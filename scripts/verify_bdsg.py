#!/usr/bin/env python3
"""Verify the BDSG package sources, Lean declarations, and demo cases."""

import argparse
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from xml.etree import ElementTree as ET
from zipfile import BadZipFile, ZipFile

from bgb_inventory import Row
from fetch_sources import ROOT, normalized_text, section_digest, sections, sha256, stand
from verify_packages import (
    archived_package_source, import_modules, json_report, make_report, markdown, md_cell, prepare_audit_shards,
    read_json, report_index, require_list, require_strings, verify_audit, verify_external_sources,
    verify_interpretive_sources, verify_promulgation_sources, verify_runtime, verify_statement, write_case_archive,
)

DOCUMENT = "BJNR209710017"


def load_source():
    source = read_json(ROOT / "sources/bdsg-manifest.json")
    archive = archived_package_source(source, ".zip", r"https://www\.gesetze-im-internet\.de/bdsg_2018/xml\.zip")
    with ZipFile(archive) as zipped:
        xml = zipped.read(source["xmlMember"])
    root = ET.fromstring(xml)
    if (root.tag != "dokumente" or root.get("doknr") != DOCUMENT or source["documentId"] != DOCUMENT
            or sha256(xml) != source["xmlSha256"] or root.get("builddate") != source["providerBuildDate"]
            or stand(root) != source["providerStand"]):
        raise ValueError("Hash oder Dokumentdaten des BDSG-XML weichen ab.")
    # Die Inhaltsübersicht ist kein Normdatensatz; die gemeinsame Inventur kennt sie nicht.
    for node in root.findall("norm"):
        if node.findtext("metadaten/enbez", "") == "Inhaltsübersicht":
            root.remove(node)
    return source, root


def repealed_placeholder(node, body):
    return "(weggefallen)" in node.findtext("metadaten/titel", "") and (
        body is None or normalized_text(body) in {"", "-"}
    )


def load_packages(source, root):
    nodes = sections(root)
    packages, statement_ids = [], set()
    for path in sorted((ROOT / "sources/bdsg-packages").glob("*.json")):
        package = read_json(path)
        if (package["schemaVersion"] != 1 or package["id"] != path.stem
                or not re.fullmatch(r"[a-z0-9][a-z0-9-]*", path.stem) or package["normSet"] != source["id"]):
            raise ValueError(f"Schema, Paketkennung oder Normenstand in {path.name} weichen ab.")
        for module in import_modules(package):
            if not ROOT.joinpath(*module.split(".")).with_suffix(".lean").is_file():
                raise ValueError(f"Lean-Modul {module} für {path.stem} fehlt.")
        require_strings(package["limits"], f"Modellgrenzen für {path.stem}")
        package_sections = require_list(package["sections"], f"Paragraphen für {path.stem}")
        if not package_sections:
            raise ValueError(f"{path.name} enthält keine Paragraphen.")
        numbers = set()
        seen_packages = set()
        for section in package_sections:
            number = section["paragraph"]
            node = nodes.get(number)
            if (node is None or number in numbers or section["xmlDocumentId"] != node.get("doknr")
                    or section["sha256"] != section_digest(node) or type(section["inventoryComplete"]) is not bool):
                raise ValueError(f"Ungültiger BDSG-Quellanker für § {number} in {path.name}.")
            body = node.find("textdaten/text")
            if body is None or not normalized_text(body) or repealed_placeholder(node, body):
                raise ValueError(f"§ {number} hat keinen Normtext im geprüften BDSG-Stand.")
            numbers.add(number)
            statements = require_list(section["statements"], f"Aussagen § {number}")
            if not statements:
                raise ValueError(f"§ {number} hat keine verzeichneten Aussagen.")
            for statement in statements:
                verify_statement(statement, number, node, {}, statement_ids)
                seen_packages.add(statement["id"])
        verify_external_sources(package)
        verify_interpretive_sources(package)
        verify_promulgation_sources(package)
        packages.append(package)
    if not packages:
        raise ValueError("Keine BDSG-Normpakete gefunden.")
    return packages


def inventory(source, root, packages):
    modeled, complete = set(), set()
    for package in packages:
        for section in package["sections"]:
            number = section["paragraph"]
            claims = section["statements"]
            if any(claim["status"] == "modeled" for claim in claims):
                modeled.add(number)
            if section["inventoryComplete"] and all(claim["status"] == "modeled" for claim in claims):
                complete.add(number)
    books, chapters = {}, []
    seen_ids, seen_numbers = set(), set()
    current = None
    part_code = None
    for node in root.findall("norm"):
        document_id = node.get("doknr")
        if not document_id or document_id in seen_ids:
            raise ValueError("Fehlende oder doppelte XML-Dokumentkennung im BDSG.")
        seen_ids.add(document_id)
        unit = node.find("metadaten/gliederungseinheit")
        if unit is not None:
            code = " ".join(unit.findtext("gliederungskennzahl", "").split())
            bez = " ".join(unit.findtext("gliederungsbez", "").split())
            heading = " ".join(unit.findtext("gliederungstitel", "").split()) or bez
            if not re.fullmatch(r"(?:[0-9]{3}){1,3}", code):
                raise ValueError(f"Ungültige BDSG-Gliederungskennung {code}.")
            if len(code) == 3:
                part_code = code
                if code in books:
                    raise ValueError(f"Doppelte Teilkennung {code}.")
                books[code] = heading
            elif part_code is None or code[:3] != part_code:
                raise ValueError(f"Unbekannter Teil zu {code}.")
            current = {"book": int(code[:3]) // 10, "code": code, "title": heading,
                       "bez": bez, "provisions": []}
            chapters.append(current)
            continue
        label = " ".join(node.findtext("metadaten/enbez", "").split())
        if not label:
            if document_id != source["documentId"]:
                raise ValueError(f"Ungegliederter BDSG-Datensatz {document_id}.")
            continue
        if current is None:
            raise ValueError(f"BDSG-Norm außerhalb einer Gliederungseinheit: {label}.")
        if not re.fullmatch(r"§ [1-9][0-9]*[a-z]*", label):
            raise ValueError(f"Unbekannter BDSG-Paragraphenschlüssel {label}.")
        number = label.removeprefix("§ ")
        if number in seen_numbers:
            raise ValueError(f"Doppelter BDSG-Paragraph {label}.")
        seen_numbers.add(number)
        body = node.find("textdaten/text")
        if repealed_placeholder(node, body):
            status = "repealed"
        elif body is not None and normalized_text(body):
            status = "complete" if number in complete else "partial" if number in modeled else "pending"
        else:
            raise ValueError(f"BDSG-Norm ohne erkennbare Einordnung: {label}.")
        notes = node.findall("textdaten/fussnoten") + node.findall("textdaten/text/Footnotes")
        current["provisions"].append({
            "paragraph": number, "label": label, "status": status,
            "xmlDocumentId": document_id,
            "title": " ".join(node.findtext("metadaten/titel", "").split()),
            "text": normalized_text(body) if body is not None else "",
            "footnotes": [normalized_text(note) for note in notes if normalized_text(note)],
        })
    statuses = [p["status"] for c in chapters for p in c["provisions"]]
    return {
        "normSet": source["id"], "xmlRecords": len(root.findall("norm")), "books": books,
        "provisionsWithText": sum(statuses.count(s) for s in ("complete", "partial", "pending")),
        "provisionsComplete": statuses.count("complete"),
        "chapters": chapters,
    }


def report_rows(coverage):
    for code, title in coverage["books"].items():
        book = int(code) // 10
        yield Row(0, "", "book", book, "", "", code, title, "", "", "structure", "structure")
        for chapter in coverage["chapters"]:
            if chapter["book"] != book:
                continue
            for entry in chapter["provisions"]:
                if entry["status"] in {"complete", "partial", "pending"}:
                    yield Row(0, entry["xmlDocumentId"], "section", book, entry["label"],
                              entry["paragraph"], chapter["code"], entry["title"], entry["text"],
                              "\n".join(entry["footnotes"]), entry["status"], "text")


def inventory_markdown(coverage):
    lines = [
        "# Strukturelles Inventar des Bundesdatenschutzgesetzes", "",
        f"Geprüfter Normenstand `{coverage['normSet']}` mit {coverage['xmlRecords']} XML-Datensätzen "
        f"und {coverage['provisionsWithText']} Paragraphen mit Normtext.",
        "[Vollständiges Inventar](bdsg-inventar.json) · [Quellenmanifest](../sources/bdsg-manifest.json)", "",
        "| Teil/Kapitel/Abschnitt | Titel | Normtext | Modelliert | Teilweise | Ausstehend |",
        "|---|---|---:|---:|---:|---:|",
    ]
    for chapter in coverage["chapters"]:
        statuses = [entry["status"] for entry in chapter["provisions"]]
        complete, partial, missing = (statuses.count(s) for s in ("complete", "partial", "pending"))
        lines.append(f"| `{chapter['code']}` {md_cell(chapter['bez'])} | {md_cell(chapter['title'])} | {complete + partial + missing} "
                     f"| {complete} | {partial} | {missing} |")
    return "\n".join(lines) + "\n"


def verify(source, root, packages, coverage, clean):
    if clean:
        subprocess.run(["lake", "clean"], cwd=ROOT, check=True)
    subprocess.run(["lake", "build", "bdsg-demo"], cwd=ROOT, check=True)
    reports = ROOT / "reports"
    reports.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".verify-bdsg-", dir=reports) as directory:
        scratch = Path(directory)
        runtime = scratch / "runtime.json"
        with runtime.open("wb") as out:
            subprocess.run(["lake", "exe", "bdsg-demo", "--json"], cwd=ROOT, stdout=out, check=True)
        runs = verify_runtime(packages, source, {}, runtime)
        prepare_audit_shards(packages, scratch / "audit")
        audit_log = scratch / "bdsg-pakete-axiome.txt"
        with audit_log.open("wb") as target:
            for shard in sorted((scratch / "audit").glob("Part*.lean")):
                target.write(subprocess.check_output(["lake", "env", "lean", str(shard)], cwd=ROOT))
        audit = verify_audit(packages, audit_log)
        report = make_report(source, list(report_rows(coverage)), {}, packages, audit, runs)
        index = scratch / "bdsg-pakete.json"
        archive = scratch / "bdsg-pakete-faelle.json.gz"
        write_case_archive(archive, report)
        index.write_text(json_report(report_index(report, archive)), encoding="utf-8")
        artifacts = {
            "bdsg-pakete.md": markdown(report, index, archive, statute="BDSG",
                                       manifest="bdsg-manifest.json", package_directory="bdsg-packages"),
            "bdsg-inventar.json": json_report(coverage),
            "bdsg-inventar.md": inventory_markdown(coverage),
        }
        for file, text in artifacts.items():
            (scratch / file).write_text(text, encoding="utf-8")
        for path in (audit_log, index, archive, *(scratch / file for file in artifacts)):
            path.replace(reports / path.name)
    cases = sum(len(run["cases"]) for run in runs.values())
    print(f"{len(packages)} BDSG-Normpakete mit {len(audit['proofNames'])} Lean-Nachweisen und {cases} Fällen geprüft.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory", action="store_true", help="BDSG-Inventur und Modellabdeckung als JSON")
    parser.add_argument("--clean", action="store_true", help="Build vor der Prüfung neu erstellen")
    args = parser.parse_args()
    try:
        source, root = load_source()
        try:
            packages = load_packages(source, root)
        except ValueError as error:
            if "Keine BDSG-Normpakete gefunden." not in str(error):
                raise
            packages = []
        coverage = inventory(source, root, packages)
        if args.inventory:
            print(json.dumps(coverage, ensure_ascii=False, indent=2))
        else:
            verify(source, root, packages, coverage, args.clean)
    except (OSError, ValueError, KeyError, TypeError, ET.ParseError, BadZipFile, subprocess.CalledProcessError) as error:
        print(str(error), file=sys.stderr)
        raise SystemExit(1) from error
