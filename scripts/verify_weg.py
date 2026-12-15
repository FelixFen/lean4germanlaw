#!/usr/bin/env python3
"""Verify the WEG package sources, Lean declarations, and demo cases."""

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
    archived_package_source, import_modules, json_report, make_report, markdown, md_cell,
    prepare_audit_shards, read_json, report_index, require_list, require_strings, verify_audit,
    verify_external_sources, verify_interpretive_sources, verify_promulgation_sources,
    verify_runtime, verify_statement, write_case_archive,
)

DOCUMENT = "BJNR001750951"


def load_source():
    source = read_json(ROOT / "sources/weg-manifest.json")
    archive = archived_package_source(
        source, ".zip", r"https://www\.gesetze-im-internet\.de/woeigg/xml\.zip")
    with ZipFile(archive) as zipped:
        xml = zipped.read(source["xmlMember"])
    root = ET.fromstring(xml)
    if (root.tag != "dokumente" or root.get("doknr") != DOCUMENT or source["documentId"] != DOCUMENT
            or sha256(xml) != source["xmlSha256"] or root.get("builddate") != source["providerBuildDate"]
            or stand(root) != source["providerStand"]):
        raise ValueError("Hash oder Dokumentdaten des WEG-XML weichen ab.")
    # The Teile/Abschnitte of the WEG carry their name in the Bezeichnung rather than the title.
    for unit in root.findall("norm/metadaten/gliederungseinheit"):
        title = unit.find("gliederungstitel")
        if title is not None and not (title.text or "").strip():
            title.text = unit.findtext("gliederungsbez", "")
    return source, root


def repealed_placeholder(node, body):
    return "(weggefallen)" in node.findtext("metadaten/titel", "") and (
        body is None or normalized_text(body) in {"", "-"}
    )


def load_packages(source, root):
    nodes = sections(root)
    packages, statement_ids = [], set()
    for path in sorted((ROOT / "sources/weg-packages").glob("*.json")):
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
        for section in package_sections:
            number = section["paragraph"]
            node = nodes.get(number)
            if (node is None or number in numbers or section["xmlDocumentId"] != node.get("doknr")
                    or section["sha256"] != section_digest(node) or type(section["inventoryComplete"]) is not bool):
                raise ValueError(f"Ungültiger WEG-Quellanker für § {number} in {path.name}.")
            body = node.find("textdaten/text")
            if body is None or not normalized_text(body) or repealed_placeholder(node, body):
                raise ValueError(f"§ {number} hat keinen Normtext im geprüften WEG-Stand.")
            numbers.add(number)
            statements = require_list(section["statements"], f"Aussagen § {number}")
            if not statements:
                raise ValueError(f"§ {number} hat keine verzeichneten Aussagen.")
            for statement in statements:
                verify_statement(statement, number, node, {}, statement_ids)
        verify_external_sources(package)
        verify_interpretive_sources(package)
        verify_promulgation_sources(package)
        packages.append(package)
    if not packages:
        raise ValueError("Keine WEG-Normpakete gefunden.")
    return packages


def inventory(source, root, packages):
    # Adapted from verify_hgb.inventory: the WEG has Teile (3-digit codes) with
    # Abschnitte (6-digit codes) only under Teil 1; Teile 2-4 carry paragraphs directly.
    modeled, complete = set(), set()
    for package in packages:
        for section in package["sections"]:
            number = section["paragraph"]
            claims = section["statements"]
            if any(claim["status"] == "modeled" for claim in claims):
                modeled.add(number)
            if section["inventoryComplete"] and all(claim["status"] == "modeled" for claim in claims):
                complete.add(number)

    books, chapters, seen_ids, seen_numbers = {}, {}, set(), set()
    book = chapter = None
    for node in root:
        document_id = node.get("doknr")
        if not document_id or document_id in seen_ids:
            raise ValueError("Fehlende oder doppelte XML-Dokumentkennung im WEG.")
        seen_ids.add(document_id)
        code = node.findtext("metadaten/gliederungseinheit/gliederungskennzahl", "")
        label = " ".join(node.findtext("metadaten/enbez", "").split())
        if code:
            if not re.fullmatch(r"(?:[0-9]{3}){1,5}", code):
                raise ValueError(f"Ungültige WEG-Gliederungskennung {code}.")
            heading = " ".join(node.findtext("metadaten/gliederungseinheit/gliederungstitel", "").split())
            if len(code) == 3:
                book, chapter = code, code
                if book in books:
                    raise ValueError(f"Doppelte Teilkennung {book}.")
                books[book] = heading
                chapters[chapter] = {"book": book, "code": chapter, "title": heading, "provisions": []}
            elif len(code) == 6:
                if code[:3] != book or code in chapters:
                    raise ValueError(f"Unbekannter Teil oder doppelter Abschnitt {code}.")
                chapter = code
                chapters[chapter] = {"book": book, "code": chapter, "title": heading, "provisions": []}
            elif chapter is None or code[:6] != chapter:
                raise ValueError(f"Unbekannter Abschnitt zu {code}.")
            continue
        if not label:
            if document_id != source["documentId"]:
                raise ValueError(f"Ungegliederter WEG-Datensatz {document_id}.")
            continue
        if chapter is None:
            raise ValueError(f"WEG-Norm außerhalb eines Teils/Abschnitts: {label}.")
        if label.startswith("(XXXX) §§ "):
            marker = {"label": label.removeprefix("(XXXX) "), "status": "range-marker"}
        else:
            if not re.fullmatch(r"§ [1-9][0-9]*[a-z]*", label):
                raise ValueError(f"Unbekannter WEG-Paragraphenschlüssel {label}.")
            number = label.removeprefix("§ ")
            if number in seen_numbers:
                raise ValueError(f"Doppelte WEG-Paragraph {label}.")
            seen_numbers.add(number)
            body = node.find("textdaten/text")
            if repealed_placeholder(node, body):
                status = "repealed"
            elif body is not None and normalized_text(body):
                status = "complete" if number in complete else "partial" if number in modeled else "pending"
            else:
                raise ValueError(f"WEG-Norm ohne erkennbare Einordnung: {label}.")
            marker = {"paragraph": number, "label": label, "status": status}
        body = node.find("textdaten/text")
        notes = node.findall("textdaten/fussnoten") + node.findall("textdaten/text/Footnotes")
        chapters[chapter]["provisions"].append(dict(
            marker, xmlDocumentId=document_id,
            title=" ".join(node.findtext("metadaten/titel", "").split()),
            text=normalized_text(body) if body is not None else "",
            footnotes=[normalized_text(note) for note in notes if normalized_text(note)],
        ))
    statuses = [p["status"] for c in chapters.values() for p in c["provisions"]]
    return {
        "normSet": source["id"], "xmlRecords": len(root), "books": books,
        "provisionsWithText": sum(statuses.count(s) for s in ("complete", "partial", "pending")),
        "provisionsComplete": statuses.count("complete"),
        "chapters": list(chapters.values()),
    }


def report_rows(coverage):
    for book, title in coverage["books"].items():
        yield Row(0, "", "book", int(book) // 10, "", "", book, title, "", "", "structure", "structure")
        for chapter in coverage["chapters"]:
            if chapter["book"] != book:
                continue
            for entry in chapter["provisions"]:
                if entry["status"] in {"complete", "partial", "pending"}:
                    yield Row(0, entry["xmlDocumentId"], "section", int(book) // 10, entry["label"],
                              entry["paragraph"], chapter["code"], entry["title"], entry["text"],
                              "\n".join(entry["footnotes"]), entry["status"], "text")


def inventory_markdown(coverage):
    lines = [
        "# Strukturelles Inventar des Wohnungseigentumsgesetzes", "",
        f"Geprüfter Normenstand `{coverage['normSet']}` mit {coverage['xmlRecords']} XML-Datensätzen "
        f"und {coverage['provisionsWithText']} Paragraphen mit Normtext.",
        "[Vollständiges Inventar](weg-inventar.json) · [Quellenmanifest](../sources/weg-manifest.json)", "",
        "| Teil und Abschnitt | Titel | Normtext | Modelliert | Teilweise | Ausstehend |",
        "|---|---|---:|---:|---:|---:|",
    ]
    for chapter in coverage["chapters"]:
        statuses = [entry["status"] for entry in chapter["provisions"]]
        complete, partial, missing = (statuses.count(s) for s in ("complete", "partial", "pending"))
        lines.append(f"| `{chapter['code']}` | {md_cell(chapter['title'])} | {complete + partial + missing} "
                     f"| {complete} | {partial} | {missing} |")
    return "\n".join(lines) + "\n"


def verify(source, root, packages, coverage, clean):
    if clean:
        subprocess.run(["lake", "clean"], cwd=ROOT, check=True)
    subprocess.run(["lake", "build", "weg-demo"], cwd=ROOT, check=True)
    reports = ROOT / "reports"
    with tempfile.TemporaryDirectory(prefix=".verify-weg-", dir=reports) as directory:
        scratch = Path(directory)
        runtime = scratch / "runtime.json"
        with runtime.open("wb") as out:
            subprocess.run(["lake", "exe", "weg-demo", "--json"], cwd=ROOT, stdout=out, check=True)
        runs = verify_runtime(packages, source, {}, runtime)
        prepare_audit_shards(packages, scratch / "audit")
        audit_log = scratch / "weg-pakete-axiome.txt"
        with audit_log.open("wb") as target:
            for shard in sorted((scratch / "audit").glob("Part*.lean")):
                target.write(subprocess.check_output(["lake", "env", "lean", str(shard)], cwd=ROOT))
        audit = verify_audit(packages, audit_log)
        report = make_report(source, list(report_rows(coverage)), {}, packages, audit, runs)
        index = scratch / "weg-pakete.json"
        archive = scratch / "weg-pakete-faelle.json.gz"
        write_case_archive(archive, report)
        index.write_text(json_report(report_index(report, archive)), encoding="utf-8")
        artifacts = {
            "weg-pakete.md": markdown(report, index, archive, statute="WEG",
                                       manifest="weg-manifest.json", package_directory="weg-packages"),
            "weg-inventar.json": json_report(coverage),
            "weg-inventar.md": inventory_markdown(coverage),
        }
        for file, text in artifacts.items():
            (scratch / file).write_text(text, encoding="utf-8")
        for path in (audit_log, index, archive, *(scratch / file for file in artifacts)):
            path.replace(reports / path.name)
    cases = sum(len(run["cases"]) for run in runs.values())
    print(f"{len(packages)} WEG-Normpakete mit {len(audit['proofNames'])} Lean-Nachweisen und {cases} Fällen geprüft.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory", action="store_true", help="WEG-Inventur und Modellabdeckung als JSON")
    parser.add_argument("--clean", action="store_true", help="Build vor der Prüfung neu erstellen")
    args = parser.parse_args()
    try:
        source, root = load_source()
        packages = load_packages(source, root)
        coverage = inventory(source, root, packages)
        if args.inventory:
            print(json.dumps(coverage, ensure_ascii=False, indent=2))
        else:
            verify(source, root, packages, coverage, args.clean)
    except (OSError, ValueError, KeyError, TypeError, ET.ParseError, BadZipFile, subprocess.CalledProcessError) as error:
        print(str(error), file=sys.stderr)
        raise SystemExit(1) from error
