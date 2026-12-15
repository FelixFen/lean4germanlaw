#!/usr/bin/env python3
"""Verify the ProdHaftG package sources, Lean declarations, and demo cases."""

import argparse
import json
import os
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

DOCUMENT = "BJNR021980989"


def load_source():
    source = read_json(ROOT / "sources/prodhaftg-manifest.json")
    archive = archived_package_source(source, ".zip", r"https://www\.gesetze-im-internet\.de/prodhaftg/xml\.zip")
    with ZipFile(archive) as zipped:
        xml = zipped.read(source["xmlMember"])
    root = ET.fromstring(xml)
    if (root.tag != "dokumente" or root.get("doknr") != DOCUMENT or source["documentId"] != DOCUMENT
            or sha256(xml) != source["xmlSha256"] or root.get("builddate") != source["providerBuildDate"]
            or stand(root) != source["providerStand"]):
        raise ValueError("Hash oder Dokumentdaten des ProdHaftG-XML weichen ab.")
    for node in root.findall("norm"):
        if node.findtext("metadaten/enbez", "") == "Inhaltsübersicht":
            root.remove(node)
    return source, root


def load_packages(source, root):
    nodes = sections(root)
    packages, statement_ids = [], set()
    for path in sorted((ROOT / "sources/prodhaftg-packages").glob("*.json")):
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
                raise ValueError(f"Ungültiger ProdHaftG-Quellanker für § {number} in {path.name}.")
            body = node.find("textdaten/text")
            if body is None or not normalized_text(body):
                raise ValueError(f"§ {number} hat keinen Normtext im geprüften ProdHaftG-Stand.")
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
        raise ValueError("Keine ProdHaftG-Normpakete gefunden.")
    return packages


def inventory(source, root, packages):
    # Das ProdHaftG hat keine Gliederungskennzahlen; alle Paragraphen bilden ein Kapitel.
    claims_by_para = {}
    complete_flags = {}
    for package in packages:
        for section in package["sections"]:
            number = section["paragraph"]
            claims_by_para.setdefault(number, []).extend(section["statements"])
            complete_flags[number] = complete_flags.get(number, True) and section["inventoryComplete"]
    modeled = {n for n, claims in claims_by_para.items() if any(c["status"] == "modeled" for c in claims)}
    complete = {n for n, claims in claims_by_para.items()
                if complete_flags.get(n) and all(c["status"] == "modeled" for c in claims)}
    chapter = {"code": "000", "bez": "", "title": "Produkthaftungsgesetz", "provisions": []}
    seen_ids, seen_numbers = set(), set()
    for node in root:
        document_id = node.get("doknr")
        if not document_id or document_id in seen_ids:
            raise ValueError("Fehlende oder doppelte XML-Dokumentkennung im ProdHaftG.")
        seen_ids.add(document_id)
        label = " ".join(node.findtext("metadaten/enbez", "").split())
        if not label:
            if document_id != source["documentId"]:
                raise ValueError(f"Ungegliederter ProdHaftG-Datensatz {document_id}.")
            continue
        if not re.fullmatch(r"§ [1-9][0-9]*[a-z]*", label):
            raise ValueError(f"Unbekannter ProdHaftG-Paragraphenschlüssel {label}.")
        number = label.removeprefix("§ ")
        if number in seen_numbers:
            raise ValueError(f"Doppelter ProdHaftG-Paragraph {label}.")
        seen_numbers.add(number)
        body = node.find("textdaten/text")
        text = normalized_text(body) if body is not None else ""
        if not text:
            raise ValueError(f"ProdHaftG-Norm ohne Text: {label}.")
        status = "complete" if number in complete else "partial" if number in modeled else "pending"
        notes = node.findall("textdaten/fussnoten")
        chapter["provisions"].append({
            "paragraph": number, "label": label, "status": status,
            "xmlDocumentId": document_id,
            "title": " ".join(node.findtext("metadaten/titel", "").split()),
            "text": text,
            "footnotes": [normalized_text(n) for n in notes if normalized_text(n)],
        })
    statuses = [p["status"] for p in chapter["provisions"]]
    return {
        "normSet": source["id"], "xmlRecords": len(root),
        "provisionsWithText": sum(statuses.count(s) for s in ("complete", "partial", "pending")),
        "provisionsComplete": statuses.count("complete"),
        "chapters": [chapter],
    }


def report_rows(coverage):
    for chapter in coverage["chapters"]:
        book = 1
        yield Row(0, "", "book", book, "", "", chapter["code"], chapter["title"], "", "", "structure", "structure")
        for entry in chapter["provisions"]:
            yield Row(0, entry["xmlDocumentId"], "section", book, entry["label"], entry["paragraph"],
                      chapter["code"], entry["title"], entry["text"], "\n".join(entry["footnotes"]),
                      entry["status"], "text")


def inventory_markdown(coverage):
    lines = [
        "# Strukturelles Inventar des Produkthaftungsgesetzes", "",
        f"Geprüfter Normenstand `{coverage['normSet']}` mit {coverage['xmlRecords']} XML-Datensätzen "
        f"und {coverage['provisionsWithText']} Paragraphen mit Normtext.",
        "[Vollständiges Inventar](prodhaftg-inventar.json) · [Quellenmanifest](../sources/prodhaftg-manifest.json)", "",
        "| Abschnitt | Titel | Normtext | Modelliert | Teilweise | Ausstehend |",
        "|---|---|---:|---:|---:|---:|",
    ]
    for chapter in coverage["chapters"]:
        statuses = [entry["status"] for entry in chapter["provisions"]]
        complete, partial, missing = (statuses.count(s) for s in ("complete", "partial", "pending"))
        lines.append(f"| `{chapter['code']}` {md_cell(chapter.get('bez', ''))} | {md_cell(chapter['title'])} | {complete + partial + missing} "
                     f"| {complete} | {partial} | {missing} |")
    return "\n".join(lines) + "\n"


def check_branch_source_superset(runs):
    for package_id, run in runs.items():
        for case in run["cases"]:
            for finding in case["findings"]:
                premise_sources = set()
                for key in ("witness", "refutedBy", "gaps"):
                    for item in finding[key]:
                        premise_sources.update(item.get("sources", []))
                if not premise_sources <= set(finding["sources"]):
                    raise ValueError(
                        f"Branch-Quellen in {finding['id']} ({case['id']}) enthalten die Prämissenquellen "
                        f"{sorted(premise_sources - set(finding['sources']))} nicht (Branch ⊇ Prämissen).")


def verify(source, root, packages, coverage, clean):
    env = dict(os.environ)
    env["PATH"] = str(Path.home() / ".elan/bin") + ":" + env.get("PATH", "")
    if clean:
        subprocess.run(["lake", "clean"], cwd=ROOT, check=True, env=env)
    subprocess.run(["lake", "build", "prodhaftg-demo"], cwd=ROOT, check=True, env=env)
    reports = ROOT / "reports"
    reports.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".verify-prodhaftg-", dir=reports) as directory:
        scratch = Path(directory)
        runtime = scratch / "runtime.json"
        with runtime.open("wb") as out:
            subprocess.run(["lake", "exe", "prodhaftg-demo", "--json"], cwd=ROOT, stdout=out, check=True, env=env)
        runs = verify_runtime(packages, source, {}, runtime)
        check_branch_source_superset(runs)
        prepare_audit_shards(packages, scratch / "audit")
        audit_log = scratch / "prodhaftg-pakete-axiome.txt"
        with audit_log.open("wb") as target:
            for shard in sorted((scratch / "audit").glob("Part*.lean")):
                target.write(subprocess.check_output(["lake", "env", "lean", str(shard)], cwd=ROOT, env=env))
        audit = verify_audit(packages, audit_log)
        report = make_report(source, list(report_rows(coverage)), {}, packages, audit, runs)
        index = scratch / "prodhaftg-pakete.json"
        archive = scratch / "prodhaftg-pakete-faelle.json.gz"
        write_case_archive(archive, report)
        index.write_text(json_report(report_index(report, archive)), encoding="utf-8")
        artifacts = {
            "prodhaftg-pakete.md": markdown(report, index, archive, statute="ProdHaftG",
                                           manifest="prodhaftg-manifest.json", package_directory="prodhaftg-packages"),
            "prodhaftg-inventar.json": json_report(coverage),
            "prodhaftg-inventar.md": inventory_markdown(coverage),
        }
        for file, text in artifacts.items():
            (scratch / file).write_text(text, encoding="utf-8")
        for path in (audit_log, index, archive, *(scratch / file for file in artifacts)):
            path.replace(reports / path.name)
    cases = sum(len(run["cases"]) for run in runs.values())
    print(f"{len(packages)} ProdHaftG-Normpakete mit {len(audit['proofNames'])} Lean-Nachweisen und {cases} Fällen geprüft.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory", action="store_true", help="ProdHaftG-Inventur und Modellabdeckung als JSON")
    parser.add_argument("--clean", action="store_true", help="ProdHaftG-Build vor der Prüfung neu erstellen")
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
