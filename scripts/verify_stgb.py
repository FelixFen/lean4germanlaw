#!/usr/bin/env python3
"""Verify the StGB package sources, Lean declarations, and demo cases."""

import argparse
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from xml.etree import ElementTree as ET
from zipfile import BadZipFile, ZipFile

from fetch_sources import ROOT, normalized_text, section_digest, sections, sha256, stand
from verify_hgb import inventory, report_rows
from verify_packages import (
    archived_package_source, import_modules, json_report, make_report, markdown, md_cell, prepare_audit_shards,
    read_json, report_index, require_list, require_strings, verify_audit, verify_external_sources,
    verify_interpretive_sources, verify_promulgation_sources, verify_runtime, verify_statement, write_case_archive,
)

DOCUMENT = "BJNR001270871"


def load_source():
    source = read_json(ROOT / "sources/stgb-manifest.json")
    archive = archived_package_source(source, ".zip", r"https://www\.gesetze-im-internet\.de/stgb/xml\.zip")
    with ZipFile(archive) as zipped:
        xml = zipped.read(source["xmlMember"])
    root = ET.fromstring(xml)
    if (root.tag != "dokumente" or root.get("doknr") != DOCUMENT or source["documentId"] != DOCUMENT
            or sha256(xml) != source["xmlSha256"] or root.get("builddate") != source["providerBuildDate"]
            or stand(root) != source["providerStand"]):
        raise ValueError("Hash oder Dokumentdaten des StGB-XML weichen ab.")
    # Die Inhaltsübersicht ist kein Normdatensatz; die gemeinsame Inventur kennt sie nicht.
    for node in root.findall("norm"):
        if node.findtext("metadaten/enbez", "") == "Inhaltsübersicht":
            root.remove(node)
    # Die Teile des StGB tragen ihren Namen in der Bezeichnung statt im Titel.
    for unit in root.findall("norm/metadaten/gliederungseinheit"):
        title = unit.find("gliederungstitel")
        if title is not None and not (title.text or "").strip():
            title.text = unit.findtext("gliederungsbez", "")
    return source, root


def load_packages(source, root):
    nodes = sections(root)
    packages, statement_ids = [], set()
    for path in sorted((ROOT / "sources/stgb-packages").glob("*.json")):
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
                raise ValueError(f"Ungültiger StGB-Quellanker für § {number} in {path.name}.")
            body = node.find("textdaten/text")
            if body is None or not normalized_text(body):
                raise ValueError(f"§ {number} hat keinen Normtext im geprüften StGB-Stand.")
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
        raise ValueError("Keine StGB-Normpakete gefunden.")
    return packages


def inventory_markdown(coverage):
    lines = [
        "# Strukturelles Inventar des Strafgesetzbuchs", "",
        f"Geprüfter Normenstand `{coverage['normSet']}` mit {coverage['xmlRecords']} XML-Datensätzen "
        f"und {coverage['provisionsWithText']} Paragraphen mit Normtext.",
        "[Vollständiges Inventar](stgb-inventar.json) · [Quellenmanifest](../sources/stgb-manifest.json)", "",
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
    subprocess.run(["lake", "build", "stgb-demo"], cwd=ROOT, check=True)
    reports = ROOT / "reports"
    with tempfile.TemporaryDirectory(prefix=".verify-stgb-", dir=reports) as directory:
        scratch = Path(directory)
        runtime = scratch / "runtime.json"
        with runtime.open("wb") as out:
            subprocess.run(["lake", "exe", "stgb-demo", "--json"], cwd=ROOT, stdout=out, check=True)
        runs = verify_runtime(packages, source, {}, runtime)
        prepare_audit_shards(packages, scratch / "audit")
        audit_log = scratch / "stgb-pakete-axiome.txt"
        with audit_log.open("wb") as target:
            for shard in sorted((scratch / "audit").glob("Part*.lean")):
                target.write(subprocess.check_output(["lake", "env", "lean", str(shard)], cwd=ROOT))
        audit = verify_audit(packages, audit_log)
        report = make_report(source, list(report_rows(coverage)), {}, packages, audit, runs)
        index = scratch / "stgb-pakete.json"
        archive = scratch / "stgb-pakete-faelle.json.gz"
        write_case_archive(archive, report)
        index.write_text(json_report(report_index(report, archive)), encoding="utf-8")
        artifacts = {
            "stgb-pakete.md": markdown(report, index, archive, statute="StGB",
                                       manifest="stgb-manifest.json", package_directory="stgb-packages"),
            "stgb-inventar.json": json_report(coverage),
            "stgb-inventar.md": inventory_markdown(coverage),
        }
        for file, text in artifacts.items():
            (scratch / file).write_text(text, encoding="utf-8")
        for path in (audit_log, index, archive, *(scratch / file for file in artifacts)):
            path.replace(reports / path.name)
    cases = sum(len(run["cases"]) for run in runs.values())
    print(f"{len(packages)} StGB-Normpakete mit {len(audit['proofNames'])} Lean-Nachweisen und {cases} Fällen geprüft.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory", action="store_true", help="StGB-Inventur und Modellabdeckung als JSON")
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
