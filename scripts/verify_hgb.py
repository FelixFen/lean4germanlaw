#!/usr/bin/env python3
"""Verify the HGB package sources, Lean declarations, and demo cases."""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from xml.etree import ElementTree as ET
from zipfile import BadZipFile, ZipFile

from bgb_inventory import Row
from fetch_sources import ROOT, normalized_text, section_digest, sections, sha256, stand
from verify_packages import (
    ALLOWED_AXIOMS, archived_package_source, compare_candidate, import_modules, json_report, make_report, markdown,
    md_cell, prepare_audit_shards, read_json, report_index, require_list, require_strings, verify_audit,
    verify_external_sources, verify_interpretive_sources, verify_promulgation_sources, verify_runtime,
    verify_statement, write_case_archive,
)


def read_hgb(xml):
    root = ET.fromstring(xml)
    if root.tag != "dokumente" or root.get("doknr") != "BJNR002190897":
        raise ValueError("Das XML gehört nicht zum GiI-Dokument BJNR002190897.")
    return root


def load_archive(source):
    archive = archived_package_source(source, ".zip", r"https://www\.gesetze-im-internet\.de/hgb/xml\.zip")
    with ZipFile(archive) as zipped:
        xml = zipped.read(source["xmlMember"])
    root = read_hgb(xml)
    if (sha256(xml) != source["xmlSha256"] or root.get("doknr") != source["documentId"]
            or root.get("builddate") != source["providerBuildDate"] or stand(root) != source["providerStand"]):
        raise ValueError("Hash oder Dokumentdaten des HGB-XML weichen ab.")
    return xml, root


def load_source():
    source = read_json(ROOT / "sources/hgb-manifest.json")
    _, root = load_archive(source)
    return source, root


def load_packages(source, root):
    nodes = sections(root)
    packages, statement_ids = [], set()
    for path in sorted((ROOT / "sources/hgb-packages").glob("*.json")):
        package = read_json(path)
        if (type(package["schemaVersion"]) is not int or package["schemaVersion"] != 1
                or package["id"] != path.stem or not re.fullmatch(r"[a-z0-9][a-z0-9-]*", path.stem)
                or package["normSet"] != source["id"]):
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
                raise ValueError(f"Ungültiger HGB-Quellanker für § {number} in {path.name}.")
            body = node.find("textdaten/text")
            if body is None or not normalized_text(body):
                raise ValueError(f"§ {number} hat keinen Normtext im geprüften HGB-Stand.")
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
        raise ValueError("Keine HGB-Normpakete gefunden.")
    if source.get("interpretiveSources"):
        verify_interpretive_sources({
            "id": "hgb",
            "sections": [section for package in packages for section in package["sections"]],
            "interpretiveSources": source["interpretiveSources"],
        })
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

    books, chapters, seen_ids, seen_numbers = {}, {}, set(), set()
    book = chapter = None
    for node in root:
        document_id = node.get("doknr")
        if not document_id or document_id in seen_ids:
            raise ValueError("Fehlende oder doppelte XML-Dokumentkennung im HGB.")
        seen_ids.add(document_id)
        code = node.findtext("metadaten/gliederungseinheit/gliederungskennzahl", "")
        label = " ".join(node.findtext("metadaten/enbez", "").split())
        if code:
            if not re.fullmatch(r"(?:[0-9]{3}){1,5}", code):
                raise ValueError(f"Ungültige HGB-Gliederungskennung {code}.")
            heading = " ".join(node.findtext("metadaten/gliederungseinheit/gliederungstitel", "").split())
            if len(code) == 3:
                book, chapter = code, None
                if book in books:
                    raise ValueError(f"Doppelte Buchkennung {book}.")
                books[book] = heading
            elif len(code) == 6:
                if code[:3] != book or code in chapters:
                    raise ValueError(f"Unbekanntes Buch oder doppelter Abschnitt {code}.")
                book, chapter = code[:3], code
                chapters[chapter] = {"book": book, "code": chapter, "title": heading, "provisions": []}
            elif code[:6] != chapter:
                raise ValueError(f"Unbekannter Abschnitt zu {code}.")
            continue
        if not label:
            if document_id != source["documentId"]:
                raise ValueError(f"Ungegliederter HGB-Datensatz {document_id}.")
            continue
        if chapter is None:
            raise ValueError(f"HGB-Norm außerhalb eines Abschnitts: {label}.")
        if label.startswith("(XXXX) §§ "):
            marker = {"label": label.removeprefix("(XXXX) "), "status": "range-marker"}
        else:
            if not re.fullmatch(r"§ [1-9][0-9]*[a-z]*", label):
                raise ValueError(f"Unbekannter HGB-Paragraphenschlüssel {label}.")
            number = label.removeprefix("§ ")
            if number in seen_numbers:
                raise ValueError(f"Doppelter HGB-Paragraph {label}.")
            seen_numbers.add(number)
            body = node.find("textdaten/text")
            if body is not None and normalized_text(body):
                status = "complete" if number in complete else "partial" if number in modeled else "pending"
            elif "(weggefallen)" in node.findtext("metadaten/titel", ""):
                status = "repealed"
            else:
                raise ValueError(f"HGB-Norm ohne erkennbare Einordnung: {label}.")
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
                if entry["text"]:
                    yield Row(0, entry["xmlDocumentId"], "section", int(book) // 10, entry["label"],
                              entry["paragraph"], chapter["code"], entry["title"], entry["text"],
                              "\n".join(entry["footnotes"]), entry["status"], "text")


def inventory_markdown(coverage):
    lines = [
        "# Strukturelles Inventar des Handelsgesetzbuchs", "",
        f"Geprüfter Normenstand `{coverage['normSet']}` mit {coverage['xmlRecords']} XML-Datensätzen "
        f"und {coverage['provisionsWithText']} Paragraphen mit Normtext.",
        "[Vollständiges Inventar](hgb-inventar.json) · [Quellenmanifest](../sources/hgb-manifest.json)", "",
        "| Buch und Abschnitt | Titel | Normtext | Modelliert | Teilweise | Ausstehend |",
        "|---|---|---:|---:|---:|---:|",
    ]
    for chapter in coverage["chapters"]:
        statuses = [entry["status"] for entry in chapter["provisions"]]
        complete, partial, missing = (statuses.count(s) for s in ("complete", "partial", "pending"))
        lines.append(f"| `{chapter['code']}` | {md_cell(chapter['title'])} | {complete + partial + missing} "
                     f"| {complete} | {partial} | {missing} |")
    return "\n".join(lines) + "\n"


def compare_version(source, root, packages, candidate):
    result = compare_candidate(source, packages, candidate, read_candidate=read_hgb)
    baseline = sections(root)
    updated = sections(read_hgb(candidate.read_bytes()))
    result["inventoryChanges"] = {
        "added": sorted(updated.keys() - baseline.keys()),
        "removed": sorted(baseline.keys() - updated.keys()),
        "changed": sorted(k for k in baseline.keys() & updated.keys()
                          if section_digest(baseline[k]) != section_digest(updated[k])
                          or baseline[k].get("doknr") != updated[k].get("doknr")),
    }
    return result


def audit_packages(packages, scratch):
    shards = scratch / "audit"
    prepare_audit_shards(packages, shards)
    files = sorted(shards.glob("Part*.lean"))
    workers = os.environ.get("GLL_AUDIT_JOBS", "2")
    if not re.fullmatch(r"[1-9][0-9]?", workers):
        raise ValueError("GLL_AUDIT_JOBS muss eine positive Zahl zwischen 1 und 99 sein.")

    def run_shard(path):
        return subprocess.check_output(["lake", "env", "lean", str(path)], cwd=ROOT)

    audit_log = scratch / "hgb-pakete-axiome.txt"
    with ThreadPoolExecutor(max_workers=int(workers)) as executor, audit_log.open("wb") as target:
        for output in executor.map(run_shard, files):
            target.write(output)
    return audit_log, verify_audit(packages, audit_log)


def audit_counterchecks(source, scratch):
    log = scratch / "hgb-gegenproben-axiome.txt"
    expected, outputs = [], []
    for path in source.get("countercheckFiles", []):
        proof_file = (ROOT / path).resolve()
        if not proof_file.is_relative_to(ROOT / "GermanLegalLean/Verification") or proof_file.suffix != ".lean":
            raise ValueError(f"Ungültiger HGB-Gegenprobenpfad {path}.")
        source_text = proof_file.read_text(encoding="utf-8")
        expected.extend(re.findall(r"^#print axioms (\S+)$", source_text, re.M))
        outputs.append(subprocess.check_output(["lake", "env", "lean", str(proof_file)], cwd=ROOT, text=True))
    audit = "".join(outputs)
    entries = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", audit, re.M)
    if not expected or sorted(name.rsplit(".", 1)[-1] for name, _ in entries) != sorted(expected):
        raise ValueError("Axiomprotokoll der HGB-Gegenproben stimmt nicht mit den Prüfdateien überein.")
    for name, axioms in entries:
        if {item.strip() for item in axioms.split(",") if item.strip()} - ALLOWED_AXIOMS:
            raise ValueError(f"Unzulässige Axiome in der HGB-Gegenprobe {name}.")
    log.write_text(audit, encoding="utf-8")
    return log


def verify(source, root, packages, coverage, clean):
    if clean:
        subprocess.run(["lake", "clean"], cwd=ROOT, check=True)
    subprocess.run(["lake", "build", "hgb-demo"], cwd=ROOT, check=True)
    directory_path = ROOT / "reports"
    directory_path.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".verify-hgb-", dir=directory_path) as directory:
        scratch = Path(directory)
        runtime = scratch / "runtime.json"
        with runtime.open("wb") as out:
            subprocess.run(["lake", "exe", "hgb-demo", "--json"], cwd=ROOT, stdout=out, check=True)
        runs = verify_runtime(packages, source, {}, runtime)
        audit_log, audit = audit_packages(packages, scratch)
        countercheck_log = audit_counterchecks(source, scratch)
        report = make_report(source, list(report_rows(coverage)), {}, packages, audit, runs)
        candidate, _ = load_archive(source["comparison"])
        candidate_path = scratch / "candidate.xml"
        candidate_path.write_bytes(candidate)
        comparison = compare_version(source, root, packages, candidate_path)
        comparison["candidate"]["archivePath"] = source["comparison"]["path"]
        index = scratch / "hgb-pakete.json"
        archive = scratch / "hgb-pakete-faelle.json.gz"
        write_case_archive(archive, report)
        index.write_text(json_report(report_index(report, archive)), encoding="utf-8")
        artifacts = {
            "hgb-pakete.md": markdown(report, index, archive, statute="HGB",
                                      manifest="hgb-manifest.json", package_directory="hgb-packages"),
            "hgb-inventar.json": json_report(coverage),
            "hgb-inventar.md": inventory_markdown(coverage),
            "hgb-fassungsvergleich.json": json_report(comparison),
        }
        for file, text in artifacts.items():
            (scratch / file).write_text(text, encoding="utf-8")
        for path in (audit_log, countercheck_log, index, archive, *(scratch / file for file in artifacts)):
            path.replace(directory_path / path.name)
    cases = sum(len(run["cases"]) for run in runs.values())
    print(f"{len(packages)} HGB-Normpakete mit {len(audit['proofNames'])} Lean-Nachweisen und {cases} Fällen geprüft.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--inventory", action="store_true", help="HGB-Inventur und Modellabdeckung als JSON")
    mode.add_argument("--compare", type=Path, help="Änderungen zu einem entpackten HGB-XML als JSON")
    parser.add_argument("--section", help="vollständige Modellabdeckung eines HGB-Abschnitts verlangen")
    parser.add_argument("--clean", action="store_true", help="HGB-Build vor der Prüfung neu erstellen")
    args = parser.parse_args()
    try:
        source, root = load_source()
        packages = load_packages(source, root)
        coverage = inventory(source, root, packages)
        if args.inventory:
            print(json.dumps(coverage, ensure_ascii=False, indent=2))
        elif args.compare:
            print(json.dumps(compare_version(source, root, packages, args.compare), ensure_ascii=False, indent=2))
        else:
            if args.section:
                chapter = next((c for c in coverage["chapters"] if c["code"] == args.section), None)
                if chapter is None:
                    raise ValueError(f"Unbekannter HGB-Abschnitt {args.section}.")
                missing = [p["label"] for p in chapter["provisions"] if p["status"] in {"partial", "pending"}]
                if missing:
                    raise ValueError(f"Abschnitt {chapter['title']}: {', '.join(missing)} noch nicht vollständig modelliert.")
                print(f"Abschnitt {chapter['title']}: Modellabdeckung geprüft.")
            verify(source, root, packages, coverage, args.clean)
    except (OSError, ValueError, KeyError, TypeError, ET.ParseError, BadZipFile, subprocess.CalledProcessError) as error:
        print(str(error), file=sys.stderr)
        raise SystemExit(1) from error
