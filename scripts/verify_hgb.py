#!/usr/bin/env python3
"""Verify the HGB package sources, Lean declarations, and demo cases."""

import argparse
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from xml.etree import ElementTree as ET
from zipfile import BadZipFile, ZipFile

from fetch_sources import ROOT, normalized_text, section_digest, sections, sha256
from verify_packages import (
    import_modules, prepare_audit, read_json, require_list, require_strings,
    verify_audit, verify_runtime, verify_statement,
)


def load_source():
    source = read_json(ROOT / "sources/hgb-manifest.json")
    archive = ROOT / source["path"]
    if source["statute"] != "HGB" or sha256(archive.read_bytes()) != source["sha256"]:
        raise ValueError("Das archivierte HGB stimmt nicht mit dem Quellenmanifest überein.")
    with ZipFile(archive) as zipped:
        xml = zipped.read(source["xmlMember"])
    root = ET.fromstring(xml)
    if (sha256(xml) != source["xmlSha256"] or root.tag != "dokumente"
            or root.get("doknr") != source["documentId"]
            or root.get("builddate") != source["providerBuildDate"]):
        raise ValueError("Hash oder Dokumentdaten des HGB-XML weichen ab.")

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
        packages.append(package)
    if not packages:
        raise ValueError("Keine HGB-Normpakete gefunden.")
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
        chapters[chapter]["provisions"].append(marker)
    statuses = [p["status"] for c in chapters.values() for p in c["provisions"]]
    return {
        "normSet": source["id"], "xmlRecords": len(root), "books": books,
        "provisionsWithText": sum(statuses.count(s) for s in ("complete", "partial", "pending")),
        "provisionsComplete": statuses.count("complete"),
        "chapters": list(chapters.values()),
    }


def verify(source, packages):
    subprocess.run(["lake", "build", "hgb-demo"], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory(prefix="verify-hgb-") as directory:
        scratch = Path(directory)
        audit_lean = scratch / "Audit.lean"
        audit_log = scratch / "audit.txt"
        runtime = scratch / "runtime.json"
        prepare_audit(packages, audit_lean)
        with audit_log.open("wb") as out:
            subprocess.run(["lake", "env", "lean", str(audit_lean)], cwd=ROOT, stdout=out, check=True)
        with runtime.open("wb") as out:
            subprocess.run(["lake", "exe", "hgb-demo", "--json"], cwd=ROOT, stdout=out, check=True)
        audit = verify_audit(packages, audit_log)
        runs = verify_runtime(packages, source, {}, runtime)
    cases = sum(len(run["cases"]) for run in runs.values())
    print(f"{len(packages)} HGB-Normpakete mit {len(audit['proofNames'])} Lean-Nachweisen und {cases} Fällen geprüft.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--inventory", action="store_true", help="HGB-Inventur und Modellabdeckung als JSON")
    mode.add_argument("--section", help="vollständige Modellabdeckung eines HGB-Abschnitts verlangen")
    args = parser.parse_args()
    try:
        source, root = load_source()
        packages = load_packages(source, root)
        coverage = inventory(source, root, packages)
        if args.inventory:
            print(json.dumps(coverage, ensure_ascii=False, indent=2))
        else:
            if args.section:
                chapter = next((c for c in coverage["chapters"] if c["code"] == args.section), None)
                if chapter is None:
                    raise ValueError(f"Unbekannter HGB-Abschnitt {args.section}.")
                missing = [p["label"] for p in chapter["provisions"] if p["status"] in {"partial", "pending"}]
                if missing:
                    raise ValueError(f"Abschnitt {chapter['title']}: {', '.join(missing)} noch nicht vollständig modelliert.")
                print(f"Abschnitt {chapter['title']}: Modellabdeckung geprüft.")
            verify(source, packages)
    except (OSError, ValueError, KeyError, TypeError, ET.ParseError, BadZipFile, subprocess.CalledProcessError) as error:
        print(str(error), file=sys.stderr)
        raise SystemExit(1) from error
