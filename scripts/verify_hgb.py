#!/usr/bin/env python3
"""Verify the HGB package sources, Lean declarations, and demo cases."""

import re
import subprocess
import sys
import tempfile
from pathlib import Path
from xml.etree import ElementTree as ET
from zipfile import BadZipFile, ZipFile

from fetch_sources import ROOT, section_digest, sections, sha256
from verify_packages import (
    import_modules, prepare_audit, read_json, require_list, require_strings,
    verify_audit, verify_runtime, verify_statement,
)


def load_packages():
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
            numbers.add(number)
            statements = require_list(section["statements"], f"Aussagen § {number}")
            if not statements:
                raise ValueError(f"§ {number} hat keine verzeichneten Aussagen.")
            for statement in statements:
                verify_statement(statement, number, node, {}, statement_ids)
        packages.append(package)
    if not packages:
        raise ValueError("Keine HGB-Normpakete gefunden.")
    return source, packages


def verify():
    source, packages = load_packages()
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
    try:
        verify()
    except (OSError, ValueError, KeyError, TypeError, ET.ParseError, BadZipFile, subprocess.CalledProcessError) as error:
        print(str(error), file=sys.stderr)
        raise SystemExit(1) from error
