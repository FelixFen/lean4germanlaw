#!/usr/bin/env python3
"""Print pinned UWG XML sections (doknr, digest, normalized text) for packet authors."""

import argparse
import json
import sys
from pathlib import Path
from xml.etree import ElementTree as ET
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fetch_sources import ROOT, normalized_text, section_digest, sections  # noqa: E402


def load():
    source = json.loads((ROOT / "sources/uwg-manifest.json").read_text(encoding="utf-8"))
    with ZipFile(ROOT / source["path"]) as zipped:
        root = ET.fromstring(zipped.read(source["xmlMember"]))
    return source, root


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paragraphs", nargs="*", help="Paragraphen, z. B. 1 3a 5 7 (ohne §); leer = alle")
    args = parser.parse_args()
    source, root = load()
    indexed = sections(root)
    print(f"normSet={source['id']} doknr={source['documentId']} build={source['providerBuildDate']}")
    for number in (args.paragraphs or sorted(indexed, key=lambda s: (len(s), s))):
        node = indexed.get(number)
        if node is None:
            print(f"§ {number}: FEHLT")
            continue
        print(f"\n§ {number} | {node.findtext('metadaten/titel', '')} | {node.get('doknr')} | sha256={section_digest(node)}")
        body = node.find("textdaten/text")
        if body is not None:
            for paragraph in body.findall("./Content/P"):
                print(f"  {normalized_text(paragraph)}")


if __name__ == "__main__":
    main()
