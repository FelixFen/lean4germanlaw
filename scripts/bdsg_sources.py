#!/usr/bin/env python3
"""Print pinned BDSG sections (doknr, sha256, Absatztexte) for excerpt pinpointing.

Usage: python3 scripts/bdsg_sources.py 1 26 37a
Excerpts in sources/bdsg-packages/*.json must appear verbatim (normalized
whitespace) inside the Absatz (absatz field) or Nummer (nummer field) given.
"""

import json
import re
import sys
from pathlib import Path
from xml.etree import ElementTree as ET
from zipfile import ZipFile

from fetch_sources import ROOT, normalized_text, section_digest, sections

SOURCE = ROOT / "sources/bdsg-manifest.json"


def load_root():
    source = json.loads(SOURCE.read_text(encoding="utf-8"))
    with ZipFile(ROOT / source["path"]) as zipped:
        xml = zipped.read(source["xmlMember"])
    return source, ET.fromstring(xml)


def main(argv):
    source, root = load_root()
    nodes = sections(root)
    for number in argv[1:]:
        node = nodes.get(number)
        if node is None:
            print(f"§ {number} NICHT GEFUNDEN")
            continue
        print(f"\n===== § {number} {node.findtext('metadaten/titel', '')}")
        print(f"xmlDocumentId={node.get('doknr')} sha256={section_digest(node)} normSet={source['id']}")
        body = node.find("textdaten/text")
        for paragraph in body.findall("Content/P"):
            print(normalized_text(paragraph))
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
