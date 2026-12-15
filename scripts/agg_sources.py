#!/usr/bin/env python3
"""Print pinned AGG sections (GiI XML) for packet modeling.

Usage:
  python3 scripts/agg_sources.py list
  python3 scripts/agg_sources.py section 3
  python3 scripts/agg_sources.py section 19 --absatz 1
"""

import argparse
import json
import re
import sys
from pathlib import Path
from xml.etree import ElementTree as ET
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fetch_sources import ROOT, normalized_text, section_digest, sections, sha256, stand  # noqa: E402


def load():
    source = json.loads((ROOT / "sources/agg-manifest.json").read_text(encoding="utf-8"))
    with ZipFile(ROOT / source["path"]) as zipped:
        xml = zipped.read(source["xmlMember"])
    if sha256(xml) != source["xmlSha256"]:
        raise ValueError("Abweichende XML-Prüfsumme des AGG-Archivs.")
    root = ET.fromstring(xml)
    if root.get("doknr") != source["documentId"] or root.get("builddate") != source["providerBuildDate"] or stand(root) != source["providerStand"]:
        raise ValueError("Abweichende Dokumentdaten des AGG-XML.")
    return source, root


def key(text):
    match = re.match(r"(\d+)(.*)", text)
    return (int(match.group(1)), match.group(2)) if match else (10**9, text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("list", help="alle Paragraphen mit Doknr, Titel und Digest")
    sec = sub.add_parser("section", help="Normaltext eines Paragraphen")
    sec.add_argument("paragraph")
    sec.add_argument("--absatz", help="nur dieser Absatz (z. B. 1 oder 2a)")
    args = parser.parse_args()
    source, root = load()
    indexed = sections(root)
    if args.command == "list":
        for number in sorted(indexed, key=key):
            node = indexed[number]
            print(f"§ {number}\t{node.get('doknr')}\t{section_digest(node)}\t{node.findtext('metadaten/titel', '')}")
        return 0
    node = indexed.get(args.paragraph)
    if node is None:
        print(f"§ {args.paragraph} nicht im gepinnten Stand.", file=sys.stderr)
        return 1
    print(f"§ {args.paragraph} {node.get('doknr')} sha256={section_digest(node)}")
    print(node.findtext("metadaten/titel", ""))
    body = node.find("textdaten/text")
    for paragraph in body.findall(".//P") if body is not None else []:
        text = normalized_text(paragraph)
        if not text:
            continue
        match = re.match(r"^\((\d+[a-z]?)\)\s*(.*)$", text)
        absatz = match.group(1) if match else None
        if args.absatz and absatz != args.absatz:
            continue
        print(text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
