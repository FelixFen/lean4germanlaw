#!/usr/bin/env python3
"""Print pinned WEG paragraph text, digests, and excerpt checks for packet work."""

import argparse
import json
import sys
from pathlib import Path
from xml.etree import ElementTree as ET
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fetch_sources import ROOT, normalized_text, section_digest, sections, sha256, stand  # noqa: E402
from verify_packages import read_json  # noqa: E402


def load():
    source = read_json(ROOT / "sources/weg-manifest.json")
    with ZipFile(ROOT / source["path"]) as zipped:
        xml = zipped.read(source["xmlMember"])
    if sha256(xml) != source["xmlSha256"]:
        raise ValueError("XML hash mismatch")
    root = ET.fromstring(xml)
    if root.get("doknr") != source["documentId"] or root.get("builddate") != source["providerBuildDate"] or stand(root) != source["providerStand"]:
        raise ValueError("WEG metadata mismatch")
    return source, root


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paragraphs", nargs="*", help="e.g. 1 9a 20 45 (default: all)")
    parser.add_argument("--digest", action="store_true", help="print digest/json only")
    parser.add_argument("--check", nargs="+", metavar="PARA:ABSATZ:EXCERPT", help="check excerpt in paragraph/absatz")
    args = parser.parse_args()
    source, root = load()
    secs = sections(root)
    if args.check:
        from fetch_sources import matches_excerpt
        for item in args.check:
            para, absatz, excerpt = item.split(":", 2)
            stmt = {"absatz": None if absatz in ("", "-") else absatz, "nummer": None, "excerpt": excerpt}
            print(para, absatz, matches_excerpt(secs[para], stmt), excerpt[:80])
        return
    wanted = args.paragraphs or sorted(secs, key=lambda x: (int("".join(c for c in x if c.isdigit()) or 0), x))
    for num in wanted:
        node = secs[num]
        if args.digest:
            print(json.dumps({"paragraph": num, "xmlDocumentId": node.get("doknr"), "sha256": section_digest(node), "title": node.findtext("metadaten/titel", "")}, ensure_ascii=False))
        else:
            print(f"\n=== §{num} {node.findtext('metadaten/titel','')} doknr={node.get('doknr')} sha256={section_digest(node)} ===")
            for p in node.findall("textdaten/text/Content/P"):
                print(normalized_text(p))


if __name__ == "__main__":
    main()
