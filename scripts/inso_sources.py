#!/usr/bin/env python3
"""Print pinned InsO paragraph anchors (doknr, sha256, absatz texts) for packet authors.

Usage: python3 scripts/inso_sources.py [1 2 17 18 ...]   (no args = all paragraphs)
Excerpts in a package JSON must satisfy fetch_sources.matches_excerpt for the
given absatz/nummer/buchstabe; check with --check '<json statement>' PARAGRAPH.
"""
import json, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from fetch_sources import ROOT, matches_excerpt, normalized_text, section_digest, sections
from verify_packages import read_json
from zipfile import ZipFile
import xml.etree.ElementTree as ET

def load():
    source = read_json(ROOT / "sources/inso-manifest.json")
    with ZipFile(ROOT / source["path"]) as z:
        root = ET.fromstring(z.read(source["xmlMember"]))
    return source, root, sections(root)

def main():
    args = sys.argv[1:]
    source, root, nodes = load()
    if args and args[0] == "--check":
        stmt = json.loads(args[1]); para = args[2]
        print(matches_excerpt(nodes[para], stmt))
        return
    def key(p):
        num = ''.join(c for c in p if c.isdigit())
        return (int(num or 0), p)
    wanted = args or sorted(nodes, key=key)
    for para in wanted:
        node = nodes.get(para)
        if node is None:
            print(f"§ {para}: NOT FOUND"); continue
        print(f"§ {para} doknr={node.get('doknr')} sha256={section_digest(node)} titel={node.findtext('metadaten/titel','')!r}")
        body = node.find("textdaten/text")
        if body is not None:
            for p in body.findall("Content/P"):
                print("  ", normalized_text(p))

if __name__ == "__main__":
    main()
