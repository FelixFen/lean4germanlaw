#!/usr/bin/env python3
"""Print pinned DSGVO (FMX4) article anchors for packet authors.

Usage: python3 scripts/dsgvo_sources.py [4 5 33 ...]   (no args = all articles)
       python3 scripts/dsgvo_sources.py --check '<json statement>' ARTICLE

Statement shape for --check (excerpt binding used by verify_dsgvo.py):
  {"absatz": "1"|null, "satz": 1|null, "nummer": 1|null, "buchstabe": "a"|null,
   "excerpt": "..."}
- buchstabe: excerpt must occur in the alphabetically indexed ITEM of the
  alpha LIST inside that Absatz (Art. 5 Abs. 1 lit. a-f, Art. 6 Abs. 1 lit. a-f, ...).
- nummer: excerpt must occur in the numbered ITEM of the ARAB LIST
  (Art. 4 definitions Nr. 1-26 at article level, absatz=null).
- otherwise: excerpt must occur in the normalised text of that Absatz
  (whitespace collapsed; FMX4 concatenates list markers without spaces,
  so keep excerpts inside a single TXT/ALINEA run where possible).
"""

import hashlib
import json
import re
import sys
from pathlib import Path
from xml.etree import ElementTree as ET

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fetch_sources import ROOT, sha256
from verify_packages import read_json


def norm_text(element):
    return " ".join("".join(element.itertext()).split())


def article_digest(article):
    return sha256(ET.tostring(article, encoding="utf-8"))


def load_articles():
    source = read_json(ROOT / "sources/dsgvo-manifest.json")
    data = (ROOT / source["path"]).read_bytes()
    if sha256(data) != source["sha256"]:
        raise ValueError("Hash der archivierten DSGVO-FMX4-Datei weicht ab.")
    root = ET.fromstring(data)
    articles = {a.get("IDENTIFIER"): a for a in root.iter("ARTICLE")}
    return source, root, articles


def matches_excerpt(article, statement):
    excerpt = " ".join(str(statement["excerpt"]).split())
    absatz, nummer, buchstabe = statement.get("absatz"), statement.get("nummer"), statement.get("buchstabe")
    container = article
    if absatz is not None:
        parag = next((p for p in article.findall("PARAG")
                      if (p.findtext("NO.PARAG", "") or "").strip() == f"({absatz})"), None)
        if parag is None:
            return False
        container = parag
    if buchstabe is not None:
        lists = [lst for lst in container.findall(".//LIST") if lst.get("TYPE") == "alpha"]
        if not lists:
            return False
        items = lists[0].findall("ITEM")
        index = ord(buchstabe) - ord("a")
        return 0 <= index < len(items) and excerpt in norm_text(items[index])
    if nummer is not None:
        lists = [lst for lst in container.findall(".//LIST") if lst.get("TYPE") == "ARAB"]
        if not lists:
            return False
        items = lists[0].findall("ITEM")
        index = int(nummer) - 1
        return 0 <= index < len(items) and excerpt in norm_text(items[index])
    return excerpt in norm_text(container)


def main():
    args = sys.argv[1:]
    source, root, articles = load_articles()
    if args and args[0] == "--check":
        stmt = json.loads(args[1])
        article = articles.get(str(args[2]).zfill(3))
        print(matches_excerpt(article, stmt) if article is not None else False)
        return
    wanted = [str(int(a)).zfill(3) for a in args] or sorted(articles)
    for ident in wanted:
        article = articles.get(ident)
        if article is None:
            print(f"Art. {int(ident)}: NOT FOUND")
            continue
        title = norm_text(article.find("STI.ART")) if article.find("STI.ART") is not None else ""
        print(f"Art. {int(ident)} identifier={ident} sha256={article_digest(article)} title={title!r}")
        for parag in article.findall("PARAG"):
            print(f"  [{parag.get('IDENTIFIER')}] {norm_text(parag)}")
        for aline in article.findall("ALINEA"):
            for p in aline.findall("P"):
                if norm_text(p):
                    print(f"  [P] {norm_text(p)}")
            for lst in aline.findall("LIST"):
                for i, item in enumerate(lst.findall("ITEM"), 1):
                    print(f"  [item {i}] {norm_text(item)}")


if __name__ == "__main__":
    main()
