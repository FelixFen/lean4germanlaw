#!/usr/bin/env python3
"""Pinned StGB inventory: GiI XML snapshot, section digests and numbering.

The archived ZIP is shared with the BGB packages that cite StGB provisions as
external premises (see sources/stgb-manifest.json). This module is the StGB
counterpart of bgb_inventory.py/fetch_sources.py for the one statute whose
document id differs; excerpt/digest primitives are reused from fetch_sources.
"""

import argparse
import json
import re
import sys
from xml.etree import ElementTree as ET
from zipfile import ZipFile

from fetch_sources import ROOT, matches_excerpt, normalized_text, section_digest, sha256, stand

STGB_MANIFEST = ROOT / "sources/stgb-manifest.json"
LAST_STAMM = 358


def load_source():
    # Das StGB-Manifest ist (wie die übrigen Einzelmanifests) der Quellen-
    # datensatz selbst; Normenstand und Archivhash stehen darin direkt.
    source = json.loads(STGB_MANIFEST.read_bytes())
    if source.get("statute") != "StGB" or source.get("documentId") != "BJNR001270871":
        raise ValueError("Ungültiges StGB-Quellenmanifest.")
    return source


def snapshot(source):
    path = ROOT / source["path"]
    data = path.read_bytes()
    if sha256(data) != source["sha256"]:
        raise ValueError(f"Abweichende SHA-256-Prüfsumme für {source['id']}.")
    with ZipFile(path) as archive:
        xml = archive.read(source["xmlMember"])
    if sha256(xml) != source["xmlSha256"]:
        raise ValueError("Abweichende SHA-256-Prüfsumme des enthaltenen StGB-XML.")
    root = ET.fromstring(xml)
    if root.tag != "dokumente" or root.get("doknr") != source["documentId"]:
        raise ValueError("Das XML gehört nicht zum GiI-Dokument des StGB.")
    if root.get("builddate") != source["providerBuildDate"] or stand(root) != source["providerStand"]:
        raise ValueError("Abweichende XML-Fassungsmetadaten für das StGB.")
    return root


def sections(root):
    """Paragraph nodes keyed by the number after '§ ', as in fetch_sources."""
    return {
        label.removeprefix("§ "): node
        for node in root.findall("norm")
        if (label := node.findtext("metadaten/enbez", "")).startswith("§ ")
    }


def paragraph_text(node):
    body = node.find("textdaten/text")
    return normalized_text(body) if body is not None else ""


def is_repealed(node):
    return node.findtext("metadaten/titel", "") == "(weggefallen)"


def group_marker_ranges(label):
    """'(XXXX) §§ 116 bis 119' -> range; '(XXXX) §§ 214 und 215' -> both keys."""
    match = re.search(r"§§\s*(\d+)[a-z]?\s+bis\s+(\d+)", label)
    if match:
        return list(range(int(match.group(1)), int(match.group(2)) + 1))
    return re.findall(r"(\d+[a-z]?)", label)


def inventory():
    source = load_source()
    root = snapshot(source)
    records, covered_stamm, text_paragraphs = [], set(), []
    for node in root.findall("norm"):
        label = node.findtext("metadaten/enbez", "")
        title = node.findtext("metadaten/titel", "")
        doknr = node.get("doknr")
        gliederung = node.find("metadaten/gliederungseinheit") is not None
        record = {
            "xmlDocumentId": doknr,
            "enbez": label,
            "title": title,
            "kind": "gliederung" if gliederung else ("paragraph" if label.startswith("§ ")
                    else ("marker" if label.startswith("(XXXX)") else "sonstige")),
            "repealed": is_repealed(node),
            "sha256": section_digest(node),
        }
        if label.startswith("§ "):
            key = label.removeprefix("§ ")
            record["paragraph"] = key
            match = re.match(r"(\d+)", key)
            if match:
                covered_stamm.add(int(match.group(1)))
            text = paragraph_text(node)
            record["hasSourceText"] = bool(text) and text != "-"
            if record["hasSourceText"] and not record["repealed"]:
                text_paragraphs.append(key)
        elif label.startswith("(XXXX)"):
            covered = group_marker_ranges(label)
            record["covers"] = covered
            for item in covered:
                covered_stamm.add(item if isinstance(item, int) else int(re.match(r"\d+", item).group()))
        records.append(record)
    missing = [n for n in range(1, LAST_STAMM + 1) if n not in covered_stamm]
    if missing:
        raise ValueError(f"Nummerierungslücken im StGB: {missing}")
    keys = [r["xmlDocumentId"] for r in records]
    if len(keys) != len(set(keys)):
        raise ValueError("Doppelte XML-Dokumentkennungen im StGB-Inventar.")
    return {
        "normSet": source["id"],
        "statute": "StGB",
        "documentId": source["documentId"],
        "providerBuildDate": source["providerBuildDate"],
        "xmlRecordCount": len(records),
        "paragraphRecords": sum(1 for r in records if r["kind"] == "paragraph"),
        "paragraphsWithSourceText": len(text_paragraphs),
        "repealedParagraphs": sorted([r["paragraph"] for r in records
                                      if r["kind"] == "paragraph" and r["repealed"]]),
        "groupMarkers": [{"enbez": r["enbez"], "covers": r["covers"]}
                         for r in records if r["kind"] == "marker"],
        "gliederungRecords": sum(1 for r in records if r["kind"] == "gliederung"),
        "coveredStammNumbers": [1, LAST_STAMM],
        "records": records,
    }


def section_text(number):
    source = load_source()
    node = sections(snapshot(source)).get(number)
    if node is None:
        raise ValueError(f"§ {number} ist im gepinnten StGB nicht vorhanden.")
    return node


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory", action="store_true", help="Vollständiges Inventar als JSON ausgeben")
    parser.add_argument("command", nargs="?", choices=("section", "digest"))
    parser.add_argument("paragraph", nargs="?")
    args = parser.parse_args()
    if args.inventory:
        print(json.dumps(inventory(), ensure_ascii=False, indent=2))
        return
    if args.command == "section":
        node = section_text(args.paragraph)
        print(f"§ {args.paragraph} [{node.findtext('metadaten/titel', '')}] doknr={node.get('doknr')}")
        print(f"digest={section_digest(node)}")
        for paragraph in node.findall("textdaten/text/Content/P"):
            print("ABSATZ:", normalized_text(paragraph))
        footnotes = node.find("textdaten/fussnoten")
        if footnotes is not None and normalized_text(footnotes):
            print("FUSSNOTEN:", normalized_text(footnotes))
        return
    if args.command == "digest":
        print(section_digest(section_text(args.paragraph)))
        return
    parser.error("section <Paragraph>, digest <Paragraph> oder --inventory angeben.")


if __name__ == "__main__":
    main()
