#!/usr/bin/env python3
"""Fetch/pin the GewSchG GiI XML ZIP and print pinned section anchors and texts."""

import argparse
import io
import json
import sys
import xml.etree.ElementTree as ET
from datetime import datetime, timezone
from pathlib import Path
from urllib.request import urlopen
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fetch_sources import ROOT, normalized_text, section_digest, sections, sha256, stand

URL = "https://www.gesetze-im-internet.de/gewschg/xml.zip"
DOCUMENT = "BJNR351310001"
MANIFEST = ROOT / "sources/gewschg-manifest.json"


def fetch():
    data = urlopen(URL, timeout=60).read()
    with ZipFile(io.BytesIO(data)) as zipped:
        members = zipped.namelist()
        if len(members) != 1:
            raise ValueError(f"Unerwartete ZIP-Mitglieder: {members}")
        member = members[0]
        xml = zipped.read(member)
    root = ET.fromstring(xml)
    if root.tag != "dokumente" or root.get("doknr") != DOCUMENT:
        raise ValueError("Das XML gehört nicht zum GewSchG-Dokument.")
    builddate = root.get("builddate", "")
    identity = f"gewschg-gii-xml-{builddate}"
    path = ROOT / f"sources/originals/{identity}/gewschg.zip"
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists() and path.read_bytes() != data:
        raise ValueError("Archivierte ZIP weicht vom frischen Abruf ab.")
    path.write_bytes(data)
    record = {
        "id": identity,
        "statute": "GewSchG",
        "path": f"sources/originals/{identity}/gewschg.zip",
        "url": URL,
        "retrievedAt": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "sha256": sha256(data),
        "xmlSha256": sha256(xml),
        "xmlMember": member,
        "documentId": DOCUMENT,
        "providerBuildDate": builddate,
        "providerStand": stand(root),
    }
    MANIFEST.write_text(json.dumps(record, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    return record


def load():
    source = json.loads(MANIFEST.read_text(encoding="utf-8"))
    with ZipFile(ROOT / source["path"]) as zipped:
        xml = zipped.read(source["xmlMember"])
    if sha256(xml) != source["xmlSha256"]:
        raise ValueError("Hash des GewSchG-XML weicht ab.")
    return source, ET.fromstring(xml)


def listed(element):
    out = []
    for listing in [*element.findall("DL"), *element.findall("LA/DL")]:
        for number, body in zip(listing.findall("DT"), listing.findall("DD")):
            sub = []
            for sublisting in [*body.findall("LA/DL"), *body.findall("DL")]:
                for sub_number, sub_body in zip(sublisting.findall("DT"), sublisting.findall("DD")):
                    sub.append((normalized_text(sub_number), normalized_text(sub_body)))
            out.append((normalized_text(number), normalized_text(body), sub))
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true", help="ZIP frisch abrufen, archivieren und Manifest schreiben")
    args = parser.parse_args()
    try:
        source = fetch() if args.fetch else load()[0]
        _, root = load()
        print(json.dumps(source, ensure_ascii=False, indent=2))
        for number, node in sections(root).items():
            body = node.find("textdaten/text")
            print(f"\n§ {number} {node.get('doknr')} sha256={section_digest(node)} "
                  f"titel={node.findtext('metadaten/titel', '')!r}")
            if body is None:
                continue
            for paragraph in body.findall(".//P"):
                print(f"  P: {normalized_text(paragraph)}")
                for marker, text, sub in listed(paragraph):
                    print(f"    {marker} {text}")
                    for sub_marker, sub_text in sub:
                        print(f"      {sub_marker} {sub_text}")
    except Exception as error:  # noqa: BLE001 - CLI diagnostic
        print(str(error), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
