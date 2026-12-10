"""Verify the pinned tax-law XML archives and locate the modelled claims offline."""

import io
import re
from xml.etree import ElementTree as ET
from zipfile import ZipFile

from fetch_sources import ROOT, listed_bodies, normalized_text, sha256, stand
from verify_packages import read_json


SOURCE_DIR = ROOT / "sources/tax"
LAWS = ("EStG", "AO", "UStG")


def read_snapshot(source):
    archive = (SOURCE_DIR / source["archive"]).read_bytes()
    if sha256(archive) != source["sha256"]:
        raise ValueError(f"{source['law']}: ZIP-Prüfsumme weicht ab.")
    with ZipFile(io.BytesIO(archive)) as zipped:
        if zipped.namelist() != [source["xml"]]:
            raise ValueError(f"{source['law']}: Unerwarteter Archivinhalt.")
        xml = zipped.read(source["xml"])
    if sha256(xml) != source["xmlSha256"]:
        raise ValueError(f"{source['law']}: XML-Prüfsumme weicht ab.")
    root = ET.fromstring(xml)
    if (root.tag != "dokumente" or not root.get("doknr")
            or source["xml"] != root.get("doknr") + ".xml"
            or not len(root) or root[0].get("doknr") != root.get("doknr")
            or root[0].findtext("metadaten/amtabk") != source["law"]
            or root.get("builddate") != source["builddate"] or stand(root) != source["stand"]
            or len(root) != source["records"]):
        raise ValueError(f"{source['law']}: Dokumentkennung, Stand oder Datensatzanzahl weicht ab.")
    return root


def record_for(node, law_id):
    doc_id = node.get("doknr", "")
    meta = node.find("metadaten")
    if node.tag != "norm" or meta is None or not doc_id.startswith(law_id):
        raise ValueError(f"Unerwarteter Normdatensatz {doc_id!r} in {law_id}.")
    heading = meta.find("gliederungseinheit")
    if doc_id == law_id:
        label, title = meta.find("amtabk"), meta.find("langue")
    elif heading is not None:
        label, title = heading.find("gliederungsbez"), heading.find("gliederungstitel")
    else:
        label, title = meta.find("enbez"), meta.find("titel")
    if label is None or not normalized_text(label):
        raise ValueError(f"Fehlende Bezeichnung bei {doc_id}.")
    return {"doknr": doc_id, "label": normalized_text(label),
            "title": normalized_text(title) if title is not None else "", "claimIds": []}


def text_fragments(node):
    """Keep inline text and list tails, omit editorial sentence digits, delimit list items."""
    yield node.text or ""
    for child in node:
        block = child.tag in {"DL", "DT", "DD", "LA"}
        if block:
            yield "\0"
        if not (child.tag == "SUP" and child.get("class") == "Rec"):
            yield from text_fragments(child)
        if block:
            yield "\0"
        yield child.tail or ""


def matches_claim(node, claim):
    paragraphs = node.findall("textdaten/text/Content/P")
    targets = []
    for p in paragraphs:
        marker = re.match(r"^\((\d+[a-z]?)\)\s*", p.text or "")
        number = marker[1] if marker else ("1" if len(paragraphs) == 1 else None)
        if number == str(claim["absatz"]):
            targets.append(p)
    if len(targets) != 1:
        return False
    if claim.get("nummer") is not None:
        targets = list(listed_bodies(targets[0], f"{claim['nummer']}."))
        if len(targets) != 1:
            return False
    quote = claim["quote"]
    if not quote.strip():
        return False
    pattern = (r"(?<!\w)" if quote[0].isalnum() else "") + re.escape(quote)
    if quote[-1].isalnum():
        pattern += r"(?!\w)"
    return any(re.search(pattern, " ".join(part.split()))
               for part in "".join(text_fragments(targets[0])).split("\0"))


def load_inventory():
    manifest = read_json(SOURCE_DIR / "manifest.json")
    if tuple(s["law"] for s in manifest) != LAWS:
        raise ValueError("Erwartete Gesetzesfolge: EStG, AO, UStG.")
    inventory = []
    document_ids = set()
    claim_ids = set()
    for source in manifest:
        law = source["law"]
        root = read_snapshot(source)
        records = []
        sections = {}
        for node in root:
            record = record_for(node, root.get("doknr"))
            if record["doknr"] in document_ids:
                raise ValueError(f"Doppelte Dokumentkennung {record['doknr']}.")
            document_ids.add(record["doknr"])
            records.append(record)
            label = node.findtext("metadaten/enbez")
            if label:
                if label in sections:
                    raise ValueError(f"{law}: Doppelte Einzelbezeichnung {label}.")
                sections[label] = (node, record)

        claims = read_json(SOURCE_DIR / f"{law.lower()}.json")
        for claim in claims:
            key = claim["id"]
            if not key or key in claim_ids:
                raise ValueError(f"Fehlende oder doppelte Aussagenkennung {key!r}.")
            claim_ids.add(key)
            label = claim["paragraph"]
            if label not in sections or not matches_claim(sections[label][0], claim):
                raise ValueError(f"{key}: Wortlaut oder Fundstelle in {law} {label} weicht ab.")
            sections[label][1]["claimIds"].append(key)
        inventory.append({"law": law, "builddate": source["builddate"],
                          "records": records, "claims": claims})
    return inventory
