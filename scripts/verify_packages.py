#!/usr/bin/env python3
"""Bind additive BGB packages to archived text, Lean proofs and run results."""

import argparse
from collections import Counter, defaultdict
from datetime import date, datetime, timedelta
import gzip
from html import unescape
import json
from pathlib import Path
import re
import subprocess
import sys
from xml.etree import ElementTree as ET
from zipfile import BadZipFile, ZipFile

from bgb_inventory import load_inventory
from fetch_sources import (MANIFEST, ROOT, matches_excerpt, normalized_text, pdf_words, read_bgb, section_digest, sections,
                           sha256, snapshot, stand)


PACKAGE_DIR = ROOT / "sources/packages"
LEAN_NAME = r"GermanLegalLean(?:\.[A-Za-z_][A-Za-z0-9_']*)+"
STATUS = ("modeled", "premise", "open")
FINDING_STATUS = ("supported", "refuted", "open")
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
FEDERAL_GAZETTE_PDF = (r"https://www\.recht\.bund\.de/bgbl/([12])/([0-9]{4})/([1-9][0-9]*)/regelungstext\.pdf"
                      r"(?:\?__blob=publicationFile(?:&v=[0-9]+)?)?")
GAZETTE_MONTHS = ("Januar", "Februar", "März", "April", "Mai", "Juni",
                  "Juli", "August", "September", "Oktober", "November", "Dezember")


def unique_object(fields):
    value = dict(fields)
    if len(value) != len(fields):
        raise ValueError("Ein JSON-Objekt enthält einen doppelten Schlüssel.")
    return value


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_object)


def nonempty_string(value):
    return isinstance(value, str) and bool(value.strip())


def require_list(value, context):
    if not isinstance(value, list):
        raise ValueError(f"{context} muss eine Liste sein.")
    return value


def require_strings(value, context):
    if not all(nonempty_string(item) for item in require_list(value, context)):
        raise ValueError(f"{context} enthält einen ungültigen Textwert.")
    return value


def identifiers(value, context, pattern=r"[^\s]+"):
    items = require_strings(value, context)
    if any(not re.fullmatch(pattern, item) for item in items) or len(items) != len(set(items)):
        raise ValueError(f"{context} enthält ungültige oder doppelte Kennungen.")
    return set(items)


def statement_location(section, statement):
    return (section, statement["absatz"], statement["satz"], statement["nummer"],
            statement.get("buchstabe"), statement.get("doppelbuchstabe"))


def import_modules(package):
    context = f"Lean-Module für {package['id']}"
    extra = require_strings(package.get("proofModules", []), context)
    return identifiers([package["leanModule"], *extra], context, LEAN_NAME)


def verify_statement(statement, number, node, legacy, seen):
    identity = statement["id"]
    if not nonempty_string(identity) or re.search(r"\s", identity) or identity in seen:
        raise ValueError(f"Doppelte oder ungültige Aussagekennung für § {number}.")
    seen.add(identity)
    _, paragraph, sentence, item, letter, subletter = statement_location(number, statement)
    if paragraph is not None and not (isinstance(paragraph, str) and re.fullmatch(r"[1-9][0-9]*[a-z]?", paragraph)):
        raise ValueError(f"Ungültige Absatzangabe für {identity}.")
    if sentence is not None and (type(sentence) is not int or sentence < 1):
        raise ValueError(f"Ungültige Satzangabe für {identity}.")
    if item is not None and not (type(item) is int and item > 0 or
            isinstance(item, str) and re.fullmatch(r"[1-9][0-9]*[a-z]", item)):
        raise ValueError(f"Ungültige Nummernangabe für {identity}.")
    if letter is not None and (item is None or not isinstance(letter, str) or not re.fullmatch(r"[a-z]", letter)):
        raise ValueError(f"Ungültiger Buchstabe für {identity}.")
    if subletter is not None and (letter is None or not isinstance(subletter, str) or not re.fullmatch(r"[a-z]{2}", subletter)):
        raise ValueError(f"Ungültiger Doppelbuchstabe für {identity}.")
    excerpt = statement["excerpt"]
    if not nonempty_string(excerpt) or not matches_excerpt(node, statement):
        raise ValueError(f"Quellausschnitt für {identity} fehlt im angegebenen Absatz beziehungsweise der Nummer.")
    if identity in legacy:
        old_number, old = legacy[identity]
        if (statement_location(number, statement) != statement_location(old_number, old)
                or not (excerpt in old["excerpt"] or old["excerpt"] in excerpt)):
            raise ValueError(f"Die Wiederverwendung von {identity} weicht vom bisherigen Quellenanker ab.")
    status = statement["status"]
    if status not in STATUS:
        raise ValueError(f"Unbekannter Modellierungsstatus für {identity}.")
    rules = identifiers(statement["leanRules"], f"Lean-Regeln für {identity}", LEAN_NAME)
    theorems = identifiers(statement["leanTheorems"], f"Lean-Nachweise für {identity}", LEAN_NAME)
    cases = identifiers(statement["caseIds"], f"Fallzuordnungen für {identity}")
    require_strings(statement["premises"], f"Fallprämissen für {identity}")
    if status == "modeled" and not (rules and theorems and cases):
        raise ValueError(f"Regel, Lean-Nachweis und ausführbarer Fall fehlen für {identity}.")


def archived_package_source(record, extension, url_pattern):
    identity = record["id"]
    path = (ROOT / record["path"]).resolve()
    timestamp = datetime.fromisoformat(record["retrievedAt"].replace("Z", "+00:00"))
    if (not path.is_relative_to(ROOT / "sources/originals") or path.parent.name != identity
            or path.suffix != extension or not re.fullmatch(url_pattern, record["url"])
            or timestamp.utcoffset() != timedelta()):
        raise ValueError(f"Archivpfad oder Abrufdaten für {identity} sind ungültig.")
    if sha256(path.read_bytes()) != record["sha256"]:
        raise ValueError(f"Abweichender Archivhash für {identity}.")
    return path


def verify_gii_section_html(record, claims):
    identity = record["id"]
    path = archived_package_source(
        record, ".html", r"https://www\.gesetze-im-internet\.de/[a-z_0-9]+/__\d+[a-z]?\.html")
    entries = require_list(record["sections"], f"Fundstellen für {identity}")
    if (len(entries) != 1 or record["encoding"] != "iso-8859-1" or record["status"] != "external-premise"
            or not all(nonempty_string(record[key]) for key in
                       ("providerStand", "temporalApplicability", "promulgationEvidence"))):
        raise ValueError(f"Einzelnorm, Kodierung oder Fassungsangaben für {identity} weichen ab.")
    raw = path.read_text(encoding=record["encoding"])
    entry = entries[0]
    paragraph = entry["paragraph"]
    document = entry["htmlDocumentId"]
    heading = re.search(r"<h1>(.*?)</h1>", raw, re.S)

    def plain_text(fragment):
        return " ".join(unescape(re.sub(r"<[^>]*>", " ", fragment)).split())

    label = f'{record["statute"]} § {paragraph}'
    if (not re.fullmatch(r"[1-9][0-9]*[a-z]?", paragraph)
            or not record["url"].endswith(f"/__{paragraph}.html")
            or heading is None or not plain_text(heading[1]).startswith(label + " ")
            or not re.fullmatch(r"BJNR\d+BJNE\d+", document) or f'name="{document}"' not in raw):
        raise ValueError(f"Dokumentkennung oder Überschrift für {identity} weicht ab.")
    linked = identifiers(entry["usedBy"], f"Aussagen für {identity} § {paragraph}")
    passages = require_list(entry["passages"], f"Wortlautanker für {identity}")
    if not linked or not linked <= claims or not passages or not nonempty_string(entry["pinpoint"]):
        raise ValueError(f"Für {identity} fehlt eine aussagenbezogene Fundstelle.")
    paragraphs = [plain_text(match) for match in re.findall(r'<div class="jurAbsatz">(.*?)</div>', raw, re.S)]
    for passage in passages:
        number, quote = passage["absatz"], passage["excerpt"]
        if (type(number) is not int or number < 1 or not nonempty_string(quote)
                or not any(text.startswith(f"({number}) ") and quote in text for text in paragraphs)):
            raise ValueError(f"Abweichendes Zitat in {identity}, Absatz {number}.")


_external_xml = {}


def external_xml(path, member):
    # Many packages cite the same GiI archives; parse each archived XML member once per run.
    key = (path, member)
    if key not in _external_xml:
        with ZipFile(path) as archive:
            data = archive.read(member)
        root = ET.fromstring(data)
        available = {node.findtext("metadaten/enbez"): node for node in root.findall("norm")}
        _external_xml[key] = sha256(data), root, stand(root), available
    return _external_xml[key]


def verify_external_sources(package):
    records = require_list(package.get("externalSources", []), f"Anschlussquellen für {package['id']}")
    identifiers([record["id"] for record in records], f"Anschlussquellen für {package['id']}", r"[a-z0-9][a-z0-9-]*")
    claims = {claim["id"] for claim in claims_of(package)}
    for record in records:
        identity = record["id"]
        if not all(nonempty_string(record[key]) for key in ("statute", "retrievalEvidence")):
            raise ValueError(f"Gesetzesbezeichnung oder Abrufnachweis für {identity} fehlt.")
        if record.get("mediaType") == "text/html":
            verify_gii_section_html(record, claims)
            continue
        path = archived_package_source(record, ".zip", r"https://www\.gesetze-im-internet\.de/[a-z_0-9]+/xml\.zip")
        xml_sha256, root, provider_stand, available = external_xml(path, record["xmlMember"])
        if xml_sha256 != record["xmlSha256"]:
            raise ValueError(f"Abweichender XML-Hash für {identity}.")
        if (root.tag != "dokumente" or root.get("doknr") != record["documentId"]
                or root.get("builddate") != record["providerBuildDate"] or provider_stand != record["providerStand"]
                or record["status"] != "external-premise"
                or not nonempty_string(record["temporalApplicability"])
                or not nonempty_string(record["promulgationEvidence"])):
            raise ValueError(f"Abweichende Fassungsangaben oder fehlende Prüfgrenze für {identity}.")
        entries = require_list(record["sections"], f"Fundstellen für {identity}")
        identifiers([entry.get("provision", "§ " + entry.get("paragraph", "")) for entry in entries],
                    f"Fundstellen für {identity}", r"(?:§ |Art )[0-9]+[a-z]?")
        for entry in entries:
            label = entry.get("provision", "§ " + entry.get("paragraph", ""))
            node = available.get(label)
            linked = identifiers(entry["usedBy"], f"Aussagen für {identity} {label}")
            if (node is None or node.get("doknr") != entry["xmlDocumentId"] or section_digest(node) != entry["sha256"]
                    or not nonempty_string(entry["pinpoint"]) or not linked or not linked <= claims):
                raise ValueError(f"Quellenanker für {identity} {label} weicht ab.")
            for passage in require_list(entry.get("passages", []), f"Wortlautanker für {identity} {label}"):
                if not matches_excerpt(node, passage):
                    raise ValueError(f"Wortlautanker für {identity} {label} weicht ab.")
        if not entries:
            raise ValueError(f"Für {identity} fehlen zugeordnete Fundstellen.")


def verify_interpretive_sources(package):
    context = f"Auslegungsquellen für {package['id']}"
    records = require_list(package.get("interpretiveSources", []), context)
    identifiers([entry["id"] for entry in records], context, r"[a-z0-9][a-z0-9-]*")
    claims = {claim["id"] for claim in claims_of(package)}
    for entry in records:
        identity = entry["id"]
        archived_package_source(entry, ".pdf", r"https://dserver\.bundestag\.de/[a-zA-Z0-9/-]+\.pdf")
        datetime.fromisoformat(entry["issuedAt"])
        locations = require_list(entry["locations"], f"Fundstellen für {identity}")
        if (entry["type"] != "legislative-material" or entry["normativeTemporalApplicability"] is not None
                or not nonempty_string(entry["title"]) or not locations):
            raise ValueError(f"Quellenrolle oder Fundstellen für {identity} sind ungültig.")
        for item in locations:
            linked = identifiers(item["usedBy"], f"Aussagen für {identity}")
            if not linked or not linked <= claims or not all(nonempty_string(item[key]) for key in ("pages", "context")):
                raise ValueError(f"Fehlender Fundstellenbezug für {identity}.")


def gazette_date(day):
    return f"{day.day}. {GAZETTE_MONTHS[day.month - 1]} {day.year}"


def verify_promulgation_sources(package):
    context = f"Verkündungsquellen für {package['id']}"
    records = require_list(package.get("promulgationSources", []), context)
    identifiers([record["id"] for record in records], context, r"bgbl-[0-9]{4}-i{1,2}-[1-9][0-9]*")
    claims = {claim["id"] for claim in claims_of(package)}
    for record in records:
        identity = record["id"]
        original = archived_package_source(record, ".pdf", FEDERAL_GAZETTE_PDF)
        part, year, number = re.fullmatch(FEDERAL_GAZETTE_PDF, record["url"]).groups()
        volume = "I" if part == "1" else "II"
        issued = date.fromisoformat(record["issuedAt"])
        published = date.fromisoformat(record["promulgatedAt"])
        with original.open("rb") as header:
            valid_pdf = header.read(5) == b"%PDF-"
        if (not valid_pdf or record["type"] != "promulgation" or not nonempty_string(record["title"])
                or not nonempty_string(record["temporalApplicability"])
                or identity != f"bgbl-{year}-{volume.lower()}-{number}"
                or record["citation"] != f"BGBl. {year} {volume} Nr. {number}"
                or issued > published or published.year != int(year)):
            raise ValueError(f"Ungültige Verkündungsangaben für {identity}.")

        transcript = (ROOT / record["textPath"]).resolve()
        extracts = ROOT / "sources/extracts"
        if transcript != extracts / f"{identity}.txt" or record["extraction"] != "layout":
            raise ValueError(f"Ungültiger PDF-Textauszug für {identity}.")
        text = transcript.read_bytes()
        if sha256(text) != record["textSha256"]:
            raise ValueError(f"Abweichender Hash des Verkündungstexts für {identity}.")
        pdf_pages = text.decode("utf-8").rstrip("\f\n").split("\f")
        front = pdf_pages[0]
        publication = rf"\bAusgegeben [^\n]*?\bam {re.escape(gazette_date(published))}\s+Nr\. {number}\b"
        issue = rf"^\s*Vom {re.escape(gazette_date(issued))}\s*$"
        if not re.search(publication, front) or not re.search(issue, front, re.MULTILINE):
            raise ValueError(f"Ausfertigungs- oder Verkündungsdatum steht so nicht im Original von {identity}.")
        locations = require_list(record["locations"], context)
        if not locations:
            raise ValueError(f"Für {identity} fehlen aussagenbezogene Fundstellen.")
        for location in locations:
            pages = require_list(location["pdfPages"], context)
            if (not pages or any(type(p) is not int or not 1 <= p <= len(pdf_pages) for p in pages)
                    or pages != sorted(set(pages)) or not nonempty_string(location["pinpoint"])):
                raise ValueError(f"Ungültige PDF-Fundstelle für {identity}.")
            linked = identifiers(location["usedBy"], f"Aussagen für {identity}")
            quotes = require_strings(location["excerpts"], f"Textausschnitte für {identity}")
            body = pdf_words("\n".join(pdf_pages[p - 1] for p in pages))
            if not linked or not linked <= claims or not quotes or any(pdf_words(quote) not in body for quote in quotes):
                raise ValueError(f"Aussagen- oder Textbezug fehlt für {identity}, PDF-Seiten {pages}.")


def reextract_promulgation_sources(packages):
    records = {}
    for package in packages:
        for record in package.get("promulgationSources", []):
            records[record["path"]] = record
    for path, record in sorted(records.items()):
        run = subprocess.run(["pdftotext", "-enc", "UTF-8", "-layout", str(ROOT / path), "-"],
                             check=True, capture_output=True)
        stored = (ROOT / record["textPath"]).read_bytes()
        if run.stdout != stored:
            raise ValueError(f"Erneute PDF-Textextraktion weicht ab für {record['id']}.")
    return len(records)


def attach_decision_references(package, archived_sources, archived_pages):
    context = f"Amtlich veröffentlichte gerichtliche Entscheidungsformeln für {package['id']}"
    references = require_list(package.get("decisionReferences", []), context)
    if not references:
        return
    identifiers([entry["sourceId"] for entry in references], context, r"bgbl-[0-9]{4}-i{1,2}-[1-9][0-9]*")
    claims = {claim["id"] for claim in claims_of(package)}

    def read_page(identity, number):
        if type(number) is not int or number < 1:
            raise ValueError(f"Ungültige PDF-Seitenangabe für {identity}.")
        page = archived_pages.get((identity, number))
        if page is None or page["extraction"] == "visual_transcription":
            raise ValueError(f"Für {identity} fehlt der extrahierte amtliche PDF-Seitenbeleg {number}.")
        path = (ROOT / page["textPath"]).resolve()
        if not path.is_relative_to(ROOT / "sources/extracts"):
            raise ValueError(f"Ungültiger Textpfad für {identity}, Seite {number}.")
        data = path.read_bytes()
        if sha256(data) != page["textSha256"]:
            raise ValueError(f"Abweichender Texthash für {identity}, Seite {number}.")
        return pdf_words(data.decode("utf-8"))

    checked = []
    for entry in references:
        identity = entry["sourceId"]
        source = archived_sources.get(identity)
        if (source is None or source["role"] != "gazette_original" or source.get("mediaType") != "application/pdf"
                or not all(nonempty_string(source.get(field)) for field in
                           ("court", "docket", "decisionAt", "announcedAt", "citation", "temporalApplicability"))):
            raise ValueError(f"Für {identity} fehlt ein archivierter gerichtlicher Tenor mit Aktenzeichen und Zeitbezug.")
        original = archived_package_source(source, ".pdf", FEDERAL_GAZETTE_PDF)
        with original.open("rb") as header:
            if header.read(5) != b"%PDF-":
                raise ValueError(f"Ungültiger PDF-Kopf für {identity}.")
        decision_date = date.fromisoformat(source["decisionAt"])
        publication_date = date.fromisoformat(source["announcedAt"])
        first_page = read_page(identity, 1)
        if (decision_date > publication_date or any(value.casefold() not in first_page.casefold() for value in
                 (source["court"], source["docket"], gazette_date(decision_date), gazette_date(publication_date)))):
            raise ValueError(f"Gericht, Aktenzeichen und Zeitpunkt stimmen für {identity} nicht mit dem amtlichen Dokument überein.")

        locations = require_list(entry["locations"], context)
        if not locations:
            raise ValueError(f"Für {identity} fehlen aussagenbezogene Tenorstellen.")
        for location in locations:
            linked = identifiers(location["usedBy"], f"Tenorbezug zu {identity}")
            excerpts = require_strings(location["excerpts"], f"Tatsächlich gelesene Tenorstellen aus {identity}")
            number = location["pdfPage"]
            body = read_page(identity, number)
            if (not linked or not linked <= claims or not nonempty_string(location["pinpoint"])
                    or not excerpts or any(pdf_words(quote) not in body for quote in excerpts)):
                raise ValueError(f"Aussagen- oder Zitatbezug fehlt für {identity}, PDF-Seite {number}.")
        checked.append(dict(entry, **{field: source[field] for field in (
            "court", "docket", "decisionAt", "announcedAt", "temporalApplicability",
            "citation", "path", "url", "retrievedAt", "sha256")}))
    package["decisionReferences"] = checked


def verify_cross_references(package, archived_sources):
    context = f"Archivierte Anschlussquellen für {package['id']}"
    references = require_list(package.get("crossReferences", []), context)
    identifiers([reference["sourceId"] for reference in references], context, r"[a-z0-9][a-z0-9-]*")
    claims = {claim["id"] for claim in claims_of(package)}
    for reference in references:
        identity = reference["sourceId"]
        source = archived_sources.get(identity)
        download = archived_sources.get(reference["originalDownloadSourceId"])
        if (source is None or download is None or download.get("snapshotSourceId") != identity
                or source["law"] != download["law"] or not nonempty_string(reference["temporalApplicability"])
                or (source["path"], source["sha256"], source["providerBuildDate"], source["providerStand"])
                != (reference["xmlPath"], reference["xmlSha256"], reference["providerBuildDate"], reference["providerStand"])
                or (download["url"], download["retrievedAt"]) != (reference["url"], reference["retrievedAt"])):
            raise ValueError(f"Abweichender Archiv- oder Abrufbezug für {identity}.")
        data = (ROOT / source["path"]).read_bytes()
        archive = ROOT / download["path"]
        with ZipFile(archive) as original:
            if (sha256(archive.read_bytes()) != download["sha256"] or sha256(data) != source["sha256"]
                    or original.read(f'{source["providerDocumentId"]}.xml') != data):
                raise ValueError(f"XML und ursprünglicher ZIP-Abruf weichen für {identity} voneinander ab.")
        root = ET.fromstring(data)
        if (root.tag != "dokumente" or root.get("doknr") != source["providerDocumentId"]
                or root.get("builddate") != source["providerBuildDate"] or stand(root) != source["providerStand"]):
            raise ValueError(f"Abweichende Fassungsangaben für {identity}.")
        nodes = {node.attrib["doknr"]: node for node in root.findall("norm")}
        provisions = require_list(reference["provisions"], f"Fundstellen für {identity}")
        citations = require_strings([entry["citation"] for entry in provisions], f"Fundstellen für {identity}")
        if not citations or len(citations) != len(set(citations)):
            raise ValueError(f"Fehlende oder doppelte Fundstellen für {identity}.")
        for entry in provisions:
            node = nodes.get(entry["xmlDocumentId"])
            linked = identifiers(entry["usedBy"], f"Bezüge zu {entry['citation']}")
            if node is None or not linked or not linked <= claims or entry["status"] != "external-premise":
                raise ValueError(f"Fehlende Fundstellen- oder Prämissenzuordnung zu {entry['citation']}.")
            article = node.findtext("metadaten/gliederungseinheit/gliederungsbez")
            provision = node.findtext("metadaten/enbez") or article
            body = node.find("textdaten/text")
            if (entry["law"] != source["law"] or (entry["article"], entry["provision"]) != (article, provision)
                    or entry["sha256"] != section_digest(node) or body is None
                    or not nonempty_string(entry["excerpt"]) or entry["excerpt"] not in normalized_text(body)):
                raise ValueError(f"Abweichender Fundstellenanker für {entry['citation']}.")


def load_packages(selected=None):
    """Load and check all packages, or only the selected IDs for a partial check.

    For a partial check the statement IDs and section keys of all other packages are still read,
    so duplicate IDs, cross-package inventory declarations and case references to statements of
    other packages are judged as in the full run.
    """
    source, _, rows, bound_sections, _ = load_inventory()
    manifest = read_json(MANIFEST)
    archived_sources = {item["id"]: item for item in manifest["sources"]}
    archived_pages = {(item["sourceId"], item["pdfPage"]): item
                      for item in manifest.get("sourceHistory", {}).get("primaryEvidence", {}).get("pages", [])}
    nodes = sections(snapshot(source))
    legacy = {claim["id"]: (number, claim) for number, (_, entry) in bound_sections.items()
              for claim in entry["statements"]}
    normative = {row.paragraphKey for row in rows if row.sourceStatus == "text"}
    paths = sorted(PACKAGE_DIR.glob("*.json"))
    other_claims, other_sections = set(), set()
    if selected is not None:
        if len(set(selected)) != len(selected):
            raise ValueError("Eine Paket-ID ist mehrfach angegeben.")
        if missing := set(selected) - {path.stem for path in paths}:
            raise ValueError(f"Unbekannte Paket-ID: {', '.join(sorted(missing))}.")
        for path in paths:
            if path.stem not in selected:
                other = read_json(path)
                other_claims.update(claim["id"] for claim in claims_of(other))
                other_sections.update((other["id"], section["paragraph"]) for section in other["sections"])
        paths = [path for path in paths if path.stem in selected]
    packages, seen = [], set(other_claims)
    for path in paths:
        package = read_json(path)
        if (type(package["schemaVersion"]) is not int or package["schemaVersion"] != 1
                or package["id"] != path.stem or not re.fullmatch(r"[a-z0-9][a-z0-9-]*", path.stem)):
            raise ValueError(f"Ungültiges Schema oder Paketkennung in {path.name}.")
        if package["normSet"] != source["id"]:
            raise ValueError(f"Abweichender Normenstand in {path.name}.")
        for module in import_modules(package):
            module_path = ROOT.joinpath(*module.split(".")).with_suffix(".lean")
            if not module_path.is_file():
                raise ValueError(f"Lean-Modul {module} für {path.stem} fehlt.")
        require_strings(package["limits"], f"Modellgrenzen für {path.stem}")
        paragraph_ids = set()
        for section in require_list(package["sections"], f"Paragraphen für {path.stem}"):
            number = section["paragraph"]
            if number not in normative or number in paragraph_ids:
                raise ValueError(f"Doppelter oder fehlender Paragraph mit Normtext in {path.name}.")
            paragraph_ids.add(number)
            node = nodes[number]
            if section["xmlDocumentId"] != node.get("doknr") or section["sha256"] != section_digest(node):
                raise ValueError(f"XML-Dokumentkennung oder Abschnittshash für § {number} weicht ab.")
            claims = require_list(section["statements"], f"Aussagen § {number}")
            if type(section["inventoryComplete"]) is not bool or not claims:
                raise ValueError(f"Ungültiger Inventurstatus oder fehlende Aussagen für § {number}.")
            for statement in claims:
                verify_statement(statement, number, node, legacy, seen)
        if not paragraph_ids:
            raise ValueError(f"{path.name} enthält keine Paragraphen.")
        verify_external_sources(package)
        verify_interpretive_sources(package)
        verify_promulgation_sources(package)
        attach_decision_references(package, archived_sources, archived_pages)
        verify_cross_references(package, archived_sources)
        packages.append(package)
    if not packages:
        raise ValueError("Es sind keine Normpakete im Quellenarchiv eingetragen.")
    list(inventory_scopes(packages, other_sections if selected is not None else None))
    return source, rows, bound_sections, legacy, packages, other_claims


def inventory_scopes(packages, extra_sections=None):
    """Reported inventory scopes declared by the source mappings."""
    indexed = {(package['id'], section['paragraph']): section
               for package in packages for section in package['sections']}
    available = indexed.keys() if extra_sections is None else indexed.keys() | extra_sections
    for (package_id, number), section in indexed.items():
        companions = identifiers(section.get('inventoryCompleteWith', []),
                                 f'Ergänzende Quellpakete für {package_id} § {number}', r'[a-z0-9][a-z0-9-]*')
        if companions and (section['inventoryComplete'] or package_id in companions):
            raise ValueError(f'Unvereinbare Inventurangaben für {package_id} § {number}.')
        if any((other, number) not in available for other in companions):
            raise ValueError(f'Ein ergänzendes Paket enthält § {number} nicht.')
        if (section['inventoryComplete'] or companions) and extra_sections is None:
            members = sorted({package_id, *companions})
            yield number, members, [claim for member in members for claim in indexed[member, number]['statements']]


def claims_of(package):
    return (claim for section in package["sections"] for claim in section["statements"])


def audit_names(packages):
    rules, theorems = set(), set()
    for package in packages:
        for claim in claims_of(package):
            rules.update(claim["leanRules"])
            theorems.update(claim["leanTheorems"])
    return rules, theorems


def write_audit(modules, rules, theorems, axiom_names, output):
    lines = [*(f"import {name}" for name in sorted(modules)), "",
             "set_option pp.fullNames true",
             "private def gllRule {α : Sort u} (_ : α) : Unit := ()",
             "private def gllProof {p : Prop} (_ : p) : Unit := ()", "",
             *(f"#check gllRule (@{name})" for name in sorted(rules)),
             *(f"#check gllProof (@{name})" for name in sorted(theorems)),
             *(f"#print axioms {name}" for name in sorted(axiom_names)), ""]
    output.write_text("\n".join(lines), encoding="utf-8")


def prepare_audit(packages, output):
    rules, theorems = audit_names(packages)
    modules = {name for package in packages for name in import_modules(package)}
    write_audit(modules, rules, theorems, rules | theorems, output)


def prepare_audit_shards(packages, output):
    # Keep compilation units bounded even when many packages share audited definitions.
    packages_per_group = 8
    names_per_file = 256
    seen_rules, seen_theorems, seen_axioms = set(), set(), set()
    output.mkdir()
    file_number = 0
    for start in range(0, len(packages), packages_per_group):
        group = packages[start:start + packages_per_group]
        rules, theorems = audit_names(group)
        modules = {name for package in group for name in import_modules(package)}
        rules -= seen_rules
        theorems -= seen_theorems
        names = sorted(rules | theorems)
        for offset in range(0, len(names), names_per_file):
            part = set(names[offset:offset + names_per_file])
            write_audit(modules, rules & part, theorems & part, part - seen_axioms,
                        output / f"Part{file_number:04d}.lean")
            seen_axioms.update(part)
            file_number += 1
        seen_rules.update(rules)
        seen_theorems.update(theorems)


def verify_audit(packages, audit_path):
    rules, theorems = audit_names(packages)
    return verify_audit_names(rules, theorems, audit_path.read_text(encoding="utf-8"))


def verify_audit_names(rules, theorems, audit):
    rule_checks = re.findall(rf"^gllRule\s+@?({LEAN_NAME})\s+: Unit$", audit, re.M)
    proofs = re.findall(rf"^gllProof\s+@?({LEAN_NAME})\s+: Unit$", audit, re.M)
    axiom_lines = re.findall(
        rf"^'({LEAN_NAME})' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", audit, re.M)
    if sorted(rule_checks) != sorted(rules) or sorted(proofs) != sorted(theorems):
        raise ValueError("Regel- oder Prop-Nachweise im Lean-Audit weichen von den Paketangaben ab.")
    if sorted(name for name, _ in axiom_lines) != sorted(rules | theorems):
        raise ValueError("Axiomnachweise im Lean-Audit weichen von den Paketangaben ab.")
    axioms = {name: sorted(item.strip() for item in used.split(",") if item.strip())
              for name, used in sorted(axiom_lines)}
    for name, used in axioms.items():
        if set(used) - ALLOWED_AXIOMS:
            raise ValueError(f"Unzulässige Axiome bei {name}.")
    return {"ruleNames": sorted(rules), "proofNames": sorted(theorems), "axiomDependencies": axioms}


def known_sources(values, known, context):
    sources = set(require_strings(values, context))
    if missing := sources - known:
        raise ValueError(f"Unbekannte Quellenkennungen in {context}: {', '.join(sorted(missing))}.")
    return sources


def check_witnesses(values, known, context):
    cited = set()
    for item in require_list(values, context):
        if isinstance(item, dict) and "sources" in item:
            cited.update(known_sources(item["sources"], known, context))
    return cited


def verify_runtime(packages, source, legacy, path, *, external_locations=None,
                   other_claims=frozenset(), selected=None):
    runtime = read_json(path)
    if type(runtime["schemaVersion"]) is not int or runtime["schemaVersion"] != 1 or runtime["normSet"] != source["id"]:
        raise ValueError("Normenstand oder Schema im Paketlauf weicht von der Quelle ab.")
    profile = runtime.get("profile")
    if profile is not None and not nonempty_string(profile):
        raise ValueError("Ungültiges Auslegungsprofil im Paketlauf.")
    run_list = require_list(runtime["packages"], "Pakete im Laufbericht")
    if selected is not None:
        run_list = [run for run in run_list if run["id"] in selected]
    runs = {run["id"]: run for run in run_list}
    if len(runs) != len(run_list) or runs.keys() != {package["id"] for package in packages}:
        raise ValueError("Paketkennungen im Laufbericht weichen von den Quellenpaketen ab.")
    local_sources = set(legacy) | other_claims | {claim["id"] for package in packages for claim in claims_of(package)}
    external_locations = external_locations or {}
    for package in packages:
        package_id = package["id"]
        run = runs[package_id]
        known = local_sources.union(external_locations.get(package_id, {}))
        if not nonempty_string(run["title"]):
            raise ValueError(f"Titel im Laufbericht für {package_id} fehlt.")
        case_links, annotated = {}, []
        for case in require_list(run["cases"], f"Fälle für {package_id}"):
            case_id = case["id"]
            identifiers([case_id], f"Fallkennung in {package_id}")
            if case_id in case_links or not nonempty_string(case["description"]):
                raise ValueError(f"Doppelte Fallkennung oder fehlende Beschreibung für {case_id}.")
            if "asOf" not in case:
                raise ValueError(f"Fehlender Bewertungszeitpunkt für {case_id}.")
            require_list(case["issues"], f"Hinweise im Fall {case_id}")
            cited = check_witnesses(case["premises"], known, f"Prämissen im Fall {case_id}")
            supported = set()
            for finding in require_list(case["findings"], f"Feststellungen im Fall {case_id}"):
                context = f"Feststellung {finding['id']} in {case_id}"
                refs = known_sources(finding["sources"], known, context)
                if finding["status"] not in FINDING_STATUS or not all(
                        field in finding for field in ("subject", "outcome", "eventAt")):
                    raise ValueError(f"Ungültiges Format für {context}.")
                for field in ("witness", "refutedBy", "gaps"):
                    cited.update(check_witnesses(finding[field], known, context))
                cited.update(refs)
                if finding["status"] == "supported":
                    supported.update(refs)
            case_links[case_id] = cited, supported
            annotated.append(dict(case, normSet=source["id"], profile=profile, sourceIds=sorted(cited)))
        for claim in claims_of(package):
            identity, case_ids = claim["id"], claim["caseIds"]
            if any(case_id not in case_links or identity not in case_links[case_id][0] for case_id in case_ids):
                raise ValueError(f"Ein angegebener Fallbezug für {identity} fehlt im Laufbericht.")
            if claim["status"] == "modeled" and not any(identity in case_links[case_id][1] for case_id in case_ids):
                raise ValueError(f"Für {identity} fehlt ein Fall mit gestützter Feststellung.")
        runs[package_id] = dict(run, profile=profile, cases=annotated)
    return runs


def locations_for(source, entries):
    result = {}
    for section in entries:
        for claim in section["statements"]:
            result[claim["id"]] = {
                "id": claim["id"],
                "sourceId": source["id"],
                "sourcePath": source["path"],
                "xmlDocumentId": section["xmlDocumentId"],
                "paragraph": section["paragraph"],
                "absatz": claim["absatz"],
                "satz": claim["satz"],
                "nummer": claim["nummer"],
                "buchstabe": claim.get("buchstabe"),
                "doppelbuchstabe": claim.get("doppelbuchstabe"),
                "excerpt": claim["excerpt"],
            }
    return result


def claim_case_evidence(claim, cases):
    evidence = {status: [] for status in FINDING_STATUS}
    for case_id in claim["caseIds"]:
        statuses = {finding["status"] for finding in cases[case_id]["findings"]
                    if claim["id"] in finding["sources"]}
        for status in statuses:
            evidence[status].append(case_id)
    return evidence


def make_report(source, rows, bound, packages, audit, runs, *, external_locations=None):
    legacy_rules = {number for number, (_, item) in bound.items()
                    if any(claim["formalizationLinks"]["rules"] for claim in item["statements"])}
    package_sections = [section for package in packages for section in package["sections"]]
    modeled = {section["paragraph"] for section in package_sections
               if any(claim["status"] == "modeled" for claim in section["statements"])}
    complete_inventories = set()
    complete_models = set()
    combined_inventories = defaultdict(list)
    for number, members, claims in inventory_scopes(packages):
        complete_inventories.add(number)
        if all(claim["status"] == "modeled" for claim in claims):
            complete_models.add(number)
        if len(members) > 1 and members not in combined_inventories[number]:
            combined_inventories[number].append(members)
    text_rows = [row for row in rows if row.sourceStatus == "text"]
    text_count = len(text_rows)
    covered = legacy_rules | modeled
    packages_by_paragraph = defaultdict(list)
    for package in packages:
        for section in package["sections"]:
            packages_by_paragraph[section["paragraph"]].append(package["id"])
    paragraph_coverage = [{
        "paragraph": row.paragraphKey, "book": row.book, "xmlDocumentId": row.xmlId, "title": row.title,
        "linkedRules": row.paragraphKey in covered,
        "legacyRuleBindings": row.paragraphKey in legacy_rules,
        "packageInventoryComplete": row.paragraphKey in complete_inventories,
        "allInventoriedPackageStatementsModeled": row.paragraphKey in complete_models,
        **({"inventoryDeclaredAcrossPackages": combined_inventories[row.paragraphKey]}
           if row.paragraphKey in combined_inventories else {}),
        "packages": packages_by_paragraph.get(row.paragraphKey, []),
    } for row in text_rows]
    books = []
    for heading in (row for row in rows if row.kind == "book"):
        paragraphs = {row.paragraphKey for row in text_rows if row.book == heading.book}
        books.append({
            "book": heading.book, "title": heading.title,
            "paragraphsWithSourceText": len(paragraphs),
            "paragraphsWithAnyLinkedRules": len(paragraphs & covered),
            "paragraphsWithoutLinkedRules": len(paragraphs - covered),
        })
    status_counts = Counter(claim["status"] for package in packages for claim in claims_of(package))
    locations = locations_for(source, [*(entry for _, entry in bound.values()), *package_sections])
    external_locations = external_locations or {}
    case_evidence_counts = Counter()
    reported_packages = []
    for package in packages:
        run = runs[package["id"]]
        cases_by_id = {case["id"]: case for case in run["cases"]}
        case_theorems = defaultdict(set)
        sections = []
        for section in package["sections"]:
            claims = []
            for claim in section["statements"]:
                evidence = claim_case_evidence(claim, cases_by_id)
                claims.append(dict(claim, caseEvidenceByStatus=evidence))
                if claim["status"] == "modeled":
                    for status, ids in evidence.items():
                        case_evidence_counts[status] += bool(ids)
                    case_evidence_counts["supportedAndRefuted"] += bool(evidence["supported"] and evidence["refuted"])
                for case_id in claim["caseIds"]:
                    case_theorems[case_id].update(claim["leanTheorems"])
            sections.append(dict(section, statements=claims))
        package_locations = locations | external_locations.get(package["id"], {})
        cases = [dict(case, sourceLocations=[package_locations[identity] for identity in case["sourceIds"]],
                      relatedAuditedTheorems=sorted(case_theorems[case["id"]])) for case in run["cases"]]
        reported_packages.append(dict(package, title=run["title"], profile=run["profile"], sections=sections, cases=cases))
    return {
        "schemaVersion": 1,
        "normSet": source["id"],
        "sourceSha256": source["sha256"],
        "scope": "Quellen- und modellgebundene Nachweise je registrierter Aussage",
        "summary": {
            "paragraphsWithSourceText": text_count,
            "legacyParagraphsWithDirectRules": len(legacy_rules),
            "paragraphsWithModeledPackageStatements": len(modeled),
            "paragraphsWithDeclaredCompleteInventories": len(complete_inventories),
            "paragraphsWithModeledCompleteInventories": len(complete_models),
            "paragraphsWithAnyLinkedRules": len(covered),
            "paragraphsWithoutLinkedRules": text_count - len(covered),
            "packageStatementsByStatus": {status: status_counts[status] for status in STATUS},
            "modeledStatementsWithCaseEvidence": {
                status: case_evidence_counts[status] for status in (*FINDING_STATUS, "supportedAndRefuted")},
            "executedCases": sum(len(run["cases"]) for run in runs.values()),
        },
        "books": books,
        "paragraphCoverage": paragraph_coverage,
        "audit": audit,
        "packages": reported_packages,
    }


def md_cell(value):
    return " ".join(str(value).split()).replace("|", "\\|")


def report_index(report, case_archive):
    packages = []
    for package in report["packages"]:
        cases = []
        for case in package["cases"]:
            counts = Counter(finding["status"] for finding in case["findings"])
            cases.append({
                "id": case["id"], "description": case["description"], "asOf": case["asOf"],
                "normSet": case["normSet"], "profile": case["profile"],
                "sourceIds": case["sourceIds"],
                "relatedAuditedTheorems": case["relatedAuditedTheorems"],
                "findingCounts": {status: counts[status] for status in FINDING_STATUS},
            })
        packages.append(dict(package, cases=cases))
    return dict(report, schemaVersion=2, fullReportArchive=case_archive.name, packages=packages)


def json_report(report):
    return json.dumps(report, ensure_ascii=False, separators=(",", ":")) + "\n"


def write_case_archive(path, report):
    """Keep package payloads in separate reproducible gzip members for Git deltas."""
    metadata = dict(report)
    packages = metadata.pop("packages")
    header = json_report(dict(metadata, packages=[])).removesuffix("[]}\n") + "["
    with path.open("wb") as target:
        def write_member(payload):
            with gzip.GzipFile(filename="", mode="wb", fileobj=target, mtime=0) as member:
                member.write(payload.encode("utf-8"))

        write_member(header)
        for index, package in enumerate(packages):
            prefix = "," if index else ""
            write_member(prefix + json_report(package).removesuffix("\n"))
        write_member("]}\n")


def markdown(report, json_path, case_archive=None, *, statute="BGB",
             manifest="manifest.json", package_directory="packages"):
    summary, audit = report["summary"], report["audit"]
    counts = summary["packageStatementsByStatus"]
    links = f"[Quellenmanifest](../sources/{manifest}) · [Maschinenlesbarer Bericht]({json_path.name})"
    if case_archive:
        links += f" · [Vollständige Fallbelege als JSON-Archiv]({case_archive.name})"
    lines = [
        f"# Modellierungsstand der {statute}-Normpakete", "",
        f"Die Quellenprüfung bindet jede Paketaussage an `{report['normSet']}` und an ihren "
        "Textausschnitt. Absatz und Listennummer stammen aus dem XML. Satznummern bezeichnen die "
        "fachlich zugeordneten Sätze des Wortlauts. " + links, "",
        f"{summary['paragraphsWithAnyLinkedRules']} der {summary['paragraphsWithSourceText']} "
        "Paragraphen mit Quellentext haben mindestens eine verknüpfte ausführbare Regel. "
        + (f"{summary['legacyParagraphsWithDirectRules']} sind im bisherigen MVP nachgewiesen. " if statute == "BGB" else "")
        + "Die Normpakete "
        f"enthalten {counts['modeled']} modellierte Aussagen. Der Prämissenstatus ist {counts['premise']} "
        f"Aussagen zugeordnet. Offen sind {counts['open']}. Für {summary['paragraphsWithDeclaredCompleteInventories']} "
        "Paragraphen ist das Aussageninventar fachlich als vollständig ausgewiesen. Davon sind bei "
        f"{summary['paragraphsWithModeledCompleteInventories']} Paragraphen alle inventarisierten Aussagen "
        "im jeweils angegebenen Umfang modelliert. Die Zähler beziehen sich auf das Aussageninventar. "
        "Offene Sachverhaltsmerkmale stehen bei den einzelnen Fällen. Der JSON-Bericht weist "
        "die Regelbindung jedes Paragraphen mit Quellentext unter `paragraphCoverage` einzeln aus.", "",
        f"Lean prüfte {len(audit['proofNames'])} Beweisterme und {len(audit['ruleNames'])} "
        f"Regelbezeichner. Der Bericht bestätigt die Quellenrückverweise aus "
        f"{summary['executedCases']} ausgeführten Fällen. Die JSON-Verknüpfungen zu auditierten "
        "Theoremen beziehen sich auf die dem Fall zugeordneten Aussagen. Den Beweisumfang bestimmt "
        "der jeweilige Satz in Lean.", "",
        f"Für {summary['modeledStatementsWithCaseEvidence']['supportedAndRefuted']} der {counts['modeled']} "
        "modellierten Paketaussagen enthalten die ausdrücklich zugeordneten Fälle sowohl einen gestützten "
        "als auch einen widerlegten Folgenbefund mit direktem Bezug auf dieselbe Aussage. Der JSON-Bericht "
        "nennt diese Fall-IDs und offene Befunde je Aussage in `caseEvidenceByStatus`. "
        "Die Übersicht macht sichtbar, wo ein dokumentierter widerlegender Fallbefund fehlt.", "",
        "| Buch | Paragraphen mit Quellentext | Mit Regelbindung | Ohne Regelbindung |",
        "|---|---:|---:|---:|",
    ]
    for book in report["books"]:
        lines.append(f"| {book['book']} · {md_cell(book['title'])} | {book['paragraphsWithSourceText']} "
                     f"| {book['paragraphsWithAnyLinkedRules']} | {book['paragraphsWithoutLinkedRules']} |")
    lines.append("")
    combined = [row['paragraph'] for row in report['paragraphCoverage'] if 'inventoryDeclaredAcrossPackages' in row]
    if combined:
        provisions = ', '.join(f'§ {number}' for number in combined)
        lines.extend([f'Die vollständigen Aussageninventare zu {provisions} verteilen sich auf mehrere Pakete. '
                      'Der JSON-Bericht nennt die zugehörigen Manifeste unter `inventoryDeclaredAcrossPackages`.', ''])
    for package in report["packages"]:
        module_path = package["leanModule"].replace(".", "/") + ".lean"
        lines += [f"## {package['title']}", "",
                  f"[Quellenzuordnung](../sources/{package_directory}/{package['id']}.json) · [Lean-Modul](../{module_path})", "",
                  "| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |",
                  "|---|---:|---:|---:|---:|---|"]
        for section in package["sections"]:
            counts = Counter(claim["status"] for claim in section["statements"])
            compared = sum(claim["status"] == "modeled" and bool(
                claim["caseEvidenceByStatus"]["supported"] and claim["caseEvidenceByStatus"]["refuted"])
                for claim in section["statements"])
            complete = "als vollständig ausgewiesen" if section["inventoryComplete"] else "Teilinventar"
            lines.append(f"| § {section['paragraph']} | {counts['modeled']} | {compared} | "
                         f"{counts['premise']} | {counts['open']} | {complete} |")
        if package["limits"]:
            lines += ["", "### Modellgrenzen", "", *(f"- {limit}" for limit in package["limits"])]
        if package.get("externalSources") or package.get("crossReferences"):
            lines += ["", "### Gelesene Quellen für externe Prämissen", ""]
            for entry in package.get("externalSources", []):
                locators = ", ".join(
                    f"{item['provision'] if 'provision' in item else '§ ' + item['paragraph']} ({item['pinpoint']})"
                    for item in entry["sections"])
                lines.append(f"- {entry['statute']} {locators}. [Archiv](../{entry['path']}) · [Gesetze im Internet]({entry['url']})")
            for entry in package.get("crossReferences", []):
                locators = ", ".join(item["citation"] for item in entry["provisions"])
                lines.append(f"- {locators}. [Archiv](../{entry['xmlPath']}) · [Gesetze im Internet]({entry['url']})")
        if package.get("euSources"):
            lines += ["", "### Quellen des Europäischen Unionsrechts", ""]
            for entry in package["euSources"]:
                locators = ", ".join(dict.fromkeys(item["pinpoint"] for item in entry["locations"]))
                lines.append(f"- {entry['title']}, {entry['citation']}, {locators}. {entry['temporalApplicability']} "
                             f"[Archiv](../{entry['path']}) · [Amt für Veröffentlichungen]({entry['url']})")
        if package.get("interpretiveSources"):
            lines += ["", "### Gesetzgebungsmaterial zur Auslegung", ""]
            for entry in package["interpretiveSources"]:
                pages = ", ".join(dict.fromkeys(item["pages"] for item in entry["locations"]))
                lines.append(f"- {entry['title']}, S. {pages}. [Archiv](../{entry['path']}) · [Bundestag]({entry['url']})")
        if package.get("promulgationSources"):
            lines += ["", "### Amtliche Verkündung und zeitliche Zuordnung", ""]
            for entry in package["promulgationSources"]:
                locators = ", ".join(dict.fromkeys(item["pinpoint"] for item in entry["locations"]))
                lines.append(f"- {entry['citation']}, {locators}. {entry['temporalApplicability']} "
                             f"[Archiv](../{entry['path']}) · [Bundesgesetzblatt]({entry['url']})")
        if package.get("caseLawSources"):
            lines += ["", "### Veröffentlichte Rechtsprechung", ""]
            for entry in package["caseLawSources"]:
                locators = ", ".join(dict.fromkeys(item["pinpoint"] for item in entry["locations"]))
                lines.append(f"- {entry['title']}, {entry['citation']}, {locators}. "
                             f"[Archiv](../{entry['path']}) · [Gericht]({entry['url']})")
        if package.get("decisionReferences"):
            lines += ["", "### Amtlich veröffentlichte gerichtliche Entscheidungsformeln", ""]
            for entry in package["decisionReferences"]:
                locators = ", ".join(dict.fromkeys(item["pinpoint"] for item in entry["locations"]))
                lines.append(f"- {entry['court']}, {entry['docket']}, {gazette_date(date.fromisoformat(entry['decisionAt']))}. "
                             f"{entry['citation']}, {locators}. {entry['temporalApplicability']} "
                             f"[Archiv](../{entry['path']}) · [Bundesgesetzblatt]({entry['url']})")
        lines += ["", "| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |",
                  "|---|---|---|---:|---:|"]
        for case in package["cases"]:
            counts = Counter(finding["status"] for finding in case["findings"])
            outcomes = dict.fromkeys(md_cell(finding["outcome"]) for finding in case["findings"]
                                     if finding["status"] == "supported")
            displayed = " · ".join(outcomes) or "—"
            lines.append(f"| `{md_cell(case['id'])}` | {md_cell(case['description'])} | "
                         f"{displayed} | {counts['refuted']} | {counts['open']} |")
        lines.append("")
    return "\n".join(lines)


def compare_candidate(source, packages, candidate, *, read_candidate=read_bgb):
    data = candidate.read_bytes()
    root = read_candidate(data)
    labels = [node.findtext("metadaten/enbez", "") for node in root.findall("norm")]
    if any(count > 1 for label, count in Counter(labels).items() if label.startswith("§ ")):
        raise ValueError("Das Kandidaten-XML enthält einer Nummer mehrfach zugeordnete Paragraphen.")
    indexed = sections(root)
    scope, changed = set(), []
    for package in packages:
        for section in package["sections"]:
            number = section["paragraph"]
            scope.add(number)
            node = indexed.get(number)
            parts = []
            if node is None:
                parts.append("individualParagraphMissing")
            else:
                if section_digest(node) != section["sha256"]:
                    parts.append("textOrMarkupOrNotes")
                if node.get("doknr") != section["xmlDocumentId"]:
                    parts.append("documentLocator")
            if parts:
                claims = section["statements"]
                changed.append({
                    "paragraph": number, "package": package["id"],
                    "status": "review_required", "changedParts": parts,
                    "affectedStatements": [claim["id"] for claim in claims],
                    **{key: sorted({value for claim in claims for value in claim[key]})
                       for key in ("leanRules", "leanTheorems", "caseIds")},
                })
    return {
        "baseline": source["id"],
        "candidate": {"xmlSha256": sha256(data), "providerBuildDate": root.get("builddate"),
                      "providerStand": stand(root)},
        "scopeParagraphCount": len(scope), "changes": changed,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    prepare = commands.add_parser("prepare-audit")
    prepare.add_argument("output", type=Path)
    prepare.add_argument("--package", dest="selected", action="append", metavar="PAKET-ID",
                         help="Nur dieses Paket auditieren (wiederholbar)")
    shards = commands.add_parser("prepare-audit-shards")
    shards.add_argument("output", type=Path)
    verify = commands.add_parser("verify")
    for field in ("audit", "runtime", "json", "markdown"):
        verify.add_argument(field, type=Path)
    verify.add_argument("--case-archive", type=Path,
                        help="Vollständigen JSON-Bericht als reproduzierbares gzip-Archiv ausgeben")
    selected = commands.add_parser("verify-selected", help="Teilprüfung ausgewählter Pakete ohne Berichtsausgabe")
    selected.add_argument("audit", type=Path)
    selected.add_argument("runtime", type=Path, help="Ausgabe von legal-demo --packages --json")
    selected.add_argument("--package", dest="selected", action="append", required=True, metavar="PAKET-ID")
    compare = commands.add_parser("compare", help="Auswirkungsprüfung für entpacktes BGB-XML")
    compare.add_argument("candidate", type=Path)
    commands.add_parser("verify-promulgation-extracts", help="Textauszüge erneut aus den Bundesgesetzblatt-PDFs erzeugen")
    args = parser.parse_args()
    try:
        source, rows, bound, legacy, packages, other_claims = load_packages(getattr(args, "selected", None))
        if args.command == "prepare-audit":
            prepare_audit(packages, args.output)
        elif args.command == "prepare-audit-shards":
            prepare_audit_shards(packages, args.output)
        elif args.command == "compare":
            print(json.dumps(compare_candidate(source, packages, args.candidate), ensure_ascii=False, indent=2))
        elif args.command == "verify-selected":
            audit = verify_audit(packages, args.audit)
            runs = verify_runtime(packages, source, legacy, args.runtime,
                                  other_claims=other_claims, selected=set(args.selected))
            print(f"Teilprüfung: {len(packages)} BGB-Normpaket(e) mit {len(audit['proofNames'])} Lean-Nachweisen und "
                  f"{sum(len(run['cases']) for run in runs.values())} ausgeführten Fällen geprüft.")
        elif args.command == "verify-promulgation-extracts":
            count = reextract_promulgation_sources(packages)
            print(f"Erneute PDF-Textextraktion für {count} amtliche Verkündungsquellen geprüft.")
        else:
            audit = verify_audit(packages, args.audit)
            runs = verify_runtime(packages, source, legacy, args.runtime)
            report = make_report(source, rows, bound, packages, audit, runs)
            output = report
            if args.case_archive:
                if args.case_archive.resolve() in {args.json.resolve(), args.markdown.resolve()}:
                    raise ValueError("Für das Fallarchiv einen anderen Ausgabepfad verwenden.")
                write_case_archive(args.case_archive, report)
                output = report_index(report, args.case_archive)
            args.json.write_text(json_report(output), encoding="utf-8")
            args.markdown.write_text(markdown(report, args.json, args.case_archive), encoding="utf-8")
            print(f"{len(packages)} BGB-Normpakete mit {len(audit['proofNames'])} Lean-Nachweisen und "
                  f"{report['summary']['executedCases']} ausgeführten Fällen geprüft.")
    except (OSError, ValueError, KeyError, TypeError, ET.ParseError, BadZipFile, subprocess.CalledProcessError) as error:
        print(str(error), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
