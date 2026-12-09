#!/usr/bin/env python3
"""Verify the recorded source or stage a fresh GiI snapshot for review."""

import argparse
import hashlib
import io
import json
import re
import subprocess
import sys
import unicodedata
import xml.etree.ElementTree as ET
from collections import defaultdict
from datetime import datetime, timezone
from html import unescape
from pathlib import Path
from urllib.request import urlopen
from zipfile import BadZipFile, ZipFile


ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "sources/manifest.json"
BGB_DOWNLOAD = "https://www.gesetze-im-internet.de/bgb/xml.zip"
XML_NAME = "BJNR001950896.xml"


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def read_bgb(data):
    root = ET.fromstring(data)
    if root.tag != "dokumente" or root.get("doknr") != "BJNR001950896":
        raise ValueError("Das XML gehört nicht zum GiI-Dokument BJNR001950896.")
    return root


def sections(root):
    return {
        label.removeprefix("§ "): node
        for node in root.findall("norm")
        if (label := node.findtext("metadaten/enbez", "")).startswith("§ ")
    }


def section_digest(node):
    payload = b"".join(
        ET.tostring(element, encoding="utf-8")
        for tag in ("metadaten/titel", "textdaten/text", "textdaten/fussnoten")
        if (element := node.find(tag)) is not None
    )
    return sha256(payload)


def stand(root):
    return [
        element.findtext("standkommentar", "")
        for element in root.findall("norm[1]/metadaten/standangabe")
    ]


def normalized_text(element):
    return " ".join("".join(element.itertext()).split())


def listed_bodies(element, marker):
    for listing in [*element.findall("DL"), *element.findall("LA/DL")]:
        for number, body in zip(listing.findall("DT"), listing.findall("DD")):
            if normalized_text(number) == marker:
                yield body


def matches_excerpt(node, statement):
    for paragraph in node.findall("textdaten/text/Content/P"):
        text = normalized_text(paragraph)
        match = re.match(r"^\((\d+[a-z]?)\) ", text)
        paragraph_number = match[1] if match else None
        if paragraph_number != statement["absatz"]:
            continue
        if statement["nummer"] is None and statement["excerpt"] in text:
            return True
        if statement["nummer"] is not None:
            bodies = list(listed_bodies(paragraph, f'{statement["nummer"]}.'))
            for key in ("buchstabe", "doppelbuchstabe"):
                if label := statement.get(key):
                    bodies = [child for body in bodies for child in listed_bodies(body, f"{label})")]
            if any(statement["excerpt"] in normalized_text(body) for body in bodies):
                return True
    return False


def snapshot(source):
    data = (ROOT / source["path"]).read_bytes()
    if sha256(data) != source["sha256"]:
        raise ValueError(f'Abweichende SHA-256-Prüfsumme für {source["id"]}.')
    root = read_bgb(data)
    if root.get("builddate") != source["providerBuildDate"] or stand(root) != source["providerStand"]:
        raise ValueError(f'Abweichende XML-Fassungsmetadaten für {source["id"]}.')
    return root


def verify_history(manifest, sources, reextract_pdf):
    history = manifest.get("sourceHistory")
    if history is None:
        return
    pair = history["comparison"]
    older, newer = (sources[pair[side]] for side in ("older", "newer"))
    if older["providerBuildDate"] >= newer["providerBuildDate"] or older["sha256"] == newer["sha256"]:
        raise ValueError("Der historische Vergleich benötigt zwei verschiedene, chronologisch geordnete Fassungen.")
    if newer["id"] != manifest["normSet"]:
        raise ValueError("Der dokumentierte Vergleich muss den aktiven Normenstand enthalten.")
    previous = sections(snapshot(older))
    expected_excerpts = set(history["historicalExcerptIds"])
    verified_excerpts = set()
    for section in manifest["sections"]:
        item = previous.get(section["paragraph"])
        for statement in section["statements"]:
            if statement["id"] in expected_excerpts and item is not None and matches_excerpt(item, statement):
                verified_excerpts.add(statement["id"])
    if verified_excerpts != expected_excerpts:
        raise ValueError("Im historischen XML fehlen vorgesehene Quellausschnitte.")
    archive_log = sources[older["archiveSnapshotEvidence"]]
    log_lines = (ROOT / archive_log["path"]).read_text(encoding="utf-8").splitlines()
    if f'- {older["archiveLoggedSnapshot"]}' not in log_lines:
        raise ValueError("Der Zeitpunkt des historischen Archivabrufs fehlt im Log.")
    old_catalog = sources[older["upstreamUrlEvidence"]]
    if ET.parse(ROOT / old_catalog["path"]).findtext('item[title="Bürgerliches Gesetzbuch"]/link') != older["upstreamUrlAsListed"]:
        raise ValueError("Der GiI-Downloadlink fehlt im historischen Katalog.")
    verify_publications(history, sources)
    verify_transitions(history, sources)
    if "initialPublication" in history:
        verify_initial_publication(history, sources)
    if "primaryEvidence" in history:
        verify_primary_evidence(manifest, sources, reextract_pdf)
    print(f"{len(expected_excerpts)} historische Quellausschnitte, "
          f"{len(history['publications'])} DIP-Vorgänge und "
          f"{len(history['transitions'])} Bezugspunkte zu Inkrafttreten und Übergangsrecht geprüft.")


def verify_publications(history, sources):
    """Check that the asserted parliamentary references are in the recorded files."""
    for entry in history["publications"]:
        evidence = entry["evidence"]
        record = sources[evidence["sourceId"]]
        document = json.loads((ROOT / record["path"]).read_bytes())
        fields = document["VORGANG"]
        if fields["TITEL"] != evidence["title"] or fields["AKTUELLER_STAND"] != "Verkündet":
            raise ValueError(f'Abweichender DIP-Gesetzgebungsvorgang für {entry["id"]}.')
        for field in ("VERKUENDUNG", "INKRAFTTRETEN"):
            if fields[field] != evidence[field]:
                raise ValueError(f'DIP-Angaben zu {field} weichen ab für {entry["id"]}.')
        gazette = fields["VERKUENDUNG"]
        first_publication = gazette if isinstance(gazette, str) else gazette[0]
        issue_date = datetime.fromisoformat(entry["announcedAt"]).strftime("%d.%m.%Y")
        signature_date = datetime.fromisoformat(entry["signedAt"]).strftime("%d.%m.%Y")
        if issue_date not in first_publication or f"Gesetz vom {signature_date}" not in first_publication:
            raise ValueError(f'Ausfertigung oder Verkündung weicht ab für {entry["id"]}.')
        original_id = entry.get("gazetteOriginalSourceId")
        if entry["gazetteOriginalChecked"]:
            original = sources.get(original_id)
            if original is None or original["role"] != "gazette_original":
                raise ValueError(f'Für {entry["id"]} fehlt das bezeichnete Verkündungsoriginal.')
            if any(original[field] != entry[field] for field in ("announcedAt", "signedAt")):
                raise ValueError(f'Abweichende Ausfertigung oder Verkündung bei {entry["id"]}.')


def verify_transitions(history, sources):
    for entry in history["transitions"]:
        evidence = sources[entry["sourceId"]]
        root = ET.parse(ROOT / evidence["path"]).getroot()
        actual_meta = root.get("doknr"), root.get("builddate"), stand(root)
        expected_meta = evidence["providerDocumentId"], evidence["providerBuildDate"], evidence["providerStand"]
        if actual_meta != expected_meta:
            raise ValueError(f'Abweichende XML-Fassungsmetadaten für {evidence["id"]}.')
        node = root.find(f'norm[@doknr="{entry["xmlDocumentId"]}"]')
        if node is None:
            raise ValueError(f'XML-Ausschnitt fehlt für {entry["id"]}.')
        grouping = node.findtext("metadaten/gliederungseinheit/gliederungsbez")
        provision = node.findtext("metadaten/enbez") or grouping
        if provision != entry["provision"] or not matches_excerpt(node, entry):
            raise ValueError(f'Quellausschnitt zur zeitlichen Anwendung fehlt für {entry["id"]}.')
        article = entry.get("article")
        if article is not None and article != grouping:
            raise ValueError(f'Abweichende Artikelzuordnung für {entry["id"]}.')


def pdf_words(text):
    """Keep punctuation and join words split by a printed line break."""
    joined = re.sub(r"(?<=\w)[-\u00ad][ \t]*\r?\n[ \t]*(?=\w)", "", text)
    return " ".join(unicodedata.normalize("NFC", joined).split())


def verify_republished_core(comparison, transcripts, active_xml):
    source_id = comparison["sourceId"]
    text = "\n".join(transcripts[(source_id, page)] for page in comparison["pdfPages"])
    clean = re.sub(r"^.*Bundesgesetzblatt Jahrgang 2002 Teil I Nr\. 2, ausgegeben zu Bonn am 8\. Januar 2002.*$",
                   "", text.replace("\f", "\n"), flags=re.M)
    chunks = re.split(r"^§ (10[4-9]|11[0-3]) *\n", clean, flags=re.M)
    printed = {chunks[i]: pdf_words(chunks[i+1].split("§§ 114, 115", 1)[0])
               for i in range(1, len(chunks), 2)}
    now = sections(read_bgb(active_xml))
    expected = comparison["courtTerminologyReplacements"]
    scope = comparison["paragraphs"]
    if set(printed) != set(scope):
        raise ValueError("Die zehn Paragraphen der Druckfassung wurden nicht eindeutig gefunden.")
    for number in scope:
        old = printed[number]
        node = now[number]
        current = pdf_words(node.findtext("metadaten/titel") + " " + " ".join(node.find("textdaten/text").itertext()))
        after, replacements = re.subn(r"\bVormundschaftsgericht(s?)\b", r"Familiengericht\1", old)
        if replacements != expected.get(number, 0) or after != current:
            raise ValueError(f'Abweichender Vergleich der veröffentlichten Neufassung für § {number}.')
    print(f"{len(scope)} Paragraphen der Neubekanntmachung 2002 mit dem gepinnten XML verglichen.")


def verify_direct_zip(direct, sources):
    package = sources[direct["zipSourceId"]]
    with ZipFile(ROOT / package["path"]) as archive:
        downloaded = archive.read(direct["member"])
    archived = (ROOT / sources[direct["archiveSourceId"]]["path"]).read_bytes()
    if downloaded != archived:
        raise ValueError(f'Der direkte GiI-Abruf {package["id"]} weicht vom gepinnten XML ab.')
    return archived


def verify_initial_publication(history, sources):
    initial = history["initialPublication"]
    for law in ("bgb", "egbgb"):
        record = initial[law]
        source = sources[record["consolidatedSourceId"]]
        metadata = ET.parse(ROOT / source["path"]).find("norm/metadaten")
        journal = metadata.findtext("fundstelle/periodikum")
        year, page = metadata.findtext("fundstelle/zitstelle").split(", ")
        if record["citation"] != f"{journal}. {year} S. {page}":
            raise ValueError(f'Abweichende Fundstelle zur Erstverkündung von {source["law"]}.')
    direct = initial["directGiI"]
    if direct["archiveSourceId"] != initial["egbgb"]["consolidatedSourceId"] or not any(
        entry["id"] == initial["egbgb"]["commencementExcerptId"]
        and entry["sourceId"] == direct["archiveSourceId"]
        for entry in history["transitions"]
    ):
        raise ValueError("Die Nachweise zum EGBGB-Abruf und zum Inkrafttreten müssen dasselbe XML referenzieren.")
    verify_direct_zip(direct, sources)
    catalogue = initial["catalogue"]
    source = sources[catalogue["sourceId"]]
    html = (ROOT / source["path"]).read_text(encoding=source["encoding"])
    linked_years = {int(year) for year in re.findall(r"aid=dra&(?:amp;)?datum=(\d{4})", html)}
    year = catalogue["unlinkedYear"]
    if (f"<td>{year}</td>" not in html or year in linked_years
            or min(linked_years, default=0) != catalogue["firstLinkedYear"]):
        raise ValueError("Der Befund zum ÖNB-Jahrgangsverzeichnis weicht vom archivierten HTML ab.")
    print("RGBl.-Fundstellen im GiI-XML, bytegleicher EGBGB-Direktabruf und ÖNB-Jahrgangsverzeichnis geprüft.")


def verify_primary_evidence(manifest, sources, reextract_pdf):
    evidence = manifest["sourceHistory"]["primaryEvidence"]
    direct = evidence["directGiI"]
    if direct["archiveSourceId"] != manifest["normSet"]:
        raise ValueError("Der direkte BGB-Abruf muss den aktiven Normenstand referenzieren.")
    archived = verify_direct_zip(direct, sources)
    notice = sources[direct["noticeSourceId"]]
    html = (ROOT / notice["path"]).read_text(encoding=notice["encoding"])
    notice_text = " ".join(unescape(re.sub(r"<[^>]*>", " ", html)).split())
    if any(quote not in notice_text for quote in direct["noticeExcerpts"]):
        raise ValueError("Die angegebenen Textstellen fehlen im GiI-Anbieterhinweis.")

    statements = {
        entry["id"]: entry["excerpt"]
        for section in manifest["sections"] for entry in section["statements"]
    }
    transcripts = {}
    extracted_count = 0
    for page in evidence["pages"]:
        original = sources[page["sourceId"]]
        original_path = ROOT / original["path"]
        if original.get("mediaType") != "application/pdf":
            raise ValueError(f'Die Quelle {original["id"]} ist kein registriertes PDF.')
        with original_path.open("rb") as file:
            if file.read(5) != b"%PDF-":
                raise ValueError(f'Ungültiger PDF-Kopf für {original["id"]}.')
        number = page["pdfPage"]
        if not isinstance(number, int) or number < 1:
            raise ValueError(f'Ungültige PDF-Seitenangabe für {original["id"]}.')
        key = (original["id"], number)
        if key in transcripts:
            raise ValueError(f'Doppelte PDF-Seitenangabe für {original["id"]}, Seite {number}.')
        transcript = (ROOT / page["textPath"]).read_bytes()
        if sha256(transcript) != page["textSha256"]:
            raise ValueError(f'Abweichende Prüfsumme für den Textauszug {page["textPath"]}.')
        mode = page["extraction"]
        if mode not in ("layout", "raw", "visual_transcription"):
            raise ValueError(f'Unbekannte Extraktionsart für {page["textPath"]}.')
        text = transcript.decode("utf-8")
        transcripts[key] = text
        if reextract_pdf and mode != "visual_transcription":
            run = subprocess.run(
                ["pdftotext", "-enc", "UTF-8", f'-{mode}', "-f", str(number),
                 "-l", str(number), str(original_path), "-"],
                check=True, capture_output=True,
            )
            if pdf_words(run.stdout.decode("utf-8")) != pdf_words(text):
                raise ValueError(f'Erneute PDF-Textextraktion weicht ab für {original["id"]}, Seite {number}.')
            extracted_count += 1
        body = pdf_words(text)
        quotes = page["excerpts"] + [statements[identity] for identity in page.get("currentStatementIds", [])]
        if any(pdf_words(quote) not in body for quote in quotes):
            raise ValueError(f'Fundstellenausschnitt fehlt für {original["id"]}, Seite {number}.')

    verify_republished_core(evidence["printedCoreComparison"], transcripts, archived)
    paragraphs = {section["paragraph"] for section in manifest["sections"]}
    found = set()
    referenced_findings = defaultdict(set)
    for finding in evidence["findings"]:
        identity = finding["id"]
        if identity in found:
            raise ValueError(f'Doppelter Verkündungsnachweis {identity}.')
        found.add(identity)
        if not finding["references"] or any(
            (ref["sourceId"], ref["pdfPage"]) not in transcripts for ref in finding["references"]
        ):
            raise ValueError(f'Fehlende Quellseite für {identity}.')
        if finding.get("inForceFrom") is not None:
            datetime.fromisoformat(finding["inForceFrom"])
        if any(number not in paragraphs for number in finding["paragraphs"]):
            raise ValueError(f'Nicht erfasster BGB-Paragraph in {identity}.')
        for number in finding["paragraphs"]:
            referenced_findings[number].add(identity)
    for section in manifest["sections"]:
        if set(section["primaryPublicationFindings"]) != referenced_findings[section["paragraph"]]:
            raise ValueError(f'Abweichende Verkündungsverweise für § {section["paragraph"]}.')
    print(f"Direkter GiI-ZIP-Abruf bytegleich, {len(transcripts)} PDF-Quellseiten und "
          f"{len(found)} verknüpfte Verkündungsbefunde geprüft.")
    if reextract_pdf:
        print(f"Textextraktion von {extracted_count} PDF-Seiten reproduziert, "
              f"{len(transcripts) - extracted_count} Seiten enthalten visuelle Transkriptionen.")


def verify(manifest, reextract_pdf=False):
    sources = {item["id"]: item for item in manifest["sources"]}
    for item in sources.values():
        data = (ROOT / item["path"]).read_bytes()
        if sha256(data) != item["sha256"]:
            raise ValueError(f'Abweichende SHA-256-Prüfsumme für {item["id"]}.')

    bgb = sources[manifest["normSet"]]
    root = snapshot(bgb)
    toc = sources[bgb["upstreamUrlEvidence"]]
    catalog = ET.parse(ROOT / toc["path"])
    if catalog.findtext('item[title="Bürgerliches Gesetzbuch"]/link') != bgb["upstreamUrlAsListed"]:
        raise ValueError("Der verzeichnete GiI-Downloadlink weicht vom Manifest ab.")
    log = sources[bgb["archiveSnapshotEvidence"]]
    if f'- {bgb["archiveLoggedSnapshot"]}' not in (ROOT / log["path"]).read_text(encoding="utf-8").splitlines():
        raise ValueError("Die Archivsnapshot-Zeit fehlt im Log.")
    status = sources[bgb["sourceStatusEvidence"]]
    page_copy = " ".join((ROOT / status["path"]).read_text(encoding="utf-8").split())
    if status["excerpt"] not in page_copy:
        raise ValueError("Der zitierte Anbieterhinweis fehlt im archivierten Seitenabzug.")

    indexed = sections(root)
    statement_ids = set()
    for section in manifest["sections"]:
        node = indexed[section["paragraph"]]
        if node.get("doknr") != section["xmlDocumentId"] or section_digest(node) != section["sha256"]:
            raise ValueError(f'Abweichender Textnachweis für § {section["paragraph"]} BGB.')
        for statement in section["statements"]:
            identity = statement["id"]
            if identity in statement_ids or not matches_excerpt(node, statement):
                raise ValueError(f'Doppelte ID oder abweichender Quellausschnitt für {identity}.')
            statement_ids.add(identity)
            links = statement["formalizationLinks"]
            if section["role"] in ("mvp", "dependency") and not (links["rules"] or links["premiseOnlyRules"]):
                raise ValueError(f'Die Regelzuordnung fehlt für {identity}.')
    verify_history(manifest, sources, reextract_pdf)
    if any(identity not in statement_ids for section in manifest["sections"]
           for identity in section.get("interfaceReviewThrough", [])):
        raise ValueError("Eine Prüfkette verweist auf eine unbekannte Schnittstellenaussage.")
    print(f"{len(sources)} archivierte Dateien, {len(indexed)} XML-Paragraphen, "
          f"{len(manifest['sections'])} erfasste Paragraphen, {len(statement_ids)} Quellausschnitte geprüft.")


def statement_links(manifest):
    return {
        entry["id"]: entry["formalizationLinks"]
        for section in manifest["sections"] for entry in section["statements"]
    }


def verify_demo(manifest, demo):
    snapshot = next(item for item in manifest["sources"] if item["id"] == manifest["normSet"])
    reported = demo["source"]
    if (reported["sourceId"], reported["providerBuildDate"], reported["sha256"]) != (
        snapshot["id"], snapshot["providerBuildDate"], snapshot["sha256"]
    ):
        raise ValueError("Fassungs-ID, XML-Stand oder Hash im Demo-Bericht weicht vom Manifest ab.")
    statements = statement_links(manifest)
    virtual = {entry["id"] for entry in manifest["syntheticReferences"]}
    documented_cases = {
        case_id for links in statements.values() for case_id in links.get("exampleCaseIds", [])
    }
    demo_cases = {case["caseId"] for case in demo["cases"]}
    if missing := documented_cases - demo_cases:
        raise ValueError(f'Fallzuordnungen fehlen im Demo-Bericht: {", ".join(sorted(missing))}')

    def known(refs):
        if missing := set(refs) - statements.keys() - virtual:
            raise ValueError(f'Unbekannte Quellen-IDs im Demo-Bericht: {", ".join(sorted(missing))}')

    direct = defaultdict(set)
    premises = defaultdict(set)
    for rule in demo["ruleCatalog"]:
        known(rule["sources"] + rule["premiseSources"])
        for identity in rule["sources"]:
            direct[identity].add(rule["ruleId"])
        for identity in rule["premiseSources"]:
            premises[identity].add(rule["ruleId"])
    for identity, links in statements.items():
        if direct[identity] != set(links["rules"]) or premises[identity] - direct[identity] != set(links["premiseOnlyRules"]):
            raise ValueError(f'Abweichende Rückverknüpfungen im Regelkatalog für {identity}.')
    for case in demo["cases"] + demo["experiments"]:
        if case["sourceSnapshot"] != snapshot["id"]:
            raise ValueError(f'Fassungs-ID im Fall {case["caseId"]} weicht vom Manifest ab.')
        for premise in case["premises"]:
            known(premise["sources"])
        for rule in case["rules"]:
            known(rule["sources"])
            for identity in rule["sources"]:
                if identity in statements and rule["ruleId"] not in statements[identity]["rules"]:
                    raise ValueError(f'Fehlende Rückverknüpfung für {identity} und {rule["ruleId"]}.')
            for entry in rule["witness"] + rule["refutedBy"] + rule["gaps"]:
                known(entry["sources"])
        for attack in case["attacks"]:
            known(attack["sources"])
    print(f"Quellenrückverweise im Demo-Bericht und {len(documented_cases)} zugeordnete Beispielfälle geprüft.")


def review_links(section, catalog):
    direct = [entry["id"] for entry in section["statements"]]
    interfaces = section.get("interfaceReviewThrough", [])
    references = [catalog[identity] for identity in direct + interfaces]
    affected_rules = {
        name for links in references for name in links["rules"] + links["premiseOnlyRules"]
    }
    affected_rules.update(
        name for links in references for edge in links.get("priorities", []) for name in edge.values()
    )
    return {
        "affectedStatements": direct,
        "viaInterfaceStatements": interfaces,
        "affectedRuleIds": sorted(affected_rules),
        "affectedExampleCaseIds": sorted({
            case_id for links in references for case_id in links.get("exampleCaseIds", [])
        }),
        "affectedLeanTheorems": sorted({name for links in references for name in links.get("leanTheorems", [])}),
    }


def compare(manifest, root):
    indexed = sections(root)
    catalog = statement_links(manifest)
    changes = []
    for section in manifest["sections"]:
        number = section["paragraph"]
        candidate = indexed.get(number)
        if candidate is None or section_digest(candidate) != section["sha256"]:
            changes.append({
                "paragraph": number,
                "status": "review_required",
                "change": "missing" if candidate is None else "text_or_note_changed",
                **review_links(section, catalog),
            })
    return {
        "baseline": manifest["normSet"],
        "candidateProviderBuildDate": root.get("builddate"),
        "candidateProviderStand": stand(root),
        "scope": [section["paragraph"] for section in manifest["sections"]],
        "changes": changes,
    }


def grouped_repeals(root):
    """Recognize the archived GiI markup for jointly listed repealed sections."""
    result = {}
    for node in root.findall('norm[metadaten]'):
        label = node.findtext("metadaten/enbez", "")
        match = re.fullmatch(r"\(XXXX\) §§ (\d+) (und|bis) (\d+)", label)
        if not match or node.findtext("metadaten/titel") != "(weggefallen)":
            continue
        first, last = int(match[1]), int(match[3])
        indices = range(first, last + 1) if match[2] == "bis" else (first, last)
        for number in indices:
            result[str(number)] = node
    return result


def version_section(indexed, repealed, number):
    node = indexed.get(number)
    if node is None:
        group = repealed.get(number)
        if group is None:
            return {"presence": "not_listed"}
        return {
            "presence": "listed_as_repealed_in_group",
            "label": group.findtext("metadaten/enbez"),
            "heading": group.findtext("metadaten/titel"),
            "documentId": group.get("doknr"),
            "contentSha256": section_digest(group),
        }

    def content(tag):
        element = node.find(tag)
        if element is None:
            return []
        return [normalized_text(el) for el in element] if len(element) else [normalized_text(element)]

    return {
        "presence": "listed",
        "documentId": node.get("doknr"),
        "heading": node.findtext("metadaten/titel", ""),
        "paragraphs": content("textdaten/text/Content"),
        "notes": content("textdaten/fussnoten"),
        "contentSha256": section_digest(node),
    }


def compare_versions(manifest, older_id, newer_id):
    sources = {item["id"]: item for item in manifest["sources"]}
    older, newer = sources[older_id], sources[newer_id]
    if older["providerBuildDate"] >= newer["providerBuildDate"]:
        raise ValueError("Die erste Fassung muss älter sein als die zweite.")
    roots = [snapshot(source) for source in (older, newer)]
    indices = [(sections(root), grouped_repeals(root)) for root in roots]
    catalog = statement_links(manifest)
    unchanged, changes = [], []
    for section in manifest["sections"]:
        number = section["paragraph"]
        before, after = [version_section(indexed, repealed, number) for indexed, repealed in indices]
        aspects = [key for key in ("presence", "heading", "paragraphs", "notes")
                   if before.get(key) != after.get(key)]
        if not aspects and before.get("contentSha256") != after.get("contentSha256"):
            aspects = ["xml_structure"]
        if aspects:
            changes.append({
                "paragraph": number,
                "role": section["role"],
                "status": "review_required",
                "changedParts": aspects,
                "before": before,
                "after": after,
                **review_links(section, catalog),
            })
        else:
            unchanged.append(number)

    def source_summary(source):
        keys = ("id", "url", "path", "retrievedAt", "sha256", "providerBuildDate", "providerStand",
                "temporalApplicability")
        return {key: source[key] for key in keys}

    return {
        "schemaVersion": 1,
        "older": source_summary(older),
        "newer": source_summary(newer),
        "activeSnapshot": manifest["normSet"],
        "scope": [section["paragraph"] for section in manifest["sections"]],
        "unchanged": unchanged,
        "changes": changes,
    }


def capture(manifest, destination):
    with urlopen(BGB_DOWNLOAD, timeout=30) as response:
        original_zip = response.read()
        retrieved_at = datetime.now(timezone.utc).isoformat(timespec="seconds")
        resolved_url = response.geturl()
    with ZipFile(io.BytesIO(original_zip)) as archive:
        original_xml = archive.read(XML_NAME)
    root = read_bgb(original_xml)
    builddate = root.get("builddate", "")
    if not re.fullmatch(r"\d{14}", builddate):
        raise ValueError("Unerwartetes XML-Attribut builddate.")
    digest = sha256(original_xml)
    version_id = f"bgb-gii-xml-{builddate[:8]}-{builddate[8:]}-{digest[:12]}"
    target = destination / version_id
    target.mkdir(parents=True, exist_ok=False)
    (target / "xml.zip").write_bytes(original_zip)
    (target / XML_NAME).write_bytes(original_xml)
    record = {
        "id": version_id,
        "requestedUrl": BGB_DOWNLOAD,
        "resolvedUrl": resolved_url,
        "retrievedAt": retrieved_at,
        "originals": {"xml.zip": sha256(original_zip), XML_NAME: digest},
        "temporalApplicability": "noch nicht ermittelt",
        "review": compare(manifest, root),
    }
    (target / "capture.json").write_text(json.dumps(record, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    return target


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    verify_command = commands.add_parser("verify", help="Prüfsummen, Fassungsmetadaten und Aussagen im Offline-Archiv prüfen")
    verify_command.add_argument("--demo", type=Path, help="Quellenverweise im erzeugten JSON-Demo-Bericht zusätzlich prüfen")
    verify_command.add_argument("--reextract-pdf", action="store_true", help="Gespeicherte Auszüge zusätzlich mit pdftotext reproduzieren")
    compare_command = commands.add_parser("compare", help="Vergleich ohne Änderung des aktiven Normenbestands")
    compare_command.add_argument("candidate", type=Path, help="BGB-XML, entpackt")
    version_command = commands.add_parser("compare-versions", help="Vergleiche zwei archivierte Fassungen in zeitlicher Reihenfolge")
    version_command.add_argument("older", nargs="?", help="Quellen-ID der älteren BGB-XML-Fassung")
    version_command.add_argument("newer", nargs="?", help="Quellen-ID der jüngeren BGB-XML-Fassung")
    capture_command = commands.add_parser("capture", help="GiI-ZIP und XML für eine neue Prüfung archivieren")
    capture_command.add_argument("destination", type=Path, help="Übergeordnetes Zielverzeichnis")
    args = parser.parse_args()
    try:
        manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
        if args.command == "verify":
            verify(manifest, args.reextract_pdf)
            if args.demo is not None:
                verify_demo(manifest, json.loads(args.demo.read_text(encoding="utf-8")))
        elif args.command == "compare":
            result = compare(manifest, read_bgb(args.candidate.read_bytes()))
            print(json.dumps(result, ensure_ascii=False, indent=2))
        elif args.command == "compare-versions":
            pair = manifest["sourceHistory"]["comparison"]
            if bool(args.older) != bool(args.newer):
                raise ValueError("Gib beide Quellen-IDs an oder verwende den dokumentierten Vergleich.")
            result = compare_versions(manifest, args.older or pair["older"], args.newer or pair["newer"])
            print(json.dumps(result, ensure_ascii=False, indent=2))
        else:
            print(capture(manifest, args.destination))
    except (OSError, ValueError, KeyError, ET.ParseError, BadZipFile, subprocess.CalledProcessError) as error:
        print(str(error), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
