#!/usr/bin/env python3
"""Verify the HGB package sources, Lean declarations, and demo cases."""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from html import unescape
from pathlib import Path
from xml.etree import ElementTree as ET
from zipfile import BadZipFile, ZipFile

from bgb_inventory import Row
from fetch_sources import MANIFEST, ROOT, normalized_text, section_digest, sections, sha256, snapshot, stand
from verify_packages import (
    ALLOWED_AXIOMS, PACKAGE_DIR, archived_package_source, compare_candidate, import_modules, json_report,
    locations_for, make_report, markdown,
    md_cell, prepare_audit_shards, read_json, report_index, require_list, require_strings, verify_audit,
    verify_external_sources, verify_interpretive_sources, verify_promulgation_sources, verify_runtime,
    verify_statement, write_case_archive,
)

HISTORICAL_GAZETTE_PDF = (
    r"(?:https://www\.bundesgerichtshof\.de/SharedDocs/Downloads/DE/Bibliothek/"
    r"Gesetzesmaterialien/[a-zA-Z0-9_/-]+/bgbl[0-9a-z]+\.pdf"
    r"(?:\?__blob=publicationFile(?:&v=[0-9]+)?)?"
    r"|https://www\.bgbl\.de/xaver/bgbl/start\.xav\?startbk=Bundesanzeiger_BGBl&jumpTo=bgbl101s3138\.pdf"
    r"|https://www\.bgbl\.de/xaver/bgbl/text\.xav\?start=%2F%2F%2A%5B%40attr_id%3D%27bgbl194s2911\.pdf%27%5D"
    r"&bk=Bundesanzeiger_BGBl&startbk=Bundesanzeiger_BGBl&skin=pdf"
    r"|https://media\.offenegesetze\.de/bgbl1/(?:2014/bgbl1_2014_63|2017/bgbl1_2017_49|2021/bgbl1_2021_52|2022/bgbl1_2022_26|2008/bgbl1_2008_48|2008/bgbl1_2008_61|2001/bgbl1_2001_66|1998/bgbl1_1998_38|1998/bgbl1_1998_85|1994/bgbl1_1994_18|1993/bgbl1_1993_39)\.pdf"
    r"|https://www\.bmjv\.de/SharedDocs/Downloads/DE/Gesetzgebung/BGBl/Bgbl_MoPeG\.pdf"
    r"\?__blob=publicationFile&v=3)"
)


COURT_DECISION_PDF = (
    r"(?:https://www\.bundesgerichtshof\.de/SharedDocs/Entscheidungen/DE/Zivilsenate/"
    r"[A-Z0-9_]+/[0-9]{4}/[A-Z0-9_-]+\.pdf\?__blob=publicationFile(?:&v=[0-9]+)?"
    r"|https://www\.dnoti\.de/download/\?cHash=[0-9a-f]{32}"
    r"&tx_dnotionlineplusapi_download%5Bnodeid%5D=[0-9a-f-]{36}"
    r"(?:&tx_dnotionlineplusapi_download%5Bpreview%5D=1)?"
    r"|https://www\.bverwg\.de/entscheidungen/pdf/[0-9]{6}B[A-Z0-9.]+\.pdf"
    r"|https://www\.bundesarbeitsgericht\.de/wp-content/uploads/[0-9]{4}/[0-9]{2}/[0-9]+-[A-Z]+-[0-9]+-[0-9]+\.pdf"
    r"|https://www\.bundesfinanzhof\.de/de/entscheidung/entscheidungen-online/detail/pdf/STRE[0-9]{9}\?type=1646225765"
    r"|https://nrwe\.justiz\.nrw\.de/pdfdownload/downloadEntscheidung\.php"
    r"\?entscheidung=%2Fnrwe%2F(?:arbgs%2F[a-z_]+%2F[a-z_]+|olgs%2F[a-z_]+)%2Fj[0-9]{4}%2F[A-Za-z0-9_]+\.html"
    r"|https://www\.gesetze-bayern\.de/Content/Pdf/Y-300-Z-BECKRS-B-[0-9]{4}-N-[0-9]+\?all=False)"
)


EU_OFFICIAL_PDF = (
    r"https://publications\.europa\.eu/resource/"
    r"(?:celex/3[0-9]{4}[LR][0-9]{4}\.DEU|cellar/[0-9a-f-]{36}\.[0-9]{4}\.[0-9]{2}/DOC_[0-9]+)"
)


def read_hgb(xml):
    root = ET.fromstring(xml)
    if root.tag != "dokumente" or root.get("doknr") != "BJNR002190897":
        raise ValueError("Das XML gehört nicht zum GiI-Dokument BJNR002190897.")
    return root


def load_archive(source):
    archive = archived_package_source(source, ".zip", r"https://www\.gesetze-im-internet\.de/hgb/xml\.zip")
    with ZipFile(archive) as zipped:
        xml = zipped.read(source["xmlMember"])
    root = read_hgb(xml)
    if (sha256(xml) != source["xmlSha256"] or root.get("doknr") != source["documentId"]
            or root.get("builddate") != source["providerBuildDate"] or stand(root) != source["providerStand"]):
        raise ValueError("Hash oder Dokumentdaten des HGB-XML weichen ab.")
    return xml, root


def load_source():
    source = read_json(ROOT / "sources/hgb-manifest.json")
    _, root = load_archive(source)
    return source, root


def repealed_placeholder(node, body):
    return "(weggefallen)" in node.findtext("metadaten/titel", "") and (
        body is None or normalized_text(body) in {"", "-"}
    )


def load_packages(source, root):
    nodes = sections(root)
    packages, statement_ids = [], set()
    for path in sorted((ROOT / "sources/hgb-packages").glob("*.json")):
        package = read_json(path)
        if (type(package["schemaVersion"]) is not int or package["schemaVersion"] != 1
                or package["id"] != path.stem or not re.fullmatch(r"[a-z0-9][a-z0-9-]*", path.stem)
                or package["normSet"] != source["id"]):
            raise ValueError(f"Schema, Paketkennung oder Normenstand in {path.name} weichen ab.")
        for module in import_modules(package):
            if not ROOT.joinpath(*module.split(".")).with_suffix(".lean").is_file():
                raise ValueError(f"Lean-Modul {module} für {path.stem} fehlt.")
        require_strings(package["limits"], f"Modellgrenzen für {path.stem}")
        package_sections = require_list(package["sections"], f"Paragraphen für {path.stem}")
        if not package_sections:
            raise ValueError(f"{path.name} enthält keine Paragraphen.")
        numbers = set()
        for section in package_sections:
            number = section["paragraph"]
            node = nodes.get(number)
            if (node is None or number in numbers or section["xmlDocumentId"] != node.get("doknr")
                    or section["sha256"] != section_digest(node) or type(section["inventoryComplete"]) is not bool):
                raise ValueError(f"Ungültiger HGB-Quellanker für § {number} in {path.name}.")
            body = node.find("textdaten/text")
            if body is None or not normalized_text(body) or repealed_placeholder(node, body):
                raise ValueError(f"§ {number} hat keinen Normtext im geprüften HGB-Stand.")
            numbers.add(number)
            statements = require_list(section["statements"], f"Aussagen § {number}")
            if not statements:
                raise ValueError(f"§ {number} hat keine verzeichneten Aussagen.")
            for statement in statements:
                verify_statement(statement, number, node, {}, statement_ids)
        verify_external_sources(package)
        verify_interpretive_sources(package)
        verify_promulgation_sources(package)
        package_claims = {claim["id"] for section in package_sections for claim in section["statements"]}
        verify_pdf_passages(package.get("euSources", []), EU_OFFICIAL_PDF, package_claims)
        verify_case_law_sources(package.get("caseLawSources", []), package_claims)
        packages.append(package)
    if not packages:
        raise ValueError("Keine HGB-Normpakete gefunden.")
    if source.get("interpretiveSources"):
        verify_interpretive_sources({
            "id": "hgb",
            "sections": [section for package in packages for section in package["sections"]],
            "interpretiveSources": source["interpretiveSources"],
        })
    verify_pdf_passages(source.get("historicalPublications", []), HISTORICAL_GAZETTE_PDF, statement_ids)
    return packages


def judgment_xml_paragraphs(publication):
    document_id = publication["documentId"]
    if not re.fullmatch(r"KORE[0-9]{9}", document_id):
        raise ValueError(f"Ungültige Entscheidungskennung {document_id}.")
    basename = "jb-" + document_id
    url = f"https://www.rechtsprechung-im-internet.de/jportal/docs/bsjrs/{basename}.zip"
    path = archived_package_source(publication, ".zip", re.escape(url))
    with ZipFile(path) as archive:
        root = ET.fromstring(archive.read(basename + ".xml"))
    if (root.tag != "dokument" or root.findtext("doknr") != document_id
            or root.findtext("ecli") != publication["citation"]
            or root.findtext("aktenzeichen") != publication["docket"]
            or root.findtext("entsch-datum") != publication["decisionAt"].replace("-", "")):
        raise ValueError(f"Entscheidungsdaten für {document_id} weichen ab.")
    paragraphs = {}
    for entry in root.findall(".//dl[@class='RspDL']"):
        number = entry.findtext("dt/a")
        if number and number.isdecimal() and entry.find("dd") is not None:
            paragraphs[int(number)] = normalized_text(entry.find("dd"))
    return paragraphs


def judgment_html_paragraphs(publication):
    nrw = r"https://nrwe\.justiz\.nrw\.de/olgs/[a-z]+/j[0-9]{4}/[A-Z0-9a-z_]+\.html"
    brandenburg = r"https://gerichtsentscheidungen\.brandenburg\.de/gerichtsentscheidung/[0-9]+"
    kvasir = r"https://kvasir\.legal/dec/bund/KORE[0-9]{9}"
    path = archived_package_source(publication, ".html", f"(?:{nrw}|{brandenburg}|{kvasir})")
    content = path.read_text(encoding="utf-8")
    if publication["citation"] not in content:
        raise ValueError(f"Abweichendes Aktenzeichen oder ECLI für {publication['id']}.")
    if re.fullmatch(brandenburg, publication["url"]):
        bodies = re.findall(r"<p><body>(.*?)</body></p>", content, re.S)
        if len(bodies) != 2:
            raise ValueError(f"Entscheidungsgründe für {publication['id']} fehlen.")
        paragraphs = enumerate(re.findall(r"<p>(.*?)</p>", bodies[1], re.S), start=1)
    elif re.fullmatch(kvasir, publication["url"]):
        paragraphs = re.findall(
            r'<dl class="RspDL"><dt><a name="rd_[0-9]+">([0-9]+)</a></dt><dd>(.*?)</dd></dl>', content, re.S
        )
    else:
        paragraphs = re.findall(
            r'<span class="absatzRechts">([0-9]+)</span>\s*<p class="absatzLinks">(.*?)</p>', content, re.S
        )
    return {int(number): " ".join(unescape(re.sub(r"<[^>]*>", "", paragraph)).split())
                for number, paragraph in paragraphs}


def verify_case_law_sources(publications, statement_ids):
    for publication in require_list(publications, "Rechtsprechung"):
        media_type = publication.get("mediaType")
        if media_type == "application/zip":
            numbered = judgment_xml_paragraphs(publication)
        elif media_type == "text/html":
            numbered = judgment_html_paragraphs(publication)
        else:
            verify_pdf_passages([publication], COURT_DECISION_PDF, statement_ids)
            continue
        locations = require_list(publication["locations"], f"Fundstellen zu {publication['id']}")
        if not locations:
            raise ValueError(f"Fehlende Fundstellen für {publication['id']}.")
        for locator in locations:
            number = locator["paragraph"]
            cited = set(require_strings(locator["usedBy"], "HGB-Quellenbezüge"))
            excerpts = require_strings(locator["excerpts"], "HGB-Quellenauszüge")
            if (not cited or not cited <= statement_ids or type(number) is not int or number not in numbered
                    or not excerpts or any(excerpt not in numbered[number] for excerpt in excerpts)):
                raise ValueError(f"Abweichende Fundstelle {publication['id']} Rn. {number}.")


def verify_pdf_passages(publications, official_url, statement_ids):
    for publication in require_list(publications, "Amtliche PDF-Quellen"):
        archived_package_source(publication, ".pdf", official_url)
        path = (ROOT / publication["textPath"]).resolve()
        if path != ROOT / "sources/extracts" / f"{publication['id']}.txt":
            raise ValueError(f"Ungültiger Textauszug für {publication['id']}.")
        transcript = path.read_bytes()
        if sha256(transcript) != publication["textSha256"]:
            raise ValueError(f"Abweichender Textauszug für {publication['id']}.")
        pages = [" ".join(re.sub(r"(?<=\w)[-\u00ad]\s*\n(?=\w)", "", page).split())
                 for page in transcript.decode("utf-8").rstrip("\f\n").split("\f")]
        locations = require_list(publication["locations"], f"Fundstellen zu {publication['id']}")
        if not locations:
            raise ValueError(f"Fehlende Fundstellen für {publication['id']}.")
        for locator in locations:
            number = locator["pdfPage"]
            cited = set(require_strings(locator["usedBy"], "HGB-Quellenbezüge"))
            excerpts = require_strings(locator["excerpts"], "HGB-Quellenauszüge")
            if (not cited or not cited <= statement_ids or type(number) is not int
                    or not 1 <= number <= len(pages) or not excerpts
                    or any(excerpt not in pages[number - 1] for excerpt in excerpts)):
                raise ValueError(f"Abweichende PDF-Fundstelle {publication['id']} Seite {number}.")


def inventory(source, root, packages):
    modeled, complete = set(), set()
    for package in packages:
        for section in package["sections"]:
            number = section["paragraph"]
            claims = section["statements"]
            if any(claim["status"] == "modeled" for claim in claims):
                modeled.add(number)
            if section["inventoryComplete"] and all(claim["status"] == "modeled" for claim in claims):
                complete.add(number)

    books, chapters, seen_ids, seen_numbers = {}, {}, set(), set()
    book = chapter = None
    for node in root:
        document_id = node.get("doknr")
        if not document_id or document_id in seen_ids:
            raise ValueError("Fehlende oder doppelte XML-Dokumentkennung im HGB.")
        seen_ids.add(document_id)
        code = node.findtext("metadaten/gliederungseinheit/gliederungskennzahl", "")
        label = " ".join(node.findtext("metadaten/enbez", "").split())
        if code:
            if not re.fullmatch(r"(?:[0-9]{3}){1,5}", code):
                raise ValueError(f"Ungültige HGB-Gliederungskennung {code}.")
            heading = " ".join(node.findtext("metadaten/gliederungseinheit/gliederungstitel", "").split())
            if len(code) == 3:
                book, chapter = code, None
                if book in books:
                    raise ValueError(f"Doppelte Buchkennung {book}.")
                books[book] = heading
            elif len(code) == 6:
                if code[:3] != book or code in chapters:
                    raise ValueError(f"Unbekanntes Buch oder doppelter Abschnitt {code}.")
                book, chapter = code[:3], code
                chapters[chapter] = {"book": book, "code": chapter, "title": heading, "provisions": []}
            elif code[:6] != chapter:
                raise ValueError(f"Unbekannter Abschnitt zu {code}.")
            continue
        if not label:
            if document_id != source["documentId"]:
                raise ValueError(f"Ungegliederter HGB-Datensatz {document_id}.")
            continue
        if chapter is None:
            raise ValueError(f"HGB-Norm außerhalb eines Abschnitts: {label}.")
        if label.startswith("(XXXX) §§ "):
            marker = {"label": label.removeprefix("(XXXX) "), "status": "range-marker"}
        else:
            if not re.fullmatch(r"§ [1-9][0-9]*[a-z]*", label):
                raise ValueError(f"Unbekannter HGB-Paragraphenschlüssel {label}.")
            number = label.removeprefix("§ ")
            if number in seen_numbers:
                raise ValueError(f"Doppelter HGB-Paragraph {label}.")
            seen_numbers.add(number)
            body = node.find("textdaten/text")
            if repealed_placeholder(node, body):
                status = "repealed"
            elif body is not None and normalized_text(body):
                status = "complete" if number in complete else "partial" if number in modeled else "pending"
            else:
                raise ValueError(f"HGB-Norm ohne erkennbare Einordnung: {label}.")
            marker = {"paragraph": number, "label": label, "status": status}
        body = node.find("textdaten/text")
        notes = node.findall("textdaten/fussnoten") + node.findall("textdaten/text/Footnotes")
        chapters[chapter]["provisions"].append(dict(
            marker, xmlDocumentId=document_id,
            title=" ".join(node.findtext("metadaten/titel", "").split()),
            text=normalized_text(body) if body is not None else "",
            footnotes=[normalized_text(note) for note in notes if normalized_text(note)],
        ))
    statuses = [p["status"] for c in chapters.values() for p in c["provisions"]]
    return {
        "normSet": source["id"], "xmlRecords": len(root), "books": books,
        "provisionsWithText": sum(statuses.count(s) for s in ("complete", "partial", "pending")),
        "provisionsComplete": statuses.count("complete"),
        "chapters": list(chapters.values()),
    }


def report_rows(coverage):
    for book, title in coverage["books"].items():
        yield Row(0, "", "book", int(book) // 10, "", "", book, title, "", "", "structure", "structure")
        for chapter in coverage["chapters"]:
            if chapter["book"] != book:
                continue
            for entry in chapter["provisions"]:
                if entry["status"] in {"complete", "partial", "pending"}:
                    yield Row(0, entry["xmlDocumentId"], "section", int(book) // 10, entry["label"],
                              entry["paragraph"], chapter["code"], entry["title"], entry["text"],
                              "\n".join(entry["footnotes"]), entry["status"], "text")


def inventory_markdown(coverage):
    lines = [
        "# Strukturelles Inventar des Handelsgesetzbuchs", "",
        f"Geprüfter Normenstand `{coverage['normSet']}` mit {coverage['xmlRecords']} XML-Datensätzen "
        f"und {coverage['provisionsWithText']} Paragraphen mit Normtext.",
        "[Vollständiges Inventar](hgb-inventar.json) · [Quellenmanifest](../sources/hgb-manifest.json)", "",
        "| Buch und Abschnitt | Titel | Normtext | Modelliert | Teilweise | Ausstehend |",
        "|---|---|---:|---:|---:|---:|",
    ]
    for chapter in coverage["chapters"]:
        statuses = [entry["status"] for entry in chapter["provisions"]]
        complete, partial, missing = (statuses.count(s) for s in ("complete", "partial", "pending"))
        lines.append(f"| `{chapter['code']}` | {md_cell(chapter['title'])} | {complete + partial + missing} "
                     f"| {complete} | {partial} | {missing} |")
    return "\n".join(lines) + "\n"


def compare_version(source, root, packages, candidate):
    result = compare_candidate(source, packages, candidate, read_candidate=read_hgb)
    baseline = sections(root)
    updated = sections(read_hgb(candidate.read_bytes()))
    result["inventoryChanges"] = {
        "added": sorted(updated.keys() - baseline.keys()),
        "removed": sorted(baseline.keys() - updated.keys()),
        "changed": sorted(k for k in baseline.keys() & updated.keys()
                          if section_digest(baseline[k]) != section_digest(updated[k])
                          or baseline[k].get("doknr") != updated[k].get("doknr")),
    }
    return result


def audit_packages(packages, scratch):
    shards = scratch / "audit"
    prepare_audit_shards(packages, shards)
    files = sorted(shards.glob("Part*.lean"))
    workers = os.environ.get("GLL_AUDIT_JOBS", "2")
    if not re.fullmatch(r"[1-9][0-9]?", workers):
        raise ValueError("GLL_AUDIT_JOBS muss eine positive Zahl zwischen 1 und 99 sein.")

    def run_shard(path):
        return subprocess.check_output(["lake", "env", "lean", str(path)], cwd=ROOT)

    audit_log = scratch / "hgb-pakete-axiome.txt"
    with ThreadPoolExecutor(max_workers=int(workers)) as executor, audit_log.open("wb") as target:
        for output in executor.map(run_shard, files):
            target.write(output)
    return audit_log, verify_audit(packages, audit_log)


def audit_counterchecks(source, scratch):
    log = scratch / "hgb-gegenproben-axiome.txt"
    expected, outputs = [], []
    for path in source.get("countercheckFiles", []):
        proof_file = (ROOT / path).resolve()
        if not proof_file.is_relative_to(ROOT / "GermanLegalLean/Verification") or proof_file.suffix != ".lean":
            raise ValueError(f"Ungültiger HGB-Gegenprobenpfad {path}.")
        source_text = proof_file.read_text(encoding="utf-8")
        expected.extend(re.findall(r"^#print axioms (\S+)$", source_text, re.M))
        outputs.append(subprocess.check_output(["lake", "env", "lean", str(proof_file)], cwd=ROOT, text=True))
    audit = "".join(outputs)
    entries = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", audit, re.M)
    if not expected or sorted(name.rsplit(".", 1)[-1] for name, _ in entries) != sorted(expected):
        raise ValueError("Axiomprotokoll der HGB-Gegenproben stimmt nicht mit den Prüfdateien überein.")
    for name, axioms in entries:
        if {item.strip() for item in axioms.split(",") if item.strip()} - ALLOWED_AXIOMS:
            raise ValueError(f"Unzulässige Axiome in der HGB-Gegenprobe {name}.")
    log.write_text(audit, encoding="utf-8")
    return log


def bgb_runtime_locations(packages):
    """Resolve reused BGB rule witnesses only for a package's verified external sections."""
    manifest = read_json(MANIFEST)
    source = next(item for item in manifest["sources"] if item["id"] == manifest["normSet"])
    # The HGB dependency pins the original ZIP. The BGB model pins its extracted XML.
    scoped = {
        package["id"]: {entry["paragraph"]
                        for record in package.get("externalSources", [])
                        if record["statute"] == "BGB" and record["id"] == source["id"]
                        and record.get("xmlSha256") == source["sha256"]
                        for entry in record["sections"] if "paragraph" in entry}
        for package in packages
    }
    relevant = set().union(*scoped.values())
    if not relevant:
        return {}

    nodes = sections(snapshot(source))
    seen = set()
    by_section = {}
    for path in sorted(PACKAGE_DIR.glob("*.json")):
        bgb_package = read_json(path)
        if bgb_package["normSet"] != source["id"]:
            continue
        for section in bgb_package["sections"]:
            number = section["paragraph"]
            if number not in relevant:
                continue
            node = nodes[number]
            if section["xmlDocumentId"] != node.get("doknr") or section["sha256"] != section_digest(node):
                raise ValueError(f"Abweichender BGB-Quellenanker für § {number}.")
            for statement in section["statements"]:
                if not statement["id"].startswith(f"bgb.{number}."):
                    raise ValueError(f"Ungültige BGB-Aussagekennung für § {number}.")
                verify_statement(statement, number, node, {}, seen)
            by_section.setdefault(number, {}).update(locations_for(source, [section]))
    return {package_id: {identity: location for number in numbers
                         for identity, location in by_section.get(number, {}).items()}
            for package_id, numbers in scoped.items()}


def verify(source, root, packages, coverage, clean):
    if clean:
        subprocess.run(["lake", "clean"], cwd=ROOT, check=True)
    subprocess.run(["lake", "build", "hgb-demo"], cwd=ROOT, check=True)
    directory_path = ROOT / "reports"
    directory_path.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".verify-hgb-", dir=directory_path) as directory:
        scratch = Path(directory)
        runtime = scratch / "runtime.json"
        with runtime.open("wb") as out:
            subprocess.run(["lake", "exe", "hgb-demo", "--json"], cwd=ROOT, stdout=out, check=True)
        external_locations = bgb_runtime_locations(packages)
        runs = verify_runtime(packages, source, {}, runtime, external_locations=external_locations)
        audit_log, audit = audit_packages(packages, scratch)
        countercheck_log = audit_counterchecks(source, scratch)
        report = make_report(source, list(report_rows(coverage)), {}, packages, audit, runs,
                             external_locations=external_locations)
        if report["summary"]["paragraphsWithSourceText"] != coverage["provisionsWithText"]:
            raise ValueError("Die Zahl der Paragraphen im Paketbericht stimmt nicht mit dem HGB-Inventar überein.")
        candidate, _ = load_archive(source["comparison"])
        candidate_path = scratch / "candidate.xml"
        candidate_path.write_bytes(candidate)
        comparison = compare_version(source, root, packages, candidate_path)
        comparison["candidate"]["archivePath"] = source["comparison"]["path"]
        index = scratch / "hgb-pakete.json"
        archive = scratch / "hgb-pakete-faelle.json.gz"
        write_case_archive(archive, report)
        index.write_text(json_report(report_index(report, archive)), encoding="utf-8")
        artifacts = {
            "hgb-pakete.md": markdown(report, index, archive, statute="HGB",
                                      manifest="hgb-manifest.json", package_directory="hgb-packages"),
            "hgb-inventar.json": json_report(coverage),
            "hgb-inventar.md": inventory_markdown(coverage),
            "hgb-fassungsvergleich.json": json_report(comparison),
        }
        for file, text in artifacts.items():
            (scratch / file).write_text(text, encoding="utf-8")
        for path in (audit_log, countercheck_log, index, archive, *(scratch / file for file in artifacts)):
            path.replace(directory_path / path.name)
    cases = sum(len(run["cases"]) for run in runs.values())
    print(f"{len(packages)} HGB-Normpakete mit {len(audit['proofNames'])} Lean-Nachweisen und {cases} Fällen geprüft.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--inventory", action="store_true", help="HGB-Inventur und Modellabdeckung als JSON")
    mode.add_argument("--compare", type=Path, help="Änderungen zu einem entpackten HGB-XML als JSON")
    parser.add_argument("--section", help="vollständige Modellabdeckung eines HGB-Abschnitts verlangen")
    parser.add_argument("--clean", action="store_true", help="HGB-Build vor der Prüfung neu erstellen")
    args = parser.parse_args()
    try:
        source, root = load_source()
        packages = load_packages(source, root)
        coverage = inventory(source, root, packages)
        if args.inventory:
            print(json.dumps(coverage, ensure_ascii=False, indent=2))
        elif args.compare:
            print(json.dumps(compare_version(source, root, packages, args.compare), ensure_ascii=False, indent=2))
        else:
            if args.section:
                chapter = next((c for c in coverage["chapters"] if c["code"] == args.section), None)
                if chapter is None:
                    raise ValueError(f"Unbekannter HGB-Abschnitt {args.section}.")
                missing = [p["label"] for p in chapter["provisions"] if p["status"] in {"partial", "pending"}]
                if missing:
                    raise ValueError(f"Abschnitt {chapter['title']}: {', '.join(missing)} noch nicht vollständig modelliert.")
                print(f"Abschnitt {chapter['title']}: Modellabdeckung geprüft.")
            verify(source, root, packages, coverage, args.clean)
    except (OSError, ValueError, KeyError, TypeError, ET.ParseError, BadZipFile, subprocess.CalledProcessError) as error:
        print(str(error), file=sys.stderr)
        raise SystemExit(1) from error
