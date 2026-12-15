#!/usr/bin/env python3
"""Verify the DSGVO package sources, Lean declarations, and demo cases.

Source route: GiI has no DSGVO (xml.zip and single-article HTML returned 404)
and EUR-Lex CELEX HTML returned a WAF challenge (HTTP 202). The archived
primary text is the official FMX4 manifestation of OJ L 119 (DE) from the
Publications Office cellar (identified via the CELEX 32016R0679 RDF record);
Artikel are ARTICLE elements of that one archived XML file. Excerpts are
bound to the archived bytes per Absatz/nummer/buchstabe (see dsgvo_sources).
"""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter, defaultdict
from datetime import datetime, timedelta
from pathlib import Path
from xml.etree import ElementTree as ET

from fetch_sources import ROOT, sha256
from verify_packages import (
    import_modules, json_report, prepare_audit_shards, read_json, report_index,
    require_list, require_strings, verify_audit, verify_external_sources,
    verify_interpretive_sources, verify_promulgation_sources, verify_runtime,
    write_case_archive, identifiers, nonempty_string, claims_of,
)
from dsgvo_sources import article_digest, load_articles, matches_excerpt, norm_text

STMT_ID = r"dsgvo\.art\d+\.\d+\.[a-z0-9][a-z0-9-]*"
LEAN_NAME = r"GermanLegalLean(?:\.[A-Za-z_][A-Za-z0-9_']*)+"


def load_source():
    source, root, articles = load_articles()
    bib = root.find("BIB.INSTANCE")
    doc_ref = bib.find("DOCUMENT.REF") if bib is not None else None
    no_doc = bib.find("NO.DOC") if bib is not None else None
    timestamp = datetime.fromisoformat(source["retrievedAt"].replace("Z", "+00:00"))
    path = (ROOT / source["path"]).resolve()
    if (root.tag != "ACT" or len(articles) != source["articleCount"]
            or sorted(articles) != [str(i).zfill(3) for i in range(1, 100)]
            or doc_ref is None or doc_ref.get("FILE") != "L_2016119DE.01000101.doc.xml"
            or doc_ref.findtext("COLL") != "L" or doc_ref.findtext("NO.OJ") != "119"
            or doc_ref.findtext("YEAR") != "2016" or doc_ref.findtext("LG.OJ") != "DE"
            or doc_ref.findtext("PAGE.FIRST") != "1"
            or no_doc is None or no_doc.findtext("NO.CURRENT") != "679"
            or bib.findtext("LG.DOC") != "DE" or bib.findtext("DATE") != "20160427"
            or not path.is_relative_to(ROOT / "sources/originals")
            or path.parent.name != source["id"] or path.suffix != ".xml"
            or not re.fullmatch(r"https://publications\.europa\.eu/resource/cellar/[0-9a-f-]+(?:\.\d+)+/DOC_\d+", source["url"])
            or timestamp.utcoffset() != timedelta()
            or not all(nonempty_string(source[key]) for key in
                       ("ojCitation", "retrievalEvidence", "promulgationEvidence", "sourceRoute"))):
        raise ValueError("Hash, Archivpfad oder ABl.-Fundstelle der DSGVO-FMX4-Datei weichen ab.")
    return source, root, articles


def verify_statement(stmt, article_no, article, seen):
    identity = stmt["id"]
    if not nonempty_string(identity) or not re.fullmatch(STMT_ID, identity) or identity in seen:
        raise ValueError(f"Doppelte oder ungültige Aussagekennung für Art. {article_no}.")
    seen.add(identity)
    if not identity.startswith(f"dsgvo.art{article_no}."):
        raise ValueError(f"Aussagekennung {identity} gehört nicht zu Art. {article_no}.")
    absatz, satz, nummer, buchstabe = stmt["absatz"], stmt["satz"], stmt["nummer"], stmt.get("buchstabe")
    if absatz is not None and not (isinstance(absatz, str) and re.fullmatch(r"[1-9][0-9]*", absatz)):
        raise ValueError(f"Ungültige Absatzangabe für {identity}.")
    if satz is not None and (type(satz) is not int or satz < 1):
        raise ValueError(f"Ungültige Satzangabe für {identity}.")
    if nummer is not None and (type(nummer) is not int or nummer < 1):
        raise ValueError(f"Ungültige Nummernangabe für {identity}.")
    if buchstabe is not None and (not isinstance(buchstabe, str) or not re.fullmatch(r"[a-z]", buchstabe)):
        raise ValueError(f"Ungültiger Buchstabe für {identity}.")
    if not nonempty_string(stmt["excerpt"]) or not matches_excerpt(article, stmt):
        raise ValueError(f"Quellausschnitt für {identity} fehlt im angegebenen Absatz beziehungsweise der Nummer.")
    if stmt["status"] not in ("modeled", "premise", "open"):
        raise ValueError(f"Unbekannter Modellierungsstatus für {identity}.")
    rules = identifiers(stmt["leanRules"], f"Lean-Regeln für {identity}", LEAN_NAME)
    theorems = identifiers(stmt["leanTheorems"], f"Lean-Nachweise für {identity}", LEAN_NAME)
    cases = identifiers(stmt["caseIds"], f"Fallzuordnungen für {identity}")
    require_strings(stmt["premises"], f"Fallprämissen für {identity}")
    if stmt["status"] == "modeled" and not (rules and theorems and cases):
        raise ValueError(f"Regel, Lean-Nachweis und ausführbarer Fall fehlen für {identity}.")


def load_packages(source, articles):
    packages, statement_ids = [], set()
    for path in sorted((ROOT / "sources/dsgvo-packages").glob("*.json")):
        package = read_json(path)
        if (package["schemaVersion"] != 1 or package["id"] != path.stem
                or not re.fullmatch(r"[a-z0-9][a-z0-9-]*", path.stem) or package["normSet"] != source["id"]):
            raise ValueError(f"Schema, Paketkennung oder Normenstand in {path.name} weichen ab.")
        for module in import_modules(package):
            if not ROOT.joinpath(*module.split(".")).with_suffix(".lean").is_file():
                raise ValueError(f"Lean-Modul {module} für {path.stem} fehlt.")
        require_strings(package["limits"], f"Modellgrenzen für {path.stem}")
        package_sections = require_list(package["sections"], f"Artikel für {path.stem}")
        if not package_sections:
            raise ValueError(f"{path.name} enthält keine Artikel.")
        numbers = set()
        for section in package_sections:
            number = section["article"]
            article = articles.get(str(number).zfill(3))
            if (article is None or number in numbers or section["articleIdentifier"] != str(number).zfill(3)
                    or section["sha256"] != article_digest(article)
                    or type(section["inventoryComplete"]) is not bool):
                raise ValueError(f"Ungültiger DSGVO-Quellanker für Art. {number} in {path.name}.")
            if not norm_text(article):
                raise ValueError(f"Art. {number} hat keinen Normtext in der geprüften Fassung.")
            numbers.add(number)
            statements = require_list(section["statements"], f"Aussagen Art. {number}")
            if not statements:
                raise ValueError(f"Art. {number} hat keine verzeichneten Aussagen.")
            for stmt in statements:
                verify_statement(stmt, number, article, statement_ids)
        verify_external_sources(package)
        verify_interpretive_sources(package)
        verify_promulgation_sources(package)
        packages.append(package)
    if not packages:
        raise ValueError("Keine DSGVO-Normpakete gefunden.")
    return packages


def inventory(source, articles, packages):
    modeled, complete, seen = set(), set(), set()
    for package in packages:
        for section in package["sections"]:
            number = section["article"]
            seen.add(number)
            if any(c["status"] == "modeled" for c in section["statements"]):
                modeled.add(number)
            if section["inventoryComplete"] and all(c["status"] == "modeled" for c in section["statements"]):
                complete.add(number)
    provisions = []
    for ident in sorted(articles, key=int):
        number = str(int(ident))
        article = articles[ident]
        status = "complete" if number in complete else "partial" if number in modeled else "pending"
        provisions.append({
            "article": number, "label": f"Art. {number}",
            "title": norm_text(article.find("STI.ART")) if article.find("STI.ART") is not None else "",
            "status": status, "text": norm_text(article),
        })
    statuses = [p["status"] for p in provisions]
    return {
        "normSet": source["id"], "articleRecords": len(articles),
        "provisionsWithText": sum(statuses.count(s) for s in ("complete", "partial", "pending")),
        "provisionsComplete": statuses.count("complete"),
        "articles": provisions,
    }


def check_branch_source_superset(runs):
    for package_id, run in runs.items():
        for case in run["cases"]:
            for finding in case["findings"]:
                premise_sources = set()
                for key in ("witness", "refutedBy", "gaps"):
                    for item in finding[key]:
                        premise_sources.update(item.get("sources", []))
                if not premise_sources <= set(finding["sources"]):
                    raise ValueError(
                        f"Branch-Quellen in {finding['id']} ({case['id']}) enthalten die Prämissenquellen "
                        f"{sorted(premise_sources - set(finding['sources']))} nicht (Branch ⊇ Prämissen).")


def dsgvo_locations(source, packages):
    result = {}
    for package in packages:
        for section in package["sections"]:
            for stmt in section["statements"]:
                result[stmt["id"]] = {
                    "id": stmt["id"], "sourceId": source["id"], "sourcePath": source["path"],
                    "articleIdentifier": section["articleIdentifier"], "article": section["article"],
                    "absatz": stmt["absatz"], "satz": stmt["satz"], "nummer": stmt["nummer"],
                    "buchstabe": stmt.get("buchstabe"), "excerpt": stmt["excerpt"],
                }
    return result


def make_dsgvo_report(source, packages, audit, runs):
    from verify_packages import claim_case_evidence
    locations = dsgvo_locations(source, packages)
    status_counts = Counter(c["status"] for p in packages for c in claims_of(p))
    modeled_evidence = Counter()
    reported = []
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
                        modeled_evidence[status] += bool(ids)
                    modeled_evidence["supportedAndRefuted"] += bool(evidence["supported"] and evidence["refuted"])
                for case_id in claim["caseIds"]:
                    case_theorems[case_id].update(claim["leanTheorems"])
            sections.append(dict(section, statements=claims))
        cases = [dict(case, sourceLocations=[locations[i] for i in case["sourceIds"]],
                      relatedAuditedTheorems=sorted(case_theorems[case["id"]])) for case in run["cases"]]
        reported.append(dict(package, title=run["title"], profile=run["profile"], sections=sections, cases=cases))
    modeled_articles = {s["article"] for p in reported for s in p["sections"]
                        if any(c["status"] == "modeled" for c in s["statements"])}
    return {
        "schemaVersion": 1, "normSet": source["id"], "sourceSha256": source["sha256"],
        "ojCitation": source["ojCitation"],
        "scope": "Quellen- und modellgebundene Nachweise je registrierter Aussage (Artikel der DSGVO, ABl. L 119, FMX4)",
        "summary": {
            "articlesWithAnyModeledStatements": len(modeled_articles),
            "packageStatementsByStatus": {s: status_counts[s] for s in ("modeled", "premise", "open")},
            "modeledStatementsWithCaseEvidence": {
                s: modeled_evidence[s] for s in ("supported", "refuted", "open", "supportedAndRefuted")},
            "executedCases": sum(len(r["cases"]) for r in runs.values()),
        },
        "audit": audit, "packages": reported,
    }


def inventory_markdown(coverage):
    lines = [
        "# Strukturelles Inventar der Datenschutz-Grundverordnung", "",
        f"Geprüfter Normenstand `{coverage['normSet']}` mit {coverage['articleRecords']} Artikeln "
        f"({coverage['provisionsWithText']} mit Normtext).",
        "[Vollständiges Inventar](dsgvo-inventar.json) · [Quellenmanifest](../sources/dsgvo-manifest.json)", "",
        "| Artikel | Titel | Normtext | Modelliert | Teilweise | Ausstehend |",
        "|---|---|---:|---:|---:|---:|",
    ]
    for entry in coverage["articles"]:
        lines.append(f"| Art. {entry['article']} | {' '.join(entry['title'].split()).replace('|', chr(92) + '|')} "
                     f"| 1 | {1 if entry['status'] == 'complete' else 0} "
                     f"| {1 if entry['status'] == 'partial' else 0} | {1 if entry['status'] == 'pending' else 0} |")
    return "\n".join(lines) + "\n"


def package_markdown(report, index, archive):
    counts = report["summary"]["packageStatementsByStatus"]
    lines = [
        "# Modellierungsstand der DSGVO-Normpakete", "",
        f"Die Quellenprüfung bindet jede Paketaussage an `{report['normSet']}` ({report['ojCitation']}) "
        "und an ihren Textausschnitt in der archivierten FMX4-Datei (Publications Office, Cellar DOC_2 zu "
        "JOL_2016_119_R_0001.DEU.fmx4). Absatz, Nummer und Buchstabe bezeichnen die Fundstelle im Artikel.",
        f"[Quellenmanifest](../sources/dsgvo-manifest.json) · [Maschinenlesbarer Bericht]({index.name})"
        f" · [Vollständige Fallbelege als JSON-Archiv]({archive.name})", "",
        f"Die Normpakete enthalten {counts['modeled']} modellierte Aussagen. Der Prämissenstatus ist "
        f"{counts['premise']} Aussagen zugeordnet. Offen sind {counts['open']}. "
        f"Die JSON-Verknüpfungen zu auditierten Theoremen beziehen sich auf die dem Fall zugeordneten Aussagen.", "",
        "| Paket | Artikel | Modelliert | Prämisse | Offen |",
        "|---|---|---:|---:|---:|",
    ]
    for package in report["packages"]:
        for section in package["sections"]:
            c = Counter(s["status"] for s in section["statements"])
            lines.append(f"| {package['id']} | Art. {section['article']} | {c['modeled']} | {c['premise']} | {c['open']} |")
        if package["limits"]:
            lines += ["", f"### Modellgrenzen {package['id']}", "", *(f"- {x}" for x in package["limits"])]
    return "\n".join(lines) + "\n"


def verify(source, articles, packages, coverage, clean):
    env = dict(os.environ)
    env["PATH"] = str(Path.home() / ".elan/bin") + ":" + env.get("PATH", "")
    if clean:
        subprocess.run(["lake", "clean"], cwd=ROOT, check=True, env=env)
    subprocess.run(["lake", "build", "dsgvo-demo"], cwd=ROOT, check=True, env=env)
    reports = ROOT / "reports"
    reports.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".verify-dsgvo-", dir=reports) as directory:
        scratch = Path(directory)
        runtime = scratch / "runtime.json"
        with runtime.open("wb") as out:
            subprocess.run(["lake", "exe", "dsgvo-demo", "--json"], cwd=ROOT, stdout=out, check=True, env=env)
        runs = verify_runtime(packages, source, {}, runtime)
        check_branch_source_superset(runs)
        prepare_audit_shards(packages, scratch / "audit")
        audit_log = scratch / "dsgvo-pakete-axiome.txt"
        with audit_log.open("wb") as target:
            for shard in sorted((scratch / "audit").glob("Part*.lean")):
                target.write(subprocess.check_output(["lake", "env", "lean", str(shard)], cwd=ROOT, env=env))
        audit = verify_audit(packages, audit_log)
        report = make_dsgvo_report(source, packages, audit, runs)
        index = scratch / "dsgvo-pakete.json"
        archive = scratch / "dsgvo-pakete-faelle.json.gz"
        write_case_archive(archive, report)
        index.write_text(json_report(report_index(report, archive)), encoding="utf-8")
        artifacts = {
            "dsgvo-pakete.md": package_markdown(report, index, archive),
            "dsgvo-inventar.json": json_report(coverage),
            "dsgvo-inventar.md": inventory_markdown(coverage),
        }
        for file, text in artifacts.items():
            (scratch / file).write_text(text, encoding="utf-8")
        for path in (audit_log, index, archive, *(scratch / file for file in artifacts)):
            path.replace(reports / path.name)
    cases = sum(len(run["cases"]) for run in runs.values())
    print(f"{len(packages)} DSGVO-Normpakete mit {len(audit['proofNames'])} Lean-Nachweisen und {cases} Fällen geprüft.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory", action="store_true", help="DSGVO-Inventur und Modellabdeckung als JSON")
    parser.add_argument("--clean", action="store_true", help="Build vor der Prüfung neu erstellen")
    args = parser.parse_args()
    try:
        source, root, articles = load_source()
        packages = load_packages(source, articles)
        coverage = inventory(source, articles, packages)
        if args.inventory:
            print(json.dumps(coverage, ensure_ascii=False, indent=2))
        else:
            verify(source, articles, packages, coverage, args.clean)
    except (OSError, ValueError, KeyError, TypeError, ET.ParseError, subprocess.CalledProcessError) as error:
        print(str(error), file=sys.stderr)
        raise SystemExit(1) from error
