#!/usr/bin/env python3
"""Verify the three tax packages against the pinned source inventory and Lean."""

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import BadZipFile

from fetch_sources import ROOT
from tax_paragraph_sources import load_paragraphs, RULE_FILES
from tax_sources import load_inventory, read_snapshot, SOURCE_DIR
from tax_table_rules import render_tables
from tax_annex_rules import render_annexes
from tax_provisions import inspect_annex, passage_counts
from verify_tax_paragraphs import tax_demo, verify_paragraphs
from verify_packages import (FINDING_STATUS, LEAN_NAME, check_witnesses, known_sources,
                             read_json, unique_object, verify_audit_names, write_audit)


def lake(*args):
    result = subprocess.run(["lake", *map(str, args)], cwd=ROOT, encoding="utf-8",
                            stdout=subprocess.PIPE)
    if result.returncode:
        raise ValueError(f"lake {' '.join(map(str, args))} fehlgeschlagen.\n{result.stdout}")
    return result.stdout


def check_proofs(inventory):
    modules = []
    proofs = set()
    claims_by_module = {book["law"]: {c["theorem"] for c in book["claims"]} for book in inventory}
    module_names = ["GermanLegalLean.Verification.Tax." + n for n in [*claims_by_module, "Tariff", "Paragraphs"]]
    for module in [*module_names, "GermanLegalLean.Statutes.EStG.AssessmentBase",
                   "GermanLegalLean.Statutes.UStG.AgriculturalRate"]:
        name = module.rsplit(".", 1)[-1]
        modules.append(module)
        source = ROOT.joinpath(*module.split(".")).with_suffix(".lean").read_text(encoding="utf-8")
        requested = re.findall(rf"^#print axioms ({LEAN_NAME})$", source, re.M)
        missing = claims_by_module.get(name, set()) - set(requested)
        if not requested or missing or len(requested) != len(set(requested)):
            raise ValueError(f"{module}: fehlende oder doppelte Axiomabfragen: {sorted(missing)}")
        proofs.update(requested)

    lake("build", *modules)
    with TemporaryDirectory(prefix="tax-audit-", dir=ROOT / ".lake") as temp:
        audit = Path(temp) / "Audit.lean"
        write_audit(modules, set(), proofs, proofs, audit)
        result = verify_audit_names(set(), proofs, lake("env", "lean", audit))
    return result["proofNames"]


def check_cases(inventory, run):
    editions = {book["law"].lower(): book["builddate"] for book in inventory}
    packages = run["packages"]
    if (run["schemaVersion"] != 1 or run["sourceBuilds"] != editions
            or [p["id"] for p in packages] != list(editions)):
        raise ValueError("Paketliste oder XML-Stände im Steuerlauf weichen vom Inventar ab.")
    all_claims = {c["id"] for book in inventory for c in book["claims"]}
    expected = read_json(ROOT / "sources/tax/case-expectations.json")
    if set(expected) != set(editions):
        raise ValueError("Die Fallerwartungen müssen alle registrierten Steuerpakete abdecken.")
    for book, package in zip(inventory, packages):
        used = set()
        cases = expected[package["id"]]
        if not cases or sorted(cases) != sorted(c["id"] for c in package["cases"]):
            raise ValueError(f"Fehlende, zusätzliche oder doppelte Fälle in {package['id']}.")
        for case in package["cases"]:
            case_id = case["id"]
            findings = case["findings"]
            if (not case["description"] or not findings
                    or sorted(cases[case_id]) != sorted(f["id"] for f in findings)):
                raise ValueError(f"Unvollständiger Fall oder abweichende Befundliste in {case_id}.")
            check_witnesses(case["premises"], all_claims, case_id)
            for f in findings:
                context = f"{case_id} / {f['id']}"
                status = f["status"]
                if not f["subject"].strip() or not f["outcome"].strip() or "eventAt" not in f:
                    raise ValueError(f"Gegenstand, Rechtsfolge oder Zeitangabe fehlt in {context}.")
                if status not in FINDING_STATUS or status != cases[case_id][f["id"]]:
                    raise ValueError(f"{context}: erwartet {cases[case_id][f['id']]}, erhalten {status}.")
                sources = known_sources(f["sources"], all_claims, context)
                if not sources or (status == "open") != (f["remainingCondition"] is not None):
                    raise ValueError(f"Quellen oder Restbedingung in {context} unvollständig.")
                used.update(sources)
                for kind, field in (("supported", "witness"), ("refuted", "refutedBy"), ("open", "gaps")):
                    check_witnesses(f[field], sources, context)
                    if kind == status and not f[field]:
                        raise ValueError(f"Begründung ({field}) fehlt in {context}.")
        missing = {c["id"] for c in book["claims"]} - used
        if missing:
            raise ValueError(f"Quellen ohne Befund im eigenen Paket: {sorted(missing)}")


def markdown(inventory, packages, proofs, catalog, counts, wording):
    lines = ["# Steuerrecht in Lean", "",
             "| Gesetz | Paragraphennummern | Mit Regeltext | Statusvermerke | Ausführbare Zweige | Getestete Eingaben |",
             "| --- | ---: | ---: | ---: | ---: | ---: |"]
    for book in inventory:
        law = book["law"].lower()
        sections = catalog[law]
        active = sum(bool(s["rules"]) for s in sections.values())
        branches = sum(len(s["rules"]) for s in sections.values())
        lines.append(f"| {book['law']} | {len(sections)} | {active} | {len(sections)-active} | "
                     f"{branches} | {counts[law]} |")
    lines += ["", f"Lean hat {len(proofs)} benannte Beweise auf ihren Typ und ihre transitiven "
              "Axiomabhängigkeiten geprüft. Die Zählung löst Sammelvermerke in einzelne Nummern auf.",
              "", "Jeder Zweig gibt an, welche Tatsachen eine bestimmte Rechtsfolge stützen. "
              "Ein widerlegter Zweig lässt andere Rechtsgrundlagen und Alternativen offen. "
              "Die Eingabetests prüfen die Fälle aus dem Erwartungskatalog und Kombinationen von "
              "wahren, falschen und fehlenden Tatsachen sowie Werte an den numerischen Grenzen.",
              "", "[Quellenmanifest](../sources/tax/manifest.json) · "
              "[Vollständiges Inventar](steuerrecht-inventar.json) · "
              "[Fachliche Gegenproben](../sources/tax/paragraph-cases.json)", ""]
    lines += ["## Abdeckung nach Absätzen", "",
              "Die Tabelle zählt nummerierte Absätze und die unnummerierten Normkörper als jeweils eine Einheit. "
              "Eine Fundstelle belegt den angegebenen Entscheidungszweig. Derselbe Absatz kann weitere "
              "Tatbestände, Ausnahmen und Verweisungen enthalten.", "",
              "| Gesetz | Einheiten mit Regeltext | Mit zugeordnetem Zweig | Ohne zugeordneten Zweig | Weggefallene Absätze innerhalb aktiver Paragraphen |",
              "| --- | ---: | ---: | ---: | ---: |"]
    for book in inventory:
        sections = catalog[book["law"].lower()]
        units = [u for s in sections.values() for u in s["subsections"].values()]
        active = [u for u in units if u["status"] == "Regeltext"]
        linked = sum(bool(u["rules"]) for u in active)
        lines.append(f"| {book['law']} | {len(active)} | {linked} | {len(active)-linked} | {len(units)-len(active)} |")
    lines += ["", "Das JSON-Inventar führt für jeden Absatz die zugehörigen Regelnummern auf. "
              "`python3 scripts/tax_provisions.py ustg 19 --absatz 3` zeigt den Wortlaut mit Gliederung "
              "und den zugeordneten Bedingungen und Rechtsfolgen.", "",
              "### Fundstellen innerhalb der Absätze", "",
              "| Gesetz | Textpassagen | Mit eindeutigem Direktzitat | Aktive Listenelemente | Davon mit Regelbeleg | Passagen mit ausdrücklicher Ausnahmesprache | Davon mit Direktzitat |",
              "| --- | ---: | ---: | ---: | ---: | ---: | ---: |"]
    for book in inventory:
        w = wording[book["law"]]
        lines.append(f"| {book['law']} | {w['passages']} | {w['direct']} | {w['listItems']} | {w['listItemsLinked']} | {w['exceptionWording']} | {w['exceptionsDirect']} |")
    lines += ["", "Eine Passage ist ein Textstück des XML mit derselben Satzmarke und Gliederung, "
              "beispielsweise ein Buchstabe oder eine Tabellenzelle. Ein Direktzitat verknüpft einen Ausschnitt "
              "eindeutig mit einer ausführbaren Regel. Eine Regel kann mehrere Voraussetzungen zusammen behandeln. "
              "Ein aktives Listenelement zählt einzeln, auch bei wiederholter Nummerierung. Sein Regelbeleg kann in einem untergeordneten Buchstaben stehen. "
              "Der Suchfilter für Ausnahmesprache erfasst unter anderem „es sei denn“ und „gilt nicht“. "
              "Sonderfälle können auch ohne solche Wörter formuliert sein. Aus diesen Zahlen lässt sich "
              "keine vollständige semantische Abdeckung ableiten.", ""]
    for book, package in zip(inventory, packages):
        links = " · ".join(f"[{file}](../sources/tax/rules/{file})" for file in RULE_FILES[package["id"]])
        lines += [f"## {book['law']}", "",
                  links, "", "Zusätzliche vertiefte Paketfälle mit Quellen, Voraussetzungen und Beweisen. "
                  f"[Quellenakte](../sources/tax/{package['id']}.json)", "",
                  "| Fall | Sachverhalt | Gestützt | Widerlegt | Offen |", "| --- | --- | ---: | ---: | ---: |"]
        for case in package["cases"]:
            count = Counter(f["status"] for f in case["findings"])
            lines.append(f"| `{case['id']}` | {case['description']} | "
                         f"{count['supported']} | {count['refuted']} | {count['open']} |")
        lines.append("")
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--inventory", action="store_true", help="Geprüftes XML-Inventar als JSON ausgeben")
    mode.add_argument("--report", type=Path, help="Bericht nach erfolgreicher Prüfung schreiben")
    args = parser.parse_args()
    inventory = load_inventory()
    estg = read_json(SOURCE_DIR / "manifest.json")[0]
    root = read_snapshot(estg)
    for file, render in [("estg-tabellen.tsv", render_tables), ("estg-anlagen.tsv", render_annexes)]:
        if (SOURCE_DIR / "rules" / file).read_text(encoding="utf-8") != render(root):
            raise ValueError(f"{file} weicht von den Daten der archivierten Fassung ab.")
    catalog = load_paragraphs()
    wording = {}
    for source in read_json(SOURCE_DIR / "manifest.json"):
        law = source["law"]
        document = read_snapshot(source)
        counts = passage_counts(document, catalog[law.lower()])
        for name in (n.findtext("metadaten/enbez") or "" for n in document.findall("norm")):
            if name.startswith("Anlage "):
                annex = inspect_annex(source, name, document)
                counts["annexes"] += 1
                counts["activeAnnexes"] += annex["status"] == "Regeltext"
        if counts["listItems"] != counts["listItemsLinked"]:
            raise ValueError(f"{law}: aktive Nummer oder Buchstabe ohne Regelbeleg")
        if counts["exceptionWording"] != counts["exceptionsDirect"]:
            raise ValueError(f"{law}: ausdrücklich formulierte Ausnahme oder Verweisung ohne Direktbeleg")
        wording[law] = counts
    if args.inventory:
        for book in inventory:
            book["wordingCoverage"] = wording[book["law"]]
            records = {r["doknr"]: r for r in book["records"]}
            for name, section in catalog[book["law"].lower()].items():
                records[section["doknr"]].setdefault("paragraphCoverage", []).append({
                    "paragraph": name, "sourceStatus": section["status"], "ruleCount": len(section["rules"]),
                    "subsections": section["subsections"]})
        payload = json.dumps(inventory, ensure_ascii=False, indent=2) + "\n"
        sys.stdout.buffer.write(payload.encode("utf-8"))
        return
    proofs = check_proofs(inventory)
    lake("build", "tax-demo")
    run = json.loads(tax_demo("--json"), object_pairs_hook=unique_object)
    check_cases(inventory, run)
    counts = verify_paragraphs(catalog, run["sourceBuilds"])
    if args.report:
        with args.report.open("w", encoding="utf-8", newline="\n") as out:
            out.write(markdown(inventory, run["packages"], proofs, catalog, counts, wording))
    print(f"{len(inventory)} Steuergesetze, {sum(len(b['records']) for b in inventory)} XML-Einträge, "
          f"{sum(map(len, catalog.values()))} Paragraphennummern, {sum(counts.values())} geprüfte Eingaben, "
          f"{sum(len(p['cases']) for p in run['packages'])} vertiefte Fälle, {len(proofs)} geprüfte Beweise.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, BadZipFile) as error:
        sys.exit(str(error))
