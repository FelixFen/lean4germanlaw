"""Check the Lean paragraph catalogue and its results against the source tables."""

import itertools
import json
import operator
import os
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from fetch_sources import ROOT
from tax_sources import SOURCE_DIR
from verify_packages import read_json


OPERATORS = {"<": operator.lt, "<=": operator.le, "=": operator.eq,
             ">=": operator.ge, ">": operator.gt}
EVIDENCE_FIELD = {"supported": "supportedBy", "refuted": "refutedBy", "open": "missing"}


def parse_atom(text):
    negated = text.startswith("!")
    text = text.removeprefix("!")
    if not text or text.strip() != text or "!" in text:
        raise ValueError(f"Unlesbares Tatbestandsmerkmal: {text!r}")
    match = re.fullmatch(r"(.+) (<=|>=|=|<|>) ([0-9]+)", text)
    if match:
        return match[1], match[2], int(match[3]), negated
    if any(c in text for c in "<>=|&"):
        raise ValueError(f"Unlesbarer Vergleich oder Verknüpfung: {text}")
    return text, None, None, negated


def groups(rule):
    return [[parse_atom(s) for s in group.split(" && ")]
            for group in rule["conditions"].split(" || ")]


def expected_status(alternatives, facts):
    undecided = False
    for group in alternatives:
        values = []
        for key, op, limit, negated in group:
            value = facts.get(key)
            if op and value is not None:
                value = OPERATORS[op](value, limit)
            values.append(not value if negated and value is not None else value)
        if all(v is True for v in values):
            return "supported"
        if all(v is not False for v in values):
            undecided = True
    return "open" if undecided else "refuted"


def assignments(alternatives):
    # Include every combination of known/unknown booleans. For integer inputs,
    # immediately adjacent values distinguish inclusive from exclusive limits.
    domains = {}
    types = {}
    for key, op, limit, _ in itertools.chain.from_iterable(alternatives):
        if types.setdefault(key, bool(op)) != bool(op):
            raise ValueError(f"Widersprüchliche Eingabetypen: {key}")
        values = domains.setdefault(key, [])
        probes = [None, 0, max(0, limit - 1), limit, limit + 1] if op else [None, False, True]
        for probe in probes:
            if probe not in values:
                values.append(probe)
    for values in itertools.product(*domains.values()):
        yield {key: v for key, v in zip(domains, values) if v is not None}


def test_inputs(law, sections, hand_cases):
    cases = []
    for name, section in sections.items():
        rules = [groups(rule) for rule in section["rules"]]
        probes = {(): {}}
        for alternatives in rules:
            for facts in assignments(alternatives):
                probes[tuple(sorted(facts.items()))] = facts
        for facts in probes.values():
            cases.append((name, facts, [expected_status(r, facts) for r in rules]))
    for case in hand_cases:
        if case["law"] == law:
            cases.append((case["paragraph"], case["facts"], case["expected"]))
    return cases


def verify_paragraphs(catalog, builds, lake):
    hand_cases = read_json(SOURCE_DIR / "paragraph-cases.json")
    if {c["law"] for c in hand_cases} != set(catalog):
        raise ValueError("Für jedes Steuergesetz werden unabhängige Fallerwartungen benötigt.")
    counts = {}
    with TemporaryDirectory() as temp:
        path = Path(temp) / "cases.json"
        for law, sections in catalog.items():
            listed = json.loads(lake("exe", "tax-demo", "--paragraphs", law))
            if listed["sourceBuild"] != builds[law] or listed["law"] != law:
                raise ValueError(f"{law}: falscher Quellenstand in der Lean-Ausgabe")
            entries = listed["result"]
            if sorted(p["paragraph"] for p in entries) != sorted(sections):
                raise ValueError(f"{law}: Paragraphenbestand stimmt nicht mit dem XML überein")
            for entry in entries:
                section = sections[entry["paragraph"]]
                projected = [{k: r[k] for k in ("anchor", "conditions", "outcome")}
                             for r in entry["rules"]]
                if entry["sourceStatus"] != section["status"] or projected != section["rules"]:
                    raise ValueError(f"{law} {entry['paragraph']}: Abweichung vom Quellenkatalog")
            cases = test_inputs(law, sections, hand_cases)
            for i in range(0, len(cases), 1000):
                batch = cases[i:i + 1000]
                inputs = [{"paragraph": n, "facts": f} for n, f, _ in batch]
                path.write_text(json.dumps(inputs, ensure_ascii=False), encoding="utf-8")
                results = json.loads(lake("exe", "tax-demo", "--cases", law, path))["result"]
                if len(results) != len(batch):
                    raise ValueError(f"{law}: unvollständiger Prüflauf")
                for (name, facts, expected), result in zip(batch, results):
                    actual = [r["status"] for r in result["rules"]]
                    if result["paragraph"] != name or actual != expected:
                        raise ValueError(f"{law} {name}, {facts}: erwartet {expected}, erhalten {actual}")
                    for rule in result["rules"]:
                        if not rule[EVIDENCE_FIELD[rule["status"]]]:
                            raise ValueError(f"{law} {name}: Begründung fehlt für {rule['conditions']}")
                        for witness in rule["supportedBy"] + rule["refutedBy"]:
                            key, op, limit, _ = parse_atom(witness["condition"])
                            value = facts.get(key)
                            observed = OPERATORS[op](value, limit) if op and value is not None else value
                            if observed is None or witness["value"] is not observed:
                                raise ValueError(f"{law} {name}: unbelegter Zeuge {witness}")
            counts[law] = len(cases)
        verify_cli_inputs(path.parent, builds["estg"])
    return counts


def verify_cli_inputs(cwd, source_build):
    """Run the compiled CLI from outside the checkout, using its stdin interface."""
    binary = ROOT / ".lake" / "build" / "bin" / ("tax-demo.exe" if os.name == "nt" else "tax-demo")
    cases = ["--cases", "estg", "-"]
    facts = ["--paragraph", "estg", "105", "--facts", "-"]
    amount = "Berechnete Mobilitätsprämie in Cent"
    valid = {"law": "estg", "sourceBuild": source_build, "paragraph": "105", "facts": {amount: 999}}

    def invoke(args, payload):
        return subprocess.run([binary, *args], input=payload, cwd=cwd,
                              capture_output=True, encoding="utf-8", timeout=30)

    result = invoke(cases, json.dumps([valid]))
    if result.returncode:
        raise ValueError(f"Tax-CLI außerhalb des Repositories fehlgeschlagen: {result.stderr}")
    report = json.loads(result.stdout)
    entry, = report["result"]
    if (report["law"] != "estg" or report["sourceBuild"] != source_build
            or entry["paragraph"] != "§ 105" or entry["sourceStatus"] != "Regeltext"
            or [rule["status"] for rule in entry["rules"]] != ["supported"]):
        raise ValueError("Tax-CLI lieferte für 999 Cent außerhalb des Repositories einen falschen Befund.")

    rejected = [
        (facts, json.dumps({"Berechnete Mobilitätsprämie in Euro": 9}), "unbekanntes Eingabefeld"),
        (facts, json.dumps({amount: -1}), "nichtnegative ganze Zahl erwartet"),
        (facts, json.dumps({amount: 1.5}), "nichtnegative ganze Zahl erwartet"),
        (facts, json.dumps({amount: True}), "nichtnegative ganze Zahl erwartet"),
        (facts, json.dumps({amount: "999"}), "nichtnegative ganze Zahl erwartet"),
        (facts, "[]", "object expected"),
        (cases, json.dumps(valid), "array expected"),
        (cases, json.dumps([{"paragraph": "1", "facts": {"Person hat im Inland einen Wohnsitz": 1}}]),
         "Wahrheitswert erwartet"),
        (cases, '[{"paragraph":"1","paragraph":"105","facts":{}}]', "Doppelter JSON-Schlüssel"),
        (cases, r'[{"paragraph":"1","facts":{"\u0050erson ist eine natürliche Person":false,'
                '"Person ist eine natürliche Person":true}}]', "Doppelter JSON-Schlüssel"),
        (cases, json.dumps([{**valid, "sourceBuid": source_build}]), "Unbekanntes Fallfeld"),
        (cases, json.dumps([{**valid, "law": "ao"}]), "law: erwartet estg"),
        (cases, json.dumps([{**valid, "sourceBuild": "00000000000000"}]), f"sourceBuild: erwartet {source_build}"),
        (cases, '[{"facts":{}}]', "paragraph"),
        (cases, '[{"paragraph":"9999","facts":{}}]', "Unbekannter Paragraph"),
    ]
    for args, payload, message in rejected:
        result = invoke(args, payload)
        if result.returncode != 2 or result.stdout.strip() or message not in result.stderr:
            raise ValueError(f"Ungültige Eingabe {payload}: erwartet Status 2 und {message!r}, "
                             f"erhalten {result.returncode}, stdout={result.stdout!r}, stderr={result.stderr!r}")
