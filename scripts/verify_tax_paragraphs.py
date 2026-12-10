"""Check the Lean paragraph catalogue and its results against the source tables."""

import itertools
import json
import math
import operator
import os
import re
import subprocess
from datetime import date, timedelta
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
    match = re.fullmatch(r"(.+) (<=|>=|=|<|>) ([0-9]+|[0-9]{4}-[0-9]{2}-[0-9]{2})", text)
    if match:
        raw = match[3]
        limit = date.fromisoformat(raw).isoformat() if "-" in raw else int(raw)
        return match[1], match[2], limit, negated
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
    # Exact truth tables for small rules. Exercise each premise of a large
    # conjunction at a supporting assignment, including unknown and boundary values.
    domains = {}
    types = {}
    for key, op, limit, _ in itertools.chain.from_iterable(alternatives):
        if types.setdefault(key, type(limit)) != type(limit):
            raise ValueError(f"Widersprüchliche Eingabetypen: {key}")
        values = domains.setdefault(key, [])
        if isinstance(limit, str):
            d = date.fromisoformat(limit)
            probes = [None, limit]
            if d > date.min:
                probes.append((d - timedelta(days=1)).isoformat())
            if d < date.max:
                probes.append((d + timedelta(days=1)).isoformat())
        else:
            probes = [None, 0, max(0, limit - 1), limit, limit + 1] if op else [None, False, True]
        for probe in probes:
            if probe not in values:
                values.append(probe)
    if math.prod(map(len, domains.values())) <= 1024:
        for values in itertools.product(*domains.values()):
            yield {key: v for key, v in zip(domains, values) if v is not None}
        return
    yield {}
    for group in alternatives:
        supporting = {}
        for key in dict.fromkeys(atom[0] for atom in group):
            constraints = [[a for a in group if a[0] == key]]
            supporting[key] = next(v for v in domains[key]
                                   if expected_status(constraints, {key: v}) == "supported")
        for key, values in domains.items():
            for value in values:
                facts = dict(supporting)
                if value is None:
                    facts.pop(key, None)
                else:
                    facts[key] = value
                yield facts


def test_inputs(law, sections, hand_cases):
    cases = []
    for name, section in sections.items():
        rules = [groups(rule) for rule in section["rules"]]
        if len(rules) > 8:
            cases.append((name, None, {}, ["open"] * len(rules)))
            for index, alternatives in enumerate(rules, 1):
                probes = {tuple(sorted(f.items())) for f in assignments(alternatives)}
                for items in sorted(probes):
                    facts = dict(items)
                    cases.append((name, index, facts, [expected_status(alternatives, facts)]))
            continue
        probes = {(): {}}
        for alternatives in rules:
            for facts in assignments(alternatives):
                probes[tuple(sorted(facts.items()))] = facts
        for facts in probes.values():
            cases.append((name, None, facts, [expected_status(r, facts) for r in rules]))
    for case in hand_cases:
        if case["law"] == law:
            selected = case.get("rule")
            if "outcome" in case:
                indices = [i for i, r in enumerate(sections[case["paragraph"]]["rules"], 1)
                           if r["outcome"] == case["outcome"]
                           and ("conditions" not in case or r["conditions"] == case["conditions"])]
                if len(indices) != 1 or selected is not None:
                    raise ValueError(f"{law} {case['paragraph']}: mehrdeutiger oder fehlender Testzweig {indices}")
                selected, = indices
            expected = case["expected"]
            if "expectedRemainder" in case:
                total = len(sections[case["paragraph"]]["rules"])
                if selected is not None or case["expectedRemainder"] != "open" or len(expected) > total:
                    raise ValueError(f"{law} {case['paragraph']}: ungültige Erwartung für zusätzliche Zweige")
                # The hand case explicitly requires every further branch to stay
                # open. An unexpectedly supported *or refuted* result still fails.
                expected = expected + ["open"] * (total - len(expected))
            cases.append((case["paragraph"], selected, case["facts"], expected))
    return cases


TAX_DEMO = ROOT / ".lake" / "build" / "bin" / ("tax-demo.exe" if os.name == "nt" else "tax-demo")


def tax_demo(*args):
    return subprocess.check_output([TAX_DEMO, *args], cwd=ROOT, encoding="utf-8")


def verify_paragraphs(catalog, builds):
    hand_cases = read_json(SOURCE_DIR / "paragraph-cases.json")
    for path in sorted((SOURCE_DIR / "detail-cases").glob("*.json")):
        extra = read_json(path)
        if not extra or any(c["law"] != path.stem.split("-")[0] for c in extra):
            raise ValueError(f"{path.name}: fehlende Fälle oder abweichende Gesetzeskennung")
        hand_cases.extend(extra)
    if {c["law"] for c in hand_cases} != set(catalog):
        raise ValueError("Für jedes Steuergesetz werden unabhängige Fallerwartungen benötigt.")
    counts = {}
    with TemporaryDirectory() as temp:
        path = Path(temp) / "cases.json"
        for law, sections in catalog.items():
            listed = json.loads(tax_demo("--paragraphs", law))
            if listed["sourceBuild"] != builds[law] or listed["law"] != law:
                raise ValueError(f"{law}: falscher Quellenstand in der Lean-Ausgabe")
            entries = listed["result"]
            if sorted(p["paragraph"] for p in entries) != sorted(sections):
                raise ValueError(f"{law}: Paragraphenbestand stimmt nicht mit dem XML überein")
            for entry in entries:
                section = sections[entry["paragraph"]]
                for unit, item in section["subsections"].items():
                    if any(entry["rules"][i - 1].get("sourceUnit") != unit for i in item["rules"]):
                        raise ValueError(f"{law} {entry['paragraph']}: Absatzangabe für die Lean-Auswahl fehlt: {unit}")
                projected = [{k: r[k] for k in ("anchor", "conditions", "outcome", "sourceUnit", "sourcePath") if k in r}
                             for r in entry["rules"]]
                if entry["sourceStatus"] != section["status"] or projected != section["rules"]:
                    raise ValueError(f"{law} {entry['paragraph']}: Abweichung vom Quellenkatalog")
            cases = test_inputs(law, sections, hand_cases)
            for i in range(0, len(cases), 1000):
                batch = cases[i:i + 1000]
                inputs = [{"paragraph": n, "facts": f, **({"rule": i} if i is not None else {})}
                          for n, i, f, _ in batch]
                path.write_text(json.dumps(inputs, ensure_ascii=False), encoding="utf-8")
                results = json.loads(tax_demo("--cases", law, path))["result"]
                if len(results) != len(batch):
                    raise ValueError(f"{law}: unvollständiger Prüflauf")
                for (name, selected, facts, expected), result in zip(batch, results):
                    actual = [r["status"] for r in result["rules"]]
                    if result["paragraph"] != name or result.get("rule") != selected or actual != expected:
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
    binary = TAX_DEMO
    cases = ["--cases", "estg", "-"]
    facts = ["--paragraph", "estg", "105", "--facts", "-"]
    amount = "Berechnete Mobilitätsprämie in Cent"
    valid = {"law": "estg", "sourceBuild": source_build, "paragraph": "105", "rule": 1, "facts": {amount: 999}}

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

    scoped = ["--paragraph", "estg", "105", "--absatz", "1", "--facts", "-"]
    result = invoke(scoped, json.dumps({amount: 999}))
    if result.returncode:
        raise ValueError(f"Tax-CLI bei Absatzauswahl fehlgeschlagen: {result.stderr}")
    subsection = json.loads(result.stdout)["result"]
    if (subsection["subsection"] != "Abs. 1" or not subsection["rules"]
            or any(r["sourceUnit"] != "Abs. 1" for r in subsection["rules"])
            or subsection["rules"][0]["status"] != "supported"):
        raise ValueError("Absatzauswahl bei § 105 Abs. 1 EStG fehlerhaft")

    rejected = [
        (["--paragraph", "estg", "105", "--absatz", "1b"], "", "kein aktiver Absatz"),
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
        (cases, json.dumps([{**valid, "rule": 0}]), "Regelnummern beginnen bei 1"),
        (cases, json.dumps([{**valid, "rule": 99999}]), "unbekannte Regelnummer"),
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
