#!/usr/bin/env python3
"""Format Lean's machine-readable demo output as a German Markdown report."""

import argparse
import json
from pathlib import Path


def sources(ids):
    return ", ".join(f"`{source}`" for source in ids)


def descriptions(rules):
    return " · ".join(f"`{rule['ruleId']}`" for rule in rules)


def describe_event(event):
    time = event["time"]
    label = f"{event['kind']} „{event['id']}“ bei t={time}"
    if event.get("madeAt") is not None:
        label += f" (Abgabe t={event['madeAt']}, {event['fromRole']} an {event['toRole']})"
    if event.get("firstAfterDeadline") is not None:
        label += f" (Frist abgelaufen ab t={event['firstAfterDeadline']})"
    return label


def render_case(case, level=3):
    header = "#" * level
    yield f"{header} {case['caseId']} · t={case['asOf']}"
    yield ""
    yield case["description"]
    yield ""
    yield (
        f"{case['legalQuestion']}. Profil `{case['profile']}` und Normenbestand "
        f"`{case['normSet']}`."
    )
    yield ""
    events = [event for event in case["timeline"] if event["time"] is not None]
    if events:
        yield "- **Zeitangaben** · " + " · ".join(describe_event(event) for event in events)
    if case["checks"]:
        yield "- **Lean-Nachweise zu den Fall-Erwartungen** · " + sources(case["checks"])
    for problem in case["problems"]:
        yield f"- **Eingabeproblem** · {problem}"
    if case["outsideQuestion"]:
        yield "- **Außerhalb des Modells** · " + case["outsideQuestion"]
    for rule in case["rules"]:
        if rule["state"] != "effective":
            continue
        bounded = rule["issue"] in {"transactionValidity", "performanceRegime", "declarationNullity"}
        timed = rule["eventAt"] is not None or (bounded and rule["effectFrom"] is not None)
        timing = []
        if timed and rule["eventAt"] is not None:
            timing.append(f"Ereignis t={rule['eventAt']}")
        if timed and rule["effectFrom"] is not None:
            label = "Status im Modell ab" if rule["timeMeaning"] == "statusFrom" else "Wirkung ab"
            timing.append(f"{label} t={rule['effectFrom']}")
        suffix = f" ({', '.join(timing)})" if timing else ""
        subject = rule["subject"]
        yield (
            f"- **{rule['description']}**{suffix}. Gegenstand `{subject['kind']}:{subject['id']}`. "
            f"Ableitung `{rule['ruleId']}` aus {sources(rule['sources'])}."
        )
    effective_indices = {
        rule["index"] for rule in case["rules"] if rule["state"] == "effective"
    }
    for rule in case["rules"]:
        if rule["state"] != "displaced":
            continue
        reasons = [
            edge for edge in case["attacks"]
            if edge["to"] == rule["index"] and edge["from"] in effective_indices
        ]
        for edge in reasons:
            yield (
                f"- **Verdrängt** · `{edge['loser']}` durch `{edge['winner']}`. "
                f"{edge['reason']} {sources(edge['sources'])}"
            )
    conditional = [rule for rule in case["rules"] if rule["state"] == "conditional"]
    if conditional:
        gaps = dict.fromkeys(p["label"] for rule in conditional for p in rule["gaps"])
        yield "- **Offene Voraussetzungen** · " + " · ".join(gaps)
        yield "- **Abhängige Ableitungen** · " + descriptions(conditional)
    unresolved = [rule for rule in case["rules"] if rule["state"] == "unresolvedPriority"]
    if unresolved:
        yield "- **Offener Vorrang** · " + descriptions(unresolved)
    if case["priorityCycles"]:
        cyclic = [rule for rule in case["rules"] if rule["index"] in case["priorityCycles"]]
        yield "- **Vorrangzyklus** · " + descriptions(cyclic)
    for conflict in case["conflicts"]:
        yield (
            f"- **Konfliktzeuge** · `{conflict['leftRule']}` und `{conflict['rightRule']}` "
            f"für {conflict['subject']['kind']} `{conflict['subject']['id']}` "
            f"in der Rechtsfrage `{conflict['issue']}`."
        )
    yield ""


def render(data):
    search = data["enumeration"]
    yield "# Ergebnisse der GermanLegalLean-Demo"
    yield ""
    yield (
        f"Die Demo enthält {len(data['cases'])} synthetische Sachverhalte. "
        f"Grundlage ist `{data['source']['sourceId']}`. Die zeitliche Anwendbarkeit "
        "wird für die Beispiele als Prämisse gesetzt. [Quellenmanifest](../sources/manifest.json)"
    )
    yield ""
    yield (
        "Die genannten Lean-Nachweise prüfen die dokumentierten Fall-Erwartungen "
        "und die Auswertungssemantik. Das Grundprofil nimmt die juristischen "
        "Beurteilungen aus den Fallakten entgegen. Die unabhängige Agentenprüfung "
        "steht neben der formalen Prüfung. Der JSON-Bericht enthält Prämissen, "
        "Belegpfade, offene Bedingungsbäume und geprüfte Einzelerwartungen. "
        "[JSON](demo.json) · [Unabhängige Prüfung](../docs/fallerwartungen.md)"
    )
    yield ""
    yield "## Endlicher Prüfbereich"
    yield ""
    yield (
        f"Untersucht wurden **{search['count']} Fälle** des Grundprofils. "
        f"Im angegebenen Bereich wurden **{search['conflictCount']} Konflikte** gefunden. "
        "Lean beweist die Aussage für die vollständig enumerierte Liste `finiteCases`. "
        "[Fallraum und Grenzen](../docs/modell.md) · "
        "[Beweis](../GermanLegalLean/Verification/MVP.lean)"
    )
    yield ""
    for axis, values in search["dimensions"].items():
        yield "- `" + axis + "` · " + ", ".join(map(str, values))
    yield ""
    for fixed in search["fixed"]:
        yield f"- {fixed}"
    yield ""
    yield "## Experimente und fiktiver Vorrang"
    yield ""
    for experiment in data["experiments"]:
        yield from render_case(experiment)
    yield "## Fallkatalog"
    yield ""
    for case in data["cases"]:
        yield from render_case(case)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("json", type=Path)
    parser.add_argument("markdown", type=Path)
    args = parser.parse_args()
    with args.json.open(encoding="utf-8") as file:
        data = json.load(file)
    args.markdown.write_text("\n".join(render(data)), encoding="utf-8")


if __name__ == "__main__":
    main()
