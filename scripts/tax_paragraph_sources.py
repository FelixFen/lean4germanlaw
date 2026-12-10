"""Bind the executable tax decision branches and inactive positions to their pinned XML."""

import re
from tax_xml_text import matches_path, normalize, passages

from tax_sources import LAWS, SOURCE_DIR, read_json, read_snapshot


RULE_DIR = SOURCE_DIR / "rules"
RULE_FILES = {
    "estg": ("estg.tsv", "estg-tabellen.tsv", "estg-anwendung.tsv", "estg-kindergeld-zulagen.tsv",
             "estg-26-61.tsv", "estg-anlagen.tsv", "estg-44b-50j.tsv", "estg-51.tsv"),
    "ao": ("ao-001-180.tsv", "ao-181-260.tsv", "ao-261-415.tsv", "ao-mustersatzung.tsv",
           "ao-weitere-1-180.tsv", "ao-weitere-181-415.tsv"),
    "ustg": ("ustg.tsv", "ustg-einzelfaelle.tsv", "ustg-1-14c.tsv"),
}
RULE_FIELDS = ("paragraph", "anchor", "conditions", "outcome")
ACTIVE = "Regeltext"
SINGLE = re.compile(r"§ (\d+[a-z]*)")
GROUP = re.compile(r"\(XXXX\) §§ (\d+[a-z]*) (bis|und) (\d+[a-z]*)")


def section_keys(label):
    """Resolve GiI single labels and the numeric or letter ranges in the three editions."""
    if SINGLE.fullmatch(label):
        return [label]
    if "§" not in label:
        return []
    match = GROUP.fullmatch(label)
    if not match:
        raise ValueError(f"Unbekannter Paragraphenschlüssel: {label}")
    first, join, last = match.groups()
    if join == "und":
        numbers = [first, last]
    elif first.isdigit() and last.isdigit() and int(first) <= int(last):
        numbers = map(str, range(int(first), int(last) + 1))
    elif (first[:-1] == last[:-1] and first[:-1].isdigit()
          and "a" <= first[-1] <= last[-1] <= "z"):
        numbers = [first[:-1] + chr(i) for i in range(ord(first[-1]), ord(last[-1]) + 1)]
    else:
        raise ValueError(f"Unbekannter Paragraphenbereich: {label}")
    return ["§ " + number for number in numbers]


def fragments(node):
    """Separate list/table cells and omit editorial sentence digits and footnotes."""
    yield node.text or ""
    for child in node:
        block = child.tag in {"P", "DL", "DT", "DD", "LA", "entry", "row", "BR"}
        if block:
            yield "\0"
        if child.tag not in {"FnR", "Footnote", "Footnotes"} and not (
                child.tag == "SUP" and child.get("class") == "Rec"):
            yield from fragments(child)
        if block:
            yield "\0"
        yield child.tail or ""


def subsection_keys(paragraph):
    head = (paragraph.text or "").strip()
    group = re.fullmatch(r"\((\d+)\) (bis|und) \((\d+)\) \(weggefallen\)", normalize(head))
    if group:
        first, last = int(group[1]), int(group[3])
        nums = range(first, last + 1) if group[2] == "bis" else [first, last]
        return [f"Abs. {n}" for n in nums]
    match = re.match(r"^\((\d+[a-z]*)\)", head)
    return ["Abs. " + match[1] if match else "unnummeriert"]


class SubsectionText(list):
    """Source fragments and their original XML node for nested citations."""

    def __init__(self, chunks, node):
        super().__init__(chunks)
        self.node = node


def read_sections(root):
    sections = {}
    bodies = {}
    for node in root.findall("norm"):
        label = node.findtext("metadaten/enbez", "")
        keys = section_keys(label)
        if not keys:
            continue
        content = node.find("textdaten/text/Content")
        units = {}
        for paragraph in content if content is not None else ():
            # GiI appends a historical footnote to § 12 Abs. 2 UStG within the P
            # after this separator. Abs. 3 starts in the following P.
            raw = "".join(fragments(paragraph)).partition("-----")[0]
            chunks = [text for chunk in raw.split("\0") if (text := normalize(chunk))]
            labels = subsection_keys(paragraph)
            for unit in labels:
                if unit in units or (unit == "unnummeriert" and len(content) != 1):
                    raise ValueError(f"{label}: mehrdeutige XML-Absatzgliederung bei {unit}")
                units[unit] = SubsectionText(["(weggefallen)"] if len(labels) > 1 else chunks, paragraph)
        body = [text for chunks in units.values() for text in chunks]
        title = normalize(node.findtext("metadaten/titel", ""))
        if title == "(weggefallen)" and body in ([], ["-"], ["(weggefallen)"]):
            status = "weggefallen"
        elif body == ["(gegenstandslos)"]:
            status = "gegenstandslos"
        elif body == ["(Inkrafttreten)"]:
            status = "Inkrafttretenshinweis"
        elif body and len(keys) == 1 and title != "(weggefallen)":
            status = ACTIVE
        else:
            raise ValueError(f"{label}: XML-Status nicht eindeutig.")
        for key in keys:
            if key in sections:
                raise ValueError(f"{label}: mehrfach belegter Paragraph {key}.")
            subsections = {}
            if status == ACTIVE:
                for unit, chunks in units.items():
                    text = re.sub(r"^\(\d+[a-z]*\)\s*", "", " ".join(chunks))
                    inactive = text in {"(weggefallen)", "weggefallen", "(aufgehoben)", "-"}
                    subsections[unit] = {"status": "weggefallen" if inactive else ACTIVE, "rules": []}
            sections[key] = {"doknr": node.attrib["doknr"], "status": status, "rules": [],
                             "subsections": subsections}
            bodies[key] = units
    return sections, bodies


def read_rows(path, fields):
    lines = path.read_text(encoding="utf-8").splitlines()
    if not lines or tuple(lines[0].split("\t")) != fields:
        raise ValueError(f"{path.name}: abweichender TSV-Kopf.")
    for line_no, line in enumerate(lines[1:], 2):
        cells = line.split("\t")
        if len(cells) != len(fields) or any(not cell.strip() or cell != cell.strip() for cell in cells):
            raise ValueError(f"{path.name}:{line_no}: unvollständige oder ungeklärte TSV-Felder.")
        yield dict(zip(fields, cells))


def check_rule(rule, units, previous, context):
    hint = None
    if " | " in rule["anchor"]:
        source, rule["anchor"] = rule["anchor"].split(" | ", 1)
        hint, *path = source.split(" / ")
        if hint not in units or not rule["anchor"]:
            raise ValueError(f"{context}: ungültige Absatzangabe oder leerer Wortlaut: {hint}")
        rule["sourceUnit"] = hint
        if path:
            rule["sourcePath"] = path
    anchor = normalize(rule["anchor"])
    pattern = (r"(?<!\w)" if anchor[0].isalnum() else "") + re.escape(anchor)
    if anchor[-1].isalnum():
        pattern += r"(?!\w)"
    match = [unit for unit, chunks in units.items() if (hint is None or hint == unit)
             and any(re.search(pattern, chunk) for chunk in chunks)]
    if len(match) != 1:
        raise ValueError(f"{context}: Wortlautanker benötigt einen eindeutigen Absatz: {anchor!r}, {match}")
    if "sourcePath" in rule:
        nested = [p for i, p in enumerate(passages(units[hint].node), 1)
                  if matches_path(rule["sourcePath"], p["path"], i)
                  and re.search(pattern, p["text"])]
        if len(nested) != 1:
            raise ValueError(f"{context}: uneindeutige Untergliederung {source!r} für {anchor!r}")
    for alternative in rule["conditions"].split(" || "):
        for condition in alternative.split(" && "):
            if not condition.strip() or "&&" in condition or "||" in condition:
                raise ValueError(f"{context}: unvollständige Bedingung.")
    if any((row["conditions"], row["outcome"]) == (rule["conditions"], rule["outcome"])
           for row in previous):
        raise ValueError(f"{context}: doppelter Entscheidungszweig.")
    return match[0]


def load_paragraphs():
    manifest = read_json(SOURCE_DIR / "manifest.json")
    if tuple(item["law"] for item in manifest) != LAWS:
        raise ValueError("Erwartete Gesetzesfolge: EStG, AO, UStG.")
    catalogue = {}
    expected_status = {}
    for item in manifest:
        law = item["law"].lower()
        sections, bodies = read_sections(read_snapshot(item))
        for filename in RULE_FILES[law]:
            for rule in read_rows(RULE_DIR / filename, RULE_FIELDS):
                key = rule.pop("paragraph")
                if key not in sections or sections[key]["status"] != ACTIVE:
                    raise ValueError(f"{filename}: kein aktiver Normtext für {key}.")
                rules = sections[key]["rules"]
                unit = check_rule(rule, bodies[key], rules, f"{filename} / {key}")
                rules.append(rule)
                subsection = sections[key]["subsections"][unit]
                if subsection["status"] != ACTIVE:
                    raise ValueError(f"{filename} / {key} {unit}: Zweig für weggefallenen Absatz.")
                subsection["rules"].append(len(rules))
        for key, record in sections.items():
            if record["status"] == ACTIVE:
                if not record["rules"]:
                    raise ValueError(f"{law} {key}: aktiver Paragraph ohne Entscheidungszweig.")
                for label, unit in record["subsections"].items():
                    if unit["status"] == ACTIVE and not unit["rules"]:
                        raise ValueError(f"{law} {key} {label}: aktiver Absatz ohne Entscheidungszweig.")
            else:
                expected_status[law, key] = record["status"]
        catalogue[law] = sections
    recorded = {}
    for row in read_rows(RULE_DIR / "inactive.tsv", ("law", "paragraph", "status")):
        key = (row["law"], row["paragraph"])
        if key in recorded:
            raise ValueError(f"Mehrfacher Statuseintrag: {key}")
        recorded[key] = row["status"]
    if recorded != expected_status:
        changed = sorted(key for key in recorded.keys() | expected_status.keys()
                         if recorded.get(key) != expected_status.get(key))
        raise ValueError(f"Statusliste weicht von den XML-Normkörpern ab: {changed}")
    return catalogue
