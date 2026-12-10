"""Bind the executable tax decision branches and inactive positions to their pinned XML."""

import re
import unicodedata

from tax_sources import LAWS, SOURCE_DIR, read_json, read_snapshot


RULE_DIR = SOURCE_DIR / "rules"
RULE_FILES = {
    "estg": ("estg.tsv",),
    "ao": ("ao-001-180.tsv", "ao-181-260.tsv", "ao-261-415.tsv"),
    "ustg": ("ustg.tsv",),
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


def normalize(text):
    return " ".join(unicodedata.normalize("NFC", text).split())


def fragments(node):
    """Separate list/table cells and omit editorial sentence digits and footnotes."""
    yield node.text or ""
    for child in node:
        block = child.tag in {"P", "DL", "DT", "DD", "LA", "ENTRY", "ROW"}
        if block:
            yield "\0"
        if child.tag not in {"FnR", "Footnote", "Footnotes"} and not (
                child.tag == "SUP" and child.get("class") == "Rec"):
            yield from fragments(child)
        if block:
            yield "\0"
        yield child.tail or ""


def read_sections(root):
    sections = {}
    bodies = {}
    for node in root.findall("norm"):
        label = node.findtext("metadaten/enbez", "")
        keys = section_keys(label)
        if not keys:
            continue
        content = node.find("textdaten/text/Content")
        body = []
        for paragraph in content if content is not None else ():
            # GiI appends a historical footnote to § 12 Abs. 2 UStG within the P
            # after this separator. Abs. 3 starts in the following P.
            raw = "".join(fragments(paragraph)).partition("-----")[0]
            body.extend(text for chunk in raw.split("\0") if (text := normalize(chunk)))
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
            sections[key] = {"doknr": node.attrib["doknr"], "status": status, "rules": []}
            bodies[key] = body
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


def check_rule(rule, body, previous, context):
    anchor = normalize(rule["anchor"])
    pattern = (r"(?<!\w)" if anchor[0].isalnum() else "") + re.escape(anchor)
    if anchor[-1].isalnum():
        pattern += r"(?!\w)"
    if not any(re.search(pattern, chunk) for chunk in body):
        raise ValueError(f"{context}: Wortlautanker fehlt im Normkörper: {anchor!r}")
    for alternative in rule["conditions"].split(" || "):
        for condition in alternative.split(" && "):
            if not condition.strip() or "&&" in condition or "||" in condition:
                raise ValueError(f"{context}: unvollständige Bedingung.")
    if any((row["conditions"], row["outcome"]) == (rule["conditions"], rule["outcome"])
           for row in previous):
        raise ValueError(f"{context}: doppelter Entscheidungszweig.")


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
                check_rule(rule, bodies[key], rules, f"{filename} / {key}")
                rules.append(rule)
        for key, record in sections.items():
            if record["status"] == ACTIVE:
                if not record["rules"]:
                    raise ValueError(f"{law} {key}: aktiver Paragraph ohne Entscheidungszweig.")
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
