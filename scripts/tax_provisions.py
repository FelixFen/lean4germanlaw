"""Inspect a subsection of the pinned tax law together with its executable branches."""

import argparse
from collections import Counter, defaultdict
import json
import re
import sys
from xml.etree import ElementTree as ET

from tax_paragraph_sources import ACTIVE, load_paragraphs, subsection_keys
from tax_xml_text import matches_path, normalize, passages
from tax_sources import SOURCE_DIR, read_json, read_snapshot


def linked_passages(node, section, indices):
    """Report only direct, unambiguous wording links, never inferred coverage."""
    chunks = passages(node)
    for position, chunk in enumerate(chunks, 1):
        chunk.update(position=position, directRules=[])
    for index in indices:
        anchor = normalize(section["rules"][index - 1]["anchor"])
        pattern = re.compile((r"(?<!\w)" if anchor[0].isalnum() else "") + re.escape(anchor)
                             + (r"(?!\w)" if anchor[-1].isalnum() else ""))
        path = section["rules"][index - 1].get("sourcePath")
        matched = [p for p in chunks if (path is None or matches_path(path, p["path"], p["position"]))
                   and pattern.search(p["text"])]
        if len(matched) == 1:
            matched[0]["directRules"].append(index)
    table_rows = defaultdict(list)
    for p in chunks:
        if len(p["path"]) >= 2 and p["path"][-2].startswith("Tabellenzeile "):
            key = (tuple(p["itemIds"]), tuple(p["path"][:-1]))
            table_rows[key].append(p)
    for cells in table_rows.values():
        indices = sorted({i for cell in cells for i in cell["directRules"]})
        for cell in cells:
            cell["tableRowRules"] = indices
    return chunks


def verify_text(node, chunks):
    """Independently verify that all operative text survives XML traversal.

    A DT label is represented by the path; superscripts and subscripts in
    formulae have a visible plain-text encoding. GiI's inline editorial
    sentence numbers and footnotes are not part of the wording.
    """
    def content(element):
        tag = element.tag
        if tag in {"FnR", "Footnote", "Footnotes", "DT"} or (tag == "SUP" and element.get("class") == "Rec"):
            return ""
        if tag in {"SUP", "SUB"}:
            return ("^" if tag == "SUP" else "_") + "(" + "".join(element.itertext()) + ")"
        return (element.text or "") + "".join(content(child) + (child.tail or "") for child in element)

    def compact(text):
        return "".join(normalize(text).split())

    expected = compact(content(node).partition("-----")[0])
    actual = compact("".join(p["text"] for p in chunks))
    if expected != actual:
        raise ValueError(f"Wortlautverlust bei {expected[:100]!r}")
    paths = {part for p in chunks for part in p["path"]}
    labels = {normalize("".join(dt.itertext())) for dt in node.iter("DT")}
    if not labels <= paths and "-----" not in content(node):
        raise ValueError(f"Fehlende Listengliederung: {sorted(labels - paths)}")


EXCEPTION_WORDING = re.compile(
    r"\b(?:abweichend|ausgenommen|es sei denn|mit Ausnahme|nicht anzuwenden|"
    r"(?:gilt|gelten) (?:jedoch )?nicht|Satz \d+ bleibt unberührt|sofern nicht|"
    r"soweit nicht|wenn nicht|dies gilt auch|entsprechend anzuwenden|ausnahmsweise|"
    r"Ausnahme\w*|unbeschadet|unberührt|stattdessen|keine Anwendung|nicht anwendbar|"
    r"(?:gilt|gelten) (?:entsprechend|sinngemäß)|nur (?:dann,? )?wenn)\b", re.I)


def passage_counts(root, sections):
    totals = Counter()
    norms = {n.get("doknr"): n for n in root.findall("norm")}
    for section in sections.values():
        if section["status"] != ACTIVE:
            continue
        norm = norms[section["doknr"]]
        content = norm.find("textdaten/text/Content")
        if (content is None or (content.text or "").strip()
                or any(child.tag != "P" or (child.tail or "").strip() for child in content)):
            raise ValueError(f"{section['doknr']}: Inhalt außerhalb der bekannten Absatzstruktur")
        for node in content:
            for key in subsection_keys(node):
                unit = section["subsections"][key]
                chunks = linked_passages(node, section, unit["rules"])
                verify_text(node, chunks)
                if unit["status"] != ACTIVE:
                    continue
                nonempty_items = set()
                linked_items = set()
                for p in chunks:
                    # A subsection label on its own and layout punctuation do not
                    # assert anything. Numeric table cells do carry legal content.
                    if not re.search(r"\w", re.sub(r"^\(\d+[a-z]*\)$", "", p["text"])):
                        continue
                    totals["passages"] += 1
                    totals["direct"] += bool(p["directRules"])
                    if not re.fullmatch(r"(?:bis \w+[.)]\s+)?\(?(?:weggefallen|aufgehoben|gegenstandslos)\)?[.,;]?|(?:und|oder)[.,;]?",
                                        p["text"], flags=re.I):
                        nonempty_items.update(p["itemIds"])
                    if p["directRules"]:
                        linked_items.update(p["itemIds"])
                    if EXCEPTION_WORDING.search(p["text"]):
                        totals["exceptionWording"] += 1
                        totals["exceptionsDirect"] += bool(p["directRules"])
                totals["listItems"] += len(nonempty_items)
                totals["listItemsLinked"] += len(nonempty_items & linked_items)
    return totals


def inspect_annex(source, name, root):
    norm = next((n for n in root.findall("norm") if n.findtext("metadaten/enbez") == name), None)
    if norm is None:
        raise ValueError(f"{source['law']}: unbekannte Anlage {name}")
    content = norm.find("textdaten/text/Content")
    blocks = []
    if content is not None:
        for node in content:
            if node.tag == "BR":
                continue
            if node.tag not in {"P", "Title", "table"}:
                raise ValueError(f"{name}: unbekannter Gliederungstyp {node.tag}")
            if node.tag == "table":
                wrapper = ET.Element("Content")
                wrapper.append(node)
                chunks = passages(wrapper)
            else:
                chunks = passages(node)
            blocks.append({"type": node.tag, "passages": chunks})
        verify_text(content, [p for block in blocks for p in block["passages"]])
    title = normalize("".join(norm.find("metadaten/titel").itertext()))
    return {"law": source["law"].lower(), "annex": name, "title": title, "doknr": norm.get("doknr"),
            "sourceBuild": source["builddate"], "status": "weggefallen" if title == "(weggefallen)" else ACTIVE,
            "blocks": blocks}


def inspect(law, paragraph, subsection):
    catalogue = load_paragraphs()
    name = "§ " + paragraph.removeprefix("§ ").strip()
    if name not in catalogue[law]:
        raise ValueError(f"{law}: unbekannter Paragraph {name}")
    section = catalogue[law][name]
    source = next(s for s in read_json(SOURCE_DIR / "manifest.json") if s["law"].lower() == law)
    norm = next(n for n in read_snapshot(source).findall("norm") if n.get("doknr") == section["doknr"])
    units = section["subsections"]
    if subsection is not None and subsection not in units:
        raise ValueError(f"{name}: unbekannter Absatz {subsection}")
    result = []
    for node in norm.findall("textdaten/text/Content/P") if units else ():
        for key in subsection_keys(node):
            if subsection is not None and subsection != key:
                continue
            indices = units[key]["rules"]
            result.append({"label": key, "status": units[key]["status"], "passages": linked_passages(node, section, indices),
                           "rules": [dict(index=i, **section["rules"][i - 1]) for i in indices]})
    return {"law": law, "paragraph": name, "sourceBuild": source["builddate"], "doknr": section["doknr"],
            "status": section["status"], "subsections": result}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("law", choices=("estg", "ao", "ustg"))
    parser.add_argument("paragraph", nargs="?")
    parser.add_argument("--anlage", help="Anlagennummer, z. B. 1a")
    parser.add_argument("--absatz", help="Absatznummer, z. B. 1a, oder unnummeriert")
    parser.add_argument("--coverage", action="store_true", help="Direkte Fundstellen eines ganzen Gesetzes zählen")
    args = parser.parse_args()
    label = args.absatz
    if label is not None and label != "unnummeriert" and not label.startswith("Abs. "):
        label = "Abs. " + label
    try:
        if args.anlage and args.paragraph is None and not args.coverage and label is None:
            source = next(s for s in read_json(SOURCE_DIR / "manifest.json") if s["law"].lower() == args.law)
            payload = inspect_annex(source, "Anlage " + args.anlage, read_snapshot(source))
        elif args.coverage and not args.anlage and args.paragraph is None and label is None:
            source = next(s for s in read_json(SOURCE_DIR / "manifest.json") if s["law"].lower() == args.law)
            payload = passage_counts(read_snapshot(source), load_paragraphs()[args.law])
        elif not args.coverage and not args.anlage and args.paragraph is not None:
            payload = inspect(args.law, args.paragraph, label)
        else:
            parser.error("Einen Paragraphen, --anlage oder --coverage angeben")
        sys.stdout.buffer.write((json.dumps(payload, ensure_ascii=False, indent=2) + "\n").encode())
    except (OSError, ValueError) as error:
        sys.exit(str(error))
