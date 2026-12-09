#!/usr/bin/env python3
"""Prepare and report the structural inventory of the pinned GiI BGB."""

import argparse
from collections import Counter
from dataclasses import asdict, dataclass
import json
import os
from pathlib import Path
import re
import sys
from xml.etree import ElementTree as ET
from zipfile import BadZipFile

from fetch_sources import MANIFEST, ROOT, section_digest, sha256, snapshot, verify_direct_zip


INPUT_SCHEMA = "gll-bgb-v1"
CHECKED_SCHEMA = "gll-bgb-checked-v1"
KEY_PATTERN = r"[1-9][0-9]*[a-z]*"
RANGE_PATTERN = re.compile(rf"\(XXXX\)\s*§§ ({KEY_PATTERN}) (bis|und|u\.) ({KEY_PATTERN})")
DIVISION_LEVELS = {"Buch": 3, "Abschnitt": 6, "Titel": 9, "Untertitel": 12,
                   "Kapitel": 15, "Unterkapitel": 18}
ROLES = {"mvp", "dependency", "interface"}

# The supported GiI markup is enumerated so a future XML form cannot silently
# disappear from the extracted text. The archived XML remains the source.
TEXT_FORMS = {
    "Content": ("P", ""),
    "P": ("noindex BR pre FnR I DL NB", ""),
    "noindex": ("DL", ""),
    "BR": ("", ""),
    "pre": ("BR", "{http://www.w3.org/XML/1998/namespace}space"),
    "FnR": ("", "ID"),
    "I": ("", ""),
    "NB": ("", ""),
    "DL": ("DT DD", "Type Font"),
    "DT": ("", ""),
    "DD": ("LA", "Font"),
    "LA": ("DL I NB", "Size"),
    "TOC": ("Ident Title", ""),
    "Ident": ("BR B SP", "Class"),
    "Title": ("BR B SP", "Align Class"),
    "B": ("BR SP", ""),
    "SP": ("", ""),
    "Footnotes": ("Footnote", ""),
    "Footnote": ("B BR DL", "FnZ Group ID Pos Postfix"),
    "gliederungstitel": ("FnR", ""),
}
BLOCKS = {"P", "DL", "DT", "DD", "LA", "BR", "SP", "Ident", "Title", "Footnote", "pre"}
CONTAINER_ATTRIBUTES = {
    "dokumente": "builddate doknr", "norm": "builddate doknr", "metadaten": "",
    "fundstelle": "typ", "standangabe": "checked", "gliederungseinheit": "",
    "textdaten": "", "text": "format", "fussnoten": "",
}
LEAF_ATTRIBUTES = {
    "jurabk": "", "amtabk": "", "ausfertigung-datum": "manuell", "periodikum": "", "zitstelle": "",
    "langue": "", "standtyp": "", "standkommentar": "", "enbez": "", "titel": "format",
    "gliederungskennzahl": "", "gliederungsbez": "",
}


@dataclass(frozen=True)
class Row:
    ordinal: int
    xmlId: str
    kind: str
    book: int
    label: str
    paragraphKey: str
    divisionCode: str
    title: str
    text: str
    footnotes: str
    coverage: str
    sourceStatus: str


def normalized(text):
    return " ".join(text.split())


def require_layout(element, *layouts):
    actual = tuple(child.tag for child in element)
    if actual not in layouts:
        raise ValueError(f"Unbekannte Knotenfolge in <{element.tag}> {actual}.")


def check_envelope(root):
    for element in root.iter():
        tag = element.tag
        if tag in TEXT_FORMS:
            continue
        attributes = CONTAINER_ATTRIBUTES.get(tag, LEAF_ATTRIBUTES.get(tag))
        if attributes is None or set(element.attrib) - set(attributes.split()):
            raise ValueError(f"Unbekannter XML-Knoten oder unbekannte Attribute in <{tag}>.")
        if tag in LEAF_ATTRIBUTES and len(element):
            raise ValueError(f"Nicht unterstützte untergeordnete Knoten in <{tag}>.")
        if tag in CONTAINER_ATTRIBUTES:
            fragments = [(element.text or ""), *(child.tail or "" for child in element)]
            if normalized(" ".join(fragments)):
                raise ValueError(f"Unerwarteter direkter Text in <{tag}>.")


def text_fragment(element):
    children, attributes = TEXT_FORMS[element.tag]
    if set(element.attrib) - set(attributes.split()):
        raise ValueError(f"Unbekannte Textattribute in <{element.tag}>.")
    if any(child.tag not in children.split() for child in element):
        raise ValueError(f"Unbekannter Textknoten in <{element.tag}>.")
    if element.tag in {"DL", "TOC"}:
        pair = ("DT", "DD") if element.tag == "DL" else ("Ident", "Title")
        require_layout(element, pair * (len(element) // 2))
    parts = [element.text or ""]
    for child in element:
        fragment = text_fragment(child)
        parts.append(f" {fragment} " if child.tag in BLOCKS else fragment)
        parts.append(child.tail or "")
    return "".join(parts)


def read_content(node, kind):
    container = node.find("textdaten")
    require_layout(container, ("text", "fussnoten"), ("fussnoten",))
    notes = container.find("fussnoten")
    require_layout(notes, (), ("Content",))
    rendered_notes = [text_fragment(child) for child in notes]
    element = container.find("text")
    if element is None:
        return "", normalized(" ".join(rendered_notes))
    if element.attrib != {"format": element.get("format")} or element.get("format") not in {"XML", "parat", "decorated"}:
        raise ValueError(f"Unbekanntes GiI-Textformat bei {node.get('doknr')}.")
    if kind == "contents":
        require_layout(element, ("TOC",))
    else:
        require_layout(element, (), ("Content",), ("Content", "Footnotes"))
    rendered = []
    for child in element:
        fragments = rendered_notes if child.tag == "Footnotes" else rendered
        fragments.append(text_fragment(child))
    return normalized(" ".join(rendered)), normalized(" ".join(rendered_notes))


def read_rows(root, manifest):
    check_envelope(root)
    bound_sections = {entry["paragraph"]: (index, entry)
                      for index, entry in enumerate(manifest["sections"])}
    if len(bound_sections) != len(manifest["sections"]):
        raise ValueError("Das Manifest enthält mehrdeutige BGB-Paragraphen.")

    book = 0
    keys, identities, bound_keys = set(), set(), set()
    rows = []
    for ordinal, node in enumerate(root, start=1):
        if node.tag != "norm":
            raise ValueError(f"Unbekannter Eintrag statt <norm> an Position {ordinal}.")
        require_layout(node, ("metadaten", "textdaten"))
        xml_id = node.get("doknr", "")
        if not re.fullmatch(r"BJNR001950896(?:BJN[EG][0-9]+)?", xml_id) or xml_id in identities:
            raise ValueError(f"Ungültige oder mehrdeutige Dokumentkennung bei Eintrag {ordinal}.")
        identities.add(xml_id)
        meta = node.find("metadaten")
        if meta.findtext("jurabk") != "BGB":
            raise ValueError(f"Eintrag {xml_id} ist dem BGB nicht zugeordnet.")

        label = normalized(meta.findtext("enbez", ""))
        title = normalized(meta.findtext("titel", ""))
        key, division = "", ""
        status, coverage = "structure", "structure"
        if ordinal == 1 and xml_id == root.get("doknr"):
            require_layout(meta, ("jurabk", "amtabk", "ausfertigung-datum", "fundstelle", "langue")
                           + ("standangabe",) * len(meta.findall("standangabe")))
            require_layout(meta.find("fundstelle"), ("periodikum", "zitstelle"))
            for entry in meta.findall("standangabe"):
                require_layout(entry, ("standtyp", "standkommentar"))
            kind = "document"
            title = normalized(meta.findtext("langue", ""))
        elif ordinal == 2 and label == "Inhaltsübersicht":
            require_layout(meta, ("jurabk", "enbez"))
            kind = "contents"
        elif (heading := meta.find("gliederungseinheit")) is not None:
            require_layout(meta, ("jurabk", "gliederungseinheit"))
            require_layout(heading, ("gliederungskennzahl", "gliederungsbez", "gliederungstitel"))
            label = normalized(heading.findtext("gliederungsbez", ""))
            division = normalized(heading.findtext("gliederungskennzahl", ""))
            title = normalized(text_fragment(heading.find("gliederungstitel")))
            match = re.fullmatch(r"(\w+) ([1-9][0-9]*[a-z]*)", label)
            if not match or not division.isascii() or not division.isdecimal() or len(division) != DIVISION_LEVELS.get(match[1]):
                raise ValueError(f"Unbekannte Gliederung {label!r} mit Kennzahl {division!r}.")
            if match[1] == "Buch":
                book += 1
                if label != f"Buch {book}":
                    raise ValueError(f"Unerwartete Reihenfolge bei {label}.")
                kind = "book"
            else:
                kind = "heading"
            if not book or not division.startswith(f"{10 * book:03d}"):
                raise ValueError(f"Gliederung {label!r} gehört zur falschen Buchkennzahl.")
        elif book and (match := re.fullmatch(rf"§ ({KEY_PATTERN})", label)):
            require_layout(meta, ("jurabk", "enbez"), ("jurabk", "enbez", "titel"))
            kind, key, coverage = "paragraph", match[1], "source"
            if key in keys:
                raise ValueError(f"§ {key} steht mehrfach im aktuellen XML.")
            keys.add(key)
            if key in bound_sections:
                _, bound = bound_sections[key]
                coverage = bound["role"]
                if (coverage not in ROLES or bound["sourceId"] != manifest["normSet"]
                        or bound["xmlDocumentId"] != xml_id or bound["sha256"] != section_digest(node)):
                    raise ValueError(f"Die Manifestbindung für § {key} weicht vom aktuellen XML ab.")
                bound_keys.add(key)
        elif book and RANGE_PATTERN.fullmatch(label):
            require_layout(meta, ("jurabk", "enbez", "titel"))
            kind, coverage = "range", "source"
            if title != "(weggefallen)":
                raise ValueError(f"Unbekannter Hinweis am Sammelmarker {label!r}.")
            status = "repealed"
        else:
            raise ValueError(f"Unbekannte BGB-Eintragsform bei {xml_id} ({label!r}).")

        text, notes = read_content(node, kind)
        if kind == "paragraph":
            if title == "(weggefallen)" or text == "(weggefallen)":
                if text not in {"", "-", "(weggefallen)"}:
                    raise ValueError(f"§ {key} ist trotz Wegfalltitel mit einem Text versehen.")
                status = "repealed"
            elif key == "651" and title == "(jetzt § 650)" and not text:
                status = "notice"
            elif text:
                status = "text"
            else:
                raise ValueError(f"Zu § {key} fehlt Text oder ein bekannter Quellenmarker.")
        if kind == "range" and text not in {"", "(weggefallen)"}:
            raise ValueError(f"Unerwarteter Text am Wegfallmarker {label!r}.")
        rows.append(Row(ordinal, xml_id, kind, book, label, key, division,
                        title, text, notes, coverage, status))

    if book != 5 or [r.kind for r in rows[:2]] != ["document", "contents"]:
        raise ValueError("Vorspann oder vollständige Buchfolge des BGB fehlt.")
    if bound_keys != set(bound_sections):
        raise ValueError("Im BGB fehlen vom Manifest gebundene Paragraphen.")
    return rows, bound_sections


def footnote_channels(root, rows):
    def marked(path):
        return {node.get("doknr") for node in root
                if (element := node.find(path)) is not None
                and normalized("".join(element.itertext()))}

    separate = marked("textdaten/fussnoten/Content")
    inline = marked("textdaten/text/Footnotes")
    if {row.xmlId for row in rows if row.footnotes} != separate | inline:
        raise ValueError("Fußnotenfelder und XML-Fußnotenkanäle weichen voneinander ab.")
    return {"fussnoten": len(separate), "inlineFootnotes": len(inline),
            "both": len(separate & inline), "recordsWithNotes": len(separate | inline)}


def load_inventory():
    manifest = json.loads(MANIFEST.read_bytes())
    sources = {source["id"]: source for source in manifest["sources"]}
    if len(sources) != len(manifest["sources"]):
        raise ValueError("Mehrdeutige Quellenkennungen im Manifest.")
    source = sources[manifest["normSet"]]
    direct = manifest["sourceHistory"]["primaryEvidence"]["directGiI"]
    archive = sources[direct["zipSourceId"]]
    if (direct["archiveSourceId"] != source["id"]
            or sha256((ROOT / archive["path"]).read_bytes()) != archive["sha256"]):
        raise ValueError("Die SHA-Bindung des direkten GiI-Abrufs stimmt nicht.")
    verify_direct_zip(direct, sources)
    root = snapshot(source)
    rows, bound_sections = read_rows(root, manifest)
    return source, archive, rows, bound_sections, footnote_channels(root, rows)


def tsv(fields):
    return "\t".join(map(str, fields))


def header(schema, source, rows):
    return tsv([schema, source["id"], source["providerBuildDate"], source["sha256"], len(rows)])


def input_tsv(source, rows):
    lines = [header(INPUT_SCHEMA, source, rows)]
    for row in rows:
        lines.append(tsv(asdict(row).values()))
    return ("\n".join(lines) + "\n").encode("utf-8")


def expand_range(label):
    first, joiner, last = RANGE_PATTERN.fullmatch(label).groups()
    if joiner != "bis":
        return {first, last}
    if first.isdecimal() and last.isdecimal():
        return {str(i) for i in range(int(first), int(last) + 1)}
    a = re.fullmatch(r"([0-9]+)([a-z])", first)
    b = re.fullmatch(r"([0-9]+)([a-z])", last)
    if a is None or b is None or a[1] != b[1]:
        raise ValueError(f"Nicht unterstützte Endpunkte am Sammelmarker {label!r}.")
    return {f"{a[1]}{chr(i)}" for i in range(ord(a[2]), ord(b[2]) + 1)}


def numbering(rows):
    individual = {row.paragraphKey for row in rows if row.kind == "paragraph"}
    grouped = set()
    for row in rows:
        if row.kind == "range":
            keys = expand_range(row.label)
            if len(keys) < 2 or (individual | grouped) & keys:
                raise ValueError(f"Leerer oder überlappender Nummernbereich bei {row.label!r}.")
            grouped.update(keys)
    base = {int(key) for key in individual | grouped if key.isdecimal()}
    last = max(base)
    if base != set(range(1, last + 1)):
        raise ValueError("Die Stammschlüssel des BGB sind nicht lückenlos belegt.")
    return {"lastBaseKey": last, "expandedGroupKeys": len(grouped)}


def lean_counts(rows):
    books = []
    for book in range(6):
        entries = [row for row in rows if row.book == book]
        kinds = Counter(row.kind for row in entries)
        roles = Counter(row.coverage for row in entries)
        statuses = Counter(row.sourceStatus for row in entries)
        books.append({
            "book": book, "rows": len(entries),
            "paragraphs": kinds["paragraph"], "ranges": kinds["range"],
            "footnoted": sum(bool(row.footnotes) for row in entries),
            "mvp": roles["mvp"], "dependency": roles["dependency"],
            "interface": roles["interface"], "source": roles["source"],
            "repealed": statuses["repealed"], "notice": statuses["notice"],
        })
    return books


def checked_summary(source, rows, checked_path):
    books = lean_counts(rows)
    numbers = numbering(rows)
    supplied = checked_path.read_text(encoding="utf-8").splitlines()
    expected = [header(CHECKED_SCHEMA, source, rows),
                *(tsv(book.values()) for book in books),
                tsv(["numbering", numbers["lastBaseKey"], numbers["expandedGroupKeys"]])]
    if len(supplied) != len(expected):
        raise ValueError("Der Lean-Nachweis enthält nicht die erwartete Anzahl an Zeilen.")
    for index, (fact, check) in enumerate(zip(supplied, expected), start=1):
        if fact != check:
            raise ValueError(f"Der Lean-Nachweis weicht in Zeile {index} vom unabhängigen Abgleich ab.")
    return books, numbers


def report_row(row, bound_sections):
    data = asdict(row)
    data["sourceLocator"] = f"/dokumente/norm[@doknr='{row.xmlId}']"
    data["manifestLinks"] = None
    if row.paragraphKey in bound_sections:
        index, bound = bound_sections[row.paragraphKey]
        data["manifestLinks"] = {
            "sectionPointer": f"sources/manifest.json#/sections/{index}",
            "statementIds": [statement["id"] for statement in bound["statements"]],
            "interfaceReviewThrough": bound.get("interfaceReviewThrough", []),
        }
    return data


def render_markdown(source, archive, rows, books, numbers, notes, json_path, markdown_path):
    def relative(path):
        return os.path.relpath(path, markdown_path.parent)
    kinds = Counter(row.kind for row in rows)
    statuses = Counter(row.sourceStatus for row in rows)
    roles = Counter(row.coverage for row in rows)
    source_texts = sum(row.coverage == "source" and row.sourceStatus == "text" for row in rows)
    book_names = {0: "Vorspann", **{row.book: row.title for row in rows if row.kind == "book"}}
    mvp = ", ".join(row.paragraphKey for row in rows if row.coverage == "mvp")
    lines = [
        "# Strukturelles Inventar des Bürgerlichen Gesetzbuchs", "",
        f"Der Durchlauf verarbeitet alle {len(rows)} XML-Datensätze der Fassung `{source['id']}`.",
        f"Darunter liegen {kinds['paragraph']} einzeln bezeichnete Paragraphen und "
        f"{kinds['range']} Sammelmarker. Der direkt bezogene GiI-Download vom "
        f"`{archive['retrievedAt']}` enthält das gepinnte XML bytegleich. Die "
        f"GiI-Fassung ist eine nichtamtliche Konsolidierung. "
        f"[XML]({relative(ROOT / source['path'])}) · "
        f"[Direkter Abruf]({relative(ROOT / archive['path'])}) · "
        f"[Vollständiges JSON-Inventar]({relative(json_path)})", "",
        "## Umfang der Prüfung", "",
        f"Der Lean-Durchlauf prüft die Struktur und Nummerierungsdeckung der gelieferten "
        f"Zeilen. Die Stammschlüssel 1 bis {numbers['lastBaseKey']} sind vollständig "
        f"zugeordnet. Die {kinds['range']} Sammelmarker umfassen "
        f"{numbers['expandedGroupKeys']} disjunkte erweiterte Schlüssel. "
        f"Diese sind Nummerierungsnachweise für die erfassten Wegfallmarker.", "",
        f"Die fachliche Regelmodellierung im MVP betrifft die §§ {mvp}. "
        f"{roles['dependency']} Anschlussnormen und {roles['interface']} Schnittstellen "
        f"sind durch das Manifest zugeordnet. Zu {source_texts} weiteren einzeln "
        f"bezeichneten Paragraphen liegen hier Quellentexte vor. "
        f"Aus der Aufnahme in das Inventar folgt keine juristische Anwendbarkeit im Einzelfall.", "",
        f"Die Quelle enthält {statuses['repealed'] - kinds['range']} einzeln bezeichnete "
        f"Wegfallmarker und {kinds['range']} Sammelmarker. § 651 ist als Hinweis "
        f"auf die Umnummerierung enthalten.", "",
        f"Das Feld für Fußnoten enthält Anmerkungen aus `fussnoten` "
        f"bei {notes['fussnoten']} Datensätzen und aus `text/Footnotes` "
        f"bei {notes['inlineFootnotes']} Datensätzen. {notes['both']} Datensätze "
        f"enthalten beide Quellenkanäle. Zusammen haben {notes['recordsWithNotes']} "
        f"Datensätze Fußnoten.", "",
        "| Buch | XML-Datensätze | Einzelne § | Sammelmarker | Mit Fußnoten | MVP | Abhängigkeit | Schnittstelle | Nur Quelle | Wegfallmarker | Hinweis |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for book in books:
        number = book["book"]
        title = book_names[number] if number == 0 else f"{number} · {book_names[number]}"
        lines.append("| " + " | ".join([title, *map(str, list(book.values())[1:])]) + " |")
    lines.extend(["", "## Verweise über die Gesetzesgrenze", "",
        "Die Verweise bleiben im Quellentext erhalten. § 1629 Abs. 3 Nr. 2 "
        "verweist auf § 269 FamFG. Art. 246a § 1 in § 312j Abs. 2 gehört zum "
        "EGBGB. Für die automatisierte Auflösung solcher Verweise braucht es die "
        "jeweilige Gesetzeskennung und den strukturellen Kontext.", ""])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    prepare = commands.add_parser("prepare", help="Struktur-TSV für Lean erzeugen")
    prepare.add_argument("inventory", type=Path)
    report = commands.add_parser("report", help="Prüfbericht als JSON und Markdown ausgeben")
    report.add_argument("inventory", type=Path)
    report.add_argument("checked", type=Path)
    report.add_argument("json", type=Path)
    report.add_argument("markdown", type=Path)
    args = parser.parse_args()

    try:
        source, archive, rows, bound_sections, notes = load_inventory()
        prepared = input_tsv(source, rows)
        if args.command == "prepare":
            args.inventory.write_bytes(prepared)
        else:
            if args.inventory.read_bytes() != prepared:
                raise ValueError("Die Eingabe-TSV weicht von der Neuausleitung aus XML und Manifest ab.")
            books, numbers = checked_summary(source, rows, args.checked)
            payload = {
                "schemaVersion": 1,
                "source": source,
                "directDownload": archive,
                "structuralCheck": {
                    "schema": CHECKED_SCHEMA,
                    "books": books,
                    "numbering": numbers,
                },
                "countsByKind": dict(Counter(row.kind for row in rows)),
                "countsByCoverage": dict(Counter(row.coverage for row in rows)),
                "countsBySourceStatus": dict(Counter(row.sourceStatus for row in rows)),
                "footnoteChannels": notes,
                "rows": [report_row(row, bound_sections) for row in rows],
            }
            markdown = render_markdown(source, archive, rows, books, numbers, notes, args.json, args.markdown)
            args.json.write_text(json.dumps(payload, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
            args.markdown.write_text(markdown, encoding="utf-8")
    except (OSError, ValueError, KeyError, ET.ParseError, BadZipFile) as error:
        print(str(error), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
