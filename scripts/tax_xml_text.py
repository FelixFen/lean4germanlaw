"""Read statutory XML text, enumeration paths and editorial sentence markers."""

import unicodedata


def normalize(text):
    return " ".join(unicodedata.normalize("NFC", text).split())


def matches_path(expected, path, position):
    """An optional final @position distinguishes repeated lists within one Absatz."""
    if expected and expected[-1].startswith("@"):
        return expected[:-1] == path and expected[-1] == f"@{position}"
    return expected == path


def passages(node):
    """Keep list items, tables and editorial sentence indices in source order.

    Sentence indices only describe explicit GiI markings. A fresh list item
    starts its own scope; a lead-in or a closing condition can sit outside it.
    """
    chunks = []
    buffer = []
    item_stack = []
    next_item = 0

    def flush(path, sentence):
        text = normalize("".join(buffer))
        buffer.clear()
        if text:
            chunks.append({"path": list(path), "itemIds": item_stack.copy(),
                           "sentenceMarker": sentence, "text": text})

    def walk(element, path, sentence):
        nonlocal next_item
        buffer.append(element.text or "")
        for child in element:
            tag = child.tag
            if tag == "SUP" and child.get("class") == "Rec":
                flush(path, sentence)
                sentence = child.text
            elif tag == "DL":
                flush(path, sentence)
                children = list(child)
                if len(children) % 2:
                    raise ValueError("Ungepaartes Gliederungselement im Gesetzes-XML")
                for label, item in zip(children[::2], children[1::2]):
                    if label.tag != "DT" or item.tag != "DD":
                        raise ValueError("Unbekannte Listenstruktur im Gesetzes-XML")
                    item_path = (*path, normalize("".join(label.itertext())))
                    next_item += 1
                    item_stack.append(next_item)
                    item_sentence = walk(item, item_path, None)
                    flush(item_path, item_sentence)
                    item_stack.pop()
                    buffer.append(item.tail or "")
            elif tag == "table":
                flush(path, sentence)
                for row_index, row in enumerate(child.iter("row"), 1):
                    for column, cell in enumerate(row.findall("entry"), 1):
                        address = (*path, f"Tabellenzeile {row_index}", f"Zelle {column}")
                        inner = walk(cell, address, None)
                        flush(address, inner)
            elif tag in {"FnR", "Footnote", "Footnotes"}:
                pass
            elif tag == "BR":
                buffer.append(" ")
            elif tag in {"SUP", "SUB"}:
                buffer.append(("^" if tag == "SUP" else "_") + "(" + "".join(child.itertext()) + ")")
            else:
                sentence = walk(child, path, sentence)
            buffer.append(child.tail or "")
        return sentence

    last = walk(node, (), None)
    flush((), last)
    # GiI includes one historical editorial note inside § 12 Abs. 2 UStG.
    for i, chunk in enumerate(chunks):
        if "-----" in chunk["text"]:
            chunk["text"] = chunk["text"].partition("-----")[0].rstrip()
            return chunks[:i + bool(chunk["text"])]
    return chunks
