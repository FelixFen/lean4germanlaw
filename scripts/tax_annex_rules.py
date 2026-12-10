"""Executable lookup branches for the four EStG annexes in the pinned XML."""

import re
from decimal import Decimal

from tax_provisions import passages
from tax_table_rules import range_test, table_rows


def support_funds(annex):
    rows = table_rows(annex.find(".//table"))
    assert rows[2] == ["1", "2", "3"]
    for prefix, age, male, female in rows[3:]:
        band = (prefix + " " + age).strip()
        band = "ab " + age.split()[0] if band.endswith(" und älter") else band.replace(" und ", " bis ")
        for sex, factor in [("männlich", male), ("weiblich", female)]:
            yield ("§ 4d", "Abs. 1 | das Deckungskapital für die laufenden Leistungen nach der dem Gesetz als Anlage 1 beigefügten Tabelle",
                   range_test("Erreichtes Lebensalter des Leistungsempfängers in Jahren", band)
                   + f" && Der Leistungsempfänger ist nach der Tabelle {sex}",
                   f"Das Deckungskapital der lebenslänglich laufenden Leistung beträgt das {factor}-Fache des Jahresbetrags.")


def agricultural_limits(annex):
    # A square metre is also sufficient for the smallest threshold (0,015 ha).
    rates, limits = map(table_rows, annex.iter("table"))
    (land, land_rate), (first, zero_rate), (additional, animal_rate) = rates
    assert "Hektar" in land and "ersten 25 Vieheinheiten" in first and "weiteren Vieheinheiten" in additional
    land_anchor = "Abs. 4 | Als Grundbetrag je Hektar der landwirtschaftlichen Nutzung"
    animal_anchor = "Abs. 4 | Als Zuschlag für Tierzucht und Tierhaltung"
    yield ("§ 13a", land_anchor, "Grundbetrag nach § 13a Absatz 4 ist zu ermitteln",
           f"Pro selbst bewirtschaftetem Hektar sind {land_rate} anzusetzen. Angefangene Hektar zählen anteilig.")
    for test, rate, scope in [("<= 2500", zero_rate, "Für den gesamten Tierbestand"),
                              ("> 2500", animal_rate, "Für den Anteil oberhalb von 25 Vieheinheiten")]:
        yield ("§ 13a", animal_anchor,
               "Gewinnermittlung nach § 13a ist anwendbar && Tierbestand in Hundertsteln einer Vieheinheit " + test,
               f"{scope} beträgt der Zuschlag {rate}. Bruchteile werden anteilig angesetzt.")
    expenses = next(p["text"] for node in annex.findall("textdaten/text/Content/P") for p in passages(node)
                    if p["path"] == ["3."] and "die Betriebsausgaben" in p["text"])
    percent = re.search(r"die Betriebsausgaben (\d+) Prozent der Betriebseinnahmen", expenses)[1]
    yield ("§ 13a", "Abs. 7 / 3. | abzüglich der pauschalen Betriebsausgaben nach Anlage 1a Nummer 3",
           "Durchschnittssatzgewinnermittlung erfasst gewerbliche Tätigkeiten, die der Land- und Forstwirtschaft zuzurechnen sind",
           f"Vom Betriebseinnahmenbetrag aus diesen Tätigkeiten sind {percent} Prozent als pauschale Betriebsausgaben abzuziehen.")
    assert limits[1] == ["1", "2", "3"]
    for name, eligibility, profit in limits[2:]:
        if name.startswith("Nutzungsteil Gemüsebau"):
            uses = ["Freilandgemüse", "Unterglasgemüse"]
        elif name.startswith("Nutzungsteil Blumen"):
            uses = ["Freilandzierpflanzen", "Unterglaszierpflanzen"]
        else:
            uses = [name]
        def amounts(cell):
            return re.findall(r"([0-9 ]+(?:,[0-9]+)?) (ha|kg Jahresfang|Völker|Mutterschafe)", cell)
        for use, (upper, unit), (lower, unit2) in zip(uses, amounts(eligibility), amounts(profit), strict=True):
            assert unit == unit2
            scale = 10000 if unit == "ha" else 1
            def to_units(value):
                return int(Decimal(value.replace(" ", "").replace(",", ".")) * scale)
            quantity = f"{use} im Wirtschaftsjahr in " + ("Quadratmetern" if unit == "ha" else unit)
            yield ("§ 13a", "Abs. 1 | die in Anlage 1a Nummer 2 Spalte 2 genannten Grenzen nicht überschreiten",
                   f"{quantity} > {to_units(upper)}",
                   f"{use} überschreitet die Grenze der Spalte 2 für die Gewinnermittlung nach Durchschnittssätzen. Der Wechselzeitpunkt richtet sich nach Absatz 1.")
            yield ("§ 13a", "Abs. 6 | Bei Sondernutzungen, die die in Anlage 1a Nummer 2 Spalte 3 genannten Grenzen überschreiten",
                   f"{quantity} > {to_units(lower)} && Gewinnermittlung nach § 13a ist anwendbar",
                   f"Für die Sondernutzung {use} ist ein Gewinn von 1.000 Euro anzusetzen.")


def legal_forms(label, text, annex_number):
    # The Irish and Cypriot paragraphs use quotation marks for the titles of
    # statutes as well as entity names. Keep these alternatives distinct.
    special = {
        (2, "a)"): ["SE nach Verordnung 2157/2001 und Richtlinie 2001/86/EG gegründet",
                    "SCE nach Verordnung 1435/2003 und Richtlinie 2003/72/EG gegründet"],
        (2, "h)"): ["Nach irischem Recht gegründete oder eingetragene Gesellschaft",
                    "Nach dem irischen Industrial and Provident Societies Act eingetragene Körperschaft",
                    "Nach dem irischen Building Societies Act gegründete building society",
                    "Irische trustee savings bank im Sinne des Trustee Savings Banks Act 1989"],
        (3, "g)"): ["Irische public company limited by shares or by guarantee",
                    "Irische private company limited by shares or by guarantee",
                    "Nach den irischen Industrial and Provident Societies Acts eingetragene Einrichtung",
                    "Nach den irischen Building Societies Acts eingetragene building society"],
        (3, "r)"): ["Nach zyprischem Gesellschaftsrecht als Gesellschaft bezeichnete Gesellschaft",
                    "Körperschaft des öffentlichen Rechts nach zyprischem Recht",
                    "Sonstige zyprische Körperschaft, die im Sinne der Einkommensteuergesetze als Gesellschaft gilt"],
    }
    if (annex_number, label) in special:
        yield from special[annex_number, label]
        return
    if "portugiesischen Rechts" in text:
        for form in ["Handelsgesellschaft", "Zivilrechtliche Handelsgesellschaft", "Genossenschaft", "Öffentliches Unternehmen"]:
            yield f"{form} portugiesischen Rechts"
        return
    if "mit der Bezeichnung" not in text:
        yield text.rstrip(";,")
        return
    jurisdiction, body = text.split(" mit der Bezeichnung", 1)
    if "zyprischen Rechts" in jurisdiction:
        yield "Gesellschaft zyprischen Rechts mit der Bezeichnung εταιρείες im Sinne der Einkommensteuergesetze"
        return
    # Only the quoted names in the enumeration are forms. A residual class
    # sometimes goes on to quote a tax name or a comparator's legal form.
    tail = re.search(r",? (?:sowie |und (?:andere |weitere |die öffentlich-rechtlichen )|,?öffentliche Unternehmen|die öffentlichen Industrie-)", body)
    forms, remainder = (body[:tail.start()], body[tail.start():]) if tail else (body, "")
    for name in re.findall("„([^“”]+)[“”]", forms):
        condition = jurisdiction + " mit der Bezeichnung " + name.strip()
        if "bulgarischen Rechts" in jurisdiction:
            condition += " && Die nach bulgarischem Recht gegründete Gesellschaft übt gewerbliche Tätigkeiten aus"
        if name == "sociétés civiles":
            condition += " && Die Gesellschaft unterliegt automatisch der französischen Körperschaftsteuer"
        yield condition
    if remainder:
        # Retain each country's conditions on unlisted companies and public
        # bodies, including the Danish ordinary company-tax calculation.
        for alternative in re.split(r" (?:und|sowie) andere (?=nach )", remainder.lstrip(", ")):
            fact = re.sub(r"^(?:(?:sowie|und) )?(?:(?:weitere|andere) )?", "", alternative).rstrip(",;")
            if fact:
                yield jurisdiction + " — " + fact


def companies(annex, annex_number):
    paragraph, form_anchor, tax_anchor = (
        ("§ 43b", "Abs. 2 | die in der Anlage 2 zu diesem Gesetz bezeichneten Voraussetzungen erfüllt",
         "Abs. 2 | die in der Anlage 2 zu diesem Gesetz bezeichneten Voraussetzungen erfüllt")
        if annex_number == 2 else
        ("§ 50g", "Abs. 3 | eine der in Anlage 3 Nummer 1 zu diesem Gesetz aufgeführten Rechtsformen aufweist",
         "Abs. 3 | einer der in Anlage 3 Nummer 2 zu diesem Gesetz aufgeführten Steuern unterliegt"))
    for node in annex.findall("textdaten/text/Content/P"):
        for passage in passages(node):
            path, text = passage["path"], passage["text"]
            if len(path) != 2:
                continue
            if path[0] == "1.":
                for condition in legal_forms(path[1], text, annex_number):
                    yield (paragraph, form_anchor, condition,
                           f"Die Rechtsform fällt unter Anlage {annex_number} Nr. 1 Buchstabe {path[1][:-1]}. Ansässigkeit und Besteuerung sind gesonderte Voraussetzungen.")
            elif path[-1] == "–":
                tax = text.rstrip(",.")
                condition = "Die Gesellschaft unterliegt der folgenden Steuer ohne Befreiung — " + tax
                if annex_number == 2:
                    condition += " && Für die Unterwerfung besteht keine Wahlmöglichkeit"
                yield (paragraph, tax_anchor, condition,
                       f"Die Steuer {tax} erfüllt das Steuermerkmal der Anlage {annex_number} Nr. {path[0].rstrip('.')}.")


def render_annexes(root):
    annexes = {n.findtext("metadaten/enbez"): n for n in root.findall("norm")}
    records = [("paragraph", "anchor", "conditions", "outcome"),
               *support_funds(annexes["Anlage 1"]), *agricultural_limits(annexes["Anlage 1a"]),
               *companies(annexes["Anlage 2"], 2), *companies(annexes["Anlage 3"], 3)]
    return "".join("\t".join(row) + "\n" for row in records)
