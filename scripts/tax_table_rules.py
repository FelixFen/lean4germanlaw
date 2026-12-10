"""Translate specific statutory EStG tables, with their units, into executable branches."""

import re

from tax_paragraph_sources import fragments, normalize


def table_rows(table):
    return [[normalize("".join(fragments(cell)).replace("\0", " ")) for cell in row.findall("entry")]
            for row in table.iter("row")]


def range_test(key, band):
    if " bis " in band:
        lo, hi = band.split(" bis ")
        return f"{key} >= {int(lo)} && {key} <= {int(hi)}"
    if band.startswith("ab "):
        return f"{key} >= {int(band[3:])}"
    if band.startswith("bis "):
        return f"{key} <= {int(band[4:])}"
    return f"{key} = {int(band)}"


def table_rules(root):
    paragraphs = {n.findtext("metadaten/enbez"): n for n in root.findall("norm")}
    records = []

    def emit(number, anchor, conditions, outcome):
        records.append((number, anchor, conditions, outcome))

    def tables(number):
        return [table_rows(t) for t in paragraphs[number].findall("textdaten/text/Content/P//table")]

    # These are lookup results. The actual allowances have additional caps,
    # reductions and case-specific adjustments in the surrounding subsections.
    for number, key, heading, anchor in [
        ("§ 19", "Maßgebliches Kalenderjahr des Versorgungsbeginns", "Jahr des Versorgungsbeginns",
         "Abs. 2 | der Höchstbetrag des Versorgungsfreibetrags und der Zuschlag zum Versorgungsfreibetrag"),
        ("§ 24a", "Auf die Vollendung des 64. Lebensjahres folgendes Kalenderjahr",
         "Das auf die Vollendung des 64. Lebensjahres folgende Kalenderjahr",
         "der Höchstbetrag des Altersentlastungsbetrags sind der nachstehenden Tabelle zu entnehmen")]:
        data, = tables(number)
        if data[0][0] != heading:
            raise ValueError(f"{number}: unerwarteter Tabellenkopf {data[0]}")
        for year, rate, cap, *supplement in data[2:]:
            condition = range_test(key, year)
            if year.startswith("bis "):
                condition = f"{key} >= 1 && " + condition
            if number == "§ 19":
                extra, = supplement
                outcome = f"Die Tabelle zum Versorgungsfreibetrag ergibt {rate} Prozent, einen Höchstbetrag von {cap} Euro und einen Zuschlag von {extra} Euro vor individuellen Kürzungen."
            else:
                outcome = f"Die Tabelle zum Altersentlastungsbetrag ergibt {rate} Prozent und einen Höchstbetrag von {cap} Euro."
            emit(number, anchor, condition, outcome)

    pension, annuity = tables("§ 22")
    if pension[0][0] != "Jahr des Rentenbeginns" or annuity[0][-1] != "Ertragsanteil in %":
        raise ValueError("§ 22: unerwartete Rententabellen")
    key = "Maßgebliches Jahr des Rentenbeginns für die Tabelle nach § 22 Nr. 1 Satz 3 Buchstabe a Doppelbuchstabe aa"
    for first_year, first_rate, second_year, second_rate in pension[1:]:
        for year, rate in [(first_year, first_rate), (second_year, second_rate)]:
            # The XML says "ab 2006"; a distinct row specifies every following year.
            condition = range_test(key, "2006" if year == "ab 2006" else year)
            if year.startswith("bis "):
                condition = f"{key} >= 1 && " + condition
            emit("§ 22", "Jahr des Rentenbeginns und dem in diesem Jahr maßgebenden Prozentsatz",
                 condition, f"Der Tabellenwert für den Besteuerungsanteil beträgt {rate} Prozent.")
    for years, rate in annuity[1:]:
        key = "Bei Beginn der lebenslangen Leibrente vollendetes Lebensjahr für die Ertragsanteilstabelle"
        emit("§ 22", "Der Ertrag des Rentenrechts (Ertragsanteil) ist aus der nachstehenden Tabelle zu entnehmen",
             range_test(key, years), f"Der Tabellenwert für den Ertragsanteil beträgt {rate} Prozent.")

    disability, *_ = tables("§ 33b")
    key = "Für den Jahresbetrag maßgeblicher festgestellter dauernder Grad der Behinderung"
    for i, (grade, amount) in enumerate(disability):
        money = re.fullmatch(r"([0-9 ]+) Euro[,.]", amount)
        if not money:
            raise ValueError(f"§ 33b: unbekannte Betragsangabe {amount}")
        upper = int(disability[i + 1][0]) - 1 if i + 1 < len(disability) else 100
        emit("§ 33b", "Abs. 3 | Die Höhe des Pauschbetrags nach Satz 2 richtet sich nach dem dauernden Grad der Behinderung",
             range_test(key, f"{grade} bis {upper}") + " && !Die Person ist hilflos, blind oder taubblind",
             f"Der Tabellenbetrag des jährlichen Behinderten-Pauschbetrags beträgt {money[1]} Euro.")
    return records


def render_tables(root):
    lines = [("paragraph", "anchor", "conditions", "outcome"), *table_rules(root)]
    return "".join("\t".join(row) + "\n" for row in lines)
