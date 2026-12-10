#!/usr/bin/env python3
"""Kartografie des gesamten Bundesrechts (gesetze-im-internet.de) und BGB-Abdeckungsübersicht.

Reine Übersichts- und Kartografiefunktion auf Basis von Python-3-Standardbibliothek ohne Änderung
an Normpaketen oder Berichtsdateien:

  python3 scripts/cartography.py --fetch [--input-xml PFAD]
  python3 scripts/cartography.py --render
  python3 scripts/cartography.py --check
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from dataclasses import dataclass
from datetime import datetime, timezone
import hashlib
import html
import json
from pathlib import Path
import re
import sys
import urllib.request
from xml.etree import ElementTree as ET

ROOT = Path(__file__).resolve().parent.parent
GII_TOC_URL = "https://www.gesetze-im-internet.de/gii-toc.xml"
DEFAULT_SNAPSHOT = ROOT / "sources" / "cartography" / "gii-toc-snapshot.json"
DEFAULT_BGB_REPORT = ROOT / "reports" / "bgb-pakete.json"
OUT_JSON = ROOT / "docs" / "rechtskartographie.json"
OUT_MD = ROOT / "docs" / "rechtskartographie.md"
OUT_SVG = ROOT / "docs" / "rechtskartographie.svg"


@dataclass(frozen=True)
class DomainRule:
    domain_id: str
    title: str
    color_hex: str
    exact_slugs: frozenset[str]
    pattern: re.Pattern[str]
    flagships: tuple[str, ...]


DOMAIN_RULES: tuple[DomainRule, ...] = (
    DomainRule(
        domain_id="zivilrecht",
        title="Zivil- & Privatrecht (BGB & Nebengesetze)",
        color_hex="#1d4ed8",
        exact_slugs=frozenset({"bgb", "bgbeg", "prodhaftg", "vvg_2008", "pflvg", "weg", "erbbaurg", "uklag", "agbg", "lpartg"}),
        pattern=re.compile(
            r"(bürgerlich|schuldrecht|sachenrecht|familien|erbrecht|mietrecht|wohnungseigentum|wohnungsfürsorge|"
            r"pacht|erbbaurecht|unterhalts|vaterschaft|adoption|betreuung|vormundschaft|personenstand|"
            r"namensrecht|schadenersatz|haftpflicht|produkthaft|pflichtversicherung|lebenspartnerschaft|"
            r"unterlassungsklagen|verbraucherkredit|pauschalreise|teilzeit-wohnrecht|stiftung|vereinsgesetz|eigentum)"
        ),
        flagships=("bgb", "bgbeg", "vvg_2008", "weg", "prodhaftg"),
    ),
    DomainRule(
        domain_id="verfahren_justiz",
        title="Verfahrens- & Gerichtsverfassungsrecht",
        color_hex="#0369a1",
        exact_slugs=frozenset({"zpo", "vwgo", "gvg", "stpo", "fgo", "sgg", "famfg", "inso", "rpflg", "rvg", "gkg", "jveg", "drigg", "zvg", "gbo"}),
        pattern=re.compile(
            r"(prozessordnung|gerichtsverfassung|familiensachen|verwaltungsgerichts|finanzgerichts|"
            r"sozialgerichts|arbeitsgerichts|freiwillige gerichtsbarkeit|insolvenz|zwangsversteiger|"
            r"zwangsvollstreck|gerichtsvollzieher|rechtspfleger|rechtsanwalts|notar|patentanwalt|"
            r"gerichtskosten|justizvergüt|kostenordnung|prozesskosten|beratungshilfe|schieds|"
            r"rechtshilfe|anerkennung und vollstreckung|zustellung|grundbuch|justiz|schlichtung)"
        ),
        flagships=("zpo", "vwgo", "gvg", "stpo", "fgo", "sgg", "famfg", "inso"),
    ),
    DomainRule(
        domain_id="straf_owi",
        title="Straf- & Ordnungswidrigkeitenrecht",
        color_hex="#be123c",
        exact_slugs=frozenset({"stgb", "owig_1968", "jgg", "vstgb", "stvollzg", "waffg_2002", "btmg_1981"}),
        pattern=re.compile(
            r"(strafgesetz|strafrecht|ordnungswidrigkeit|jugendgericht|strafvollzug|strafregister|"
            r"bundeszentralregister|waffengesetz|sprengstoff|betäubungsmittel|cannabis|"
            r"korruption|geldwäsche|sicherungsverwahr|bewährungs|gnaden|amnestie|auslieferung|straf)"
        ),
        flagships=("stgb", "owig_1968", "jgg", "vstgb", "waffg_2002"),
    ),
    DomainRule(
        domain_id="steuer_finanzen",
        title="Steuer-, Abgaben- & Finanzrecht",
        color_hex="#b45309",
        exact_slugs=frozenset({"ao_1977", "estg", "kstg", "ustg_1980", "gewstg", "erbstg", "grstg", "grestg", "fvg", "kredwg", "wphg", "zag_2018"}),
        pattern=re.compile(
            r"(abgabenordnung|steuer|einkommen|körperschaft|gewerbesteuer|umsatzsteuer|erbschaft|"
            r"grundsteuer|grunderwerb|verbrauchsteuer|verbrauchssteuer|energiesteuer|stromsteuer|tabak|alkohol|branntwein|"
            r"kaffee|schaumwein|kraftfahrzeugsteuer|versicherungsteuer|rennwetten|lotterie|"
            r"zoll|einfuhr|finanzausgleich|haushalt|bundesschulden|münz|goldmünze|"
            r"währung|d-mark|bundesbank|kreditwesen|zahlungsdienst|wertpapier|börse|finanzdienst|"
            r"finanzmarkt|bankwesen|einlagensicher|bauspar|hypotheken|pfandbrief|vermögens|"
            r"eigenheimzulage|investitionszulage|subvention|zuwendung|finanzverwaltung|bundesfinanz)"
        ),
        flagships=("ao_1977", "estg", "kstg", "ustg_1980", "kredwg"),
    ),
    DomainRule(
        domain_id="arbeit_soziales",
        title="Arbeits- & Sozialrecht",
        color_hex="#0f766e",
        exact_slugs=frozenset({"betrvg", "kschg", "tzbfg", "burlg", "entgfg", "arbzg", "milog", "muschg_2018", "begg"}),
        pattern=re.compile(
            r"(sozialgesetzbuch|^sgb_|arbeits|arbeitsschutz|kündigungsschutz|mindestlohn|"
            r"betriebsverfassung|tarifvertrag|mitbestimmung|mutterschutz|elterngeld|kindergeld|unterhaltsvorschuss|"
            r"entgeltfortzahlung|urlaub|teilzeit|befrist|leiharbeit|ausbild|berufsbild|meister|fortbild|"
            r"renten|rente|alterssicherung|krankenversicherung|pflegeversicherung|unfallversicherung|"
            r"arbeitsförderung|grundsicherung|sozialhilfe|soziale entschädigung|schwerbehindert|rehabilitation|"
            r"künstlersozial|altersversorg|pflegezeit|infektionsschutz|krankenhaus|arznei|apothek|"
            r"medizin|ärzt|zahnärzt|psychotherap|hebamme|pflegeberuf|tierarzt|schwerbeschädigt|kriegsopfer|versorgungs)"
        ),
        flagships=("sgb_1", "sgb_5", "betrvg", "kschg", "arbzg"),
    ),
    DomainRule(
        domain_id="umwelt_energie_verkehr",
        title="Umwelt-, Energie-, Infrastruktur- & Verkehrsrecht",
        color_hex="#047857",
        exact_slugs=frozenset({"bimschg", "uig_2005", "uiggebv", "stvo_2013", "stvg", "stvzo_2012", "tkg_2021", "enwg_2005", "eeg_2014", "krwg"}),
        pattern=re.compile(
            r"(umwelt|immissions|fluglärm|naturschutz|wasser|abwasser|abfall|kreislaufwirtschaft|"
            r"verpackung|chemikalien|pflanzenschutz|dünge|tierschutz|tierseuchen|forst|wald|jagd|fischerei|"
            r"klima|treibhausgas|emissions|energie|elektrizität|strom|gas|erneuerbar|wärme|"
            r"kernenergie|atom|strahlenschutz|bergbau|lagerstätte|"
            r"verkehr|straßen|kraftfahr|führerschein|fahrerlaubnis|zulassung|fahrzeug|bußgeldkatalog|"
            r"eisenbahn|schienen|personenbeförderung|güterkraft|luftfahrt|luftbodv|luftverkehr|drohne|"
            r"seeschiff|binnenschiff|schiff|maritim|wasserstraße|autobahn|fernstraße|maut|"
            r"telekommunikation|postgesetz|postdienst|digital|frequenz|weltraum)"
        ),
        flagships=("bimschg", "uig_2005", "stvo_2013", "tkg_2021", "enwg_2005"),
    ),
    DomainRule(
        domain_id="wirtschaft_handel",
        title="Wirtschafts-, Handels-, Gesellschafts- & Verbraucherrecht",
        color_hex="#4338ca",
        exact_slugs=frozenset({"hgb", "aktg", "gmbhg", "uwg_2004", "gwb", "gewo", "patg", "markeng", "urhg", "vig", "viggebv_2012"}),
        pattern=re.compile(
            r"(handelsgesetz|aktien|gmbh|genossenschaft|partnerschaft|umwandlung|firma|kaufmann|"
            r"rechnungslegung|bilanz|wirtschaftsprüf|handelsregister|gewerbeordnung|handwerk|"
            r"gaststätten|wettbewerb|kartell|unlauteren|preisangaben|verbraucherinformation|"
            r"markenrecht|patent|gebrauchsmuster|designgesetz|urheber|verlagsrecht|geschäftsgeheimnis|"
            r"außenwirtschaft|export|rohstoff|lebensmittel|futtermittel|wein|bier|milch|fleisch|schlacht|"
            r"landwirtschaft|agrar|saatgut|marktorganisation|eich|messwesen|produktsicherheit|normung|akkreditier|"
            r"wirtschaft|berg|handel|versicherungsaufsicht|brennerei)"
        ),
        flagships=("hgb", "aktg", "gmbhg", "uwg_2004", "vig"),
    ),
    DomainRule(
        domain_id="verfassungs_verwaltungsrecht",
        title="Öffentliches Recht, Verfassung & Verwaltung",
        color_hex="#7c3aed",
        exact_slugs=frozenset({"gg", "vwvfg", "ifg", "ifggebv", "bmeldd_v_1_2015", "bdsg_2018"}),
        pattern=re.compile(
            r"(grundgesetz|verfassung|bundestag|bundesrat|bundespräsident|parlament|abgeordneten|wahlgesetz|wahlordnung|partei|"
            r"informationsfreiheit|informationszugang|verwalt|entschädigung|lastenausgleich|rückerstatt|wiedergutmach|"
            r"beamt|besoldung|disziplinar|richtergesetz|soldat|wehr|zivildienst|truppen|"
            r"pass|personalausweis|melde|aufenthalt|asyl|staatsangehörig|vertrieben|"
            r"datenschutz|statisti|mikrozensus|volkszähl|hoheits|orden|feiertag|"
            r"polizei|kriminal|nachrichtendienst|geheim|sicherheitsüberprüf|"
            r"kommunal|gemeinde|raumordnung|baugesetz|städtebau|baunutz|wohngeld|"
            r"hochschul|bildung|schul|wissenschaft|forschung|kultur|denkmal|archiv|rundfunk|medien|"
            r"europäisch|völkerrecht|abkommen|übereinkommen|konsular|ausländ|botschaft)"
        ),
        flagships=("gg", "vwvfg", "ifg", "bdsg_2018"),
    ),
)

OTHER_DOMAIN = ("sonstiges", "Sonstiges Bundesrecht & Organisationserlasse", "#64748b")


def extract_slug(link: str) -> str:
    """Extrahiert ausschließlich das Rechtsaktskürzel (Slug) aus der GiI-URL.

    Beispiel: ``http://www.gesetze-im-internet.de/bgb/xml.zip`` -> ``bgb``.
    Verhindert Fehlklassifikationen durch den Hostnamen ``gesetze-im-internet.de``.
    """
    cleaned = link.strip().rstrip("/")
    parts = [p for p in cleaned.split("/") if p]
    if len(parts) >= 2 and parts[-1].lower().endswith(".xml") or (len(parts) >= 2 and parts[-1].lower() == "xml.zip"):
        return parts[-2]
    if "://" in cleaned and len(parts) >= 4:
        return parts[-2]
    return parts[-1] if parts else ""


def parse_gii_toc_xml(raw_xml: bytes) -> list[dict[str, str]]:
    """Parst das Inhaltsverzeichnis ``gii-toc.xml`` deterministisch und sortiert."""
    root = ET.fromstring(raw_xml)
    entries: list[dict[str, str]] = []
    for item in root.findall(".//item"):
        title = " ".join(((item.findtext("title") or "").strip()).split())
        link = (item.findtext("link") or "").strip()
        if not title or not link:
            continue
        entries.append({
            "slug": extract_slug(link),
            "title": title,
            "link": link,
        })
    entries.sort(key=lambda e: (e["slug"].lower(), e["title"], e["link"]))
    return entries


def classify_act(title: str, slug: str) -> str:
    """Ordnet einen Bundesrechtsakt über exakte Flaggschiff-Kürzel und Stammwort-Muster zu."""
    t_low = title.lower()
    s_low = slug.lower()
    for rule in DOMAIN_RULES:
        if s_low in rule.exact_slugs:
            return rule.domain_id
    for rule in DOMAIN_RULES:
        if rule.pattern.search(t_low) or rule.pattern.search(s_low):
            return rule.domain_id
    return OTHER_DOMAIN[0]


def fetch_snapshot(input_xml: Path | None, out_path: Path = DEFAULT_SNAPSHOT, fetched_date: str | None = None) -> dict:
    if input_xml is not None:
        raw = input_xml.read_bytes()
    else:
        req = urllib.request.Request(GII_TOC_URL, headers={"User-Agent": "lean4germanlaw-cartography/1.0"})
        with urllib.request.urlopen(req, timeout=60) as resp:
            raw = resp.read()
    acts = parse_gii_toc_xml(raw)
    snap = {
        "schemaVersion": 1,
        "sourceUrl": GII_TOC_URL,
        "fetchedDate": fetched_date or datetime.now(timezone.utc).strftime("%Y-%m-%d"),
        "xmlSha256": hashlib.sha256(raw).hexdigest(),
        "totalActs": len(acts),
        "acts": acts,
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(snap, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return snap


def build_summary(snapshot_data: dict, bgb_report: dict) -> dict:
    by_domain: dict[str, list[dict[str, str]]] = defaultdict(list)
    for act in snapshot_data["acts"]:
        by_domain[classify_act(act["title"], act["slug"])].append(act)

    meta = {r.domain_id: (r.title, r.color_hex, r.flagships) for r in DOMAIN_RULES}
    meta[OTHER_DOMAIN[0]] = (OTHER_DOMAIN[1], OTHER_DOMAIN[2], ())

    total_acts = int(snapshot_data["totalActs"])
    domains = []
    for did, acts in sorted(by_domain.items(), key=lambda kv: (-len(kv[1]), kv[0])):
        title, color_hex, flagships = meta[did]
        present = {a["slug"].lower(): a for a in acts}
        examples = [
            {"slug": present[fs]["slug"], "title": present[fs]["title"]}
            for fs in flagships
            if fs.lower() in present
        ]
        if not examples:
            examples = [{"slug": a["slug"], "title": a["title"]} for a in acts[:4]]
        domains.append({
            "id": did,
            "title": title,
            "colorHex": color_hex,
            "count": len(acts),
            "sharePercent": round(len(acts) * 100.0 / total_acts, 1) if total_acts else 0.0,
            "examples": examples,
        })

    bgb_books = []
    for b in bgb_report["books"]:
        src_count = int(b["paragraphsWithSourceText"])
        linked_count = int(b["paragraphsWithAnyLinkedRules"])
        bgb_books.append({
            "book": int(b["book"]),
            "title": b["title"],
            "paragraphsWithSourceText": src_count,
            "paragraphsWithAnyLinkedRules": linked_count,
            "paragraphsWithoutLinkedRules": int(b["paragraphsWithoutLinkedRules"]),
            "coveragePercent": round(linked_count * 100.0 / src_count, 1) if src_count else 0.0,
        })

    s = bgb_report["summary"]
    total_src = int(s["paragraphsWithSourceText"])
    total_linked = int(s["paragraphsWithAnyLinkedRules"])
    return {
        "schemaVersion": 1,
        "source": {
            "url": snapshot_data["sourceUrl"],
            "fetchedDate": snapshot_data["fetchedDate"],
            "xmlSha256": snapshot_data["xmlSha256"],
            "totalActs": total_acts,
        },
        "domains": domains,
        "formalizedCoverage": {
            "statute": "BGB",
            "normSet": bgb_report["normSet"],
            "paragraphsWithSourceText": total_src,
            "paragraphsWithAnyLinkedRules": total_linked,
            "paragraphsWithoutLinkedRules": int(s["paragraphsWithoutLinkedRules"]),
            "coveragePercent": round(total_linked * 100.0 / total_src, 1) if total_src else 0.0,
            "packages": len(bgb_report["packages"]),
            "modeledStatements": int(s["packageStatementsByStatus"]["modeled"]),
            "executedCases": int(s["executedCases"]),
            "books": bgb_books,
        },
    }


def _fmt_int(n: int) -> str:
    return f"{n:,}".replace(",", " ")


def render_svg(summary: dict) -> str:
    W, H = 1120, 790
    total_acts = summary["source"]["totalActs"]
    domains = summary["domains"]
    max_dom = max((d["count"] for d in domains), default=1)
    cov = summary["formalizedCoverage"]

    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" '
        f'role="img" aria-labelledby="title desc">',
        '  <title id="title">Rechtskartographie Deutschland: Bundesrecht (GiI) und BGB-Abdeckung in GermanLegalLean</title>',
        '  <desc id="desc">Übersicht über 6 153 Bundesgesetze und Rechtsverordnungen nach Rechtsgebieten sowie den Stand der BGB-Formalisierung.</desc>',
        f'  <rect x="0" y="0" width="{W}" height="{H}" fill="#ffffff"/>',
        '  <g font-family="ui-sans-serif, system-ui, -apple-system, Segoe UI, Roboto, Helvetica, Arial, sans-serif">',
        f'    <text x="36" y="42" font-size="22" font-weight="700" fill="#0f172a" text-anchor="start">'
        f'Rechtskartographie Deutschland: Bundesrecht (GiI) &amp; BGB-Formalisierung</text>',
        f'    <text x="36" y="66" font-size="13" font-weight="400" fill="#475569" text-anchor="start">'
        f'{html.escape(_fmt_int(total_acts))} erfasste Bundesnormakte im GiI-Inhaltsverzeichnis (Abruf {html.escape(summary["source"]["fetchedDate"])}) '
        f'und gepinnte BGB-Abdeckung in GermanLegalLean</text>',
        # Panel A
        '    <rect x="28" y="88" width="1064" height="404" rx="10" fill="#f8fafc" stroke="#cbd5e1" stroke-width="1"/>',
        f'    <text x="48" y="118" font-size="15" font-weight="700" fill="#0f172a" text-anchor="start">'
        f'1. Bestand des Bundesrechts auf gesetze-im-internet.de nach Rechtsgebieten (heuristisch)</text>',
    ]

    for i, d in enumerate(domains):
        row_y = 152 + i * 35
        bar_w = max(2, round(430 * d["count"] / max_dom))
        pct_str = f'{d["sharePercent"]:.1f}'.replace(".", ",")
        lines.append(
            f'    <text x="48" y="{row_y}" font-size="13" font-weight="500" fill="#1e293b" text-anchor="start">'
            f'{html.escape(d["title"])}</text>'
        )
        lines.append(
            f'    <rect x="492" y="{row_y - 13}" width="430" height="18" rx="4" fill="#e2e8f0"/>'
        )
        lines.append(
            f'    <rect x="492" y="{row_y - 13}" width="{bar_w}" height="18" rx="4" fill="{d["colorHex"]}"/>'
        )
        lines.append(
            f'    <text x="938" y="{row_y}" font-size="13" font-weight="600" fill="#0f172a" text-anchor="start">'
            f'{html.escape(_fmt_int(d["count"]))} ({pct_str} %)</text>'
        )

    sha_short = summary["source"]["xmlSha256"][:16]
    lines.extend([
        f'    <text x="48" y="476" font-size="11" font-weight="400" fill="#475569" text-anchor="start">'
        f'Quelle: gii-toc.xml (SHA-256: {html.escape(sha_short)}…) · Stichwort- und Kürzelklassifikation auf Titel und Slug</text>',
        # Panel B
        '    <rect x="28" y="512" width="1064" height="236" rx="10" fill="#f8fafc" stroke="#cbd5e1" stroke-width="1"/>',
        f'    <text x="48" y="542" font-size="15" font-weight="700" fill="#0f172a" text-anchor="start">'
        f'2. Formalisierte BGB-Abdeckung nach Büchern (Stand aus reports/bgb-pakete.json)</text>',
    ])

    for i, b in enumerate(cov["books"]):
        row_y = 574 + i * 29
        src_n = max(1, b["paragraphsWithSourceText"])
        bar_w = max(2, round(470 * b["paragraphsWithAnyLinkedRules"] / src_n))
        pct_str = f'{b["coveragePercent"]:.1f}'.replace(".", ",")
        bar_color = "#15803d" if b["paragraphsWithoutLinkedRules"] == 0 else "#1d4ed8"
        lines.append(
            f'    <text x="48" y="{row_y}" font-size="13" font-weight="500" fill="#1e293b" text-anchor="start">'
            f'Buch {b["book"]} · {html.escape(b["title"])}</text>'
        )
        lines.append(
            f'    <rect x="370" y="{row_y - 13}" width="470" height="16" rx="4" fill="#e2e8f0"/>'
        )
        lines.append(
            f'    <rect x="370" y="{row_y - 13}" width="{bar_w}" height="16" rx="4" fill="{bar_color}"/>'
        )
        lines.append(
            f'    <text x="856" y="{row_y}" font-size="13" font-weight="600" fill="#0f172a" text-anchor="start">'
            f'{b["paragraphsWithAnyLinkedRules"]} / {b["paragraphsWithSourceText"]} §§ ({pct_str} %)</text>'
        )

    cov_pct = f'{cov["coveragePercent"]:.1f}'.replace(".", ",")
    lines.extend([
        f'    <text x="48" y="730" font-size="12" font-weight="600" fill="#0f172a" text-anchor="start">'
        f'BGB gesamt: {_fmt_int(cov["paragraphsWithAnyLinkedRules"])} / {_fmt_int(cov["paragraphsWithSourceText"])} §§ ({cov_pct} %) · '
        f'{cov["packages"]} Normpakete · {_fmt_int(cov["modeledStatements"])} modellierte Aussagen · '
        f'{_fmt_int(cov["executedCases"])} Fälle (Stand {html.escape(cov["normSet"])})</text>',
        f'    <text x="28" y="772" font-size="11" font-weight="400" fill="#475569" text-anchor="start">'
        f'Nur Übersicht und Kartografie (scripts/cartography.py); keine Struktur- oder Belegänderung an Normpaketen.</text>',
        '  </g>',
        '</svg>',
    ])
    return "\n".join(lines) + "\n"


def render_markdown(summary: dict) -> str:
    src = summary["source"]
    cov = summary["formalizedCoverage"]
    cov_pct = f'{cov["coveragePercent"]:.1f}'.replace(".", ",")
    lines = [
        "# Rechtskartographie Deutschland: Bundesrecht & BGB-Abdeckung",
        "",
        f"Übersicht über das gepinnte Inhaltsverzeichnis von **gesetze-im-internet.de** (`gii-toc.xml`, "
        f"**{_fmt_int(src['totalActs'])}** Bundesgesetze und Rechtsverordnungen, Abruf `{src['fetchedDate']}`, "
        f"`SHA-256: {src['xmlSha256'][:16]}…`) sowie den aus [reports/bgb-pakete.json](../reports/bgb-pakete.json) "
        f"gelesenen Formalisierungsstand des BGB.",
        "",
        "![Rechtskartographie Deutschland](rechtskartographie.svg)",
        "",
        "## 1. Bundesrecht nach Rechtsgebieten (heuristische Klassifikation)",
        "",
        "Die Zuordnung erfolgt über exakte Flaggschiff-Kürzel (`slug` ohne Hostnamen) sowie deutsche "
        "Stammwort-Muster auf Titel und URL-Kürzel:",
        "",
        "| Rechtsgebiet | Anzahl | Anteil | Beispiele |",
        "|---|---:|---:|---|",
    ]
    for d in summary["domains"]:
        ex = ", ".join(f"`{e['slug']}`" for e in d["examples"])
        pct_str = f'{d["sharePercent"]:.1f} %'.replace(".", ",")
        lines.append(f"| {d['title']} | {_fmt_int(d['count'])} | {pct_str} | {ex} |")

    lines.extend([
        "",
        "## 2. BGB-Formalisierungsstand in `GermanLegalLean`",
        "",
        f"Stand `{cov['normSet']}`: **{_fmt_int(cov['paragraphsWithAnyLinkedRules'])} von "
        f"{_fmt_int(cov['paragraphsWithSourceText'])}** BGB-Paragraphen mit Normtext (**{cov_pct} %**) sind über "
        f"**{cov['packages']} Normpakete** mit **{_fmt_int(cov['modeledStatements'])}** modellierten Aussagen und "
        f"**{_fmt_int(cov['executedCases'])}** ausgeführten Fällen verknüpft.",
        "",
        "| Buch | Titel | Verknüpfte §§ | Gesamt §§ | Offen | Abdeckung |",
        "|---:|---|---:|---:|---:|---:|",
    ])
    for b in cov["books"]:
        pct_str = f'{b["coveragePercent"]:.1f} %'.replace(".", ",")
        lines.append(
            f"| {b['book']} | {b['title']} | {b['paragraphsWithAnyLinkedRules']} | "
            f"{b['paragraphsWithSourceText']} | {b['paragraphsWithoutLinkedRules']} | {pct_str} |"
        )

    lines.extend([
        "",
        "## 3. Aktualisierung und Prüfung",
        "",
        "Diese Kartografie ist eine reine Orientierungs- und Planungshilfe außerhalb des BGB-Beweissystems. "
        "Weitere Rechtsgebiete außerhalb des BGB werden im Repository erst erschlossen, wenn der Maintainer "
        "dafür eine Richtung vorgibt.",
        "",
        "```bash",
        "python3 scripts/cartography.py --fetch   # aktualisiert sources/cartography/gii-toc-snapshot.json",
        "python3 scripts/cartography.py --render  # erzeugt docs/rechtskartographie.{json,md,svg}",
        "python3 scripts/cartography.py --check   # prüft Synchronität & SVG-Geometrie",
        "python3 -m unittest scripts/test_cartography.py -v",
        "```",
    ])
    return "\n".join(lines) + "\n"


def _estimate_text_bbox(elem: ET.Element) -> tuple[float, float, float, float]:
    txt = "".join(elem.itertext()).strip()
    x = float(elem.attrib["x"])
    y = float(elem.attrib["y"])
    size = float(elem.attrib.get("font-size", "12"))
    anchor = elem.attrib.get("text-anchor", "start")
    width = max(1.0, len(txt) * size * 0.56)
    height = size * 1.1
    if anchor == "end":
        x0, x1 = x - width, x
    elif anchor == "middle":
        x0, x1 = x - width / 2.0, x + width / 2.0
    else:
        x0, x1 = x, x + width
    y0, y1 = y - size * 0.9, y + size * 0.2
    return (x0, y0, x1, y1)


def verify_svg_no_overlaps(svg_text: str) -> list[str]:
    """Prüft XML-Wohlgeformtheit und garantiert überlappungsfreie `<text>`-Boxen im SVG."""
    root = ET.fromstring(svg_text)
    boxes = []
    for elem in root.iter():
        if elem.tag.endswith("text"):
            txt = "".join(elem.itertext()).strip()
            if txt:
                boxes.append((txt, _estimate_text_bbox(elem)))
    overlaps: list[str] = []
    for i in range(len(boxes)):
        t1, (x0a, y0a, x1a, y1a) = boxes[i]
        for j in range(i + 1, len(boxes)):
            t2, (x0b, y0b, x1b, y1b) = boxes[j]
            if x0a < x1b and x1a > x0b and y0a < y1b and y1a > y0b:
                overlaps.append(f"{t1!r} <-> {t2!r}")
    return overlaps


def render_outputs(snapshot_path: Path = DEFAULT_SNAPSHOT, bgb_report_path: Path = DEFAULT_BGB_REPORT) -> tuple[str, str, str]:
    snapshot_data = json.loads(snapshot_path.read_text(encoding="utf-8"))
    bgb_report = json.loads(bgb_report_path.read_text(encoding="utf-8"))
    summary = build_summary(snapshot_data, bgb_report)
    json_text = json.dumps(summary, ensure_ascii=False, indent=2) + "\n"
    md_text = render_markdown(summary)
    svg_text = render_svg(summary)
    return json_text, md_text, svg_text


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Bundesrechts-Kartografie und BGB-Übersicht")
    ap.add_argument("--fetch", action="store_true", help="gii-toc.xml abrufen und Snapshot schreiben")
    ap.add_argument("--input-xml", type=Path, default=None, help="Lokale gii-toc.xml statt Netzabruf lesen")
    ap.add_argument("--fetched-date", type=str, default=None, help="Festes Datum JJJJ-MM-TT für Snapshot")
    ap.add_argument("--render", action="store_true", help="docs/rechtskartographie.{json,md,svg} erzeugen")
    ap.add_argument("--check", action="store_true", help="Synchronität und SVG-Überlappungsfreiheit prüfen")
    ap.add_argument("--snapshot", type=Path, default=DEFAULT_SNAPSHOT)
    ap.add_argument("--bgb-report", type=Path, default=DEFAULT_BGB_REPORT)
    args = ap.parse_args(argv)

    if not (args.fetch or args.render or args.check):
        ap.error("Mindestens eines von --fetch, --render oder --check angeben.")

    if args.fetch:
        snap = fetch_snapshot(args.input_xml, args.snapshot, args.fetched_date)
        print(f"Snapshot geschrieben: {snap['totalActs']} Akte ({args.snapshot.relative_to(ROOT)})")

    if args.render:
        json_text, md_text, svg_text = render_outputs(args.snapshot, args.bgb_report)
        OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
        OUT_JSON.write_text(json_text, encoding="utf-8")
        OUT_MD.write_text(md_text, encoding="utf-8")
        OUT_SVG.write_text(svg_text, encoding="utf-8")
        overlaps = verify_svg_no_overlaps(svg_text)
        if overlaps:
            print(f"SVG-Textüberlappung nach Render: {overlaps}", file=sys.stderr)
            return 1
        print("Kartografie erzeugt: docs/rechtskartographie.{json,md,svg}")

    if args.check:
        expected_json, expected_md, expected_svg = render_outputs(args.snapshot, args.bgb_report)
        targets = [
            (OUT_JSON, expected_json),
            (OUT_MD, expected_md),
            (OUT_SVG, expected_svg),
        ]
        bad = False
        for path, exp in targets:
            if not path.is_file():
                print(f"FEHLT: {path.relative_to(ROOT)}", file=sys.stderr)
                bad = True
            elif path.read_text(encoding="utf-8") != exp:
                print(f"ABWEICHUNG: {path.relative_to(ROOT)} ist nicht aktuell (--render ausführen)", file=sys.stderr)
                bad = True
        overlaps = verify_svg_no_overlaps(expected_svg)
        if overlaps:
            print(f"SVG-Textüberlappung erkannt: {overlaps}", file=sys.stderr)
            bad = True
        if bad:
            return 1
        print("OK: Kartografie aktuell und SVG überlappungsfrei")
    return 0


if __name__ == "__main__":
    sys.exit(main())
