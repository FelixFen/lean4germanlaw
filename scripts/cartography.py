#!/usr/bin/env python3
"""Kartografie des gesamten Bundesrechts (gesetze-im-internet.de) und Formalisierungsübersicht.

Reine Übersichts- und Kartografiefunktion auf Basis von Python-3-Standardbibliothek ohne Änderung
an Normpaketen oder Berichtsdateien (BGB, HGB, StGB sowie Steuerrecht: EStG, AO, UStG):

  python3 scripts/cartography.py --fetch [--input-xml PFAD]
  python3 scripts/cartography.py --render
  python3 scripts/cartography.py --check [--strict]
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
DEFAULT_HGB_REPORT = ROOT / "reports" / "hgb-pakete.json"
DEFAULT_STGB_REPORT = ROOT / "reports" / "stgb-pakete.json"
DEFAULT_TAX_INVENTORY = ROOT / "reports" / "steuerrecht-inventar.json"
OUT_JSON = ROOT / "docs" / "rechtskartographie.json"
OUT_MD = ROOT / "docs" / "rechtskartographie.md"
OUT_SVG = ROOT / "docs" / "rechtskartographie.svg"

STATUTE_META: dict[str, dict[str, str]] = {
    "BGB": {
        "domainId": "zivilrecht",
        "reportPath": "reports/bgb-pakete.json",
        "colorHex": "#1d4ed8",
        "unitSingular": "Buch",
        "unitPlural": "Büchern",
    },
    "HGB": {
        "domainId": "wirtschaft_handel",
        "reportPath": "reports/hgb-pakete.json",
        "colorHex": "#4338ca",
        "unitSingular": "Buch",
        "unitPlural": "Büchern",
    },
    "StGB": {
        "domainId": "straf_owi",
        "reportPath": "reports/stgb-pakete.json",
        "colorHex": "#be123c",
        "unitSingular": "Teil",
        "unitPlural": "Teilen",
    },
}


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


def _extract_package_statute_coverage(statute: str, report: dict) -> dict:
    meta = STATUTE_META.get(
        statute,
        {
            "domainId": "sonstiges",
            "reportPath": f"reports/{statute.lower()}-pakete.json",
            "colorHex": "#1d4ed8",
            "unitSingular": "Buch",
            "unitPlural": "Büchern",
        },
    )
    books = []
    for b in report["books"]:
        src_count = int(b["paragraphsWithSourceText"])
        linked_count = int(b["paragraphsWithAnyLinkedRules"])
        books.append({
            "book": int(b["book"]),
            "title": b["title"],
            "paragraphsWithSourceText": src_count,
            "paragraphsWithAnyLinkedRules": linked_count,
            "paragraphsWithoutLinkedRules": int(b["paragraphsWithoutLinkedRules"]),
            "coveragePercent": round(linked_count * 100.0 / src_count, 1) if src_count else 0.0,
        })

    s = report["summary"]
    total_src = int(s["paragraphsWithSourceText"])
    total_linked = int(s["paragraphsWithAnyLinkedRules"])
    return {
        "statute": statute,
        "domainId": meta["domainId"],
        "reportPath": meta["reportPath"],
        "normSet": report["normSet"],
        "paragraphsWithSourceText": total_src,
        "paragraphsWithAnyLinkedRules": total_linked,
        "paragraphsWithoutLinkedRules": int(s["paragraphsWithoutLinkedRules"]),
        "coveragePercent": round(total_linked * 100.0 / total_src, 1) if total_src else 0.0,
        "packages": len(report["packages"]),
        "modeledStatements": int(s["packageStatementsByStatus"]["modeled"]),
        "executedCases": int(s["executedCases"]),
        "books": books,
    }


def _extract_tax_coverage(tax_inventory: list[dict]) -> dict:
    laws = []
    for book in tax_inventory:
        records = book.get("records", [])
        paragraphs = [
            pc
            for rec in records
            for pc in rec.get("paragraphCoverage", [])
        ]
        paragraphs_total = len(paragraphs)
        paragraphs_with_rule_text = sum(1 for p in paragraphs if p.get("sourceStatus") == "Regeltext")
        paragraphs_with_linked_rules = sum(
            1 for p in paragraphs if p.get("sourceStatus") == "Regeltext" and int(p.get("ruleCount", 0)) > 0
        )
        paragraphs_status_only = paragraphs_total - paragraphs_with_rule_text
        executable_branches = sum(int(p.get("ruleCount", 0)) for p in paragraphs)

        units = [u for p in paragraphs for u in p.get("subsections", {}).values()]
        active_units = [u for u in units if u.get("status") == "Regeltext"]
        linked_units = sum(1 for u in active_units if u.get("rules"))
        repealed_units = len(units) - len(active_units)

        raw_wording = book.get("wordingCoverage", {})
        wording = {
            "passages": int(raw_wording.get("passages", 0)),
            "direct": int(raw_wording.get("direct", 0)),
            "listItems": int(raw_wording.get("listItems", 0)),
            "listItemsLinked": int(raw_wording.get("listItemsLinked", 0)),
            "exceptionWording": int(raw_wording.get("exceptionWording", 0)),
            "exceptionsDirect": int(raw_wording.get("exceptionsDirect", 0)),
            "annexes": int(raw_wording.get("annexes", 0)),
            "activeAnnexes": int(raw_wording.get("activeAnnexes", 0)),
        }

        laws.append({
            "statute": book["law"],
            "builddate": str(book["builddate"]),
            "xmlRecords": len(records),
            "paragraphsTotal": paragraphs_total,
            "paragraphsWithRuleText": paragraphs_with_rule_text,
            "paragraphsWithLinkedRules": paragraphs_with_linked_rules,
            "paragraphsStatusOnly": paragraphs_status_only,
            "paragraphCoveragePercent": (
                round(paragraphs_with_linked_rules * 100.0 / paragraphs_with_rule_text, 1)
                if paragraphs_with_rule_text
                else 0.0
            ),
            "activeUnits": len(active_units),
            "linkedUnits": linked_units,
            "repealedUnits": repealed_units,
            "unitCoveragePercent": (
                round(linked_units * 100.0 / len(active_units), 1)
                if active_units
                else 0.0
            ),
            "executableBranches": executable_branches,
            "packageClaims": len(book.get("claims", [])),
            "wordingCoverage": wording,
        })

    tot_xml_records = sum(x["xmlRecords"] for x in laws)
    tot_paragraphs_total = sum(x["paragraphsTotal"] for x in laws)
    tot_paragraphs_rule_text = sum(x["paragraphsWithRuleText"] for x in laws)
    tot_paragraphs_linked = sum(x["paragraphsWithLinkedRules"] for x in laws)
    tot_paragraphs_status_only = sum(x["paragraphsStatusOnly"] for x in laws)
    tot_active_units = sum(x["activeUnits"] for x in laws)
    tot_linked_units = sum(x["linkedUnits"] for x in laws)
    tot_repealed_units = sum(x["repealedUnits"] for x in laws)
    tot_branches = sum(x["executableBranches"] for x in laws)
    tot_claims = sum(x["packageClaims"] for x in laws)
    tot_passages = sum(x["wordingCoverage"]["passages"] for x in laws)
    tot_direct = sum(x["wordingCoverage"]["direct"] for x in laws)
    tot_list_items = sum(x["wordingCoverage"]["listItems"] for x in laws)
    tot_list_linked = sum(x["wordingCoverage"]["listItemsLinked"] for x in laws)
    tot_exc = sum(x["wordingCoverage"]["exceptionWording"] for x in laws)
    tot_exc_direct = sum(x["wordingCoverage"]["exceptionsDirect"] for x in laws)
    tot_annexes = sum(x["wordingCoverage"]["annexes"] for x in laws)
    tot_active_annexes = sum(x["wordingCoverage"]["activeAnnexes"] for x in laws)

    return {
        "domainId": "steuer_finanzen",
        "reportPath": "reports/steuerrecht-inventar.json",
        "methodology": "rule-branches-and-paragraph-units",
        "totals": {
            "xmlRecords": tot_xml_records,
            "paragraphsTotal": tot_paragraphs_total,
            "paragraphsWithRuleText": tot_paragraphs_rule_text,
            "paragraphsWithLinkedRules": tot_paragraphs_linked,
            "paragraphsStatusOnly": tot_paragraphs_status_only,
            "paragraphCoveragePercent": (
                round(tot_paragraphs_linked * 100.0 / tot_paragraphs_rule_text, 1)
                if tot_paragraphs_rule_text
                else 0.0
            ),
            "activeUnits": tot_active_units,
            "linkedUnits": tot_linked_units,
            "repealedUnits": tot_repealed_units,
            "unitCoveragePercent": (
                round(tot_linked_units * 100.0 / tot_active_units, 1)
                if tot_active_units
                else 0.0
            ),
            "executableBranches": tot_branches,
            "packageClaims": tot_claims,
            "passages": tot_passages,
            "directPassages": tot_direct,
            "listItems": tot_list_items,
            "listItemsLinked": tot_list_linked,
            "exceptionWording": tot_exc,
            "exceptionsDirect": tot_exc_direct,
            "annexes": tot_annexes,
            "activeAnnexes": tot_active_annexes,
        },
        "laws": laws,
    }


def build_summary(
    snapshot_data: dict,
    bgb_report: dict,
    *,
    hgb_report: dict | None = None,
    stgb_report: dict | None = None,
    tax_inventory: list[dict] | None = None,
) -> dict:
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

    bgb_cov = _extract_package_statute_coverage("BGB", bgb_report)
    package_statutes = [bgb_cov]
    if hgb_report is not None:
        package_statutes.append(_extract_package_statute_coverage("HGB", hgb_report))
    if stgb_report is not None:
        package_statutes.append(_extract_package_statute_coverage("StGB", stgb_report))

    tax_cov = _extract_tax_coverage(tax_inventory) if tax_inventory else None

    bgb_legacy = {
        "statute": bgb_cov["statute"],
        "normSet": bgb_cov["normSet"],
        "paragraphsWithSourceText": bgb_cov["paragraphsWithSourceText"],
        "paragraphsWithAnyLinkedRules": bgb_cov["paragraphsWithAnyLinkedRules"],
        "paragraphsWithoutLinkedRules": bgb_cov["paragraphsWithoutLinkedRules"],
        "coveragePercent": bgb_cov["coveragePercent"],
        "packages": bgb_cov["packages"],
        "modeledStatements": bgb_cov["modeledStatements"],
        "executedCases": bgb_cov["executedCases"],
        "books": bgb_cov["books"],
    }

    return {
        "schemaVersion": 2,
        "source": {
            "url": snapshot_data["sourceUrl"],
            "fetchedDate": snapshot_data["fetchedDate"],
            "xmlSha256": snapshot_data["xmlSha256"],
            "totalActs": total_acts,
        },
        "domains": domains,
        "formalizedCoverage": bgb_legacy,
        "packageStatutes": package_statutes,
        "taxStatutes": tax_cov,
    }


def _fmt_int(n: int) -> str:
    return f"{n:,}".replace(",", " ")


def _fmt_pct(pct: float) -> str:
    return f"{pct:.1f} %".replace(".", ",")


def _format_statute_list_label(package_statutes: list[dict], tax_statutes: dict | None) -> str:
    pkg_names = [p["statute"] for p in package_statutes]
    parts = list(pkg_names)
    if tax_statutes and tax_statutes.get("laws"):
        tax_names = ", ".join(law["statute"] for law in tax_statutes["laws"])
        parts.append(f"Steuerrecht: {tax_names}")
    return ", ".join(parts)


def _format_book_breakdown_line(statute_cov: dict) -> str:
    statute = statute_cov["statute"]
    unit = STATUTE_META.get(statute, {}).get("unitSingular", "Buch")
    books = statute_cov.get("books", [])
    if len(books) <= 2:
        items = [
            f'{unit} {b["book"]}: {b["title"]} ({b["paragraphsWithAnyLinkedRules"]}/{b["paragraphsWithSourceText"]})'
            for b in books
        ]
    else:
        items = [
            f'{unit} {b["book"]} ({b["paragraphsWithAnyLinkedRules"]}/{b["paragraphsWithSourceText"]})'
            for b in books
        ]
    items.append(f'Stand {statute_cov["normSet"]}')
    return " · ".join(items)


def render_svg(summary: dict) -> str:
    W = 1160
    total_acts = summary["source"]["totalActs"]
    domains = summary["domains"]
    max_dom = max((d["count"] for d in domains), default=1)
    package_statutes = summary.get("packageStatutes") or [summary["formalizedCoverage"]]
    tax_statutes = summary.get("taxStatutes")
    multi_pkg = len(package_statutes) > 1
    has_tax = bool(tax_statutes and tax_statutes.get("laws"))
    statute_label = _format_statute_list_label(package_statutes, tax_statutes)

    # Panel 1 geometry
    p1_y = 88
    p1_h = 404
    p2_y = p1_y + p1_h + 20  # 512

    if multi_pkg:
        p2_h = 56 + len(package_statutes) * 56
    else:
        bgb_cov = package_statutes[0]
        p2_h = 74 + len(bgb_cov["books"]) * 29 + 34

    cur_y = p2_y + p2_h
    if has_tax:
        p3_y = cur_y + 20
        tax_laws = tax_statutes["laws"]
        p3_h = 98 + len(tax_laws) * 36 + 8
        footer_y = p3_y + p3_h + 24
    else:
        p3_y = 0
        p3_h = 0
        footer_y = cur_y + 24

    H = footer_y + 20

    title_text = (
        "Rechtskartographie Deutschland: Bundesrecht (GiI) & Formalisierungsstand"
        if (multi_pkg or has_tax)
        else "Rechtskartographie Deutschland: Bundesrecht (GiI) & BGB-Formalisierung"
    )
    subtitle_text = (
        f'{_fmt_int(total_acts)} erfasste Bundesnormakte im GiI-Inhaltsverzeichnis '
        f'(Abruf {summary["source"]["fetchedDate"]}) und Formalisierungsstand ({statute_label})'
    )

    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" '
        f'role="img" aria-labelledby="title desc">',
        '  <title id="title">Rechtskartographie Deutschland: Bundesrecht (GiI) und Formalisierungsstand in GermanLegalLean</title>',
        f'  <desc id="desc">Übersicht über {html.escape(_fmt_int(total_acts))} Bundesgesetze und Rechtsverordnungen nach '
        f'Rechtsgebieten sowie den Formalisierungsstand in GermanLegalLean ({html.escape(statute_label)}).</desc>',
        f'  <rect x="0" y="0" width="{W}" height="{H}" fill="#ffffff"/>',
        '  <g font-family="ui-sans-serif, system-ui, -apple-system, Segoe UI, Roboto, Helvetica, Arial, sans-serif">',
        f'    <text x="36" y="42" font-size="22" font-weight="700" fill="#0f172a" text-anchor="start">'
        f'{html.escape(title_text)}</text>',
        f'    <text x="36" y="66" font-size="13" font-weight="400" fill="#475569" text-anchor="start">'
        f'{html.escape(subtitle_text)}</text>',
        # Panel 1: Federal acts by domain
        f'    <rect x="28" y="{p1_y}" width="1104" height="{p1_h}" rx="10" fill="#f8fafc" stroke="#cbd5e1" stroke-width="1"/>',
        f'    <text x="48" y="{p1_y + 30}" font-size="15" font-weight="700" fill="#0f172a" text-anchor="start">'
        f'1. Bestand des Bundesrechts auf gesetze-im-internet.de nach Rechtsgebieten (heuristisch)</text>',
    ]

    for i, d in enumerate(domains):
        row_y = p1_y + 64 + i * 35
        bar_w = max(2, round(440 * d["count"] / max_dom))
        pct_str = _fmt_pct(d["sharePercent"])
        lines.append(
            f'    <text x="48" y="{row_y}" font-size="13" font-weight="500" fill="#1e293b" text-anchor="start">'
            f'{html.escape(d["title"])}</text>'
        )
        lines.append(
            f'    <rect x="496" y="{row_y - 13}" width="440" height="18" rx="4" fill="#e2e8f0"/>'
        )
        lines.append(
            f'    <rect x="496" y="{row_y - 13}" width="{bar_w}" height="18" rx="4" fill="{d["colorHex"]}"/>'
        )
        lines.append(
            f'    <text x="952" y="{row_y}" font-size="13" font-weight="600" fill="#0f172a" text-anchor="start">'
            f'{html.escape(_fmt_int(d["count"]))} ({html.escape(pct_str)})</text>'
        )

    sha_short = summary["source"]["xmlSha256"][:16]
    lines.append(
        f'    <text x="48" y="{p1_y + p1_h - 16}" font-size="11" font-weight="400" fill="#475569" text-anchor="start">'
        f'Quelle: gii-toc.xml (SHA-256: {html.escape(sha_short)}…) · Stichwort- und Kürzelklassifikation auf Titel und Slug</text>'
    )

    # Panel 2: Package-based statutes (BGB, HGB, StGB)
    lines.append(
        f'    <rect x="28" y="{p2_y}" width="1104" height="{p2_h}" rx="10" fill="#f8fafc" stroke="#cbd5e1" stroke-width="1"/>'
    )
    if multi_pkg:
        pkg_names = ", ".join(p["statute"] for p in package_statutes)
        lines.append(
            f'    <text x="48" y="{p2_y + 30}" font-size="15" font-weight="700" fill="#0f172a" text-anchor="start">'
            f'2. Formalisierungsstand: Normpaket-Gesetze ({html.escape(pkg_names)} — Paragraphen mit Normtext)</text>'
        )
        for i, cov in enumerate(package_statutes):
            row_y = p2_y + 66 + i * 56
            src_n = max(1, cov["paragraphsWithSourceText"])
            bar_w = 0 if cov["paragraphsWithAnyLinkedRules"] == 0 else max(2, round(360 * cov["paragraphsWithAnyLinkedRules"] / src_n))
            pct_str = _fmt_pct(cov["coveragePercent"])
            base_color = STATUTE_META.get(cov["statute"], {}).get("colorHex", "#2563eb")
            is_complete = cov["paragraphsWithSourceText"] > 0 and cov["paragraphsWithoutLinkedRules"] == 0
            bar_color = "#16a34a" if is_complete else base_color
            metrics = (
                f'{_fmt_int(cov["paragraphsWithAnyLinkedRules"])} / {_fmt_int(cov["paragraphsWithSourceText"])} §§ '
                f'({pct_str}) · {_fmt_int(cov["packages"])} Pakete · '
                f'{_fmt_int(cov["modeledStatements"])} Aussagen · {_fmt_int(cov["executedCases"])} Fälle'
            )
            sub_line = _format_book_breakdown_line(cov)
            lines.append(
                f'    <text x="48" y="{row_y}" font-size="14" font-weight="700" fill="#0f172a" text-anchor="start">'
                f'{html.escape(cov["statute"])}</text>'
            )
            lines.append(
                f'    <rect x="130" y="{row_y - 13}" width="360" height="18" rx="4" fill="#e2e8f0"/>'
            )
            if bar_w > 0:
                lines.append(
                    f'    <rect x="130" y="{row_y - 13}" width="{bar_w}" height="18" rx="4" fill="{bar_color}"/>'
                )
            lines.append(
                f'    <text x="508" y="{row_y}" font-size="12.5" font-weight="600" fill="#0f172a" text-anchor="start">'
                f'{html.escape(metrics)}</text>'
            )
            lines.append(
                f'    <text x="130" y="{row_y + 20}" font-size="11" font-weight="400" fill="#475569" text-anchor="start">'
                f'{html.escape(sub_line)}</text>'
            )
    else:
        cov = package_statutes[0]
        lines.append(
            f'    <text x="48" y="{p2_y + 30}" font-size="15" font-weight="700" fill="#0f172a" text-anchor="start">'
            f'2. Formalisierte BGB-Abdeckung nach Büchern (Stand aus reports/bgb-pakete.json)</text>'
        )
        for i, b in enumerate(cov["books"]):
            row_y = p2_y + 62 + i * 29
            src_n = max(1, b["paragraphsWithSourceText"])
            bar_w = 0 if b["paragraphsWithAnyLinkedRules"] == 0 else max(2, round(470 * b["paragraphsWithAnyLinkedRules"] / src_n))
            pct_str = _fmt_pct(b["coveragePercent"])
            is_complete = b["paragraphsWithSourceText"] > 0 and b["paragraphsWithoutLinkedRules"] == 0
            bar_color = "#16a34a" if is_complete else "#2563eb"
            lines.append(
                f'    <text x="48" y="{row_y}" font-size="13" font-weight="500" fill="#1e293b" text-anchor="start">'
                f'Buch {b["book"]} · {html.escape(b["title"])}</text>'
            )
            lines.append(
                f'    <rect x="370" y="{row_y - 13}" width="470" height="16" rx="4" fill="#e2e8f0"/>'
            )
            if bar_w > 0:
                lines.append(
                    f'    <rect x="370" y="{row_y - 13}" width="{bar_w}" height="16" rx="4" fill="{bar_color}"/>'
                )
            lines.append(
                f'    <text x="856" y="{row_y}" font-size="13" font-weight="600" fill="#0f172a" text-anchor="start">'
                f'{b["paragraphsWithAnyLinkedRules"]} / {b["paragraphsWithSourceText"]} §§ ({html.escape(pct_str)})</text>'
            )
        cov_pct = _fmt_pct(cov["coveragePercent"])
        lines.append(
            f'    <text x="48" y="{p2_y + p2_h - 18}" font-size="12" font-weight="600" fill="#0f172a" text-anchor="start">'
            f'BGB gesamt: {html.escape(_fmt_int(cov["paragraphsWithAnyLinkedRules"]))} / '
            f'{html.escape(_fmt_int(cov["paragraphsWithSourceText"]))} §§ ({html.escape(cov_pct)}) · '
            f'{cov["packages"]} Normpakete · {html.escape(_fmt_int(cov["modeledStatements"]))} modellierte Aussagen · '
            f'{html.escape(_fmt_int(cov["executedCases"]))} Fälle (Stand {html.escape(cov["normSet"])})</text>'
        )

    # Panel 3: Tax law (EStG, AO, UStG) — distinct rule-branch & paragraph-unit methodology
    if has_tax:
        tot = tax_statutes["totals"]
        lines.extend([
            f'    <rect x="28" y="{p3_y}" width="1104" height="{p3_h}" rx="10" fill="#f8fafc" stroke="#cbd5e1" stroke-width="1"/>',
            f'    <text x="48" y="{p3_y + 30}" font-size="15" font-weight="700" fill="#0f172a" text-anchor="start">'
            f'3. Steuerrecht: Entscheidungszweige &amp; Absatzeinheiten (reports/steuerrecht-inventar.json)</text>',
            f'    <text x="48" y="{p3_y + 52}" font-size="11.5" font-weight="400" fill="#475569" text-anchor="start">'
            f'Getrennte Methodik zu Normpaketen: Balken &amp; % zeigen aktive Absatzeinheiten; zusätzlich §§ mit Regeltext &amp; Zweige</text>',
        ])
        for i, law in enumerate(tax_statutes["laws"]):
            row_y = p3_y + 86 + i * 36
            unit_den = max(1, law["activeUnits"])
            bar_w = 0 if law["linkedUnits"] == 0 else max(2, round(360 * law["linkedUnits"] / unit_den))
            unit_pct_str = _fmt_pct(law["unitCoveragePercent"])
            is_complete = law["activeUnits"] > 0 and law["linkedUnits"] >= law["activeUnits"]
            bar_color = "#16a34a" if is_complete else "#d97706"
            metrics = (
                f'{_fmt_int(law["linkedUnits"])} / {_fmt_int(law["activeUnits"])} Absätze ({unit_pct_str}) · '
                f'{_fmt_int(law["paragraphsWithLinkedRules"])} / {_fmt_int(law["paragraphsWithRuleText"])} §§ · '
                f'{_fmt_int(law["executableBranches"])} Zweige (Stand {law["builddate"]})'
            )
            lines.append(
                f'    <text x="48" y="{row_y}" font-size="13.5" font-weight="700" fill="#0f172a" text-anchor="start">'
                f'{html.escape(law["statute"])}</text>'
            )
            lines.append(
                f'    <rect x="130" y="{row_y - 13}" width="360" height="18" rx="4" fill="#e2e8f0"/>'
            )
            if bar_w > 0:
                lines.append(
                    f'    <rect x="130" y="{row_y - 13}" width="{bar_w}" height="18" rx="4" fill="{bar_color}"/>'
                )
            lines.append(
                f'    <text x="508" y="{row_y}" font-size="12" font-weight="600" fill="#0f172a" text-anchor="start">'
                f'{html.escape(metrics)}</text>'
            )
        tot_unit_pct = _fmt_pct(tot["unitCoveragePercent"])
        tot_para_pct = _fmt_pct(tot["paragraphCoveragePercent"])
        tax_total_line = (
            f'Steuerrecht gesamt: {_fmt_int(tot["linkedUnits"])} / {_fmt_int(tot["activeUnits"])} Absätze ({tot_unit_pct}) · '
            f'{_fmt_int(tot["paragraphsWithLinkedRules"])} / {_fmt_int(tot["paragraphsWithRuleText"])} §§ '
            f'({tot_para_pct}; +{_fmt_int(tot["paragraphsStatusOnly"])} Statusvermerke) · '
            f'{_fmt_int(tot["executableBranches"])} Zweige · {_fmt_int(tot["listItemsLinked"])} Listenelemente'
        )
        lines.append(
            f'    <text x="48" y="{p3_y + p3_h - 16}" font-size="12" font-weight="600" fill="#0f172a" text-anchor="start">'
            f'{html.escape(tax_total_line)}</text>'
        )

    footer_text = (
        f'Nur Übersicht und Kartografie (scripts/cartography.py); liest gepinnte Berichte ({statute_label}) unverändert.'
    )
    lines.extend([
        f'    <text x="28" y="{footer_y}" font-size="11" font-weight="400" fill="#475569" text-anchor="start">'
        f'{html.escape(footer_text)}</text>',
        '  </g>',
        '</svg>',
    ])
    return "\n".join(lines) + "\n"


def render_markdown(summary: dict) -> str:
    src = summary["source"]
    package_statutes = summary.get("packageStatutes") or [summary["formalizedCoverage"]]
    tax_statutes = summary.get("taxStatutes")
    has_multi_pkg = len(package_statutes) > 1
    has_tax = bool(tax_statutes and tax_statutes.get("laws"))
    statute_label = _format_statute_list_label(package_statutes, tax_statutes)

    heading = (
        "# Rechtskartographie Deutschland: Bundesrecht & Formalisierungsstand"
        if (has_multi_pkg or has_tax)
        else "# Rechtskartographie Deutschland: Bundesrecht & BGB-Abdeckung"
    )
    intro = (
        f"Übersicht über das gepinnte Inhaltsverzeichnis von **gesetze-im-internet.de** (`gii-toc.xml`, "
        f"**{_fmt_int(src['totalActs'])}** Bundesgesetze und Rechtsverordnungen, Abruf `{src['fetchedDate']}`, "
        f"`SHA-256: {src['xmlSha256'][:16]}…`) sowie den aus den maschinenlesbaren Berichten unter `reports/` "
        f"gelesenen Formalisierungsstand in `GermanLegalLean` (**{statute_label}**)."
    )

    lines = [
        heading,
        "",
        intro,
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
        pct_str = _fmt_pct(d["sharePercent"])
        lines.append(f"| {d['title']} | {_fmt_int(d['count'])} | {pct_str} | {ex} |")

    lines.extend([
        "",
        "## 2. Formalisierungsstand in `GermanLegalLean`",
        "",
    ])

    if has_multi_pkg or has_tax:
        bgb_cov = next((p for p in package_statutes if p["statute"] == "BGB"), package_statutes[0])
        if bgb_cov["paragraphsWithSourceText"] > 0 and bgb_cov["paragraphsWithoutLinkedRules"] == 0:
            bgb_phrase = "vollständig verknüpften **BGB**"
        else:
            bgb_phrase = f"zu {_fmt_pct(bgb_cov['coveragePercent'])} verknüpften **BGB**"
        other_pkgs = [p["statute"] for p in package_statutes if p["statute"] != "BGB"]
        pkg_names = ", ".join(f"**{p['statute']}**" for p in package_statutes)
        if has_tax:
            tax_list = [f"**{law['statute']}**" for law in tax_statutes["laws"]]
            tax_names = (
                ", ".join(tax_list[:-1]) + f" und {tax_list[-1]}"
                if len(tax_list) > 1
                else tax_list[0]
            )
            if other_pkgs:
                other_fmt = (
                    ", ".join(f"**{s}**" for s in other_pkgs[:-1]) + f" und **{other_pkgs[-1]}**"
                    if len(other_pkgs) > 1
                    else f"**{other_pkgs[0]}**"
                )
                lead = (
                    f"Neben dem {bgb_phrase} verfügt `lean4germanlaw` bereits über formale "
                    f"Lean-Modelle und geprüfte Berichte zu {other_fmt} sowie im **Steuerrecht** zu {tax_names}."
                )
            else:
                lead = (
                    f"Neben dem {bgb_phrase} verfügt `lean4germanlaw` bereits über formale "
                    f"Lean-Modelle und geprüfte Berichte im **Steuerrecht** zu {tax_names}."
                )
            lines.append(
                f"{lead} Da die **Normpaket-Gesetze** Paragraphen über Normpakete, modellierte Aussagen und "
                f"ausgeführte Paketfälle ausweisen, während das **Steuerrecht** Paragraphen und aktive "
                f"Absatzeinheiten über ausführbare Entscheidungszweige und Wortlautbelege inventarisiert, "
                f"werden beide Methodiken getrennt dargestellt."
            )
        else:
            lines.append(
                f"`lean4germanlaw` erfasst die Normpaket-Gesetze {pkg_names} mit verknüpften Paragraphen, "
                f"modellierten Aussagen und ausgeführten Fällen."
            )
        lines.extend([
            "",
            f"### 2.1 Normpaket-Gesetze ({', '.join(p['statute'] for p in package_statutes)})",
            "",
            "| Gesetz | Stand (`normSet`) | Verknüpfte §§ | Gesamt §§ | Offen | Abdeckung | Normpakete | Modellierte Aussagen | Ausgeführte Fälle | Bericht |",
            "|---|---|---:|---:|---:|---:|---:|---:|---:|---|",
        ])
        for cov in package_statutes:
            pct_str = _fmt_pct(cov["coveragePercent"])
            rel_report = cov.get("reportPath", f"reports/{cov['statute'].lower()}-pakete.json")
            report_name = Path(rel_report).name
            lines.append(
                f"| **{cov['statute']}** | `{cov['normSet']}` | {_fmt_int(cov['paragraphsWithAnyLinkedRules'])} | "
                f"{_fmt_int(cov['paragraphsWithSourceText'])} | {_fmt_int(cov['paragraphsWithoutLinkedRules'])} | "
                f"{pct_str} | {_fmt_int(cov['packages'])} | {_fmt_int(cov['modeledStatements'])} | "
                f"{_fmt_int(cov['executedCases'])} | [{report_name}](../{rel_report}) |"
            )

        for cov in package_statutes:
            meta = STATUTE_META.get(cov["statute"], {"unitSingular": "Buch", "unitPlural": "Büchern"})
            lines.extend([
                "",
                f"#### {cov['statute']} nach {meta['unitPlural']}",
                "",
                f"| {meta['unitSingular']} | Titel | Verknüpfte §§ | Gesamt §§ | Offen | Abdeckung |",
                "|---:|---|---:|---:|---:|---:|",
            ])
            for b in cov["books"]:
                pct_str = _fmt_pct(b["coveragePercent"])
                lines.append(
                    f"| {b['book']} | {b['title']} | {b['paragraphsWithAnyLinkedRules']} | "
                    f"{b['paragraphsWithSourceText']} | {b['paragraphsWithoutLinkedRules']} | {pct_str} |"
                )
    else:
        cov = package_statutes[0]
        cov_pct = _fmt_pct(cov["coveragePercent"])
        lines.extend([
            f"Stand `{cov['normSet']}`: **{_fmt_int(cov['paragraphsWithAnyLinkedRules'])} von "
            f"{_fmt_int(cov['paragraphsWithSourceText'])}** BGB-Paragraphen mit Normtext (**{cov_pct}**) sind über "
            f"**{cov['packages']} Normpakete** mit **{_fmt_int(cov['modeledStatements'])}** modellierten Aussagen und "
            f"**{_fmt_int(cov['executedCases'])}** ausgeführten Fällen verknüpft.",
            "",
            "| Buch | Titel | Verknüpfte §§ | Gesamt §§ | Offen | Abdeckung |",
            "|---:|---|---:|---:|---:|---:|",
        ])
        for b in cov["books"]:
            pct_str = _fmt_pct(b["coveragePercent"])
            lines.append(
                f"| {b['book']} | {b['title']} | {b['paragraphsWithAnyLinkedRules']} | "
                f"{b['paragraphsWithSourceText']} | {b['paragraphsWithoutLinkedRules']} | {pct_str} |"
            )

    if has_tax:
        tot = tax_statutes["totals"]
        p_pct = _fmt_pct(tot["paragraphCoveragePercent"])
        u_pct = _fmt_pct(tot["unitCoveragePercent"])
        law_names = ", ".join(law["statute"] for law in tax_statutes["laws"])
        lines.extend([
            "",
            f"### 2.2 Steuerrecht ({law_names} — Entscheidungszweige & Absatzeinheiten)",
            "",
            f"Aus [reports/steuerrecht-inventar.json](../reports/steuerrecht-inventar.json): "
            f"Über **{law_names}** hinweg sind **{_fmt_int(tot['paragraphsWithLinkedRules'])} von "
            f"{_fmt_int(tot['paragraphsWithRuleText'])}** Paragraphen mit Regeltext (**{p_pct}**; zusätzlich "
            f"**{_fmt_int(tot['paragraphsStatusOnly'])}** Statusvermerke, insgesamt "
            f"**{_fmt_int(tot['paragraphsTotal'])}** Paragraphennummern aus **{_fmt_int(tot['xmlRecords'])}** "
            f"XML-Datensätzen) sowie **{_fmt_int(tot['linkedUnits'])} von {_fmt_int(tot['activeUnits'])}** "
            f"aktiven Absätzen und unnummerierten Normtexten (**{u_pct}**; zusätzlich "
            f"**{_fmt_int(tot['repealedUnits'])}** weggefallene Absatzpositionen) mit "
            f"**{_fmt_int(tot['executableBranches'])}** ausführbaren Entscheidungszweigen verknüpft.",
            "",
            "| Gesetz | XML-Stand (`builddate`) | XML-Datensätze | §§ mit Regeltext (verknüpft / gesamt) | Statusvermerke | Aktive Absätze (verknüpft / gesamt) | Ausführbare Zweige | Listenelemente belegt |",
            "|---|---|---:|---:|---:|---:|---:|---:|",
        ])
        for law in tax_statutes["laws"]:
            lp_pct = _fmt_pct(law["paragraphCoveragePercent"])
            lu_pct = _fmt_pct(law["unitCoveragePercent"])
            wc = law["wordingCoverage"]
            lines.append(
                f"| **{law['statute']}** | `{law['builddate']}` | {_fmt_int(law['xmlRecords'])} | "
                f"{_fmt_int(law['paragraphsWithLinkedRules'])} / {_fmt_int(law['paragraphsWithRuleText'])} ({lp_pct}) | "
                f"{_fmt_int(law['paragraphsStatusOnly'])} | "
                f"{_fmt_int(law['linkedUnits'])} / {_fmt_int(law['activeUnits'])} ({lu_pct}) | "
                f"{_fmt_int(law['executableBranches'])} | "
                f"{_fmt_int(wc['listItemsLinked'])} / {_fmt_int(wc['listItems'])} |"
            )
        lines.append(
            f"| **Gesamt** | — | **{_fmt_int(tot['xmlRecords'])}** | "
            f"**{_fmt_int(tot['paragraphsWithLinkedRules'])} / {_fmt_int(tot['paragraphsWithRuleText'])} ({p_pct})** | "
            f"**{_fmt_int(tot['paragraphsStatusOnly'])}** | "
            f"**{_fmt_int(tot['linkedUnits'])} / {_fmt_int(tot['activeUnits'])} ({u_pct})** | "
            f"**{_fmt_int(tot['executableBranches'])}** | "
            f"**{_fmt_int(tot['listItemsLinked'])} / {_fmt_int(tot['listItems'])}** |"
        )

    lines.extend([
        "",
        "## 3. Aktualisierung und Prüfung",
        "",
        f"Diese Kartografie fasst den gepinnten Bundesrechtsbestand (`sources/cartography/gii-toc-snapshot.json`) "
        f"und die maschinenlesbaren Berichte zu **{statute_label}** rein lesend zusammen, ohne Normpakete oder "
        f"Berichtsdateien zu verändern.",
        "",
        "```bash",
        "python3 scripts/cartography.py --fetch          # aktualisiert sources/cartography/gii-toc-snapshot.json",
        "python3 scripts/cartography.py --render         # erzeugt docs/rechtskartographie.{json,md,svg}",
        "python3 scripts/cartography.py --check          # prüft Kern-Synchronität (GiI/BGB), Templates & SVG-Geometrie",
        "python3 scripts/cartography.py --check --strict # erzwingt zusätzlich volle Synchronität der Nicht-BGB-Berichte",
        "python3 -m unittest scripts/test_cartography.py -v",
        "```",
        "",
        "**Hinweis zu `--check` vs. `--check --strict`:** `--check` (Standard in PR-CI und wöchentlichem Cron) "
        "schlägt bei fehlenden/ungültigen Dateien, SVG-Überlappungen oder -Überläufen, Template-/"
        "Manipulationsabweichungen sowie bei Änderungen am GiI-Snapshot oder an `reports/bgb-pakete.json` "
        "mit Exit-Code `1` fehl. Haben sich außerhalb dieser Kernquellen ausschließlich optionale "
        "Nicht-BGB-Berichte (`HGB`, `StGB`, `Steuerrecht`) geändert, gibt `--check` einen `HINWEIS` zur "
        "Aktualisierung per `--render` aus und beendet sich mit Exit-Code `0`, sodass Fach-PRs und der "
        "wöchentliche Cron grün bleiben; `--check --strict` erzwingt dagegen auch für alle Nicht-BGB-Berichte "
        "volle Synchronität (Exit-Code `1` bei jeder Abweichung).",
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


SVG_PANEL_RIGHT = 1132.0
CANONICAL_PACKAGE_ORDER = ("BGB", "HGB", "StGB")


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


def verify_svg_bounds(svg_text: str, *, max_right: float | None = None) -> list[str]:
    """Prüft, dass alle `<text>`-Boxen innerhalb von Canvas und innerer Panelbreite liegen."""
    root = ET.fromstring(svg_text)
    width = float(root.attrib["width"])
    height = float(root.attrib["height"])
    if max_right is None:
        panel_rights = [
            float(elem.attrib["x"]) + float(elem.attrib["width"])
            for elem in root.iter()
            if elem.tag.endswith("rect")
            and elem.attrib.get("rx") == "10"
            and "x" in elem.attrib
            and "width" in elem.attrib
        ]
        right_limit = min(width, max(panel_rights)) if panel_rights else min(width, SVG_PANEL_RIGHT)
    else:
        right_limit = min(width, max_right)

    violations: list[str] = []
    for elem in root.iter():
        if elem.tag.endswith("text"):
            txt = "".join(elem.itertext()).strip()
            if not txt:
                continue
            x0, y0, x1, y1 = _estimate_text_bbox(elem)
            if x0 < 0.0:
                violations.append(f"Linksüberlauf ({x0:.1f} < 0.0): {txt!r}")
            if x1 > width:
                violations.append(f"Canvas-Rechtsüberlauf ({x1:.1f} > {width:.1f}): {txt!r}")
            elif x1 > right_limit:
                violations.append(f"Panel-Rechtsüberlauf ({x1:.1f} > {right_limit:.1f}): {txt!r}")
            if y0 < 0.0:
                violations.append(f"Obenüberlauf ({y0:.1f} < 0.0): {txt!r}")
            if y1 > height:
                violations.append(f"Untenüberlauf ({y1:.1f} > {height:.1f}): {txt!r}")
    return violations


def _is_non_neg_int(val: object) -> bool:
    return isinstance(val, int) and not isinstance(val, bool) and val >= 0


def _is_number(val: object) -> bool:
    return isinstance(val, (int, float)) and not isinstance(val, bool)


def _validate_summary_schema(summary: object) -> list[str]:
    """Validiert Schema- und Rechenintegrität einer eingecheckten Summary-Struktur."""
    errors: list[str] = []
    if not isinstance(summary, dict):
        return ["Wurzelobjekt ist kein JSON-Objekt"]

    expected_top_keys = {
        "schemaVersion",
        "source",
        "domains",
        "formalizedCoverage",
        "packageStatutes",
        "taxStatutes",
    }
    if set(summary.keys()) != expected_top_keys:
        errors.append(f"Unerwartete Top-Level-Schlüssel: {sorted(summary.keys())}")
        return errors

    pkg_statutes = summary["packageStatutes"]
    if not isinstance(pkg_statutes, list) or not pkg_statutes:
        errors.append("packageStatutes muss eine nicht-leere Liste sein")
    else:
        seen_order: list[str] = []
        pkg_keys = {
            "statute",
            "domainId",
            "reportPath",
            "normSet",
            "paragraphsWithSourceText",
            "paragraphsWithAnyLinkedRules",
            "paragraphsWithoutLinkedRules",
            "coveragePercent",
            "packages",
            "modeledStatements",
            "executedCases",
            "books",
        }
        book_keys = {
            "book",
            "title",
            "paragraphsWithSourceText",
            "paragraphsWithAnyLinkedRules",
            "paragraphsWithoutLinkedRules",
            "coveragePercent",
        }
        for idx, entry in enumerate(pkg_statutes):
            if not isinstance(entry, dict) or set(entry.keys()) != pkg_keys:
                errors.append(f"packageStatutes[{idx}] hat ungültiges Schema")
                continue
            statute = entry["statute"]
            if statute not in STATUTE_META:
                errors.append(f"Unbekanntes Normpaket-Gesetz: {statute!r}")
                continue
            seen_order.append(statute)
            meta = STATUTE_META[statute]
            if entry["domainId"] != meta["domainId"] or entry["reportPath"] != meta["reportPath"]:
                errors.append(f"Metadaten-Abweichung für {statute}")
            if not isinstance(entry["normSet"], str) or not entry["normSet"].strip():
                errors.append(f"Ungültiges normSet für {statute}")
            int_fields = (
                "paragraphsWithSourceText",
                "paragraphsWithAnyLinkedRules",
                "paragraphsWithoutLinkedRules",
                "packages",
                "modeledStatements",
                "executedCases",
            )
            if not all(_is_non_neg_int(entry[k]) for k in int_fields) or not _is_number(entry["coveragePercent"]):
                errors.append(f"Ungültige Kennzahltypen für {statute}")
                continue
            src_n = entry["paragraphsWithSourceText"]
            linked_n = entry["paragraphsWithAnyLinkedRules"]
            open_n = entry["paragraphsWithoutLinkedRules"]
            if linked_n + open_n != src_n:
                errors.append(f"Inkonsistente Paragraphensumme für {statute}")
            exp_pct = round(linked_n * 100.0 / src_n, 1) if src_n else 0.0
            if entry["coveragePercent"] != exp_pct:
                errors.append(f"Inkonsistente coveragePercent für {statute}")
            books = entry["books"]
            if not isinstance(books, list):
                errors.append(f"books für {statute} ist keine Liste")
                continue
            for b_idx, b in enumerate(books):
                if not isinstance(b, dict) or set(b.keys()) != book_keys:
                    errors.append(f"{statute}.books[{b_idx}] hat ungültiges Schema")
                    continue
                if (
                    not _is_non_neg_int(b["book"])
                    or not isinstance(b["title"], str)
                    or not _is_non_neg_int(b["paragraphsWithSourceText"])
                    or not _is_non_neg_int(b["paragraphsWithAnyLinkedRules"])
                    or not _is_non_neg_int(b["paragraphsWithoutLinkedRules"])
                    or not _is_number(b["coveragePercent"])
                ):
                    errors.append(f"{statute}.books[{b_idx}] hat ungültige Feldtypen")
                    continue
                b_src = b["paragraphsWithSourceText"]
                b_linked = b["paragraphsWithAnyLinkedRules"]
                b_open = b["paragraphsWithoutLinkedRules"]
                if b_linked + b_open != b_src:
                    errors.append(f"{statute}.books[{b_idx}] hat inkonsistente Paragraphensumme")
                b_pct = round(b_linked * 100.0 / b_src, 1) if b_src else 0.0
                if b["coveragePercent"] != b_pct:
                    errors.append(f"{statute}.books[{b_idx}] hat inkonsistente coveragePercent")
        canonical_subseq = [s for s in CANONICAL_PACKAGE_ORDER if s in seen_order]
        if not seen_order or seen_order[0] != "BGB" or len(seen_order) != len(set(seen_order)) or seen_order != canonical_subseq:
            errors.append(f"Ungültige Reihenfolge in packageStatutes: {seen_order}")

    tax = summary["taxStatutes"]
    if tax is not None:
        tax_keys = {"domainId", "reportPath", "methodology", "totals", "laws"}
        if not isinstance(tax, dict) or set(tax.keys()) != tax_keys:
            errors.append("taxStatutes hat ungültiges Schema")
            return errors
        if (
            tax["domainId"] != "steuer_finanzen"
            or tax["reportPath"] != "reports/steuerrecht-inventar.json"
            or tax["methodology"] != "rule-branches-and-paragraph-units"
        ):
            errors.append("taxStatutes-Metadaten sind ungültig")
        laws = tax["laws"]
        if not isinstance(laws, list) or not laws:
            errors.append("taxStatutes.laws muss eine nicht-leere Liste sein")
            return errors
        law_keys = {
            "statute",
            "builddate",
            "xmlRecords",
            "paragraphsTotal",
            "paragraphsWithRuleText",
            "paragraphsWithLinkedRules",
            "paragraphsStatusOnly",
            "paragraphCoveragePercent",
            "activeUnits",
            "linkedUnits",
            "repealedUnits",
            "unitCoveragePercent",
            "executableBranches",
            "packageClaims",
            "wordingCoverage",
        }
        wc_keys = {
            "passages",
            "direct",
            "listItems",
            "listItemsLinked",
            "exceptionWording",
            "exceptionsDirect",
            "annexes",
            "activeAnnexes",
        }
        valid_laws = True
        for idx, law in enumerate(laws):
            if not isinstance(law, dict) or set(law.keys()) != law_keys:
                errors.append(f"taxStatutes.laws[{idx}] hat ungültiges Schema")
                valid_laws = False
                continue
            if not isinstance(law["statute"], str) or not law["statute"].strip() or not isinstance(law["builddate"], str) or not law["builddate"].strip():
                errors.append(f"taxStatutes.laws[{idx}] hat ungültigen Namen oder builddate")
                valid_laws = False
                continue
            int_fields = (
                "xmlRecords",
                "paragraphsTotal",
                "paragraphsWithRuleText",
                "paragraphsWithLinkedRules",
                "paragraphsStatusOnly",
                "activeUnits",
                "linkedUnits",
                "repealedUnits",
                "executableBranches",
                "packageClaims",
            )
            wc = law["wordingCoverage"]
            if (
                not all(_is_non_neg_int(law[k]) for k in int_fields)
                or not _is_number(law["paragraphCoveragePercent"])
                or not _is_number(law["unitCoveragePercent"])
                or not isinstance(wc, dict)
                or set(wc.keys()) != wc_keys
                or not all(_is_non_neg_int(wc[k]) for k in wc_keys)
            ):
                errors.append(f"taxStatutes.laws[{idx}] hat ungültige Feldtypen")
                valid_laws = False
                continue
            if law["paragraphsWithRuleText"] + law["paragraphsStatusOnly"] != law["paragraphsTotal"]:
                errors.append(f"taxStatutes.laws[{idx}] hat inkonsistente Paragraphensumme")
                valid_laws = False
            if law["paragraphsWithLinkedRules"] > law["paragraphsWithRuleText"]:
                errors.append(f"taxStatutes.laws[{idx}] hat mehr verknüpfte als Regeltext-Paragraphen")
                valid_laws = False
            if law["linkedUnits"] > law["activeUnits"]:
                errors.append(f"taxStatutes.laws[{idx}] hat mehr verknüpfte als aktive Absätze")
                valid_laws = False
            exp_p_pct = round(law["paragraphsWithLinkedRules"] * 100.0 / law["paragraphsWithRuleText"], 1) if law["paragraphsWithRuleText"] else 0.0
            exp_u_pct = round(law["linkedUnits"] * 100.0 / law["activeUnits"], 1) if law["activeUnits"] else 0.0
            if law["paragraphCoveragePercent"] != exp_p_pct or law["unitCoveragePercent"] != exp_u_pct:
                errors.append(f"taxStatutes.laws[{idx}] hat inkonsistente Prozentwerte")
                valid_laws = False

        if valid_laws:
            tot_rule_text = sum(x["paragraphsWithRuleText"] for x in laws)
            tot_para_linked = sum(x["paragraphsWithLinkedRules"] for x in laws)
            tot_active = sum(x["activeUnits"] for x in laws)
            tot_linked = sum(x["linkedUnits"] for x in laws)
            expected_totals = {
                "xmlRecords": sum(x["xmlRecords"] for x in laws),
                "paragraphsTotal": sum(x["paragraphsTotal"] for x in laws),
                "paragraphsWithRuleText": tot_rule_text,
                "paragraphsWithLinkedRules": tot_para_linked,
                "paragraphsStatusOnly": sum(x["paragraphsStatusOnly"] for x in laws),
                "paragraphCoveragePercent": round(tot_para_linked * 100.0 / tot_rule_text, 1) if tot_rule_text else 0.0,
                "activeUnits": tot_active,
                "linkedUnits": tot_linked,
                "repealedUnits": sum(x["repealedUnits"] for x in laws),
                "unitCoveragePercent": round(tot_linked * 100.0 / tot_active, 1) if tot_active else 0.0,
                "executableBranches": sum(x["executableBranches"] for x in laws),
                "packageClaims": sum(x["packageClaims"] for x in laws),
                "passages": sum(x["wordingCoverage"]["passages"] for x in laws),
                "directPassages": sum(x["wordingCoverage"]["direct"] for x in laws),
                "listItems": sum(x["wordingCoverage"]["listItems"] for x in laws),
                "listItemsLinked": sum(x["wordingCoverage"]["listItemsLinked"] for x in laws),
                "exceptionWording": sum(x["wordingCoverage"]["exceptionWording"] for x in laws),
                "exceptionsDirect": sum(x["wordingCoverage"]["exceptionsDirect"] for x in laws),
                "annexes": sum(x["wordingCoverage"]["annexes"] for x in laws),
                "activeAnnexes": sum(x["wordingCoverage"]["activeAnnexes"] for x in laws),
            }
            if tax["totals"] != expected_totals:
                errors.append("taxStatutes.totals stimmt nicht mit Summe über laws überein")

    return errors


def _display_path(path: Path) -> str:
    try:
        return str(path.relative_to(ROOT))
    except ValueError:
        return str(path)


def _load_optional_json(path: Path | None):
    if path is None or not path.is_file():
        return None
    return json.loads(path.read_text(encoding="utf-8"))


def render_outputs(
    snapshot_path: Path = DEFAULT_SNAPSHOT,
    bgb_report_path: Path = DEFAULT_BGB_REPORT,
    *,
    hgb_report_path: Path | None = DEFAULT_HGB_REPORT,
    stgb_report_path: Path | None = DEFAULT_STGB_REPORT,
    tax_inventory_path: Path | None = DEFAULT_TAX_INVENTORY,
) -> tuple[str, str, str]:
    snapshot_data = json.loads(snapshot_path.read_text(encoding="utf-8"))
    bgb_report = json.loads(bgb_report_path.read_text(encoding="utf-8"))
    hgb_report = _load_optional_json(hgb_report_path)
    stgb_report = _load_optional_json(stgb_report_path)
    tax_inventory = _load_optional_json(tax_inventory_path)
    summary = build_summary(
        snapshot_data,
        bgb_report,
        hgb_report=hgb_report,
        stgb_report=stgb_report,
        tax_inventory=tax_inventory,
    )
    json_text = json.dumps(summary, ensure_ascii=False, indent=2) + "\n"
    md_text = render_markdown(summary)
    svg_text = render_svg(summary)
    return json_text, md_text, svg_text


def check_outputs(
    snapshot_path: Path = DEFAULT_SNAPSHOT,
    bgb_report_path: Path = DEFAULT_BGB_REPORT,
    *,
    hgb_report_path: Path | None = DEFAULT_HGB_REPORT,
    stgb_report_path: Path | None = DEFAULT_STGB_REPORT,
    tax_inventory_path: Path | None = DEFAULT_TAX_INVENTORY,
    out_json: Path = OUT_JSON,
    out_md: Path = OUT_MD,
    out_svg: Path = OUT_SVG,
    strict: bool = False,
) -> int:
    """Zweistufige Prüfung der Kartografie-Ausgaben (`--check` vs. `--check --strict`)."""
    bad = False

    # (a) Vorhandensein & Parsebarkeit der eingecheckten Ausgabedateien
    for path in (out_json, out_md, out_svg):
        if not path.is_file():
            print(f"FEHLT: {_display_path(path)}", file=sys.stderr)
            bad = True
    if bad:
        return 1

    actual_json_text = out_json.read_text(encoding="utf-8")
    actual_md_text = out_md.read_text(encoding="utf-8")
    actual_svg_text = out_svg.read_text(encoding="utf-8")

    try:
        actual_summary = json.loads(actual_json_text)
    except json.JSONDecodeError as exc:
        print(f"UNGÜLTIGES JSON: {_display_path(out_json)} ({exc})", file=sys.stderr)
        return 1
    if not isinstance(actual_summary, dict):
        print(f"UNGÜLTIGES JSON: {_display_path(out_json)} enthält kein JSON-Objekt", file=sys.stderr)
        return 1

    try:
        actual_overlaps = verify_svg_no_overlaps(actual_svg_text)
        actual_bounds = verify_svg_bounds(actual_svg_text)
    except (ET.ParseError, KeyError, ValueError) as exc:
        print(f"UNGÜLTIGES SVG/XML: {_display_path(out_svg)} ({exc})", file=sys.stderr)
        return 1

    # Frisch berechneter Soll-Zustand
    expected_json, expected_md, expected_svg = render_outputs(
        snapshot_path,
        bgb_report_path,
        hgb_report_path=hgb_report_path,
        stgb_report_path=stgb_report_path,
        tax_inventory_path=tax_inventory_path,
    )
    expected_summary = json.loads(expected_json)

    # (b) SVG-Geometrie (Überlappungen & Canvas-/Panel-Grenzen) für Bestand & Soll
    expected_overlaps = verify_svg_no_overlaps(expected_svg)
    expected_bounds = verify_svg_bounds(expected_svg)
    if actual_overlaps:
        print(f"SVG-Textüberlappung erkannt ({_display_path(out_svg)}): {actual_overlaps}", file=sys.stderr)
        bad = True
    if actual_bounds:
        print(f"SVG-Textgrenzen überschritten ({_display_path(out_svg)}): {actual_bounds}", file=sys.stderr)
        bad = True
    if expected_overlaps:
        print(f"SVG-Textüberlappung im aktuellen Render erkannt: {expected_overlaps}", file=sys.stderr)
        bad = True
    if expected_bounds:
        print(f"SVG-Textgrenzen im aktuellen Render überschritten: {expected_bounds}", file=sys.stderr)
        bad = True
    if bad:
        return 1

    # Exakte Übereinstimmung (Schnellpfad)
    if (
        actual_json_text == expected_json
        and actual_md_text == expected_md
        and actual_svg_text == expected_svg
    ):
        print("OK: Kartografie aktuell und SVG überlappungsfrei")
        return 0

    # Schema- und Formatierungsintegrität gegen stille Korruption / Manipulation
    schema_errors = _validate_summary_schema(actual_summary)
    if schema_errors:
        print(f"UNGÜLTIGES SCHEMA ({_display_path(out_json)}): {'; '.join(schema_errors)}", file=sys.stderr)
        bad = True
    else:
        canonical_actual_json = json.dumps(actual_summary, ensure_ascii=False, indent=2) + "\n"
        if actual_json_text != canonical_actual_json:
            print(
                f"ABWEICHUNG: {_display_path(out_json)} ist nicht kanonisch formatiert (--render ausführen)",
                file=sys.stderr,
            )
            bad = True

    # (c) Kern-Synchronität: schemaVersion, GiI-Snapshot (source & domains) und BGB (formalizedCoverage & packageStatutes[BGB])
    if actual_summary.get("schemaVersion") != expected_summary["schemaVersion"]:
        print(
            f"ABWEICHUNG: schemaVersion in {_display_path(out_json)} ist nicht aktuell (--render ausführen)",
            file=sys.stderr,
        )
        bad = True
    if actual_summary.get("source") != expected_summary["source"]:
        print(
            f"ABWEICHUNG: GiI-Snapshot (source) in {_display_path(out_json)} ist nicht aktuell (--render ausführen)",
            file=sys.stderr,
        )
        bad = True
    if actual_summary.get("domains") != expected_summary["domains"]:
        print(
            f"ABWEICHUNG: Rechtsgebietsklassifikation (domains) in {_display_path(out_json)} ist nicht aktuell (--render ausführen)",
            file=sys.stderr,
        )
        bad = True
    if actual_summary.get("formalizedCoverage") != expected_summary["formalizedCoverage"]:
        print(
            f"ABWEICHUNG: BGB-Abdeckung (formalizedCoverage) in {_display_path(out_json)} ist nicht aktuell (--render ausführen)",
            file=sys.stderr,
        )
        bad = True

    actual_pkgs = actual_summary.get("packageStatutes") if isinstance(actual_summary.get("packageStatutes"), list) else []
    expected_pkgs = expected_summary["packageStatutes"]
    actual_bgb = [p for p in actual_pkgs if isinstance(p, dict) and p.get("statute") == "BGB"]
    expected_bgb = [p for p in expected_pkgs if p.get("statute") == "BGB"]
    if len(actual_bgb) != 1 or actual_bgb != expected_bgb:
        print(
            f"ABWEICHUNG: BGB-Eintrag in packageStatutes ({_display_path(out_json)}) ist nicht aktuell (--render ausführen)",
            file=sys.stderr,
        )
        bad = True

    # (d) Template- und Manipulationsprüfung auf Basis der eingecheckten Summary
    if not schema_errors:
        if actual_md_text != render_markdown(actual_summary):
            print(
                f"ABWEICHUNG: {_display_path(out_md)} stimmt nicht mit aktuellem Template / {_display_path(out_json)} überein (--render ausführen)",
                file=sys.stderr,
            )
            bad = True
        if actual_svg_text != render_svg(actual_summary):
            print(
                f"ABWEICHUNG: {_display_path(out_svg)} stimmt nicht mit aktuellem Template / {_display_path(out_json)} überein (--render ausführen)",
                file=sys.stderr,
            )
            bad = True

    if bad:
        return 1

    # Optionale Nicht-BGB-Berichte (HGB, StGB, Steuerrecht) vergleichen
    actual_non_bgb = {p["statute"]: p for p in actual_pkgs if p["statute"] != "BGB"}
    expected_non_bgb = {p["statute"]: p for p in expected_pkgs if p["statute"] != "BGB"}
    drifted_optional: list[str] = []
    for statute in ("HGB", "StGB"):
        if actual_non_bgb.get(statute) != expected_non_bgb.get(statute):
            drifted_optional.append(f"{statute} ({STATUTE_META[statute]['reportPath']})")
    for statute in sorted((set(actual_non_bgb) | set(expected_non_bgb)) - {"HGB", "StGB"}):
        if actual_non_bgb.get(statute) != expected_non_bgb.get(statute):
            drifted_optional.append(statute)
    if actual_summary.get("taxStatutes") != expected_summary.get("taxStatutes"):
        drifted_optional.append("Steuerrecht (reports/steuerrecht-inventar.json)")

    if not drifted_optional:
        print(
            f"ABWEICHUNG: Unerwartete Strukturabweichung in {_display_path(out_json)} (--render ausführen)",
            file=sys.stderr,
        )
        return 1

    drifted_label = ", ".join(drifted_optional)
    if strict:
        print(
            f"ABWEICHUNG: Optionale Nicht-BGB-Berichte weichen ab: {drifted_label} (--render ausführen)",
            file=sys.stderr,
        )
        return 1

    print(
        f"HINWEIS: Optionale Nicht-BGB-Berichte weichen vom eingecheckten Stand ab: {drifted_label} — "
        f"zur Aktualisierung 'python3 scripts/cartography.py --render' ausführen."
    )
    return 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Bundesrechts-Kartografie und Formalisierungsübersicht")
    ap.add_argument("--fetch", action="store_true", help="gii-toc.xml abrufen und Snapshot schreiben")
    ap.add_argument("--input-xml", type=Path, default=None, help="Lokale gii-toc.xml statt Netzabruf lesen")
    ap.add_argument("--fetched-date", type=str, default=None, help="Festes Datum JJJJ-MM-TT für Snapshot")
    ap.add_argument("--render", action="store_true", help="docs/rechtskartographie.{json,md,svg} erzeugen")
    ap.add_argument("--check", action="store_true", help="Synchronität und SVG-Geometrie prüfen")
    ap.add_argument(
        "--strict",
        action="store_true",
        help="Nur mit --check: auch bei Abweichungen optionaler Nicht-BGB-Berichte mit Exit-Code 1 abbrechen",
    )
    ap.add_argument("--snapshot", type=Path, default=DEFAULT_SNAPSHOT)
    ap.add_argument("--bgb-report", type=Path, default=DEFAULT_BGB_REPORT)
    ap.add_argument("--hgb-report", type=Path, default=DEFAULT_HGB_REPORT)
    ap.add_argument("--stgb-report", type=Path, default=DEFAULT_STGB_REPORT)
    ap.add_argument("--tax-inventory", type=Path, default=DEFAULT_TAX_INVENTORY)
    ap.add_argument("--out-dir", type=Path, default=None, help="Zielverzeichnis für rechtskartographie.{json,md,svg}")
    args = ap.parse_args(argv)

    if not (args.fetch or args.render or args.check):
        ap.error("Mindestens eines von --fetch, --render oder --check angeben.")
    if args.strict and not args.check:
        ap.error("--strict kann nur zusammen mit --check verwendet werden.")

    if args.out_dir is not None:
        out_json = args.out_dir / "rechtskartographie.json"
        out_md = args.out_dir / "rechtskartographie.md"
        out_svg = args.out_dir / "rechtskartographie.svg"
    else:
        out_json, out_md, out_svg = OUT_JSON, OUT_MD, OUT_SVG

    if args.fetch:
        snap = fetch_snapshot(args.input_xml, args.snapshot, args.fetched_date)
        print(f"Snapshot geschrieben: {snap['totalActs']} Akte ({_display_path(args.snapshot)})")

    if args.render:
        json_text, md_text, svg_text = render_outputs(
            args.snapshot,
            args.bgb_report,
            hgb_report_path=args.hgb_report,
            stgb_report_path=args.stgb_report,
            tax_inventory_path=args.tax_inventory,
        )
        out_json.parent.mkdir(parents=True, exist_ok=True)
        out_json.write_text(json_text, encoding="utf-8")
        out_md.write_text(md_text, encoding="utf-8")
        out_svg.write_text(svg_text, encoding="utf-8")
        overlaps = verify_svg_no_overlaps(svg_text)
        bounds = verify_svg_bounds(svg_text)
        if overlaps:
            print(f"SVG-Textüberlappung nach Render: {overlaps}", file=sys.stderr)
            return 1
        if bounds:
            print(f"SVG-Textgrenzen nach Render überschritten: {bounds}", file=sys.stderr)
            return 1
        print(f"Kartografie erzeugt: {_display_path(out_json.parent)}/rechtskartographie.{{json,md,svg}}")

    if args.check:
        return check_outputs(
            args.snapshot,
            args.bgb_report,
            hgb_report_path=args.hgb_report,
            stgb_report_path=args.stgb_report,
            tax_inventory_path=args.tax_inventory,
            out_json=out_json,
            out_md=out_md,
            out_svg=out_svg,
            strict=args.strict,
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
