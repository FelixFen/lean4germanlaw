#!/usr/bin/env python3
"""Tests für scripts/cartography.py (Klassifikation, Multi-Gesetz-Berichte, Rendering, SVG-Geometrie)."""

import contextlib
import copy
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from xml.etree import ElementTree as ET

sys.path.insert(0, str(Path(__file__).resolve().parent))
import cartography as carto  # noqa: E402


SAMPLE_XML = b"""<?xml version="1.0" encoding="utf-8"?>
<items>
  <item>
    <title>Gesetz zur Regelung des Zugangs zu Informationen des Bundes</title>
    <link>http://www.gesetze-im-internet.de/ifg/xml.zip</link>
  </item>
  <item>
    <title>B\xc3\xbcrgerliches Gesetzbuch</title>
    <link>http://www.gesetze-im-internet.de/bgb/xml.zip</link>
  </item>
  <item>
    <title>Gesetz \xc3\xbcber den Abschluss einer Rahmenvereinbarung</title>
    <link>http://www.gesetze-im-internet.de/rahmenvbg/xml.zip</link>
  </item>
</items>
"""

SAMPLE_BGB_REPORT = {
    "normSet": "bgb-test-20261210",
    "summary": {
        "paragraphsWithSourceText": 10,
        "paragraphsWithAnyLinkedRules": 10,
        "paragraphsWithoutLinkedRules": 0,
        "packageStatementsByStatus": {"modeled": 42, "premise": 0, "open": 0},
        "executedCases": 128,
    },
    "packages": [{"id": "pkg-1"}, {"id": "pkg-2"}],
    "books": [
        {
            "book": 1,
            "title": "Allgemeiner Teil",
            "paragraphsWithSourceText": 10,
            "paragraphsWithAnyLinkedRules": 10,
            "paragraphsWithoutLinkedRules": 0,
        },
    ],
}

SAMPLE_HGB_REPORT = {
    "normSet": "hgb-test-20261210",
    "summary": {
        "paragraphsWithSourceText": 20,
        "paragraphsWithAnyLinkedRules": 5,
        "paragraphsWithoutLinkedRules": 15,
        "packageStatementsByStatus": {"modeled": 12, "premise": 0, "open": 0},
        "executedCases": 30,
    },
    "packages": [{"id": "hgb-pkg-1"}],
    "books": [
        {
            "book": 1,
            "title": "Handelsstand",
            "paragraphsWithSourceText": 20,
            "paragraphsWithAnyLinkedRules": 5,
            "paragraphsWithoutLinkedRules": 15,
        },
    ],
}

SAMPLE_STGB_REPORT = {
    "normSet": "stgb-test-20261210",
    "summary": {
        "paragraphsWithSourceText": 10,
        "paragraphsWithAnyLinkedRules": 2,
        "paragraphsWithoutLinkedRules": 8,
        "packageStatementsByStatus": {"modeled": 8, "premise": 0, "open": 0},
        "executedCases": 16,
    },
    "packages": [{"id": "stgb-pkg-1"}],
    "books": [
        {
            "book": 1,
            "title": "Allgemeiner Teil",
            "paragraphsWithSourceText": 4,
            "paragraphsWithAnyLinkedRules": 2,
            "paragraphsWithoutLinkedRules": 2,
        },
        {
            "book": 2,
            "title": "Besonderer Teil",
            "paragraphsWithSourceText": 6,
            "paragraphsWithAnyLinkedRules": 0,
            "paragraphsWithoutLinkedRules": 6,
        },
    ],
}

SAMPLE_TAX_INVENTORY = [
    {
        "law": "EStG",
        "builddate": "20261209215506",
        "claims": [{"id": "c1"}, {"id": "c2"}],
        "wordingCoverage": {
            "passages": 100,
            "direct": 90,
            "listItems": 20,
            "listItemsLinked": 20,
            "exceptionWording": 5,
            "exceptionsDirect": 5,
            "annexes": 1,
            "activeAnnexes": 1,
        },
        "records": [
            {
                "doknr": "BJNR1",
                "paragraphCoverage": [
                    {
                        "paragraph": "§ 1",
                        "sourceStatus": "Regeltext",
                        "ruleCount": 3,
                        "subsections": {
                            "Abs. 1": {"status": "Regeltext", "rules": [1, 2]},
                            "Abs. 2": {"status": "Regeltext", "rules": [3]},
                            "Abs. 3": {"status": "weggefallen", "rules": []},
                        },
                    },
                    {
                        "paragraph": "§ 2",
                        "sourceStatus": "Regeltext",
                        "ruleCount": 0,
                        "subsections": {
                            "unnummeriert": {"status": "Regeltext", "rules": []},
                        },
                    },
                    {
                        "paragraph": "§ 3",
                        "sourceStatus": "weggefallen",
                        "ruleCount": 0,
                        "subsections": {},
                    },
                ],
            }
        ],
    }
]


def _assert_svg_text_within_bounds(test_case: unittest.TestCase, svg_text: str) -> None:
    test_case.assertEqual(carto.verify_svg_bounds(svg_text), [])
    root = ET.fromstring(svg_text)
    width = float(root.attrib["width"])
    height = float(root.attrib["height"])
    panel_right = min(width, carto.SVG_PANEL_RIGHT)
    for elem in root.iter():
        if elem.tag.endswith("text"):
            txt = "".join(elem.itertext()).strip()
            if not txt:
                continue
            x0, y0, x1, y1 = carto._estimate_text_bbox(elem)
            test_case.assertGreaterEqual(x0, 0.0, f"Text ragt links heraus: {txt!r}")
            test_case.assertLessEqual(x1, width, f"Text ragt rechts aus Canvas ({x1:.1f} > {width}): {txt!r}")
            test_case.assertLessEqual(x1, panel_right, f"Text ragt rechts aus Panel ({x1:.1f} > {panel_right}): {txt!r}")
            test_case.assertGreaterEqual(y0, 0.0, f"Text ragt oben heraus: {txt!r}")
            test_case.assertLessEqual(y1, height, f"Text ragt unten heraus ({y1:.1f} > {height}): {txt!r}")


class CartographyTests(unittest.TestCase):
    def test_extract_slug_ignores_host(self):
        self.assertEqual(carto.extract_slug("http://www.gesetze-im-internet.de/bgb/xml.zip"), "bgb")
        self.assertEqual(carto.extract_slug("https://www.gesetze-im-internet.de/ao_1977/xml.zip"), "ao_1977")
        self.assertEqual(carto.extract_slug("http://www.gesetze-im-internet.de/bimschv_1_2010/xml.zip"), "bimschv_1_2010")
        # Das Wort „internet“ im Hostnamen darf keine Telekom-/Digital-Klassifikation auslösen:
        items = carto.parse_gii_toc_xml(SAMPLE_XML)
        by_slug = {e["slug"]: e["title"] for e in items}
        self.assertEqual(carto.classify_act(by_slug["rahmenvbg"], "rahmenvbg"), "sonstiges")

    def test_flagship_statutes(self):
        cases = [
            ("Bürgerliches Gesetzbuch", "bgb", "zivilrecht"),
            ("Handelsgesetzbuch", "hgb", "wirtschaft_handel"),
            ("Strafgesetzbuch", "stgb", "straf_owi"),
            ("Grundgesetz für die Bundesrepublik Deutschland", "gg", "verfassungs_verwaltungsrecht"),
            ("Verwaltungsverfahrensgesetz", "vwvfg", "verfassungs_verwaltungsrecht"),
            ("Verwaltungsgerichtsordnung", "vwgo", "verfahren_justiz"),
            ("Gesetz zur Regelung des Zugangs zu Informationen des Bundes", "ifg", "verfassungs_verwaltungsrecht"),
            ("Umweltinformationsgesetz", "uig_2005", "umwelt_energie_verkehr"),
            ("Gesetz zur Verbesserung der gesundheitsbezogenen Verbraucherinformation", "vig", "wirtschaft_handel"),
            ("Einkommensteuergesetz", "estg", "steuer_finanzen"),
            ("Abgabenordnung", "ao_1977", "steuer_finanzen"),
            ("Umsatzsteuergesetz", "ustg_1980", "steuer_finanzen"),
            ("Sozialgesetzbuch (SGB) Erstes Buch (I)", "sgb_1", "arbeit_soziales"),
            ("Zivilprozessordnung", "zpo", "verfahren_justiz"),
            ("Straßenverkehrs-Ordnung", "stvo_2013", "umwelt_energie_verkehr"),
            ("Telekommunikationsgesetz", "tkg_2021", "umwelt_energie_verkehr"),
            ("Gesetz zum Schutz vor schädlichen Umwelteinwirkungen durch Luftverunreinigungen", "bimschg", "umwelt_energie_verkehr"),
        ]
        for title, slug, expected in cases:
            with self.subTest(slug=slug):
                self.assertEqual(carto.classify_act(title, slug), expected)

    def test_german_formatting_and_tax_extraction(self):
        self.assertEqual(carto._fmt_int(0), "0")
        self.assertEqual(carto._fmt_int(2484), "2 484")
        self.assertEqual(carto._fmt_int(11072), "11 072")
        self.assertEqual(carto._fmt_pct(100.0), "100,0 %")
        self.assertEqual(carto._fmt_pct(12.8), "12,8 %")

        tax = carto._extract_tax_coverage(SAMPLE_TAX_INVENTORY)
        self.assertEqual(tax["methodology"], "rule-branches-and-paragraph-units")
        self.assertEqual(len(tax["laws"]), 1)
        estg = tax["laws"][0]
        self.assertEqual(estg["statute"], "EStG")
        self.assertEqual(estg["paragraphsTotal"], 3)
        self.assertEqual(estg["paragraphsWithRuleText"], 2)
        self.assertEqual(estg["paragraphsWithLinkedRules"], 1)
        self.assertEqual(estg["paragraphsStatusOnly"], 1)
        self.assertEqual(estg["paragraphCoveragePercent"], 50.0)
        self.assertEqual(estg["activeUnits"], 3)
        self.assertEqual(estg["linkedUnits"], 2)
        self.assertEqual(estg["repealedUnits"], 1)
        self.assertEqual(estg["unitCoveragePercent"], 66.7)
        self.assertEqual(estg["executableBranches"], 3)
        self.assertEqual(tax["totals"]["executableBranches"], 3)
        self.assertEqual(tax["totals"]["packageClaims"], 2)

    def test_bgb_only_fallback_without_extra_reports(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            xml_p = tmp_dir / "toc.xml"
            snap_p = tmp_dir / "snap.json"
            bgb_p = tmp_dir / "bgb.json"
            xml_p.write_bytes(SAMPLE_XML)
            snap = carto.fetch_snapshot(xml_p, snap_p, fetched_date="2026-12-10")
            bgb_p.write_text(json.dumps(SAMPLE_BGB_REPORT), encoding="utf-8")

            # Zwei-Argumente-Kompatibilität von build_summary:
            summary_direct = carto.build_summary(snap, SAMPLE_BGB_REPORT)
            self.assertEqual([p["statute"] for p in summary_direct["packageStatutes"]], ["BGB"])
            self.assertIsNone(summary_direct["taxStatutes"])
            self.assertEqual(summary_direct["formalizedCoverage"]["statute"], "BGB")

            # Fallback bei None sowie bei nicht existierenden Zusatzpfaden:
            for missing in (None, tmp_dir / "does-not-exist.json"):
                json_text, md_text, svg_text = carto.render_outputs(
                    snap_p,
                    bgb_p,
                    hgb_report_path=missing,
                    stgb_report_path=missing,
                    tax_inventory_path=missing,
                )
                parsed = json.loads(json_text)
                self.assertEqual([p["statute"] for p in parsed["packageStatutes"]], ["BGB"])
                self.assertIsNone(parsed["taxStatutes"])
                self.assertIn("bgb-test-20261210", md_text)
                self.assertNotIn("### 2.2 Steuerrecht", md_text)
                self.assertEqual(carto.verify_svg_no_overlaps(svg_text), [])
                _assert_svg_text_within_bounds(self, svg_text)

    def test_dynamic_bgb_wording_and_tax_svg_consistency(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            xml_p = tmp_dir / "toc.xml"
            snap_p = tmp_dir / "snap.json"
            xml_p.write_bytes(SAMPLE_XML)
            snap = carto.fetch_snapshot(xml_p, snap_p, fetched_date="2026-12-10")

            # Partielles BGB (8/10 = 80,0 %) + partielles Steuerrecht (Absätze 2/3 = 66,7 % vs. §§ 1/2 = 50,0 %)
            partial_bgb = copy.deepcopy(SAMPLE_BGB_REPORT)
            partial_bgb["summary"]["paragraphsWithAnyLinkedRules"] = 8
            partial_bgb["summary"]["paragraphsWithoutLinkedRules"] = 2
            partial_bgb["books"][0]["paragraphsWithAnyLinkedRules"] = 8
            partial_bgb["books"][0]["paragraphsWithoutLinkedRules"] = 2

            summary_partial = carto.build_summary(
                snap,
                partial_bgb,
                hgb_report=SAMPLE_HGB_REPORT,
                stgb_report=SAMPLE_STGB_REPORT,
                tax_inventory=SAMPLE_TAX_INVENTORY,
            )
            md_partial = carto.render_markdown(summary_partial)
            svg_partial = carto.render_svg(summary_partial)
            self.assertIn("zu 80,0 % verknüpften **BGB**", md_partial)
            self.assertNotIn("vollständig verknüpften **BGB**", md_partial)

            # Steuerrecht-Balken und Prozentlabel messen beide activeUnits (2/3 = 66,7 %, Breite 240, Farbe #d97706)
            self.assertIn("2 / 3 Absätze (66,7 %)", svg_partial)
            self.assertNotIn("1 / 2 §§ (50,0 %)", svg_partial)
            self.assertIn('width="240" height="18" rx="4" fill="#d97706"', svg_partial)
            self.assertNotIn('fill="#16a34a"', svg_partial)
            self.assertEqual(carto.verify_svg_no_overlaps(svg_partial), [])
            _assert_svg_text_within_bounds(self, svg_partial)

            # Vollständiges BGB + vollständiges Steuerrecht: beide Panels nutzen #16a34a und "vollständig"
            full_tax = copy.deepcopy(SAMPLE_TAX_INVENTORY)
            full_tax[0]["records"][0]["paragraphCoverage"][1]["ruleCount"] = 1
            full_tax[0]["records"][0]["paragraphCoverage"][1]["subsections"]["unnummeriert"]["rules"] = [4]

            summary_full = carto.build_summary(
                snap,
                SAMPLE_BGB_REPORT,
                hgb_report=SAMPLE_HGB_REPORT,
                stgb_report=SAMPLE_STGB_REPORT,
                tax_inventory=full_tax,
            )
            md_full = carto.render_markdown(summary_full)
            svg_full = carto.render_svg(summary_full)
            self.assertIn("vollständig verknüpften **BGB**", md_full)
            self.assertIn("3 / 3 Absätze (100,0 %)", svg_full)
            self.assertEqual(svg_full.count('width="360" height="18" rx="4" fill="#16a34a"'), 2)
            self.assertEqual(carto.verify_svg_no_overlaps(svg_full), [])
            _assert_svg_text_within_bounds(self, svg_full)

    def test_check_modes_and_drift_detection(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            xml_p = tmp_dir / "toc.xml"
            snap_p = tmp_dir / "snap.json"
            bgb_p = tmp_dir / "bgb.json"
            hgb_p = tmp_dir / "hgb.json"
            stgb_p = tmp_dir / "stgb.json"
            tax_p = tmp_dir / "tax.json"
            out_dir = tmp_dir / "out"

            xml_p.write_bytes(SAMPLE_XML)
            carto.fetch_snapshot(xml_p, snap_p, fetched_date="2026-12-10")
            bgb_p.write_text(json.dumps(SAMPLE_BGB_REPORT), encoding="utf-8")
            hgb_p.write_text(json.dumps(SAMPLE_HGB_REPORT), encoding="utf-8")
            stgb_p.write_text(json.dumps(SAMPLE_STGB_REPORT), encoding="utf-8")
            tax_p.write_text(json.dumps(SAMPLE_TAX_INVENTORY), encoding="utf-8")

            base_args = [
                "--snapshot", str(snap_p),
                "--bgb-report", str(bgb_p),
                "--hgb-report", str(hgb_p),
                "--stgb-report", str(stgb_p),
                "--tax-inventory", str(tax_p),
                "--out-dir", str(out_dir),
            ]

            def run_cli(*extra: str) -> tuple[int, str, str]:
                buf_out, buf_err = io.StringIO(), io.StringIO()
                with contextlib.redirect_stdout(buf_out), contextlib.redirect_stderr(buf_err):
                    rc = carto.main([*extra, *base_args])
                return rc, buf_out.getvalue(), buf_err.getvalue()

            # 1. Frisch gerenderte Multi-Statute-Dateien bestehen --check und --check --strict
            rc, _, _ = run_cli("--render")
            self.assertEqual(rc, 0)
            rc, out, err = run_cli("--check")
            self.assertEqual(rc, 0, err)
            self.assertIn("OK:", out)
            rc, out, err = run_cli("--check", "--strict")
            self.assertEqual(rc, 0, err)
            self.assertIn("OK:", out)

            # 2a. Nur StGB-Bericht auf Platte geändert: --check -> 0 mit HINWEIS, --check --strict -> 1 mit ABWEICHUNG
            stgb_mod = copy.deepcopy(SAMPLE_STGB_REPORT)
            stgb_mod["summary"]["paragraphsWithAnyLinkedRules"] = 3
            stgb_mod["summary"]["paragraphsWithoutLinkedRules"] = 7
            stgb_mod["books"][0]["paragraphsWithAnyLinkedRules"] = 3
            stgb_mod["books"][0]["paragraphsWithoutLinkedRules"] = 1
            stgb_p.write_text(json.dumps(stgb_mod), encoding="utf-8")
            rc, out, err = run_cli("--check")
            self.assertEqual(rc, 0, err)
            self.assertIn("HINWEIS:", out)
            self.assertIn("StGB", out)
            rc, out, err = run_cli("--check", "--strict")
            self.assertEqual(rc, 1)
            self.assertIn("ABWEICHUNG:", err)
            self.assertIn("StGB", err)
            stgb_p.write_text(json.dumps(SAMPLE_STGB_REPORT), encoding="utf-8")

            # 2b. Nur HGB-Bericht geändert
            hgb_mod = copy.deepcopy(SAMPLE_HGB_REPORT)
            hgb_mod["summary"]["executedCases"] = 31
            hgb_p.write_text(json.dumps(hgb_mod), encoding="utf-8")
            rc, out, _ = run_cli("--check")
            self.assertEqual(rc, 0)
            self.assertIn("HINWEIS:", out)
            self.assertIn("HGB", out)
            rc, _, err = run_cli("--check", "--strict")
            self.assertEqual(rc, 1)
            self.assertIn("ABWEICHUNG:", err)
            self.assertIn("HGB", err)
            hgb_p.write_text(json.dumps(SAMPLE_HGB_REPORT), encoding="utf-8")

            # 2c. Nur Steuerrecht-Inventar geändert
            tax_mod = copy.deepcopy(SAMPLE_TAX_INVENTORY)
            tax_mod[0]["records"][0]["paragraphCoverage"][1]["ruleCount"] = 1
            tax_mod[0]["records"][0]["paragraphCoverage"][1]["subsections"]["unnummeriert"]["rules"] = [4]
            tax_p.write_text(json.dumps(tax_mod), encoding="utf-8")
            rc, out, _ = run_cli("--check")
            self.assertEqual(rc, 0)
            self.assertIn("HINWEIS:", out)
            self.assertIn("Steuerrecht", out)
            rc, _, err = run_cli("--check", "--strict")
            self.assertEqual(rc, 1)
            self.assertIn("ABWEICHUNG:", err)
            self.assertIn("Steuerrecht", err)
            tax_p.write_text(json.dumps(SAMPLE_TAX_INVENTORY), encoding="utf-8")

            # 3a. BGB-Bericht geändert -> auch OHNE --strict Exit 1
            bgb_mod = copy.deepcopy(SAMPLE_BGB_REPORT)
            bgb_mod["summary"]["executedCases"] = 129
            bgb_p.write_text(json.dumps(bgb_mod), encoding="utf-8")
            rc, _, err = run_cli("--check")
            self.assertEqual(rc, 1)
            self.assertIn("ABWEICHUNG:", err)
            bgb_p.write_text(json.dumps(SAMPLE_BGB_REPORT), encoding="utf-8")

            # 3b. GiI-Snapshot geändert -> auch OHNE --strict Exit 1
            snap_orig = snap_p.read_text(encoding="utf-8")
            snap_mod = json.loads(snap_orig)
            snap_mod["fetchedDate"] = "2026-12-11"
            snap_p.write_text(json.dumps(snap_mod), encoding="utf-8")
            rc, _, err = run_cli("--check")
            self.assertEqual(rc, 1)
            self.assertIn("ABWEICHUNG:", err)
            snap_p.write_text(snap_orig, encoding="utf-8")

            # 3c. Manuelle Manipulation an Markdown -> auch OHNE --strict Exit 1
            md_path = out_dir / "rechtskartographie.md"
            md_orig = md_path.read_text(encoding="utf-8")
            md_path.write_text(md_orig + "\nManuelle Änderung\n", encoding="utf-8")
            rc, _, err = run_cli("--check")
            self.assertEqual(rc, 1)
            self.assertIn("ABWEICHUNG:", err)
            md_path.write_text(md_orig, encoding="utf-8")

            # 3d. Manuelle Manipulation / Überlauf / kaputtes XML im SVG -> auch OHNE --strict Exit 1
            svg_path = out_dir / "rechtskartographie.svg"
            svg_orig = svg_path.read_text(encoding="utf-8")
            svg_overflow = svg_orig.replace(
                "</g>",
                '    <text x="1080" y="30" font-size="14" text-anchor="start">UeberlaufUeber1132px</text>\n  </g>',
            )
            svg_path.write_text(svg_overflow, encoding="utf-8")
            rc, _, err = run_cli("--check")
            self.assertEqual(rc, 1)
            self.assertIn("SVG-Textgrenzen", err)
            svg_path.write_text("<svg><unclosed></svg>", encoding="utf-8")
            rc, _, err = run_cli("--check")
            self.assertEqual(rc, 1)
            self.assertIn("UNGÜLTIGES SVG/XML", err)
            svg_path.write_text(svg_orig, encoding="utf-8")

            # 3e. Schema-Korruption im eingecheckten JSON -> auch OHNE --strict Exit 1
            json_path = out_dir / "rechtskartographie.json"
            json_orig = json_path.read_text(encoding="utf-8")
            corrupted = json.loads(json_orig)
            corrupted["packageStatutes"][2]["coveragePercent"] = 99.9
            json_path.write_text(json.dumps(corrupted, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
            rc, _, err = run_cli("--check")
            self.assertEqual(rc, 1)
            self.assertIn("UNGÜLTIGES SCHEMA", err)
            json_path.write_text(json_orig, encoding="utf-8")

            # 3f. Fehlende Ausgabedatei -> Exit 1
            md_path.unlink()
            rc, _, err = run_cli("--check")
            self.assertEqual(rc, 1)
            self.assertIn("FEHLT:", err)

    def test_multi_statute_repo_reports_consistency(self):
        if not carto.DEFAULT_SNAPSHOT.is_file() or not carto.DEFAULT_BGB_REPORT.is_file():
            self.skipTest("Gepinnte Berichte fehlen")
        snap_raw = json.loads(carto.DEFAULT_SNAPSHOT.read_text(encoding="utf-8"))
        bgb_raw = json.loads(carto.DEFAULT_BGB_REPORT.read_text(encoding="utf-8"))
        hgb_raw = carto._load_optional_json(carto.DEFAULT_HGB_REPORT)
        stgb_raw = carto._load_optional_json(carto.DEFAULT_STGB_REPORT)
        tax_raw = carto._load_optional_json(carto.DEFAULT_TAX_INVENTORY)

        json_text, md_text, svg_text = carto.render_outputs()
        summary = json.loads(json_text)

        self.assertEqual(summary["schemaVersion"], 2)
        self.assertEqual(summary["source"]["totalActs"], snap_raw["totalActs"])
        self.assertEqual(summary["source"]["xmlSha256"], snap_raw["xmlSha256"])
        self.assertEqual(sum(d["count"] for d in summary["domains"]), snap_raw["totalActs"])
        valid_domain_ids = {r.domain_id for r in carto.DOMAIN_RULES} | {carto.OTHER_DOMAIN[0]}
        self.assertTrue({d["id"] for d in summary["domains"]}.issubset(valid_domain_ids))

        pkg_by_name = {p["statute"]: p for p in summary["packageStatutes"]}
        expected_pkg_names = ["BGB"]
        if hgb_raw is not None:
            expected_pkg_names.append("HGB")
        if stgb_raw is not None:
            expected_pkg_names.append("StGB")
        self.assertEqual(list(pkg_by_name.keys()), expected_pkg_names)

        # Backwards-compatible BGB slot matches BGB package entry and loaded report
        self.assertEqual(
            summary["formalizedCoverage"]["paragraphsWithAnyLinkedRules"],
            pkg_by_name["BGB"]["paragraphsWithAnyLinkedRules"],
        )
        for name, raw in (("BGB", bgb_raw), ("HGB", hgb_raw), ("StGB", stgb_raw)):
            if raw is None:
                continue
            self.assertEqual(
                pkg_by_name[name]["paragraphsWithSourceText"],
                int(raw["summary"]["paragraphsWithSourceText"]),
            )
            self.assertEqual(
                pkg_by_name[name]["paragraphsWithAnyLinkedRules"],
                int(raw["summary"]["paragraphsWithAnyLinkedRules"]),
            )
            self.assertEqual(
                pkg_by_name[name]["paragraphsWithoutLinkedRules"],
                int(raw["summary"]["paragraphsWithoutLinkedRules"]),
            )
            self.assertEqual(len(pkg_by_name[name]["books"]), len(raw["books"]))
            self.assertEqual(pkg_by_name[name]["packages"], len(raw["packages"]))

        # Tax law pillar separated cleanly from Normpaket statutes
        tax = summary["taxStatutes"]
        if tax_raw is not None:
            self.assertIsNotNone(tax)
            self.assertEqual(tax["methodology"], "rule-branches-and-paragraph-units")
            self.assertEqual([law["statute"] for law in tax["laws"]], [book["law"] for book in tax_raw])
            self.assertEqual(
                tax["totals"]["paragraphsWithRuleText"],
                sum(law["paragraphsWithRuleText"] for law in tax["laws"]),
            )
            self.assertEqual(
                tax["totals"]["activeUnits"],
                sum(law["activeUnits"] for law in tax["laws"]),
            )
            self.assertEqual(
                tax["totals"]["executableBranches"],
                sum(law["executableBranches"] for law in tax["laws"]),
            )

        # Markdown consistency and removal of outdated BGB-only statement
        self.assertIn(f"### 2.1 Normpaket-Gesetze ({', '.join(expected_pkg_names)})", md_text)
        for name in expected_pkg_names:
            self.assertIn(carto._fmt_pct(pkg_by_name[name]["coveragePercent"]), md_text)
        if tax is not None:
            tax_names = ", ".join(law["statute"] for law in tax["laws"])
            self.assertIn(f"### 2.2 Steuerrecht ({tax_names}", md_text)
            self.assertIn(carto._fmt_int(tax["totals"]["executableBranches"]), md_text)
        if bgb_raw["summary"]["paragraphsWithoutLinkedRules"] == 0:
            self.assertIn("vollständig verknüpften **BGB**", md_text)
        else:
            self.assertIn(f"zu {carto._fmt_pct(pkg_by_name['BGB']['coveragePercent'])} verknüpften **BGB**", md_text)
        self.assertNotIn("erst erschlossen, wenn der Maintainer", md_text)

        # SVG consistency & overlap/bounds checks
        for token in expected_pkg_names:
            self.assertIn(token, svg_text)
        if tax is not None:
            for law in tax["laws"]:
                self.assertIn(law["statute"], svg_text)
        self.assertEqual(carto.verify_svg_no_overlaps(svg_text), [])
        _assert_svg_text_within_bounds(self, svg_text)

    def test_snapshot_render_and_check_roundtrip(self):
        if not carto.DEFAULT_SNAPSHOT.is_file() or not carto.OUT_SVG.is_file():
            self.skipTest("Gepinnte Kartografiedateien fehlen noch")
        json_text, _, svg_text = carto.render_outputs()
        fresh_summary = json.loads(json_text)
        checked_in_summary = json.loads(carto.OUT_JSON.read_text(encoding="utf-8"))

        # Kern-Felder (GiI-Snapshot & BGB) müssen stets synchron sein
        self.assertEqual(checked_in_summary["schemaVersion"], fresh_summary["schemaVersion"])
        self.assertEqual(checked_in_summary["source"], fresh_summary["source"])
        self.assertEqual(checked_in_summary["domains"], fresh_summary["domains"])
        self.assertEqual(checked_in_summary["formalizedCoverage"], fresh_summary["formalizedCoverage"])
        self.assertEqual(checked_in_summary["packageStatutes"][0], fresh_summary["packageStatutes"][0])

        # Eingechecktes Markdown & SVG müssen exakt zum eingecheckten JSON und aktuellen Template passen
        checked_in_md = carto.OUT_MD.read_text(encoding="utf-8")
        checked_in_svg = carto.OUT_SVG.read_text(encoding="utf-8")
        self.assertEqual(checked_in_md, carto.render_markdown(checked_in_summary))
        self.assertEqual(checked_in_svg, carto.render_svg(checked_in_summary))

        # SVG-Geometrie für eingecheckten Bestand und frischen Render prüfen (inkl. Panelgrenze <= 1132)
        self.assertEqual(carto.verify_svg_no_overlaps(checked_in_svg), [])
        _assert_svg_text_within_bounds(self, checked_in_svg)
        self.assertEqual(carto.verify_svg_no_overlaps(svg_text), [])
        _assert_svg_text_within_bounds(self, svg_text)
        self.assertEqual(carto.main(["--check"]), 0)

    def test_fetch_writes_sorted_snapshot_with_sha256(self):
        with tempfile.TemporaryDirectory() as tmp:
            xml_p = Path(tmp) / "toc.xml"
            snap_p = Path(tmp) / "snap.json"
            xml_p.write_bytes(SAMPLE_XML)
            snap = carto.fetch_snapshot(xml_p, snap_p, fetched_date="2026-12-10")
            self.assertEqual(snap["totalActs"], 3)
            self.assertEqual([a["slug"] for a in snap["acts"]], ["bgb", "ifg", "rahmenvbg"])
            self.assertEqual(len(snap["xmlSha256"]), 64)


if __name__ == "__main__":
    unittest.main()
