#!/usr/bin/env python3
"""Tests für scripts/cartography.py (Klassifikation, URL-Slug-Isolierung, Rendering, SVG-Geometrie)."""

from pathlib import Path
import sys
import tempfile
import unittest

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
            ("Sozialgesetzbuch (SGB) Erstes Buch (I)", "sgb_1", "arbeit_soziales"),
            ("Zivilprozessordnung", "zpo", "verfahren_justiz"),
            ("Straßenverkehrs-Ordnung", "stvo_2013", "umwelt_energie_verkehr"),
            ("Telekommunikationsgesetz", "tkg_2021", "umwelt_energie_verkehr"),
            ("Gesetz zum Schutz vor schädlichen Umwelteinwirkungen durch Luftverunreinigungen", "bimschg", "umwelt_energie_verkehr"),
        ]
        for title, slug, expected in cases:
            with self.subTest(slug=slug):
                self.assertEqual(carto.classify_act(title, slug), expected)

    def test_snapshot_render_and_check_roundtrip(self):
        if not carto.DEFAULT_SNAPSHOT.is_file() or not carto.OUT_SVG.is_file():
            self.skipTest("Gepinnte Kartografiedateien fehlen noch")
        json_text, md_text, svg_text = carto.render_outputs()
        self.assertEqual(carto.OUT_JSON.read_text(encoding="utf-8"), json_text)
        self.assertEqual(carto.OUT_MD.read_text(encoding="utf-8"), md_text)
        self.assertEqual(carto.OUT_SVG.read_text(encoding="utf-8"), svg_text)
        self.assertEqual(carto.verify_svg_no_overlaps(svg_text), [])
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
