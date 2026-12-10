# Rechtskartographie Deutschland: Bundesrecht & BGB-Abdeckung

Übersicht über das gepinnte Inhaltsverzeichnis von **gesetze-im-internet.de** (`gii-toc.xml`, **6 153** Bundesgesetze und Rechtsverordnungen, Abruf `2026-12-10`, `SHA-256: 6c8d8077436ed8c3…`) sowie den aus [reports/bgb-pakete.json](../reports/bgb-pakete.json) gelesenen Formalisierungsstand des BGB.

![Rechtskartographie Deutschland](rechtskartographie.svg)

## 1. Bundesrecht nach Rechtsgebieten (heuristische Klassifikation)

Die Zuordnung erfolgt über exakte Flaggschiff-Kürzel (`slug` ohne Hostnamen) sowie deutsche Stammwort-Muster auf Titel und URL-Kürzel:

| Rechtsgebiet | Anzahl | Anteil | Beispiele |
|---|---:|---:|---|
| Arbeits- & Sozialrecht | 1 212 | 19,7 % | `sgb_1`, `sgb_5`, `betrvg`, `kschg`, `arbzg` |
| Sonstiges Bundesrecht & Organisationserlasse | 1 072 | 17,4 % | `_anlg`, `_bkbern_berlinav`, `_blg1dv_1`, `_blg2_10dv` |
| Steuer-, Abgaben- & Finanzrecht | 1 050 | 17,1 % | `ao_1977`, `estg`, `ustg_1980`, `kredwg` |
| Wirtschafts-, Handels-, Gesellschafts- & Verbraucherrecht | 855 | 13,9 % | `hgb`, `aktg`, `gmbhg`, `uwg_2004`, `vig` |
| Umwelt-, Energie-, Infrastruktur- & Verkehrsrecht | 852 | 13,8 % | `bimschg`, `uig_2005`, `stvo_2013`, `tkg_2021`, `enwg_2005` |
| Öffentliches Recht, Verfassung & Verwaltung | 644 | 10,5 % | `gg`, `vwvfg`, `ifg`, `bdsg_2018` |
| Zivil- & Privatrecht (BGB & Nebengesetze) | 196 | 3,2 % | `bgb`, `bgbeg`, `vvg_2008` |
| Verfahrens- & Gerichtsverfassungsrecht | 176 | 2,9 % | `zpo`, `vwgo`, `gvg`, `stpo`, `fgo`, `sgg`, `famfg`, `inso` |
| Straf- & Ordnungswidrigkeitenrecht | 96 | 1,6 % | `stgb`, `owig_1968`, `jgg`, `vstgb`, `waffg_2002` |

## 2. BGB-Formalisierungsstand in `GermanLegalLean`

Stand `bgb-gii-xml-20261202-215508`: **2 484 von 2 484** BGB-Paragraphen mit Normtext (**100,0 %**) sind über **846 Normpakete** mit **10 375** modellierten Aussagen und **20 203** ausgeführten Fällen verknüpft.

| Buch | Titel | Verknüpfte §§ | Gesamt §§ | Offen | Abdeckung |
|---:|---|---:|---:|---:|---:|
| 1 | Allgemeiner Teil | 248 | 248 | 0 | 100,0 % |
| 2 | Recht der Schuldverhältnisse | 889 | 889 | 0 | 100,0 % |
| 3 | Sachenrecht | 434 | 434 | 0 | 100,0 % |
| 4 | Familienrecht | 477 | 477 | 0 | 100,0 % |
| 5 | Erbrecht | 436 | 436 | 0 | 100,0 % |

## 3. Aktualisierung und Prüfung

Diese Kartografie ist eine reine Orientierungs- und Planungshilfe außerhalb des BGB-Beweissystems. Weitere Rechtsgebiete außerhalb des BGB werden im Repository erst erschlossen, wenn der Maintainer dafür eine Richtung vorgibt.

```bash
python3 scripts/cartography.py --fetch   # aktualisiert sources/cartography/gii-toc-snapshot.json
python3 scripts/cartography.py --render  # erzeugt docs/rechtskartographie.{json,md,svg}
python3 scripts/cartography.py --check   # prüft Synchronität & SVG-Geometrie
python3 -m unittest scripts/test_cartography.py -v
```
