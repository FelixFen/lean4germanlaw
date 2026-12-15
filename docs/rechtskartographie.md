# Rechtskartographie Deutschland: Bundesrecht & Formalisierungsstand

Übersicht über das gepinnte Inhaltsverzeichnis von **gesetze-im-internet.de** (`gii-toc.xml`, **6 153** Bundesgesetze und Rechtsverordnungen, Abruf `2026-12-10`, `SHA-256: 6c8d8077436ed8c3…`) sowie den aus den maschinenlesbaren Berichten unter `reports/` gelesenen Formalisierungsstand in `GermanLegalLean` (**BGB, HGB, StGB, Steuerrecht: EStG, AO, UStG**).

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

## 2. Formalisierungsstand in `GermanLegalLean`

Neben dem vollständig verknüpften **BGB** verfügt `lean4germanlaw` bereits über formale Lean-Modelle und geprüfte Berichte zu **HGB** und **StGB** sowie im **Steuerrecht** zu **EStG**, **AO** und **UStG**. Da die **Normpaket-Gesetze** Paragraphen über Normpakete, modellierte Aussagen und ausgeführte Paketfälle ausweisen, während das **Steuerrecht** Paragraphen und aktive Absatzeinheiten über ausführbare Entscheidungszweige und Wortlautbelege inventarisiert, werden beide Methodiken getrennt dargestellt.

### 2.1 Normpaket-Gesetze (BGB, HGB, StGB)

| Gesetz | Stand (`normSet`) | Verknüpfte §§ | Gesamt §§ | Offen | Abdeckung | Normpakete | Modellierte Aussagen | Ausgeführte Fälle | Bericht |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| **BGB** | `bgb-gii-xml-20261202-215508` | 2 484 | 2 484 | 0 | 100,0 % | 846 | 10 375 | 20 203 | [bgb-pakete.json](../reports/bgb-pakete.json) |
| **HGB** | `hgb-gii-xml-20261204-215503` | 544 | 663 | 119 | 82,1 % | 252 | 2 692 | 6 276 | [hgb-pakete.json](../reports/hgb-pakete.json) |
| **StGB** | `stgb-gii-xml-20260928220002` | 361 | 519 | 158 | 69,6 % | 89 | 1 901 | 2 318 | [stgb-pakete.json](../reports/stgb-pakete.json) |

#### BGB nach Büchern

| Buch | Titel | Verknüpfte §§ | Gesamt §§ | Offen | Abdeckung |
|---:|---|---:|---:|---:|---:|
| 1 | Allgemeiner Teil | 248 | 248 | 0 | 100,0 % |
| 2 | Recht der Schuldverhältnisse | 889 | 889 | 0 | 100,0 % |
| 3 | Sachenrecht | 434 | 434 | 0 | 100,0 % |
| 4 | Familienrecht | 477 | 477 | 0 | 100,0 % |
| 5 | Erbrecht | 436 | 436 | 0 | 100,0 % |

#### HGB nach Büchern

| Buch | Titel | Verknüpfte §§ | Gesamt §§ | Offen | Abdeckung |
|---:|---|---:|---:|---:|---:|
| 1 | Handelsstand | 113 | 113 | 0 | 100,0 % |
| 2 | Handelsgesellschaften und stille Gesellschaft | 74 | 74 | 0 | 100,0 % |
| 3 | Handelsbücher | 63 | 182 | 119 | 34,6 % |
| 4 | Handelsgeschäfte | 150 | 150 | 0 | 100,0 % |
| 5 | Seehandel | 144 | 144 | 0 | 100,0 % |

#### StGB nach Teilen

| Teil | Titel | Verknüpfte §§ | Gesamt §§ | Offen | Abdeckung |
|---:|---|---:|---:|---:|---:|
| 1 | Allgemeiner Teil | 93 | 138 | 45 | 67,4 % |
| 2 | Besonderer Teil | 268 | 381 | 113 | 70,3 % |

### 2.2 Steuerrecht (EStG, AO, UStG — Entscheidungszweige & Absatzeinheiten)

Aus [reports/steuerrecht-inventar.json](../reports/steuerrecht-inventar.json): Über **EStG, AO, UStG** hinweg sind **798 von 798** Paragraphen mit Regeltext (**100,0 %**; zusätzlich **42** Statusvermerke, insgesamt **840** Paragraphennummern aus **994** XML-Datensätzen) sowie **2 862 von 2 862** aktiven Absätzen und unnummerierten Normtexten (**100,0 %**; zusätzlich **52** weggefallene Absatzpositionen) mit **11 072** ausführbaren Entscheidungszweigen verknüpft.

| Gesetz | XML-Stand (`builddate`) | XML-Datensätze | §§ mit Regeltext (verknüpft / gesamt) | Statusvermerke | Aktive Absätze (verknüpft / gesamt) | Ausführbare Zweige | Listenelemente belegt |
|---|---|---:|---:|---:|---:|---:|---:|
| **EStG** | `20261209215506` | 293 | 221 / 221 (100,0 %) | 27 | 991 / 991 (100,0 %) | 5 796 | 1 503 / 1 503 |
| **AO** | `20261123220005` | 599 | 494 / 494 (100,0 %) | 10 | 1 425 / 1 425 (100,0 %) | 3 298 | 1 179 / 1 179 |
| **UStG** | `20261123220014` | 102 | 83 / 83 (100,0 %) | 5 | 446 / 446 (100,0 %) | 1 978 | 735 / 735 |
| **Gesamt** | — | **994** | **798 / 798 (100,0 %)** | **42** | **2 862 / 2 862 (100,0 %)** | **11 072** | **3 417 / 3 417** |

## 3. Aktualisierung und Prüfung

Diese Kartografie fasst den gepinnten Bundesrechtsbestand (`sources/cartography/gii-toc-snapshot.json`) und die maschinenlesbaren Berichte zu **BGB, HGB, StGB, Steuerrecht: EStG, AO, UStG** rein lesend zusammen, ohne Normpakete oder Berichtsdateien zu verändern.

```bash
python3 scripts/cartography.py --fetch          # aktualisiert sources/cartography/gii-toc-snapshot.json
python3 scripts/cartography.py --render         # erzeugt docs/rechtskartographie.{json,md,svg}
python3 scripts/cartography.py --check          # prüft Kern-Synchronität (GiI/BGB), Templates & SVG-Geometrie
python3 scripts/cartography.py --check --strict # erzwingt zusätzlich volle Synchronität der Nicht-BGB-Berichte
python3 -m unittest scripts/test_cartography.py -v
```

**Hinweis zu `--check` vs. `--check --strict`:** `--check` (Standard in PR-CI und wöchentlichem Cron) schlägt bei fehlenden/ungültigen Dateien, SVG-Überlappungen oder -Überläufen, Template-/Manipulationsabweichungen sowie bei Änderungen am GiI-Snapshot oder an `reports/bgb-pakete.json` mit Exit-Code `1` fehl. Haben sich außerhalb dieser Kernquellen ausschließlich optionale Nicht-BGB-Berichte (`HGB`, `StGB`, `Steuerrecht`) geändert, gibt `--check` einen `HINWEIS` zur Aktualisierung per `--render` aus und beendet sich mit Exit-Code `0`, sodass Fach-PRs und der wöchentliche Cron grün bleiben; `--check --strict` erzwingt dagegen auch für alle Nicht-BGB-Berichte volle Synchronität (Exit-Code `1` bei jeder Abweichung).
