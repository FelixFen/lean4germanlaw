# Beitragen zu GermanLegalLean

GermanLegalLean formalisiert deutsches Recht in Lean 4. Das BGB ist der
Ausgangspunkt und inzwischen für jeden Paragraphen mit Quellentext mit
mindestens einer ausführbaren Regel verbunden; daneben gibt es
Normpakete und Kataloge zu HGB, StGB und Steuerrecht (EStG, AO, UStG)
sowie einen Normenexplorer im Web.

Dieses Dokument fasst zusammen, was im Repository bereits dokumentiert
ist. Abschnitte, die nur ein Vorschlag sind, sind als **Vorschlag**
gekennzeichnet und keine vom Maintainer beschlossene Regel. Die erste
Fassung dieser Datei kam mit Pull Request #4 ins Repository; diese
Aktualisierung bringt sie auf den Stand nach den Merges vom
10. Dezember 2026.

## Aktueller Stand

Stand: 11. Dezember 2026, Branch `work`. Die jeweils aktuellen Zahlen
stehen in `STATUS.md` und in den Berichten unter `reports/`; sie
ändern sich laufend und werden hier nur als Orientierung genannt.

| Gesetz | Stand | Quelle |
|---|---|---|
| BGB | Alle 2.484 Paragraphen mit Quellentext haben mindestens eine ausführbare Regelbindung; 846 Normpakete, 20.203 ausgeführte Fälle. Welche Aussagen im Einzelnen modelliert, vorausgesetzt oder offen sind, zeigt der Paketbericht. | `STATUS.md` (10. Dezember 2026); `reports/bgb-pakete.md` |
| HGB | 219 von 663 Paragraphen mit Normtext sind integriert. | `README.md`, Abschnitt „HGB“; `reports/hgb-inventar.md` |
| StGB | Pilot zum Allgemeinen Teil, unter anderem §§ 13–37 vollständig erfasst, plus erstes Paket des Besonderen Teils (§§ 242–244, 248a). | `README.md`, Abschnitt „StGB-Pilot“; `reports/stgb-pakete.md` |
| EStG, AO, UStG | Katalog aller 840 Paragraphennummern der archivierten Fassungen; in den 798 Paragraphen mit Regeltext sind die aktiven Absätze mit ausführbaren Entscheidungszweigen verknüpft. | `README.md`, Abschnitt „Steuerrecht ausführen“; `reports/steuerrecht.md` |

Die Lean-Module liegen unter `GermanLegalLean/Statutes/` (`BGB`,
`HGB`, `StGB`, `EStG`, `AO`, `UStG`, `Tax`), die Quellenakten unter
`sources/` (`packages/` für das BGB, `hgb-packages/`,
`stgb-packages/`, `tax/`), die Berichte unter `reports/`, der
Normenexplorer unter `web/` und die Rechtskartographie in
`docs/rechtskartographie.md`.

## Grundlagen im Repository

Jede Regel unten nennt ihre Quelle.

| Regel in dieser Datei | Quelle im Repository |
|---|---|
| Lean 4.19.0, Lake, Init und Std, keine Mathlib-Abhängigkeit; Python 3 Standardbibliothek für Quellenprüfung und Markdown | `README.md`, Abschnitt „Ausführen“; `lean-toolchain` (`leanprover/lean4:v4.19.0`); `lakefile.toml` |
| Ausführbare Demos: `legal-demo` (BGB), `hgb-demo`, `stgb-demo`, `tax-demo` | `lakefile.toml`; `README.md` |
| Ein BGB-Normpaket verwendet die Fall- und Regeltypen aus `Package.lean`, wird in `Packages.lean` registriert und ergänzt eine Quellenakte in `sources/packages/` | `README.md`, Abschnitt „Normpakete ausführen und erweitern“; `GermanLegalLean/Statutes/BGB/Package.lean` (`Branch`, `PackageCase`, `Package`) |
| Eine Quellenakte verortet jede Aussage nach Absatz, Satz und gegebenenfalls Nummer, Buchstabe und Doppelbuchstabe | `README.md`, Abschnitt „Normpakete ausführen und erweitern“ |
| Beispiel für den Aufbau einer Quellenakte | `sources/packages/accession-and-processing.json` (`schemaVersion`, `id`, `normSet`, `leanModule`, je Paragraph `paragraph`, `xmlDocumentId`, `sha256`, je Aussage `id`, `absatz`, `satz`, `nummer`, `excerpt`, `status`, `leanRules`, `leanTheorems`, `caseIds`, `premises`) |
| Jeder Quellenanker führt zu den angegebenen Regeln, Sätzen und ausgeführten Fällen; die Paketprüfung auditiert die Abhängigkeiten und kontrolliert die Quellrückverweise | `docs/modell.md`, Abschnitt „Normpakete im übrigen BGB“ |
| Unabhängige Sollfälle und Gegenproben ergänzen die Prüfung | `docs/modell.md`, Abschnitt „Normpakete im übrigen BGB“; `docs/normpakete-prueferwartungen.md` |
| Für einzelne BGB-Pakete: `bash scripts/verify.sh --package PAKET-ID` (wiederholbar). Die Teilprüfung lässt `reports/` unverändert und ersetzt nicht den vollständigen Lauf vor dem Push. | `README.md`, Abschnitt „Normpakete ausführen und erweitern“; `scripts/verify.sh` |
| Vor dem Einreichen: `lake build`, `bash scripts/check_bgb.sh`, `bash scripts/verify.sh --clean` | `README.md`, Abschnitt „Ausführen“ |
| `verify.sh` kennt `--clean`, `--check-reports`, `--statute bgb\|hgb` und `--package PAKET-ID` | `scripts/verify.sh` (Verwendungszeile) |
| Eigene Prüfer für HGB, StGB und Steuerrecht: `scripts/verify_hgb.py`, `scripts/verify_stgb.py`, `scripts/verify_tax.py` | `README.md`, Abschnitte „HGB“, „StGB-Pilot“, „Steuerrecht ausführen“ |
| Nur die Standardaxiome `propext`, `Quot.sound`, `Classical.choice` sind zulässig | `scripts/verify.sh` (`allowed = {"propext", "Quot.sound", "Classical.choice"}`) |
| Grundlage ist die gepinnte, nichtamtliche Konsolidierung von Gesetze im Internet, XML-Stand 2. Dezember 2026 | `README.md`, Abschnitt „Gesamtes BGB durchlaufen“; `STATUS.md` |
| Beiträge zu weiteren Rechtsgebieten werden über die Planungs-Issues abgestimmt: konkreten Paragraphen oder Abschnitt, Rechtsfrage und Anschlussnormen nennen, offene PRs zum selben Umfang prüfen, den fachlichen PR im Issue verlinken | `docs/rechtsgebiete.md`, Abschnitt „Beiträge abstimmen“ |
| Ziel-Branch für Pull Requests ist `work`; die CI läuft auf Pushes und Pull Requests gegen `work` | `.github/workflows/ci.yml` |

## Voraussetzungen

- Lean und Lake aus der stabilen Toolchain **Lean 4.19.0**, zum Beispiel
  über Elan mit der Datei `lean-toolchain`.
- Python 3 (Standardbibliothek) für Quellenprüfung und Markdown-Ausgabe.
- Der formale Kern verwendet Init und Std. Es gibt keine
  Mathlib-Abhängigkeit.
- Optional: Bun, wenn der Visualisierungsindex des Normenexplorers
  (`web/`) aktualisiert werden soll. Mit installiertem Bun aktualisiert
  der Prüflauf den Index mit; für `--check-reports` wird Bun benötigt.

Quelle: `README.md`, Abschnitt „Ausführen“; `scripts/verify.sh`.

## Beitrag abstimmen

Für neue Rechtsgebiete und größere Vorhaben gilt die Abstimmung aus
`docs/rechtsgebiete.md`:

1. Im zugehörigen Planungs-Issue den konkreten Paragraphen oder
   Abschnitt, die Rechtsfrage und die benötigten Anschlussnormen
   nennen. Vor dem Start offene Pull Requests zum selben Umfang
   prüfen.
2. Die maßgebliche Fassung und Fundstelle dokumentieren.
3. Das Normpaket mit ausführbaren Regeln, Fallbefunden, unabhängigen
   Gegenproben und Axiomprüfung zur Prüfung vorlegen. Annahmen und
   offene Rechtsfragen in der Quellenakte dokumentieren.
4. Den fachlichen Pull Request im Planungs-Issue verlinken.

## Ein Normpaket hinzufügen

Ein Normpaket ist der übliche Beitrag. Für das BGB umfasst es in der
Regel:

1. **Lean-Regeln und Fälle** mit den Fall- und Regeltypen aus
   `GermanLegalLean/Statutes/BGB/Package.lean`
   (`Branch`, `PackageCase`, `Package`).
2. **Registrierung** des Pakets in
   `GermanLegalLean/Statutes/BGB/Packages.lean`.
3. **Quellenakte** in `sources/packages/<paketname>.json` mit
   `schemaVersion`, `id`, `normSet`, `leanModule` und, je Paragraph,
   `paragraph`, `xmlDocumentId`, `sha256` sowie je Aussage `id`,
   `absatz`, `satz`, `nummer`, `excerpt`, `status`, `leanRules`,
   `leanTheorems`, `caseIds` und `premises`.
   Jede Aussage ist nach Absatz, Satz und gegebenenfalls Nummer,
   Buchstabe und Doppelbuchstabe verortet.
4. **Fälle**, die die gestützte, widerlegte oder offene Ableitung zeigen,
   einschließlich Gegenfällen, wo sie den Modellumfang klären.

Quellen: `README.md`, Abschnitt „Normpakete ausführen und erweitern“;
`docs/modell.md`, Abschnitt „Normpakete im übrigen BGB“;
`sources/packages/accession-and-processing.json` als Beispiel.

Für HGB und StGB liegen Module und Quellenakten entsprechend unter
`GermanLegalLean/Statutes/HGB/` beziehungsweise `.../StGB/` und
`sources/hgb-packages/` beziehungsweise `sources/stgb-packages/`;
geprüft wird mit `scripts/verify_hgb.py` beziehungsweise
`scripts/verify_stgb.py`. Der Steuerkatalog (EStG, AO, UStG) folgt
seiner eigenen Struktur unter `sources/tax/` und wird mit
`scripts/verify_tax.py` geprüft. Quellen: `README.md`, Abschnitte
„HGB“, „StGB-Pilot“ und „Steuerrecht ausführen“.

**Vorschlag, nicht im Repository belegt:** Ein Pull Request sollte in der
Regel **ein Paket** enthalten, damit er unabhängig geprüft werden kann.
Größere Vorhaben bitte vorher in einem Issue oder in der
Pull-Request-Beschreibung in Pakete aufteilen.

## Quellen

- Grundlage ist die gepinnte, nichtamtliche Konsolidierung von
  Gesetze im Internet. Die Inventur prüft die gespeicherte Fassung auf
  Struktur und Vollständigkeit; sie ersetzt keine fachjuristische
  Prüfung des Wortlauts, des Inkrafttretens oder der zeitlichen
  Anwendbarkeit auf einen Fall.
- Jede verzeichnete Aussage braucht einen Quellausschnitt und die
  angegebenen Lean-Regeln und Nachweise.
- Offene Prämissen, Grenzen und abweichende Lesarten bitte ausdrücklich
  in der Quellenakte (`limits`, `premises`) und, wo nötig, in der
  Pull-Request-Beschreibung nennen, statt sie stillschweigend zu
  ergänzen.

Quellen: `README.md`, Abschnitte „Gesamtes BGB durchlaufen“ und
„Normpakete ausführen und erweitern“; `docs/modell.md`.

## Vor dem Pull Request prüfen

Beim Arbeiten an einzelnen BGB-Paketen prüft die Teilprüfung nur die
ausgewählten Pakete und lässt `reports/` unverändert:

```bash
bash scripts/verify.sh --package PAKET-ID
```

Sie ersetzt nicht den vollständigen Lauf. Bitte vor dem Einreichen
lokal ausführen:

```bash
lake build
bash scripts/check_bgb.sh
bash scripts/verify.sh --clean
```

Für HGB-, StGB- oder Steuerbeiträge kommen die jeweiligen Prüfer
hinzu, zum Beispiel `python3 scripts/verify_hgb.py --inventory`,
`python3 scripts/verify_stgb.py --clean` oder
`python3 scripts/verify_tax.py`. Quellen: `README.md`.

`scripts/verify.sh` führt unter anderem den Build, die Axiomprüfung,
die Paketfälle, den Quellenabgleich und die BGB-Inventur aus und
schreibt versionierte Berichte neu nach `reports/`. Für BGB-Beiträge
gehören geänderte BGB-Berichte zum Pull Request. Die CI prüft die
weiteren Normpakete mit `bash scripts/verify_additional_statutes.sh`.

### HGB-Quellen und Berichte zusammenführen

Ein HGB-PR enthält das Lean-Paket, die Quellenakte und den Eintrag im
Paketregister. Die PR-Prüfung erzeugt die HGB-Berichte und den
Explorer-Index aus dem geprüften Stand. Wenn mehrere HGB-PRs
zusammenkommen, übernimmt der Merge die jeweiligen Quellenakten,
Module und Registereinträge. Anschließend wird die Berichtsfassung
auf dem gemeinsamen Stand erzeugt.

```bash
bash scripts/verify.sh --statute hgb
python3 scripts/cartography.py --render
```

Der integrierte Commit enthält die erzeugten `reports/hgb-*`,
`web/data/visualization-index.json` und die aktualisierte Kartographie.
Auf `work` prüft die CI die eingecheckten Berichte gegen die neu
erzeugten Dateien. [Issue #135](https://github.com/lukaskawerau/lean4germanlaw/issues/135)

Es gelten:

- Kein `sorry` in neuem Code. Hinweis: Ein ausdrückliches
  `sorry`-Verbot steht nicht in `README.md` oder `scripts/verify.sh`;
  es folgt aus dem im Repository ausgewiesenen Stand von 0 sorries und
  0 Axiomen im BGB-Modell (`STATUS.md`) und aus der Axiomprüfung in
  `scripts/verify.sh`. Wenn der Maintainer `sorry` in einem
  Zwischenstand zulassen will, muss er das hier erst festlegen.
- Keine neuen Axiomabhängigkeiten außer den im Protokoll ausgewiesenen
  Standardaxiomen `propext`, `Quot.sound` und `Classical.choice`.
  Quelle: `scripts/verify.sh`.
- Neue Theoreme müssen durch die vorgesehenen Prüfungen laufen; ein
  bestandener Build allein genügt nicht.
  Quelle: `README.md`; `docs/modell.md`.

Für einen einzelnen Fall steht `lake exe legal-demo --case FALL-ID --json`
zur Verfügung, für ein Paket
`lake exe legal-demo --package <paket-id>`. Entsprechend gibt es
`lake exe hgb-demo`, `lake exe stgb-demo` und `lake exe tax-demo`.
Quelle: `README.md`, Abschnitte „Ausführen“, „HGB“, „StGB-Pilot“ und
„Steuerrecht ausführen“.

Auf GitHub laufen drei Workflows gegen `work`: `CI`
(`.github/workflows/ci.yml`, inkrementelle Prüfung bei Pull Requests,
vollständige Prüfung mit `--clean` bei Pushes auf `work`),
`Report freshness and visualization`
(`.github/workflows/report-freshness.yml`) und die
Rechtskartographie-Prüfung (`.github/workflows/cartography.yml`).
Die CI ersetzt die lokale vollständige Prüfung vor dem Push nicht.

## Pull Request einreichen

- Ziel-Branch ist `work`. Quelle: `.github/workflows/ci.yml` und die
  bisherigen Pull Requests gegen `work`.
- **Vorschlag, nicht im Repository belegt:** Branch-Name kurz und
  sprechend, zum Beispiel `docs/contributing` oder
  `bgb/§-293-creditor-default`; Titel kurz und sachlich, zum Beispiel
  `docs: CONTRIBUTING auf aktuellen Stand bringen`.
- Beschreibung: welches Paket beziehungsweise welche Änderung, welche
  Paragraphen und Aussagen, welche Fälle, welche Prüfungen gelaufen
  sind (zum Beispiel `bash scripts/verify.sh --package PAKET-ID` beim
  Iterieren und der vollständige Lauf vor dem Push) und was bewusst
  offen bleibt.

Dokumentationsbeiträge, etwa zur README, zu `docs/` oder zu diesem
Dokument, sind ebenfalls willkommen und folgen denselben Prüfschritten,
soweit sie Berichte oder Befehle betreffen.

## Lizenz

Es gibt bisher **keine `LICENSE`-Datei** im Repository. Ohne Lizenz
gelten die gesetzlichen Standardregeln, das heißt: Alle Rechte bleiben
beim jeweiligen Rechteinhaber, und eine Nutzung, Vervielfältigung oder
Weiterverbreitung ist ohne ausdrückliche Erlaubnis nicht gestattet.

Die Entscheidung über eine Lizenz steht noch aus und liegt beim
Maintainer. Bitte Lizenzfragen nicht in einem Beitrags-Pull-Request
entscheiden, sondern vorher mit dem Maintainer klären. Sobald er sich
für eine Lizenz entscheidet, kann die `LICENSE`-Datei in einem
eigenen Pull Request ergänzt und dieser Abschnitt entsprechend
aktualisiert werden.

## Was noch offen ist

- Eine fachjuristische Validierung der formalisierten Aussagen ist
  nicht Teil der automatischen Prüfung und bleibt gesondert zu leisten.
  Quelle: `README.md`, Abschnitt „Nachvollziehen“; `docs/abdeckung.md`.
- Im BGB hat inzwischen jeder Paragraph mit Quellentext mindestens
  eine Regel; offen bleiben einzelne Aussagen, die der Paketbericht
  als vorausgesetzt oder offen ausweist. Quelle:
  `reports/bgb-pakete.md`.
- Für weitere Rechtsgebiete gilt die Übersicht in
  `docs/rechtsgebiete.md` mit ihren Planungs-Issues; die
  Ausbaureihenfolge steht in `docs/ausbau.md`.
- Die Lizenzentscheidung ist offen, siehe Abschnitt „Lizenz“.
- Was in dieser Datei als **Vorschlag** steht, kann der Maintainer
  ändern oder streichen.
