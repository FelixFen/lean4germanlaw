# Beitragen zu GermanLegalLean

GermanLegalLean formalisiert deutsches Recht in Lean 4, beginnend mit dem BGB.
Dieses Dokument fasst zusammen, was im Repository bereits dokumentiert ist.
Abschnitte, die nur ein Vorschlag sind, sind als **Vorschlag** gekennzeichnet.
Es gibt im Repository bisher keine CONTRIBUTING-Datei, kein Issue, das eine
solche Datei verlangt, und keine Entscheidung des Maintainers dazu. Diese
Datei ist daher ein Vorschlag, keine vom Maintainer beschlossene Regel.

## Grundlagen im Repository

Jede Regel unten nennt ihre Quelle. Stand: Commit
`e78a56568cd25cce5cc75ddc780d99feb417f259`, Branch `work`, 10. Dezember 2026.

| Regel in dieser Datei | Quelle im Repository |
|---|---|
| Lean 4.19.0, Lake, Init und Std, keine Mathlib-Abhängigkeit; Python 3 Standardbibliothek für Quellenprüfung und Markdown | `README.md`, Abschnitt „Ausführen“; `lean-toolchain` (`leanprover/lean4:v4.19.0`); `lakefile.toml` |
| Ein Normpaket verwendet die Fall- und Regeltypen aus `Package.lean` | `README.md`, Abschnitt „Normpakete ausführen und erweitern“; `GermanLegalLean/Statutes/BGB/Package.lean` (`Branch`, `PackageCase`, `Package`) |
| Ein Paket wird in `Packages.lean` registriert und ergänzt eine Quellenakte in `sources/packages/` | `README.md`, Abschnitt „Normpakete ausführen und erweitern“ |
| Eine Quellenakte verortet jede Aussage nach Absatz, Satz und gegebenenfalls Nummer, Buchstabe und Doppelbuchstabe | `README.md`, Abschnitt „Normpakete ausführen und erweitern“ |
| Beispiel für den Aufbau einer Quellenakte | `sources/packages/accession-and-processing.json` (`schemaVersion`, `id`, `normSet`, `leanModule`, je Paragraph `paragraph`, `xmlDocumentId`, `sha256`, je Aussage `id`, `absatz`, `satz`, `nummer`, `excerpt`, `status`, `leanRules`, `leanTheorems`, `caseIds`, `premises`) |
| Jeder Quellenanker führt zu den angegebenen Regeln, Sätzen und ausgeführten Fällen; die Paketprüfung auditiert die Abhängigkeiten und kontrolliert die Quellrückverweise | `docs/modell.md`, Abschnitt „Normpakete im übrigen BGB“ |
| Unabhängige Sollfälle und Gegenproben ergänzen die Prüfung | `docs/modell.md`, Abschnitt „Normpakete im übrigen BGB“; `docs/normpakete-prueferwartungen.md` |
| Vor dem Einreichen: `lake build`, `bash scripts/check_bgb.sh`, `bash scripts/verify.sh --clean` | `README.md`, Abschnitt „Ausführen“ |
| `verify.sh` führt Build, Axiomprüfung, Paketfälle, Quellenabgleich und BGB-Inventur aus und schreibt Berichte neu nach `reports/` | `README.md`, Abschnitt „Ausführen“; `scripts/verify.sh` |
| Nur die Standardaxiome `propext`, `Quot.sound`, `Classical.choice` sind zulässig | `scripts/verify.sh` (`allowed = {"propext", "Quot.sound", "Classical.choice"}`) |
| Grundlage ist die gepinnte, nichtamtliche Konsolidierung von Gesetze im Internet, XML-Stand 2. Dezember 2026 | `README.md`, Abschnitt „Gesamtes BGB durchlaufen“; `STATUS.md` |
| Ausbaureihenfolge: erst das BGB in zusammenhängenden Paketen, dann Zuständigkeit und Regelungswirkung, dann weitere Rechtsgebiete nach Abhängigkeiten | `docs/ausbau.md` |
| Ziel-Branch des bisher einzigen offenen Pull Requests (#1, JaneKoch) ist `work` | Pull Request #1, `README: Versionierte Ausgaben der Prüfbefehle dokumentieren` |

## Voraussetzungen

- Lean und Lake aus der stabilen Toolchain **Lean 4.19.0**, zum Beispiel
  über Elan mit der Datei `lean-toolchain`.
- Python 3 (Standardbibliothek) für Quellenprüfung und Markdown-Ausgabe.
- Der formale Kern verwendet Init und Std. Es gibt keine
  Mathlib-Abhängigkeit.

Quelle: `README.md`, Abschnitt „Ausführen“.

## Ein Normpaket hinzufügen

Ein Normpaket ist der übliche Beitrag. Es umfasst in der Regel:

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

Bitte vor dem Einreichen lokal ausführen:

```bash
lake build
bash scripts/check_bgb.sh
bash scripts/verify.sh --clean
```

`scripts/verify.sh` führt unter anderem den Build, die Axiomprüfung,
die Paketfälle, den Quellenabgleich und die BGB-Inventur aus und
schreibt versionierte Berichte neu nach `reports/`. Geänderte
Berichtsdateien gehören zum Pull Request, damit der Stand
nachvollziehbar bleibt.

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
`lake exe legal-demo --package <paket-id>`.
Quelle: `README.md`, Abschnitt „Ausführen“.

## Pull Request einreichen

- Ziel-Branch ist `work`. Quelle: Pull Request #1, Ziel-Branch `work`.
- **Vorschlag, nicht im Repository belegt:** Branch-Name kurz und
  sprechend, zum Beispiel `docs/contributing` oder
  `bgb/§-293-creditor-default`; Titel kurz und sachlich, zum Beispiel
  `CONTRIBUTING: Anleitung für neue Normpakete`.
- Beschreibung: welches Paket beziehungsweise welche Änderung, welche
  Paragraphen und Aussagen, welche Fälle, welche Prüfungen gelaufen
  sind (`lake build`, `scripts/check_bgb.sh`,
  `scripts/verify.sh --clean`) und was bewusst offen bleibt.

Dokumentationsbeiträge, etwa zur README, zu `docs/` oder zu diesem
Dokument, sind ebenfalls willkommen und folgen denselben Prüfschritten,
soweit sie Berichte oder Befehle betreffen. Hinweis: Das ist ein
Vorschlag. Der einzige bisherige Dokumentations-Pull-Request ist PR #1
von JaneKoch zur README.

## Was noch offen ist

- Eine fachjuristische Validierung der formalisierten Aussagen ist
  nicht Teil der automatischen Prüfung und bleibt gesondert zu leisten.
  Quelle: `README.md`, Abschnitt „Nachvollziehen“; `docs/abdeckung.md`.
- Es gibt bisher keine `LICENSE`-Datei im Repository. Lizenzfragen
  bitte nicht in einem Beitrags-Pull-Request entscheiden, sondern
  vorher mit dem Maintainer klären. Das Fehlen der Datei wurde am
  10. Dezember 2026 im Repository geprüft.
- Für weitere Rechtsgebiete gilt die Ausbaureihenfolge in
  `docs/ausbau.md`: erst das BGB in zusammenhängenden Paketen, dann
  Zuständigkeit und Regelungswirkung, dann weitere Rechtsgebiete nach
  ihren Abhängigkeiten.
- Diese Datei selbst ist bisher vom Maintainer nicht bestätigt. Was
  hier als **Vorschlag** steht, kann er ändern oder streichen.
