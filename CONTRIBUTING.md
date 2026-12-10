# Beitragen zu GermanLegalLean

GermanLegalLean formalisiert deutsches Recht in Lean 4, beginnend mit dem BGB.
Beiträge sind willkommen, insbesondere neue Normpakete. Dieses Dokument
beschreibt den kleinsten Weg zu einem prüffähigen Pull Request.

## Voraussetzungen

- Lean und Lake aus der stabilen Toolchain **Lean 4.19.0**, zum Beispiel
  über Elan mit der Datei `lean-toolchain`.
- Python 3 (Standardbibliothek) für Quellenprüfung und Markdown-Ausgabe.
- Der formale Kern verwendet Init und Std. Es gibt keine
  Mathlib-Abhängigkeit.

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

Ein Pull Request sollte in der Regel **ein Paket** enthalten, damit er
unabhängig geprüft werden kann. Größere Vorhaben bitte vorher in einem
Issue oder in der Pull-Request-Beschreibung in Pakete aufteilen.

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

- Kein `sorry` in neuem Code.
- Keine neuen Axiomabhängigkeiten außer den im Protokoll ausgewiesenen
  Standardaxiomen `propext`, `Quot.sound` und `Classical.choice`.
- Neue Theoreme müssen durch die vorgesehenen Prüfungen laufen; ein
  bestandener Build allein genügt nicht.

Für einen einzelnen Fall steht `lake exe legal-demo --case FALL-ID --json`
zur Verfügung, für ein Paket
`lake exe legal-demo --package <paket-id>`.

## Pull Request einreichen

- Ziel-Branch ist `work`.
- Branch-Name: kurz und sprechend, zum Beispiel
  `docs/contributing` oder `bgb/§-293-creditor-default`.
- Titel: kurz und sachlich, zum Beispiel
  `CONTRIBUTING: Anleitung für neue Normpakete`.
- Beschreibung: welches Paket beziehungsweise welche Änderung, welche
  Paragraphen und Aussagen, welche Fälle, welche Prüfungen gelaufen
  sind (`lake build`, `scripts/check_bgb.sh`,
  `scripts/verify.sh --clean`) und was bewusst offen bleibt.

Dokumentationsbeiträge, etwa zur README, zu `docs/` oder zu diesem
Dokument, sind ebenfalls willkommen und folgen denselben Prüfschritten,
soweit sie Berichte oder Befehle betreffen.

## Was noch offen ist

- Eine fachjuristische Validierung der formalisierten Aussagen ist
  nicht Teil der automatischen Prüfung und bleibt gesondert zu leisten.
- Es gibt bisher keine `LICENSE`-Datei im Repository. Lizenzfragen
  bitte nicht in einem Beitrags-Pull-Request entscheiden, sondern
  vorher mit dem Maintainer klären.
- Für weitere Rechtsgebiete gilt die Ausbaureihenfolge in
  `docs/ausbau.md`: erst das BGB in zusammenhängenden Paketen, dann
  Zuständigkeit und Regelungswirkung, dann weitere Rechtsgebiete nach
  ihren Abhängigkeiten.
