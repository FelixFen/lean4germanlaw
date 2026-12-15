# Strafgesetzbuch (StGB) in Lean

Die StGB-Normpakete folgen demselben Paketmuster wie BGB und HGB: Jede
Aussage ist an ihren Wortlautausschnitt im gepinnten GiI-XML gebunden und
einer ausführbaren Lean-Regel, einem Theoreme und ausgeführten Fällen
zugeordnet. Grundlage ist die Fassung mit Build `20260928220002`
(zuletzt geändert durch Art. 1 G v. 20.3.2026 I Nr. 95), archiviert unter
`sources/originals/` und über [das Manifest](../sources/stgb-manifest.json)
geführt. Derselbe Bestand dient den BGB-Paketen zu §§ 259–261 und 2339 als
Anschlussquelle.

## Inventar und Abdeckung

`python3 scripts/verify_stgb.py --inventory` gibt das strukturelle Inventar
als JSON aus; die Berichte liegen als
[Inventar (Markdown)](../reports/stgb-inventar.md) und
[Inventar (JSON)](../reports/stgb-inventar.json) vor. `python3
scripts/stgb_sources.py section <Paragraph>` gibt den normierten Absatztext
mit Dokumentkennung und Abschnittshash eines Paragraphen aus (Arbeitsgrundlage
für neue Paketaussagen).

## Pakete

Pakete liegen in `GermanLegalLean/Statutes/StGB/`, werden in `Packages.lean`
registriert und über `stgb-demo` ausgeführt. Quellenakten liegen in
`sources/stgb-packages/<id>.json`, die Hilfstypen (Guard, Branch, PackageCase,
Package) stammen wie beim BGB aus `Core` und dem BGB-Paketmodul; die Datei
`Statutes/StGB/Package.lean` ergänzt Zeit- und Schwellenhilfen für die hier
ergänzten Pakete.
`python3 scripts/verify_stgb.py` baut `stgb-demo`, prüft die
Paketaussagen gegen die Inventur, auditiert Regeln und Theoreme (Typ und
Axiome) und gleicht die ausgeführten Fälle ab; die Berichte entstehen unter
`reports/stgb-pakete.md`, `reports/stgb-pakete.json` und
`reports/stgb-pakete-axiome.txt`.

Neben den in der README unter „StGB-Pilot“ verzeichneten sechzehn Paketen
des Allgemeinen Teils ergänzt dieser Stand dreizehn Pakete:

- `territorial-scope` (§§ 3–9): die Kataloge der §§ 5 und 6 je Nummer;
- `personal-concepts` (§§ 10–11): Jugendstrafrechts-Verweisung und die
  Legaldefinitionen einzeln;
- `sentencing` (§§ 46–47): Zumessungsgrundlagen, Ausgleich, Kronzeuge;
- `suspension` (§§ 56–59c): Auflagen, Weisungen, Widerruf, Reststrafe,
  Verwarnung;
- `measures` (§§ 61–67h): Katalog, Unterbringungen, Sicherungsverwahrung;
- `forfeiture` (§§ 73–74f): Taterträge, Wertersatz, Gegenstände, Dritte;
- `false-testimony` (§§ 153–158, 161), `insult` (§§ 185–188, 193),
  `homicide` (§§ 211–213), `bodily-harm` (§§ 223–228), `fraud`
  (§§ 263–263a), `embezzlement` (§§ 266–266b) und `document-offences`
  (§§ 267, 271, 273, 274) aus dem Besonderen Teil.

Einzelne Paragraphen sind dabei in zwei Paketen gebunden (etwa `§ 3` in
`territorial-scope` und `time-and-place`, `§ 46a` in `sentencing` und
`sentencing-thresholds`, `§ 67d` in `measures` und `measure-duration`); der
Paketbericht weist die Zuordnung je Paragraph aus. Die Tatbestandsdelikte
des Besonderen Teils schließen die Lücken, die die BGB-Pakete als Übergaben
zur gesonderten strafrechtlichen Prüfung ausgewiesen hatten.

## Modellierung

`Facts`-Datensätze halten festgestellte Voraussetzungen als `Evidence`
(ja/nein/offen/streitig). Rechenbare Schwellen des Gesetzes – etwa § 12
Abs. 1, Tagessatzgrenzen des § 40, die Rahmenverschiebung des § 49 oder die
Verjährungstabelle des § 78 – werden als `Nat`-Vergleiche mit
`.check`-Prämissen geprüft und per `by decide` bewiesen. Unbestimmte
Merkmale – Vorsatz, Tatherrschaft, Irrtum, Prognosen, „mildestes Gesetz“ –
sind benannte Fallprämissen und werden nie aus dem Fehlen eines Belegs
abgeleitet. Was ein Paket nicht leistet (Fassungswahl, Gesamtwürdigungen,
Verweisungen), steht in den `limits` seiner Quellenakte und im Paketbericht.

## Neues Paket

1. Wortlaut per `stgb_sources.py section <n>` lesen; Aussagen je Absatz,
   Satz und Nummer mit wörtlichen Ausschnitten in
   `sources/stgb-packages/<id>.json` verzeichnen.
2. Lean-Modul mit `Facts`, `Outcome`, Regeln, `by decide`-Theoremen und
   Fällen anlegen; jede im Guard zitierte Quellenkennung in die
   Quellenliste des Zweigs aufnehmen.
3. In `Packages.lean` importieren und registrieren; `lake build stgb-demo`
   und `python3 scripts/verify_stgb.py` laufen lassen.
