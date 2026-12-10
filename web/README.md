# Normenexplorer

Das §-Register durchsucht die Nummern, Überschriften und Gliederung des BGB und HGB. Jeder Treffer öffnet eine eigene Normseite mit dem gepinnten Gesetzestext. Für § 10 HGB bietet der Explorer einen Fallvergleich mit Zeitachse, Feststellungen und Lean-Nachweisen.

## Lokal starten

```sh
cd web
bun install --frozen-lockfile
bun run dev --hostname 127.0.0.1
```

Die Startseite führt zu `/hgb/10`. `bun run build` erstellt den Produktionsbuild. `bun run typecheck` prüft die TypeScript-Typen.

## Daten aus den Berichten

- Die Normseiten lesen die Inventar- und Normpaketberichte über `data/laws.json`. Der BGB verwendet die Berichte aus `reports/`, das HGB den exportierten, komprimierten Quellstand. Neue §§ mit Quelltext erhalten automatisch eine Route `/<gesetz>/<paragraph>` samt Modellbezügen, sobald ihre Berichte aktualisiert sind.
- Für das HGB enthält `data/` das komprimierte Inventar und den Paketbericht sowie einen Auszug aus dem Fallarchiv für die Zeitachse. Die Dateien dokumentieren den verwendeten Normenstand. Der Fallvergleich nennt außerdem die Git-Revision. Der Fallauszug enthält den SHA-256-Wert der Normenquelle und die XML-Dokument-ID von § 10.
- Die vier Fallausgänge und ihre Begründungen stammen aus den ausführbaren Lean-Fällen. Die Zeitachse verwendet deren Kalenderdaten und Tagessekunden. Der gemeinsame Tagesablauf stammt aus der gestützten Feststellung des Referenzfalls. Die Oberfläche zeigt die Ergebnisse für diese Fälle an und berechnet sie nicht neu.

Den HGB-Auszug kann man aus einer lokal verfügbaren Git-Revision mit HGB-Berichten aktualisieren.

```sh
bun run export:hgb 2e2599324d1ee4d1d1717057751c75ff111f1642
```

## Fassungsvergleich

`/bgb/130#fassungsvergleich` verbindet die Textänderungen mit aktuellen Modellregeln, Fallbezügen und weiteren §§ im selben Normpaket. Die markierten Verknüpfungen sind Prüfpunkte für den neuen Wortlaut. Die beiden Archive werden mit ihren Quellständen gezeigt. Das Datum des Inkrafttretens erscheint bei strukturiert belegten Verkündungsnachweisen separat.

Die Komponente zeigt automatisch alle Einträge des in `data/laws.json` hinterlegten Vergleichsberichts an. Das Format verlangt `older`, `newer`, `activeSnapshot` und `changes` mit `before` und `after` pro Norm. Pro neuer Änderung oder neuem § ist keine React-Datei nötig. Audits erscheinen automatisch bei allen §§, die im eingetragenen Auditbericht enthalten sind.

## Gegenproben aus Lean-Fällen

`/hgb/10#gegenprobe` zeigt zwei ausgeführte Fälle mit demselben Prüfgegenstand, Stichtag und Auslegungsprofil. Der Vergleich hebt unterschiedliche Fallannahmen und abweichende Feststellungen hervor. Das Programm wählt für jede Aussage mit geeigneten Fallpaaren einen Vergleich aus den registrierten Fallbezügen. Die Fallannahmen und die Ergebnisse bleiben auf den archivierten Modelllauf zurückführbar.

`caseArchive` in `data/laws.json` bezeichnet das zum Quellenstand passende Paketarchiv. Für neu hinzugefügte §§, Aussagen und Fälle erzeugen die Berichte dadurch auch die passenden Gegenproben. In React bleibt dieselbe Normseite zuständig. Für einen neuen Gesetzesbestand wird die Berichtsquelle einmal eingetragen.

[US Codex](https://uscodex.org/about) dient als Referenz für die Suche nach Zitationen und direkte Links zu einzelnen Normen.

## Abhängigkeiten und reproduzierbare Prüfungen

Auf `/hgb/10#pruefung` zeigt der Pilot zu §§ 8a–10 HGB die belegten Gesetzesverweise, die Importpfade zwischen den Lean-Modulen und die Ergebnisse einer neu ausgeführten Fallprüfung. Im Prüfprotokoll bedeutet `Zu prüfen`, dass ein Prüfschritt offen blieb. Die Grenzfallmatrix zeigt die gestützten, widerlegten und offenen Feststellungen des Modells.

Voraussetzungen sind Bun, Git, `tar` und Lake für die Lean-Version der gewählten Revision. `LEAN_AUDIT_LAKE` kann auf eine lokale Lake-Binärdatei zeigen, wenn `lake` nicht im Suchpfad liegt. Die eingetragene Git-Revision muss lokal verfügbar sein. Der Lauf baut die versionierten Lean-Dateien in einem temporären Verzeichnis.

```sh
cd web
bun test
bun run audit:law audits/hgb-register.json data/hgb-register-audit.json --check
```

Für ein anderes Gesetz dieselbe Befehlsform mit eigener JSON-Konfiguration verwenden. `law` wählt `reports/<law>-inventar.json` und `reports/<law>-pakete-faelle.json.gz`. Das Inventar muss eine der vorhandenen Strukturen (`rows` oder `chapters[].provisions`) verwenden. `leanRegistry` bezeichnet das Lean-Modul mit der Liste der Pakete und dem gepinnten Normenstand. Der Lauf prüft die Deklarationen und Fälle für den gesamten Prüfbereich in einem Lean-Prozess. `leanRegistry.packages` kann für gezielte Läufe auch eine Zuordnung von Paket-IDs zu Lean-Deklarationen sein. Ohne `sections` oder `sectionRange` werden alle §§ mit Normtext berücksichtigt. Neue Pakete werden aus den Berichten der gewählten Revision übernommen. Zum Aktualisieren des Exports die Revision in der Konfiguration setzen und den Befehl ohne `--check` ausführen.

Die allgemeinen Prüfungen gleichen Wortlaut, XML-Kennungen, Fallbezüge und Lean-Ergebnisse ab. Geprüfte Verweisstellen und fachspezifische Erwartungen an Grenzfälle stehen in der Konfiguration. Einzelverweise mit ausdrücklicher Gesetzesabkürzung können automatisch geprüft werden. Übrige Verweisstellen bleiben zur Prüfung ausgewiesen. Beim HGB-Pilot werden gestützte Bekanntmachungszeitpunkte desselben Gegenstands verglichen. Jeder Prüffall steht für die Daten und Annahmen im Lean-Modell.
