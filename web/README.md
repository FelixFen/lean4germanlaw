# Normenexplorer

Das §-Register durchsucht die Nummern, Überschriften und Gliederung des BGB und HGB. Die Treffer führen zum Gesetzestext. Für § 10 HGB bietet der Explorer einen Fallvergleich mit Zeitachse, Feststellungen und Lean-Nachweisen.

## Lokal starten

```sh
cd web
bun install --frozen-lockfile
bun run dev --hostname 127.0.0.1
```

Die Startseite führt zu `/hgb/10`. `bun run build` erstellt den Produktionsbuild. `bun run typecheck` prüft die TypeScript-Typen.

## Daten aus den Berichten

- Der BGB-Index entsteht aus `reports/bgb-inventar.json` und `reports/bgb-pakete.json`. Das Register enthält einzelne §§ mit Quelltext.
- Für das HGB enthält `data/` einen kompakten Auszug aus dem Inventar und dem Fallarchiv. Die Dateien dokumentieren den verwendeten Normenstand. Der Fallvergleich nennt außerdem die Git-Revision. Der Fallauszug enthält den SHA-256-Wert der Normenquelle und die XML-Dokument-ID von § 10.
- Die vier Fallausgänge und ihre Begründungen stammen aus den ausführbaren Lean-Fällen. Die Zeitachse verwendet deren Kalenderdaten und Tagessekunden. Der gemeinsame Tagesablauf stammt aus der gestützten Feststellung des Referenzfalls. Die Oberfläche zeigt die Ergebnisse für diese Fälle an und berechnet sie nicht neu.

Den HGB-Auszug kann man aus einer lokal verfügbaren Git-Revision mit HGB-Berichten aktualisieren.

```sh
bun run export:hgb 2e2599324d1ee4d1d1717057751c75ff111f1642
```

[US Codex](https://uscodex.org/about) dient als Referenz für die Suche nach Zitationen und direkte Links zu einzelnen Normen.
