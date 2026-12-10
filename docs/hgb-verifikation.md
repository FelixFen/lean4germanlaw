# Quellen und Prüfung des HGB

Die Normpakete verwenden das archivierte XML vom 4. Dezember 2026 aus Gesetze im Internet. Das Quellenmanifest bindet ZIP und XML über SHA-256. Die Inventur erfasst fünf Bücher, 31 Abschnitte, 665 Paragraphen mit Normtext und die einzelnen sowie zusammengefassten Wegfallkennzeichnungen. Die Ausgangsfassung ist eine nichtamtliche Konsolidierung. Ihre zeitliche Anwendbarkeit auf den konkreten Fall wird eigens festgestellt. [Quellenmanifest](../sources/hgb-manifest.json) · [Inventur](../reports/hgb-inventar.md)

Der Direktabruf vom 10. Dezember 2026 enthält das Anbieter-XML vom 9. Dezember. Der Vergleich prüft bei jedem Einzelparagraphen Text, Metadaten des Paragraphen und Fundstellenkennung. Die geprüften Absatztexte und Fundstellen blieben gleich. Der dokumentweite Standhinweis berichtigt die Zeichensetzung des Datums der letzten Änderung. [Fassungsvergleich](../reports/hgb-fassungsvergleich.json)

Das Handelsrechtsreformgesetz von 1998 ist die einschlägige Verkündungsquelle für die Neuregelung des Kaufmanns- und Firmenrechts. Die Drucksache erläutert auf S. 47–50 den Gewerbemaßstab, die freiwillige Eintragung und die Aufhebung des § 4. Für die Modellregeln ist der Wortlaut im gepinnten HGB maßgeblich. Die prozessuale Darlegungs- und Beweislast sowie die historische Fallanwendung einschließlich Übergangsrecht werden gesondert geprüft. [Bundesgesetzblatt 1998 I S. 1474](https://www.bgbl.de/xaver/bgbl/start.xav?start=%2F%2F%2A%5B%40attr_id%3D%27bgbl198s1474.pdf%27%5D) · [Archivierte BT-Drs. 13/8444](../sources/originals/bt-drs-13-8444/1308444.pdf)

## Gegenproben zum Abschnitt Kaufleute

Die Gegenproben ändern jeweils den Registerbefund, den Zeitpunkt oder eine rechtliche Fallprämisse. Sie laufen getrennt von den Paketfällen als Lean-Beweisziele. Eine fachjuristische Gegenprüfung steht aus. [Lean-Gegenproben](../GermanLegalLean/Verification/HGBMerchantCounterexamples.lean) · [Axiomprotokoll](../reports/hgb-gegenproben-axiome.txt)

| Vorschrift | Erwarteter Befund |
|---|---|
| § 1 | Ein betriebener Gewerbebetrieb mit dem bezeugten Organisationsbedarf erfüllt die allgemeinen Voraussetzungen auch bei vollständigem Registerbefund ohne Eintragung. |
| § 2 | Eine erst später wirksame Löschung lässt die Eintragung am Bewertungsstichtag bestehen. Ein Antrag vor Eintragung öffnet den Löschungsweg nach Satz 3 nicht. |
| § 3 | Der verkleinerte Forstbetrieb kann nach § 3 weiterhin wirksam eingetragen sein. Die bis dahin geltenden allgemeinen Löschungsvorschriften hängen von der rechtlich zugeordneten Eintragung ab. |
| § 5 | Die Berufung auf die Eintragung muss im geprüften Zeitpunkt erfolgt sein. |
| § 6 | Die bezeugte Stellung als Handelsgesellschaft und Formkaufmann bleibt auch ohne tatsächlichen Gewerbebetrieb im Fall erhalten. |
| § 7 | Die Wirkung der öffentlich-rechtlichen Beschränkung setzt eine unabhängig festgestellte handelsrechtliche Grundlage voraus. |

## Aufrufe

```bash
lake exe hgb-demo --json
python3 scripts/verify_hgb.py --clean --section 010010
python3 scripts/verify_hgb.py --inventory
python3 scripts/verify_hgb.py --compare PFAD-ZUR-HGB-XML
```

Der Prüflauf erstellt Inventur, Abdeckungsbericht, vollständige Fallbelege, Paket- und Gegenprobenaxiome sowie den Fassungsvergleich neu. Die Abschnittsprüfung verlangt Regel- und Nachweisabdeckung für jeden Paragraphen mit Normtext im gewählten Abschnitt. Das Fallarchiv enthält die vollständigen Ableitungen und die verbundenen Quellanker. [Paketbericht](../reports/hgb-pakete.md) · [Paketaxiome](../reports/hgb-pakete-axiome.txt) · [Fallarchiv](../reports/hgb-pakete-faelle.json.gz)
