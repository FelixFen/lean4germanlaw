# Modellierungsstand der ZPO-Normpakete

Die Quellenprüfung bindet jede Paketaussage an `zpo-gii-xml-20261130215505` und an ihren Textausschnitt. Absatz und Listennummer stammen aus dem XML. Satznummern bezeichnen die fachlich zugeordneten Sätze des Wortlauts. [Quellenmanifest](../sources/zpo-manifest.json) · [Maschinenlesbarer Bericht](zpo-pakete.json) · [Vollständige Fallbelege als JSON-Archiv](zpo-pakete-faelle.json.gz)

64 der 1073 Paragraphen mit Quellentext haben mindestens eine verknüpfte ausführbare Regel. Die Normpakete enthalten 114 modellierte Aussagen. Der Prämissenstatus ist 0 Aussagen zugeordnet. Offen sind 0. Für 0 Paragraphen ist das Aussageninventar fachlich als vollständig ausgewiesen. Davon sind bei 0 Paragraphen alle inventarisierten Aussagen im jeweils angegebenen Umfang modelliert. Die Zähler beziehen sich auf das Aussageninventar. Offene Sachverhaltsmerkmale stehen bei den einzelnen Fällen. Der JSON-Bericht weist die Regelbindung jedes Paragraphen mit Quellentext unter `paragraphCoverage` einzeln aus.

Lean prüfte 24 Beweisterme und 122 Regelbezeichner. Der Bericht bestätigt die Quellenrückverweise aus 62 ausgeführten Fällen. Die JSON-Verknüpfungen zu auditierten Theoremen beziehen sich auf die dem Fall zugeordneten Aussagen. Den Beweisumfang bestimmt der jeweilige Satz in Lean.

Für 1 der 114 modellierten Paketaussagen enthalten die ausdrücklich zugeordneten Fälle sowohl einen gestützten als auch einen widerlegten Folgenbefund mit direktem Bezug auf dieselbe Aussage. Der JSON-Bericht nennt diese Fall-IDs und offene Befunde je Aussage in `caseEvidenceByStatus`. Die Übersicht macht sichtbar, wo ein dokumentierter widerlegender Fallbefund fehlt.

| Buch | Paragraphen mit Quellentext | Mit Regelbindung | Ohne Regelbindung |
|---|---:|---:|---:|
| 1 · Allgemeine Vorschriften | 258 | 56 | 202 |
| 2 · Verfahren im ersten Rechtszug | 257 | 8 | 249 |
| 3 · Rechtsmittel | 69 | 0 | 69 |
| 4 · Wiederaufnahme des Verfahrens | 14 | 0 | 14 |
| 5 · Urkunden- und Wechselprozess | 15 | 0 | 15 |
| 6 · Weitere besondere Verfahren | 9 | 0 | 9 |
| 7 · Mahnverfahren | 20 | 0 | 20 |
| 8 · Zwangsvollstreckung | 317 | 0 | 317 |
| 9 · (weggefallen) | 0 | 0 | 0 |
| 10 · Schiedsrichterliches Verfahren | 42 | 0 | 42 |
| 11 · Justizielle Zusammenarbeit in der Europäischen Union | 56 | 0 | 56 |
| 12 · Erprobung und Evaluierung | 16 | 0 | 16 |

## Prozessbevollmächtigte und Prozessvollmacht (§§ 78–89 ZPO)

[Quellenzuordnung](../sources/zpo-packages/authorised-representatives.json) · [Lean-Modul](../GermanLegalLean/Statutes/ZPO/AuthorisedRepresentatives.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 78 | 4 | 0 | 0 | 0 | Teilinventar |
| § 79 | 4 | 0 | 0 | 0 | Teilinventar |
| § 80 | 2 | 0 | 0 | 0 | Teilinventar |
| § 81 | 1 | 0 | 0 | 0 | Teilinventar |
| § 82 | 1 | 0 | 0 | 0 | Teilinventar |
| § 85 | 2 | 0 | 0 | 0 | Teilinventar |
| § 86 | 1 | 0 | 0 | 0 | Teilinventar |
| § 88 | 1 | 0 | 0 | 0 | Teilinventar |
| § 89 | 1 | 0 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Gerichtszug und die Frage, ob Anwaltszwang besteht, sowie alle Vertretungsbefugnisse sind Eingaben; eine Prüfung der Zulassung einzelner Rechtsanwälte oder der Katalogfälle des § 79 Abs. 2 Satz 2 Nr. 1 bis 3 im Einzelnen ist nicht modelliert.
- § 78 Abs. 2 (Beschäftigte öffentlicher Stellen in der Nichtzulassungsbeschwerde), § 83, § 84, § 87 und der Beistand des § 90 sind nicht modelliert; § 79 Abs. 2 wird nur mit Satz 1 (Rechtsanwalt als Bevollmächtigter) erfasst.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `zpo-rep-landgericht` | Anwaltsprozess vor dem Landgericht. | Vertretung durch einen Rechtsanwalt ist geboten und erfolgt | 0 | 16 |
| `zpo-rep-bgh` | Verfahren vor dem Bundesgerichtshof mit zugelassenem Rechtsanwalt. | Vertretung durch einen Rechtsanwalt ist geboten und erfolgt · Vertretung durch einen beim Bundesgerichtshof zugelassenen Rechtsanwalt | 0 | 15 |
| `zpo-rep-commissioned` | Handlung vor beauftragtem Richter oder Urkundsbeamten. | Vertretung durch einen Rechtsanwalt ist geboten und erfolgt · Anwaltszwang gilt für diese Handlung nicht | 0 | 15 |
| `zpo-rep-self-lawyer` | Berechtigter Rechtsanwalt vertritt sich selbst. | Vertretung durch einen Rechtsanwalt ist geboten und erfolgt · Der berechtigte Rechtsanwalt kann sich selbst vertreten | 0 | 15 |
| `zpo-rep-party-process` | Parteiprozess ohne Anwaltszwang, zugleich anwaltlicher Bevollmächtigter. | Die Partei kann den Rechtsstreit selbst führen · Vertretung durch einen Rechtsanwalt als Bevollmächtigten | 1 | 14 |
| `zpo-rep-unauthorised` | Nicht vertretungsbefugter Bevollmächtigter vor Zurückweisung. | Vertretung durch einen Rechtsanwalt ist geboten und erfolgt · Zurückweisung des nicht vertretungsbefugten Bevollmächtigten · Handlungen und Zustellungen bis zur Zurückweisung sind wirksam | 0 | 14 |
| `zpo-rep-power-filed` | Schriftliche Vollmacht zu den Gerichtsakten. | Vertretung durch einen Rechtsanwalt ist geboten und erfolgt · Vollmacht schriftlich zu den Gerichtsakten eingereicht · Nachreichung der Vollmacht, gegebenenfalls mit gerichtlich bestimmter Frist | 0 | 14 |
| `zpo-rep-power-scope` | Umfang der Prozessvollmacht einschließlich Nebenverfahren. | Vertretung durch einen Rechtsanwalt ist geboten und erfolgt · Prozessvollmacht ermächtigt zu allen den Rechtsstreit betreffenden Prozesshandlungen · Vollmacht für das Nebenverfahren umfasst | 0 | 14 |
| `zpo-rep-binding` | Wirkung und Fortbestand der Prozessvollmacht. | Vertretung durch einen Rechtsanwalt ist geboten und erfolgt · Prozesshandlungen des Bevollmächtigten verpflichten die Partei · Das Verschulden des Bevollmächtigten steht dem Verschulden der Partei gleich · Fortbestand der Prozessvollmacht trotz Veränderung | 0 | 13 |
| `zpo-rep-lack` | Vollmachtmangel und mündliche Genehmigung. | Vertretung durch einen Rechtsanwalt ist geboten und erfolgt · Rüge des Mangels der Vollmacht durch den Gegner · Die Partei muss die Prozessführung gegen sich gelten lassen | 0 | 14 |

## Klageerhebung, Rechtshängigkeit und Klagerücknahme (§§ 253–276 ZPO)

[Quellenzuordnung](../sources/zpo-packages/commencement.json) · [Lean-Modul](../GermanLegalLean/Statutes/ZPO/Commencement.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 253 | 3 | 0 | 0 | 0 | Teilinventar |
| § 261 | 3 | 0 | 0 | 0 | Teilinventar |
| § 263 | 1 | 0 | 0 | 0 | Teilinventar |
| § 264 | 1 | 0 | 0 | 0 | Teilinventar |
| § 269 | 3 | 0 | 0 | 0 | Teilinventar |
| § 271 | 2 | 0 | 0 | 0 | Teilinventar |
| § 274 | 2 | 0 | 0 | 0 | Teilinventar |
| § 276 | 1 | 0 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Kalendervereinfachung: Tick sind Tage; zwei Wochen zählen 14 und ein Monat vereinfachend 30 Tage. Die Verschiebung des § 222 Abs. 2 ZPO und die Folgen des § 276 Abs. 2 für eine fehlende Anzeige sind nicht modelliert.
- § 270 (formlose Mitteilung), die besonderen Klagearten der §§ 254 bis 260, § 265 bis 268 und die Fristen des frühen ersten Termins des § 275 werden nicht erfasst.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `zpo-filing-basic` | Klageerhebung mit allen Pflichtangaben, Rechtshängigkeit und Anzeige in der Notfrist. | Klageerhebung durch Zustellung der Klageschrift · Bezeichnung von Parteien, Gericht, Gegenstand, Grund und Antrag · Begründung der Rechtshängigkeit durch Klageerhebung · Unverzügliche Zustellung der Klageschrift · Aufforderung zur Bestellung eines Rechtsanwalts bei Zustellung · Mindestens zwei Wochen Einlassungsfrist bis zum Termin · Schriftliche Verteidigungsanzeige in der Notfrist | 2 | 6 |
| `zpo-filing-abroad` | Auslandszustellung mit Monatsfristen. | Klageerhebung durch Zustellung der Klageschrift · Bezeichnung von Parteien, Gericht, Gegenstand, Grund und Antrag · Begründung der Rechtshängigkeit durch Klageerhebung · Unverzügliche Zustellung der Klageschrift · Aufforderung zur Bestellung eines Rechtsanwalts bei Zustellung · Mindestens zwei Wochen Einlassungsfrist bis zum Termin · Ein Monat Einlassungsfrist bei Auslandszustellung · Schriftliche Verteidigungsanzeige in der Notfrist | 1 | 6 |
| `zpo-filing-short` | Termin und Verteidigungsanzeige zu früh beziehungsweise zu spät. | Klageerhebung durch Zustellung der Klageschrift · Bezeichnung von Parteien, Gericht, Gegenstand, Grund und Antrag · Begründung der Rechtshängigkeit durch Klageerhebung · Unverzügliche Zustellung der Klageschrift · Aufforderung zur Bestellung eines Rechtsanwalts bei Zustellung | 4 | 6 |
| `zpo-filing-amendment` | Rechtshängigkeitswirkungen und Klageänderung. | Klageerhebung durch Zustellung der Klageschrift · Bezeichnung von Parteien, Gericht, Gegenstand, Grund und Antrag · Begründung der Rechtshängigkeit durch Klageerhebung · Keine anderweitige Anhängigmachung während der Rechtshängigkeit · Zuständigkeit wird durch Veränderung der Umstände nicht berührt · Klageänderung mit Einwilligung oder als sachdienlich · Klageantragserweiterung ohne Grundänderung ist keine Klageänderung · Unverzügliche Zustellung der Klageschrift · Aufforderung zur Bestellung eines Rechtsanwalts bei Zustellung · Mindestens zwei Wochen Einlassungsfrist bis zum Termin · Schriftliche Verteidigungsanzeige in der Notfrist | 2 | 2 |
| `zpo-filing-withdrawal` | Klagerücknahme vor Beklagtenverhandlung ohne Widerspruch in zwei Wochen. | Klageerhebung durch Zustellung der Klageschrift · Bezeichnung von Parteien, Gericht, Gegenstand, Grund und Antrag · Begründung der Rechtshängigkeit durch Klageerhebung · Rücknahme ohne Einwilligung vor Beginn der Beklagtenverhandlung · Einwilligung gilt nach zwei Wochen ohne Widerspruch als erteilt · Zurückgenommene Klage gilt als nicht anhängig geworden · Unverzügliche Zustellung der Klageschrift · Aufforderung zur Bestellung eines Rechtsanwalts bei Zustellung · Mindestens zwei Wochen Einlassungsfrist bis zum Termin · Schriftliche Verteidigungsanzeige in der Notfrist | 1 | 4 |
| `zpo-filing-withdrawal-objection` | Fristgerechter Widerspruch gegen die Rücknahme. | Klageerhebung durch Zustellung der Klageschrift · Bezeichnung von Parteien, Gericht, Gegenstand, Grund und Antrag · Begründung der Rechtshängigkeit durch Klageerhebung · Rücknahme ohne Einwilligung vor Beginn der Beklagtenverhandlung · Zurückgenommene Klage gilt als nicht anhängig geworden · Unverzügliche Zustellung der Klageschrift · Aufforderung zur Bestellung eines Rechtsanwalts bei Zustellung · Mindestens zwei Wochen Einlassungsfrist bis zum Termin · Schriftliche Verteidigungsanzeige in der Notfrist | 2 | 4 |

## Grundsätze der Prozesskosten und Kostenfestsetzung (§§ 91–103 ZPO)

[Quellenzuordnung](../sources/zpo-packages/costs-basic.json) · [Lean-Modul](../GermanLegalLean/Statutes/ZPO/CostsBasic.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 91 | 2 | 0 | 0 | 0 | Teilinventar |
| § 91a | 2 | 0 | 0 | 0 | Teilinventar |
| § 92 | 2 | 0 | 0 | 0 | Teilinventar |
| § 93 | 1 | 0 | 0 | 0 | Teilinventar |
| § 96 | 1 | 0 | 0 | 0 | Teilinventar |
| § 97 | 1 | 0 | 0 | 0 | Teilinventar |
| § 98 | 1 | 0 | 0 | 0 | Teilinventar |
| § 103 | 2 | 0 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Gebührenhöhen, Streitwertfestsetzung und die Bemessung notwendiger Kosten sind Eingaben; das RVG und das GKG sind nicht modelliert. Ermessensentscheidungen des Gerichts (etwa § 92 Abs. 2, § 96) sind Evidence-Prämissen.
- Die Notfrist des § 91a Abs. 1 Satz 2 wird als 14-Tage-Tick gerechnet; eine Verschiebung nach § 222 Abs. 2 ZPO (Sonnabend, Sonntag, Feiertag) und andere Kalendereffekte sind nicht modelliert.
- §§ 99 bis 102 und § 104 werden nicht erfasst.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `zpo-costs-loser` | Unterliegende Partei mit notwendigen Kosten und Anwaltsgebühren. | Die unterliegende Partei trägt die notwendigen Kosten des Rechtsstreits · Gesetzliche Gebühren und Auslagen des Anwalts der obsiegenden Partei sind zu erstatten | 0 | 10 |
| `zpo-costs-settled` | Erledigungserklärung ohne Widerspruch innerhalb der Notfrist. | Die unterliegende Partei trägt die notwendigen Kosten des Rechtsstreits · Gesetzliche Gebühren und Auslagen des Anwalts der obsiegenden Partei sind zu erstatten · Kostenentscheidung nach billigem Ermessen durch Beschluss · Gleiche Kostenentscheidung ohne fristgerechten Widerspruch des Beklagten | 0 | 8 |
| `zpo-costs-settled-late` | Widerspruch erst nach Ablauf der zweiwöchigen Notfrist. | Die unterliegende Partei trägt die notwendigen Kosten des Rechtsstreits · Gesetzliche Gebühren und Auslagen des Anwalts der obsiegenden Partei sind zu erstatten · Kostenentscheidung nach billigem Ermessen durch Beschluss · Gleiche Kostenentscheidung ohne fristgerechten Widerspruch des Beklagten | 0 | 8 |
| `zpo-costs-settled-timely` | Fristgerechter Widerspruch gegen die Erledigungserklärung. | Die unterliegende Partei trägt die notwendigen Kosten des Rechtsstreits · Gesetzliche Gebühren und Auslagen des Anwalts der obsiegenden Partei sind zu erstatten · Kostenentscheidung nach billigem Ermessen durch Beschluss | 1 | 8 |
| `zpo-costs-partial` | Teilweises Obsiegen und Unterliegen beider Seiten. | Die unterliegende Partei trägt die notwendigen Kosten des Rechtsstreits · Gesetzliche Gebühren und Auslagen des Anwalts der obsiegenden Partei sind zu erstatten · Kosten sind gegeneinander aufzuheben oder verhältnismäßig zu teilen · Gerichtskosten fallen jeder Partei zur Hälfte zur Last | 0 | 8 |
| `zpo-costs-ack` | Sofortiges Anerkenntnis ohne Veranlassung zur Klage. | Die unterliegende Partei trägt die notwendigen Kosten des Rechtsstreits · Gesetzliche Gebühren und Auslagen des Anwalts der obsiegenden Partei sind zu erstatten · Die Prozesskosten fallen dem Kläger zur Last | 0 | 9 |
| `zpo-costs-means-appeal` | Erfolgloses Verteidigungsmittel und erfolgloses Rechtsmittel. | Die unterliegende Partei trägt die notwendigen Kosten des Rechtsstreits · Gesetzliche Gebühren und Auslagen des Anwalts der obsiegenden Partei sind zu erstatten · Kosten des erfolglosen Mittels werden der Partei auferlegt · Kosten des erfolglosen Rechtsmittels fallen der einlegenden Partei zur Last | 0 | 8 |
| `zpo-costs-settlement` | Abgeschlossener Vergleich ohne abweichende Kostenvereinbarung. | Die unterliegende Partei trägt die notwendigen Kosten des Rechtsstreits · Gesetzliche Gebühren und Auslagen des Anwalts der obsiegenden Partei sind zu erstatten · Vergleichskosten gelten als gegeneinander aufgehoben | 0 | 9 |
| `zpo-costs-fixation` | Geeigneter Titel und Antrag beim erstinstanzlichen Gericht. | Die unterliegende Partei trägt die notwendigen Kosten des Rechtsstreits · Gesetzliche Gebühren und Auslagen des Anwalts der obsiegenden Partei sind zu erstatten · Erstattungsanspruch nur aufgrund eines geeigneten Titels · Festsetzungsantrag beim Gericht des ersten Rechtszuges | 0 | 8 |

## Prozesskostenhilfe (§§ 114–119 ZPO, Ratenberechnung § 115)

[Quellenzuordnung](../sources/zpo-packages/legal-aid.json) · [Lean-Modul](../GermanLegalLean/Statutes/ZPO/LegalAid.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 114 | 2 | 0 | 0 | 0 | Teilinventar |
| § 115 | 7 | 0 | 0 | 0 | Teilinventar |
| § 116 | 1 | 0 | 0 | 0 | Teilinventar |
| § 117 | 2 | 0 | 0 | 0 | Teilinventar |
| § 119 | 1 | 0 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Die Abzüge des § 115 Abs. 1 (Regelsätze, Unterkunft, Mehrbedarfe) sind nicht nachgerechnet; ihr Ergebnis ist das als Eingabe geführte einzusetzende Einkommen in vollen Euro. Zeitabhängige Regelsätze und § 90 SGB XII sind nicht modelliert.
- Die Ratenberechnung arbeitet in vollen Euro und ohne Kalendermonate; Ratenzahlung, Festsetzung im Einzelnen (§ 120), Beiordnung (§ 121) und Aufhebung (§ 124) sind nicht modelliert.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `zpo-aid-granted` | Hinreichende Aussicht, nicht mutwillig, mittleres einzusetzendes Einkommen. | Prozesskostenhilfe wird auf Antrag gewährt · Einzusetzendes Einkommen der Partei · Monatsrate von 250 Euro als Hälfte des einzusetzenden Einkommens · Höchstens 48 Monatsraten, insgesamt höchstens 12000 Euro · Zumutbarer Einsatz des Vermögens · Antrag beim Prozessgericht · Antrag mit Verfassungserklärung und Belegen · Bewilligung für jeden Rechtszug besonders | 3 | 2 |
| `zpo-aid-over600` | Einzusetzendes Einkommen über 600 Euro. | Prozesskostenhilfe wird auf Antrag gewährt · Einzusetzendes Einkommen der Partei · Monatsrate von 500 Euro bei Einkommen über 600 Euro · Höchstens 48 Monatsraten, insgesamt höchstens 24000 Euro · Zumutbarer Einsatz des Vermögens · Antrag beim Prozessgericht · Antrag mit Verfassungserklärung und Belegen · Bewilligung für jeden Rechtszug besonders | 3 | 2 |
| `zpo-aid-no-rate` | Einzusetzendes Einkommen von 18 Euro und kostenfreies Verfahren. | Einzusetzendes Einkommen der Partei · Keine Festsetzung einer Monatsrate unter 10 Euro · Zumutbarer Einsatz des Vermögens · Keine Bewilligung bei voraussichtlich kostenarmen Verfahren · Antrag beim Prozessgericht · Antrag mit Verfassungserklärung und Belegen · Bewilligung für jeden Rechtszug besonders | 4 | 2 |
| `zpo-aid-wanton` | Verständige Partei ohne Hilfe würde absehen. | Mutwilligkeit nach dem Maßstab der verständigen Partei ohne Hilfe · Einzusetzendes Einkommen der Partei · Monatsrate von 250 Euro als Hälfte des einzusetzenden Einkommens · Höchstens 48 Monatsraten, insgesamt höchstens 12000 Euro · Zumutbarer Einsatz des Vermögens · Antrag beim Prozessgericht · Antrag mit Verfassungserklärung und Belegen · Bewilligung für jeden Rechtszug besonders | 4 | 1 |
| `zpo-aid-legal-person` | Juristische Person und allgemeines Interesse. | Prozesskostenhilfe wird auf Antrag gewährt · Einzusetzendes Einkommen der Partei · Monatsrate von 250 Euro als Hälfte des einzusetzenden Einkommens · Höchstens 48 Monatsraten, insgesamt höchstens 12000 Euro · Zumutbarer Einsatz des Vermögens · Prozesskostenhilfe für juristische Person im allgemeinen Interesse · Antrag beim Prozessgericht · Antrag mit Verfassungserklärung und Belegen · Bewilligung für jeden Rechtszug besonders | 3 | 1 |
| `zpo-aid-cheap` | Erwartete Kosten innerhalb von vier Monatsraten. | Einzusetzendes Einkommen der Partei · Monatsrate von 250 Euro als Hälfte des einzusetzenden Einkommens · Höchstens 48 Monatsraten, insgesamt höchstens 12000 Euro · Zumutbarer Einsatz des Vermögens · Keine Bewilligung bei voraussichtlich kostenarmen Verfahren · Antrag beim Prozessgericht · Antrag mit Verfassungserklärung und Belegen · Bewilligung für jeden Rechtszug besonders | 3 | 2 |

## Parteifähigkeit, Prozessfähigkeit und Vertretung (§§ 50–57 ZPO)

[Quellenzuordnung](../sources/zpo-packages/party-capacity.json) · [Lean-Modul](../GermanLegalLean/Statutes/ZPO/PartyCapacity.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 50 | 1 | 0 | 0 | 0 | Teilinventar |
| § 51 | 2 | 0 | 0 | 0 | Teilinventar |
| § 52 | 1 | 0 | 0 | 0 | Teilinventar |
| § 53 | 2 | 0 | 0 | 0 | Teilinventar |
| § 54 | 1 | 0 | 0 | 0 | Teilinventar |
| § 55 | 1 | 0 | 0 | 0 | Teilinventar |
| § 56 | 2 | 0 | 0 | 0 | Teilinventar |
| § 57 | 1 | 0 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Rechtsfähigkeit, vertragliche Bindungsfähigkeit nach bürgerlichem Recht (Anschluss an die BGB-Geschäftsfähigkeit), Betreuung und Vertretungsverhältnisse sind Eingaben beziehungsweise Evidence-Prämissen; das BGB wird nicht importiert und keine BGB-Geschäftsfähigkeitsregel wird nachgerechnet.
- § 51 Abs. 3 (schriftliche Bevollmächtigung durch nicht prozessfähige volljährige Person), die Rücknahme der Ausschließlichkeitserklärung in § 53 Abs. 2 Satz 3, § 58 sowie die Streitgenossenschaft der §§ 59, 60 sind nicht modelliert.
- Die gerichtliche Prüfung von Amts wegen und die Bestellung eines Prozesspflegers werden nur als prämissengestützte Entscheidungen abgebildet.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `zpo-party-capable` | Rechtsfähige und vertragsfähige Partei. | Die Partei ist parteifähig · Die Partei ist insoweit prozessfähig, als sie sich durch Verträge verpflichten kann | 0 | 8 |
| `zpo-party-incapable` | Rechtsfähig, aber nach der BGB-Prämisse nicht vertragsfähig. | Die Partei ist parteifähig | 1 | 8 |
| `zpo-party-foreign` | Ausländerin ohne Heimat-Prozessfähigkeit, mit Prozessfähigkeit nach Gerichtsortsrecht. | Die Partei ist parteifähig · Die Partei ist insoweit prozessfähig, als sie sich durch Verträge verpflichten kann · Die ausländische Partei gilt als prozessfähig | 0 | 7 |
| `zpo-party-betreuer` | Betreute Partei nach Eingang der Ausschließlichkeitserklärung. | Die Partei ist parteifähig · Die Prozessfähigkeit richtet sich nach den allgemeinen Vorschriften · Der Betreute steht für den weiteren Rechtsstreit einer nicht prozessfähigen Person gleich | 0 | 7 |
| `zpo-party-special-act` | Prozesshandlung mit allgemeiner Ermächtigung. | Die Partei ist parteifähig · Die Partei ist insoweit prozessfähig, als sie sich durch Verträge verpflichten kann · Die einzelne Prozesshandlung ist ohne besondere Ermächtigung gültig | 0 | 7 |
| `zpo-party-defect` | Behebbarer Mangel bei Gefahr im Verzug. | Die Partei ist parteifähig · Das Gericht berücksichtigt den Mangel von Amts wegen · Zulassung zur Prozessführung mit Vorbehalt der Beseitigung des Mangels | 0 | 7 |
| `zpo-party-pfleger` | Nicht prozessfähige Beklagtenseite ohne gesetzlichen Vertreter. | Die Partei ist parteifähig · Bestellung eines besonderen Vertreters bis zum Eintritt des gesetzlichen Vertreters | 1 | 7 |
| `zpo-party-rep-fault` | Verschulden eines gesetzlichen Vertreters. | Die Partei ist parteifähig · Die Partei ist insoweit prozessfähig, als sie sich durch Verträge verpflichten kann · Das Verschulden des gesetzlichen Vertreters steht dem Verschulden der Partei gleich | 0 | 7 |

## Wiedereinsetzung in den vorigen Stand und Fristberechnung (§§ 222–238 ZPO)

[Quellenzuordnung](../sources/zpo-packages/restoration.json) · [Lean-Modul](../GermanLegalLean/Statutes/ZPO/Restoration.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 222 | 1 | 0 | 0 | 0 | Teilinventar |
| § 224 | 2 | 0 | 0 | 0 | Teilinventar |
| § 233 | 2 | 0 | 0 | 0 | Teilinventar |
| § 234 | 4 | 0 | 0 | 0 | Teilinventar |
| § 236 | 3 | 0 | 0 | 0 | Teilinventar |
| § 237 | 1 | 0 | 0 | 0 | Teilinventar |
| § 238 | 2 | 0 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Kalendervereinfachung: Tick sind Tage; zwei Wochen zählen 14, der Monatsfall des § 234 Abs. 1 Satz 2 vereinfachend 30 und ein Jahr 365 Tage. Monatliche Längen, Schaltjahre und die Verschiebung des § 222 Abs. 2 ZPO auf den nächsten Werktag sind nicht modelliert.
- Verschulden, Verhinderung und die Eignung der Gründe sind Evidence-Prämissen; § 235 ist weggefallen und wird nicht erfasst.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `zpo-restoration-timely` | Hindernis an Tick 10 beseitigt, Antrag an Tick 20, Handlung an Tick 22 nachgeholt. | Fristberechnung nach den Vorschriften des BGB · Vereinbarte Verkürzung einer Nicht-Notfrist · Nur gesetzlich als solche bezeichnete Fristen sind Notfristen · Verhinderung ohne Verschulden · Wiedereinsetzungsfrist endet an Tick 24 · Fristbeginn an dem Tag der Hindernisbeseitigung · Antrag vor Ablauf eines Jahres seit Fristende · Form des Antrags nach der versäumten Handlung · Angabe und Glaubhaftmachung der Wiedereinsetzungsgründe · Nachholung der versäumten Prozesshandlung in der Frist · Zuständigkeit des Gerichts der nachgeholten Handlung · Die Wiedereinsetzung ist unanfechtbar · Kosten der Wiedereinsetzung beim Antragsteller · Wiedereinsetzung in den vorigen Stand ist zu gewähren | 2 | 0 |
| `zpo-restoration-late` | Antrag erst an Tick 30 nach der Zweiwochenfrist. | Fristberechnung nach den Vorschriften des BGB · Vereinbarte Verkürzung einer Nicht-Notfrist · Nur gesetzlich als solche bezeichnete Fristen sind Notfristen · Verhinderung ohne Verschulden · Fristbeginn an dem Tag der Hindernisbeseitigung · Antrag vor Ablauf eines Jahres seit Fristende · Form des Antrags nach der versäumten Handlung · Angabe und Glaubhaftmachung der Wiedereinsetzungsgründe · Nachholung der versäumten Prozesshandlung in der Frist · Zuständigkeit des Gerichts der nachgeholten Handlung · Die Wiedereinsetzung ist unanfechtbar · Kosten der Wiedereinsetzung beim Antragsteller | 4 | 0 |
| `zpo-restoration-month` | Begründungsfrist mit Monatsfrist bis Tick 40. | Fristberechnung nach den Vorschriften des BGB · Vereinbarte Verkürzung einer Nicht-Notfrist · Nur gesetzlich als solche bezeichnete Fristen sind Notfristen · Verhinderung ohne Verschulden · Monatsfrist für Begründungsversäumnis endet an Tick 40 · Fristbeginn an dem Tag der Hindernisbeseitigung · Antrag vor Ablauf eines Jahres seit Fristende · Form des Antrags nach der versäumten Handlung · Angabe und Glaubhaftmachung der Wiedereinsetzungsgründe · Nachholung der versäumten Prozesshandlung in der Frist · Zuständigkeit des Gerichts der nachgeholten Handlung · Die Wiedereinsetzung ist unanfechtbar · Kosten der Wiedereinsetzung beim Antragsteller · Wiedereinsetzung in den vorigen Stand ist zu gewähren | 2 | 0 |
| `zpo-restoration-year` | Antrag nach Ablauf der Jahresgrenze. | Fristberechnung nach den Vorschriften des BGB · Vereinbarte Verkürzung einer Nicht-Notfrist · Nur gesetzlich als solche bezeichnete Fristen sind Notfristen · Verhinderung ohne Verschulden · Wiedereinsetzungsfrist endet an Tick 414 · Fristbeginn an dem Tag der Hindernisbeseitigung · Form des Antrags nach der versäumten Handlung · Angabe und Glaubhaftmachung der Wiedereinsetzungsgründe · Nachholung der versäumten Prozesshandlung in der Frist · Zuständigkeit des Gerichts der nachgeholten Handlung · Die Wiedereinsetzung ist unanfechtbar · Kosten der Wiedereinsetzung beim Antragsteller | 4 | 0 |
| `zpo-restoration-presumed` | Fehlende Rechtsbehelfsbelehrung mit gesetzlicher Vermutung. | Fristberechnung nach den Vorschriften des BGB · Vereinbarte Verkürzung einer Nicht-Notfrist · Nur gesetzlich als solche bezeichnete Fristen sind Notfristen · Vermutung fehlenden Verschuldens bei fehlender Belehrung · Wiedereinsetzungsfrist endet an Tick 24 · Fristbeginn an dem Tag der Hindernisbeseitigung · Antrag vor Ablauf eines Jahres seit Fristende · Form des Antrags nach der versäumten Handlung · Angabe und Glaubhaftmachung der Wiedereinsetzungsgründe · Nachholung der versäumten Prozesshandlung in der Frist · Zuständigkeit des Gerichts der nachgeholten Handlung · Die Wiedereinsetzung ist unanfechtbar · Kosten der Wiedereinsetzung beim Antragsteller · Wiedereinsetzung in den vorigen Stand ist zu gewähren | 1 | 1 |

## Sicherheitsleistung und Prozesskostensicherheit (§§ 108–113 ZPO)

[Quellenzuordnung](../sources/zpo-packages/security-for-costs.json) · [Lean-Modul](../GermanLegalLean/Statutes/ZPO/SecurityForCosts.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 108 | 2 | 0 | 0 | 0 | Teilinventar |
| § 109 | 2 | 0 | 0 | 0 | Teilinventar |
| § 110 | 2 | 1 | 0 | 0 | Teilinventar |
| § 111 | 1 | 0 | 0 | 0 | Teilinventar |
| § 112 | 3 | 0 | 0 | 0 | Teilinventar |
| § 113 | 2 | 0 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Art und Höhe der Sicherheit sowie der voraussichtliche Beklagtenaufwand sind Eingaben beziehungsweise gerichtliche Ermessensprämissen; eine Vorschrift zur Bemessung konkreter Beträge wird nicht nachgerechnet.
- § 108 Abs. 2 (entsprechende Anwendung von §§ 234, 235 BGB) und die völkervertraglichen Ausschlusstatbestände des § 110 Abs. 2 Nr. 1, 2, 4 und 5 werden nur gebündelt als Prämisse erfasst; modelliert ist Nr. 3.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `zpo-security-ordered` | Gerichtlich bestimmte Art und Höhe der Sicherheit. | Gericht bestimmt Art und Höhe der Sicherheit · Gerichtliche Festsetzung der Sicherheitshöhe · Wahrscheinlicher Beklagtenaufwand als Bemessungsgrundlage | 1 | 8 |
| `zpo-security-default` | Keine gerichtliche Bestimmung und keine Parteivereinbarung. | Defaultmäßige Bürgschaft oder Hinterlegung · Gerichtliche Festsetzung der Sicherheitshöhe · Wahrscheinlicher Beklagtenaufwand als Bemessungsgrundlage | 1 | 8 |
| `zpo-security-return` | Weggefallener Anlass und abgelaufene Rückgabefrist. | Gericht bestimmt Art und Höhe der Sicherheit · Fristbestimmung zur Einwilligung in die Rückgabe · Anordnung der Rückgabe nach Fristablauf ohne Klagenachweis · Gerichtliche Festsetzung der Sicherheitshöhe · Wahrscheinlicher Beklagtenaufwand als Bemessungsgrundlage | 1 | 6 |
| `zpo-security-foreign` | Kläger ohne EU- oder EWR-Aufenthalt auf Beklagtenverlangen. | Gericht bestimmt Art und Höhe der Sicherheit · Prozesskostensicherheit auf Verlangen des Beklagten · Gerichtliche Festsetzung der Sicherheitshöhe · Wahrscheinlicher Beklagtenaufwand als Bemessungsgrundlage | 2 | 6 |
| `zpo-security-assets` | Hinreichendes Inlandsvermögen des Klägers. | Gericht bestimmt Art und Höhe der Sicherheit · Keine Sicherheitspflicht wegen hinreichender Inlandsdeckung · Gerichtliche Festsetzung der Sicherheitshöhe · Wahrscheinlicher Beklagtenaufwand als Bemessungsgrundlage | 2 | 6 |
| `zpo-security-later` | Nachträglich eintretende Voraussetzungen und unzureichende Sicherheit. | Gericht bestimmt Art und Höhe der Sicherheit · Nachträgliche Prozesskostensicherheit · Gerichtliche Festsetzung der Sicherheitshöhe · Wahrscheinlicher Beklagtenaufwand als Bemessungsgrundlage · Weitere Sicherheit bei unzureichender erster Sicherheit | 1 | 6 |
| `zpo-security-missed` | Fristablauf ohne Leistung der Sicherheit. | Gericht bestimmt Art und Höhe der Sicherheit · Gerichtliche Festsetzung der Sicherheitshöhe · Wahrscheinlicher Beklagtenaufwand als Bemessungsgrundlage · Gerichtlich bestimmte Leistungsfrist · Klage gilt als zurückgenommen oder Rechtsmittel wird verworfen | 1 | 6 |
| `zpo-security-timely` | Leistung der Sicherheit vor der Entscheidung. | Gericht bestimmt Art und Höhe der Sicherheit · Gerichtliche Festsetzung der Sicherheitshöhe · Wahrscheinlicher Beklagtenaufwand als Bemessungsgrundlage · Gerichtlich bestimmte Leistungsfrist | 2 | 6 |

## Zustellung (§§ 166–195 ZPO, Kernarten und Ersatzformen)

[Quellenzuordnung](../sources/zpo-packages/service.json) · [Lean-Modul](../GermanLegalLean/Statutes/ZPO/Service.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 166 | 2 | 0 | 0 | 0 | Teilinventar |
| § 167 | 1 | 0 | 0 | 0 | Teilinventar |
| § 170 | 3 | 0 | 0 | 0 | Teilinventar |
| § 171 | 2 | 0 | 0 | 0 | Teilinventar |
| § 172 | 1 | 0 | 0 | 0 | Teilinventar |
| § 173 | 1 | 0 | 0 | 0 | Teilinventar |
| § 174 | 1 | 0 | 0 | 0 | Teilinventar |
| § 176 | 1 | 0 | 0 | 0 | Teilinventar |
| § 177 | 1 | 0 | 0 | 0 | Teilinventar |
| § 178 | 2 | 0 | 0 | 0 | Teilinventar |
| § 179 | 1 | 0 | 0 | 0 | Teilinventar |
| § 180 | 1 | 0 | 0 | 0 | Teilinventar |
| § 181 | 1 | 0 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Zustellungssachverhalte (Empfängerrolle, Form und tatsächlicher Vorgang) sind Evidence-Prämissen; die Zustellungsurkunde des § 182, die öffentliche Zustellung (§ 185), Auslandszustellung (§ 183) und die Zustellung von Anwalt zu Anwalt (§ 195) sind nicht modelliert.
- Zeitangaben sind Tages-Ticks; die elektronische Zustellung des § 173 Abs. 4 wird als Eingangstag zuzüglich vier Tage gerechnet, ohne eine kalenderische Feiertagsverschiebung.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `zpo-service-base` | Von Amts wegen zuzustellende Klageschrift mit Rückwirkung und elektronischem Postfach. | Zustellung als Bekanntgabe in der bestimmten Form · Zustellung von Amts wegen · Wirkung bereits mit Eingang von Antrag oder Erklärung · Als zugestellt am Tag 14 nach Eingang im Postfach | 0 | 14 |
| `zpo-service-incapable-rep` | Nicht prozessfähiger Empfänger, Zustellung an den gesetzlichen Vertreter. | Zustellung als Bekanntgabe in der bestimmten Form · Zustellung von Amts wegen · Wirkung bereits mit Eingang von Antrag oder Erklärung · Zustellung an den gesetzlichen Vertreter · Als zugestellt am Tag 14 nach Eingang im Postfach | 0 | 13 |
| `zpo-service-incapable-direct` | Unmittelbare Zustellung an die nicht prozessfähige Person. | Zustellung als Bekanntgabe in der bestimmten Form · Zustellung von Amts wegen · Wirkung bereits mit Eingang von Antrag oder Erklärung · Unmittelbare Zustellung an die nicht prozessfähige Person ist unwirksam · Als zugestellt am Tag 14 nach Eingang im Postfach | 0 | 13 |
| `zpo-service-company` | Nichtnatürlicher Adressat und Zustellung an den Leiter. | Zustellung als Bekanntgabe in der bestimmten Form · Zustellung von Amts wegen · Wirkung bereits mit Eingang von Antrag oder Erklärung · Zustellung an den Leiter genügt · Als zugestellt am Tag 14 nach Eingang im Postfach | 0 | 13 |
| `zpo-service-agent` | Zustellung an Vertreter und Prozessbevollmächtigten mit schriftlicher Vollmacht. | Zustellung als Bekanntgabe in der bestimmten Form · Zustellung von Amts wegen · Wirkung bereits mit Eingang von Antrag oder Erklärung · Zustellung an den Vertreter mit gleicher Wirkung · Vorlage der schriftlichen Vollmacht durch den Vertreter · Zustellung an den Prozessbevollmächtigten des Rechtszugs · Als zugestellt am Tag 14 nach Eingang im Postfach | 0 | 11 |
| `zpo-service-counter` | Aushändigung an der Amtsstelle, Rückschein und persönliche Übergabe. | Zustellung als Bekanntgabe in der bestimmten Form · Zustellung von Amts wegen · Wirkung bereits mit Eingang von Antrag oder Erklärung · Als zugestellt am Tag 14 nach Eingang im Postfach · Zustellung durch Aushändigung an der Amtsstelle · Rückschein als Zustellungsnachweis · Übergabe an jedem Ort, an dem die Person angetroffen wird | 0 | 11 |
| `zpo-service-substitute` | Ersatzzustellung in der Wohnung an erwachsene Familienperson. | Zustellung als Bekanntgabe in der bestimmten Form · Zustellung von Amts wegen · Wirkung bereits mit Eingang von Antrag oder Erklärung · Als zugestellt am Tag 14 nach Eingang im Postfach · Ersatzzustellung an erwachsene Familienperson in der Wohnung | 1 | 12 |
| `zpo-service-opponent` | Ersatzperson ist Gegnerin des Empfängers. | Zustellung als Bekanntgabe in der bestimmten Form · Zustellung von Amts wegen · Wirkung bereits mit Eingang von Antrag oder Erklärung · Als zugestellt am Tag 14 nach Eingang im Postfach · Ersatzzustellung an erwachsene Familienperson in der Wohnung · Ersatzzustellung an den Gegner ist unwirksam | 0 | 12 |
| `zpo-service-deemed` | Annahmeverweigerung, Briefkasten und Niederlegung mit Mitteilung. | Zustellung als Bekanntgabe in der bestimmten Form · Zustellung von Amts wegen · Wirkung bereits mit Eingang von Antrag oder Erklärung · Als zugestellt am Tag 14 nach Eingang im Postfach · Gilt mit der Annahmeverweigerung als zugestellt · Gilt mit der Einlegung in den Briefkasten als zugestellt · Gilt mit Abgabe der schriftlichen Mitteilung nach Niederlegung als zugestellt | 0 | 11 |
| `zpo-service-electronic-late-proof` | Nachweis späteren Zugangs durch die Empfängerin. | Zustellung als Bekanntgabe in der bestimmten Form · Zustellung von Amts wegen · Wirkung bereits mit Eingang von Antrag oder Erklärung | 1 | 14 |
