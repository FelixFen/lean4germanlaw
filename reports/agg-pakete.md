# Modellierungsstand der AGG-Normpakete

Die Quellenprüfung bindet jede Paketaussage an `zag-gii-xml-20260702-215526` und an ihren Textausschnitt. Absatz und Listennummer stammen aus dem XML. Satznummern bezeichnen die fachlich zugeordneten Sätze des Wortlauts. [Quellenmanifest](../sources/zag-manifest.json) · [Maschinenlesbarer Bericht](zag-pakete.json) · [Vollständige Fallbelege als JSON-Archiv](zag-pakete-faelle.json.gz)

19 der 76 Paragraphen mit Quellentext haben mindestens eine verknüpfte ausführbare Regel. Die Normpakete enthalten 39 modellierte Aussagen. Der Prämissenstatus ist 0 Aussagen zugeordnet. Offen sind 0. Für 0 Paragraphen ist das Aussageninventar fachlich als vollständig ausgewiesen. Davon sind bei 0 Paragraphen alle inventarisierten Aussagen im jeweils angegebenen Umfang modelliert. Die Zähler beziehen sich auf das Aussageninventar. Offene Sachverhaltsmerkmale stehen bei den einzelnen Fällen. Der JSON-Bericht weist die Regelbindung jedes Paragraphen mit Quellentext unter `paragraphCoverage` einzeln aus.

Lean prüfte 36 Beweisterme und 49 Regelbezeichner. Der Bericht bestätigt die Quellenrückverweise aus 83 ausgeführten Fällen. Die JSON-Verknüpfungen zu auditierten Theoremen beziehen sich auf die dem Fall zugeordneten Aussagen. Den Beweisumfang bestimmt der jeweilige Satz in Lean.

Für 23 der 39 modellierten Paketaussagen enthalten die ausdrücklich zugeordneten Fälle sowohl einen gestützten als auch einen widerlegten Folgenbefund mit direktem Bezug auf dieselbe Aussage. Der JSON-Bericht nennt diese Fall-IDs und offene Befunde je Aussage in `caseEvidenceByStatus`. Die Übersicht macht sichtbar, wo ein dokumentierter widerlegender Fallbefund fehlt.

| Buch | Paragraphen mit Quellentext | Mit Regelbindung | Ohne Regelbindung |
|---|---:|---:|---:|
| 1 · Allgemeine Vorschriften | 12 | 4 | 8 |
| 2 · Erlaubnis; Inhaber bedeutender Beteiligungen | 5 | 4 | 1 |
| 3 · Eigenmittel, Absicherung im Haftungsfall | 2 | 2 | 0 |
| 4 · Sicherungsanforderungen | 2 | 2 | 0 |
| 5 · Vorschriften über die laufende Beaufsichtigung von Instituten | 12 | 4 | 8 |
| 6 · Sondervorschriften für das E-Geld-Geschäft und den Vertrieb und die Rücktauschbarkeit | 3 | 0 | 3 |
| 7 · Sonderbestimmungen für Kontoinformationsdienste | 4 | 0 | 4 |
| 8 · Europäischer Pass, Zweigniederlassung und grenzüberschreitender Dienstleistungsverkehr, Zweigstellen aus Drittstaaten | 5 | 0 | 5 |
| 9 · Register | 2 | 0 | 2 |
| 10 · Gemeinsame Bestimmungen für alle Zahlungsdienstleister | 16 | 3 | 13 |
| 11 · Datenschutz | 1 | 0 | 1 |
| 12 · Beschwerden; Außergerichtliche Streitbeilegung und kollektive Verbraucherinformation | 4 | 0 | 4 |
| 13 · Strafvorschriften, Bußgeldvorschriften | 4 | 0 | 4 |
| 14 · Übergangsvorschriften | 4 | 0 | 4 |

## Begriffsbestimmungen und Ausnahmen vom Anwendungsbereich nach §§ 1, 2 ZAG

[Quellenzuordnung](../sources/agg-packages/definitions-and-scope.json) · [Lean-Modul](../GermanLegalLean/Statutes/ZAG/DefinitionsAndScope.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 1 | 5 | 3 | 0 | 0 | Teilinventar |
| § 2 | 2 | 0 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Die weiteren Begriffsbestimmungen des § 1 (unter anderem Zahlungsdienstleister, Zahlungsdienste, E-Geld, Zahlungsvorgang und die übrigen Nummern) sind nicht modelliert.
- Die Einstufung als Zahlungsinstitut oder E-Geld-Institut im Einzelfall, einschließlich Erlaubnis- und Zulassungsvoraussetzungen, ist Eingabe; modelliert ist nur die Sammeldefinition des § 1 Abs. 3 in Verbindung mit der festgestellten gewerbsmäßigen Tätigkeit.
- Die Unabhängigkeit der Authentifizierungselemente im Sinne des § 1 Abs. 24 Satz 1 und die Kategorien Besitz und Inhärenz sind nicht als eigene Prüfung modelliert; die Zahl unabhängiger Elemente und die Kategorie Wissen sind Eingaben.
- Die Zusammensetzung des Kernkapitals nach der Verordnung (EU) Nr. 575/2013, insbesondere hartes Kernkapital nach Artikel 50, ist nicht modelliert; nur die Prozent- und Drittelgrenzen des § 1 Abs. 29 werden an festgestellten Beträgen geprüft.
- Die übrigen Ausnahmen des § 2 Abs. 1 (Nummern 2 bis 4 und 6 bis 15), die Anzeigepflichten nach § 2 Abs. 2 und 3 sowie die Verordnungsermächtigung nach § 2 Abs. 5 sind nicht modelliert.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `zag-1-institute-definition` | Die Beispiel GmbH erbringt gewerbsmäßig Zahlungsdienste. | Institut im Sinne dieses Gesetzes: Zahlungsinstitut oder E-Geld-Institut | 2 | 3 |
| `zag-1-institute-not-established` | Ob die Beispiel GmbH gewerbsmäßig Zahlungsdienste erbringt, ist nicht festgestellt. | — | 2 | 4 |
| `zag-1-knowledge-category` | Ein Element der Kategorie Wissen, das nur der Nutzer weiß, wird eingesetzt. | Kategorie Wissen: etwas, das nur der Nutzer weiß | 2 | 3 |
| `zag-1-knowledge-category-not-established` | Ob ein Element der Kategorie Wissen eingesetzt wird, ist nicht festgestellt. | — | 2 | 4 |
| `zag-1-strong-authentication-two-elements` | Zwei voneinander unabhängige Authentifizierungselemente werden herangezogen. | Starke Kundenauthentifizierung mit 2 voneinander unabhängigen Elementen | 1 | 4 |
| `zag-1-strong-authentication-one-element` | Nur ein Authentifizierungselement wird herangezogen. | — | 2 | 4 |
| `zag-1-own-funds-composition-ok` | Kernkapital 100000 Euro, davon 80000 Euro hartes Kernkapital, und 20000 Euro Ergänzungskapital sind festgestellt. | Eigenmittel: 80000 Euro hartes Kernkapital von 100000 Euro Kernkapital und 20000 Euro Ergänzungskapital | 1 | 4 |
| `zag-1-own-funds-75-percent-too-low` | Von 100000 Euro Kernkapital sind nur 70000 Euro hartes Kernkapital; das Ergänzungskapital beträgt 20000 Euro. | — | 2 | 4 |
| `zag-1-own-funds-supplementary-too-high` | Von 100000 Euro Kernkapital sind 80000 Euro hartes Kernkapital; das Ergänzungskapital beträgt 30000 Euro. | — | 2 | 4 |
| `zag-2-cash-direct-not-a-payment-service` | Der Zahlungsvorgang erfolgt ohne zwischengeschaltete Stellen ausschließlich als unmittelbare Bargeldzahlung vom Zahler an den Zahlungsempfänger. | Kein Zahlungsdienst: unmittelbare Bargeldzahlung ohne zwischengeschaltete Stellen | 2 | 3 |
| `zag-2-cash-direct-not-established` | Ob der Zahlungsvorgang ausschließlich als unmittelbare Bargeldzahlung ohne zwischengeschaltete Stellen erfolgt, ist nicht festgestellt. | — | 2 | 4 |
| `zag-2-cash-money-exchange-not-a-payment-service` | Ein Geldwechselgeschäft wird bar abgewickelt. | Kein Zahlungsdienst: bar abgewickeltes Geldwechselgeschäft | 2 | 3 |
| `zag-2-cash-money-exchange-not-established` | Ob ein Geldwechselgeschäft bar abgewickelt wird, ist nicht festgestellt. | — | 2 | 4 |

## Erlaubnis für Zahlungsdienste und E-Geld-Geschäfte, Geschäftsplan und Geschäftsleiter nach §§ 10, 11 ZAG

[Quellenzuordnung](../sources/agg-packages/licensing.json) · [Lean-Modul](../GermanLegalLean/Statutes/ZAG/Licensing.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 10 | 2 | 1 | 0 | 0 | Teilinventar |
| § 11 | 3 | 2 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Die übrigen Antragsunterlagen des § 10 Abs. 2 Satz 1 Nummern 1 und 3 bis 17 sowie die übrigen Verfahrensregeln des § 10 und des § 11 sind nicht modelliert.
- Zuverlässigkeit, Kenntnisse und Leitungserfahrung der Geschäftsleiter, das Anfangskapital und die Eignung der Systeme, Mittel und Verfahren sind nicht modelliert und bleiben Eingaben.
- Die Entscheidung der Bundesanstalt über die Erteilung oder Versagung der Erlaubnis, Auflagen und Beschränkungen sowie die Fristen des § 10 Abs. 3 sind nicht modelliert.
- Die geringe Größe eines Unternehmens im Sinne des § 11 Abs. 2 Satz 4 ist eine als Bool eingegebene Falltatsache; eine Schwelle für die geringe Größe ist nicht modelliert.
- Die Ausnahmen für Zahlungsdienstleister und E-Geld-Emittenten im Sinne des § 1 sowie der Umfang der von der Erlaubnis umfassten Nebendienstleistungen sind nicht modelliert; das Inlandsziel ist eine Evidence-Eingabe.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `zag-10-payment-services-licence-required` | Die Beispiel GmbH will im Inland gewerbsmäßig Zahlungsdienste erbringen. | Schriftliche oder elektronische Erlaubnis der Bundesanstalt für das Erbringen von Zahlungsdiensten erforderlich | 2 | 1 |
| `zag-10-payment-services-licence-not-established` | Ob die Beispiel GmbH im Inland Zahlungsdienste erbringen will, ist nicht festgestellt. | — | 2 | 2 |
| `zag-11-emoney-licence-required` | Die Beispiel GmbH will im Inland das E-Geld-Geschäft betreiben. | Schriftliche oder elektronische Erlaubnis der Bundesanstalt für das Betreiben des E-Geld-Geschäfts erforderlich | 2 | 1 |
| `zag-11-emoney-licence-not-established` | Ob die Beispiel GmbH im Inland das E-Geld-Geschäft betreiben will, ist nicht festgestellt. | — | 2 | 2 |
| `zag-10-business-plan-three-years` | Der Geschäftsplan enthält eine Budgetplanung für drei Geschäftsjahre. | Budgetplanung für 3 Geschäftsjahre; erforderlich ist ein Geschäftsplan mit einer Budgetplanung für die ersten drei Geschäftsjahre | 1 | 2 |
| `zag-10-business-plan-two-years` | Der Geschäftsplan enthält eine Budgetplanung nur für zwei Geschäftsjahre. | — | 2 | 2 |
| `zag-11-two-managing-directors` | Es sind zwei Geschäftsleiter bestellt. | Es sind mindestens zwei Geschäftsleiter zu bestellen; bei Unternehmen mit geringer Größe genügt ein Geschäftsleiter (2 Geschäftsleiter bestellt) | 1 | 2 |
| `zag-11-one-managing-director` | Es ist nur ein Geschäftsleiter bestellt; eine geringe Größe ist nicht festgestellt. | — | 2 | 2 |
| `zag-11-small-company-one-managing-director` | Bei geringer Größe ist ein Geschäftsleiter bestellt. | Es sind mindestens zwei Geschäftsleiter zu bestellen; bei Unternehmen mit geringer Größe genügt ein Geschäftsleiter (1 Geschäftsleiter bestellt) | 1 | 2 |
| `zag-11-no-managing-director` | Es ist kein Geschäftsleiter bestellt. | — | 2 | 2 |

## Laufende Pflichten und Vorfallmeldungen nach §§ 27, 28, 53, 54, 55 ZAG

[Quellenzuordnung](../sources/agg-packages/ongoing-duties-and-incidents.json) · [Lean-Modul](../GermanLegalLean/Statutes/ZAG/OngoingDutiesAndIncidents.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 27 | 1 | 0 | 0 | 0 | Teilinventar |
| § 28 | 1 | 1 | 0 | 0 | Teilinventar |
| § 53 | 2 | 1 | 0 | 0 | Teilinventar |
| § 54 | 1 | 0 | 0 | 0 | Teilinventar |
| § 55 | 3 | 0 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Die im Einzelnen erforderliche Ausgestaltung einer ordnungsgemäßen Geschäftsorganisation (§ 27 Abs. 1 Satz 3, Abs. 2 bis 4) ist nicht modelliert; sie ist Eingabe.
- Die übrigen Anzeigepflichten des § 28 Abs. 1 Nummern 1 bis 4 und 6 bis 10 sowie Abs. 2 bis 4 sind nicht modelliert.
- Die Angemessenheit und Wirksamkeit der Risikominderungsmaßnahmen und Kontrollmaßnahmen (§ 53) sowie eine von der Bundesanstalt angeordnete kürzere Übermittlungsfrist (§ 53 Abs. 2 Satz 2) sind nicht modelliert; sie sind Eingaben.
- Die Unterrichtung anderer Stellen, die Benachrichtigung der Zahlungsdienstnutzer und die Statistik zu Betrugsfällen (§ 54 Abs. 1 Satz 2 und 3, Abs. 2 bis 6) sind nicht modelliert.
- Die Ausnahmen für Zahlungsdienstleister nach § 1 Abs. 1 Satz 1 Nummern 1 bis 3 (§ 54 Abs. 7, § 53 Abs. 1 Satz 3) sind nicht modelliert; die Nummern des § 55 Abs. 1 Satz 1 sind nur als festgestellter Auslöse-Tatbestand modelliert.
- Die Vorschriften zu Zahlungsauslösediensten und Kontoinformationsdiensten (§ 55 Abs. 3 und 4) sowie der delegierte Rechtsakt nach § 55 Abs. 5 sind nicht modelliert.
- Ob eine Bewertung aktuell und umfassend ist, ob ein Vorfall schwerwiegend ist und ob eine Verknüpfung dynamisch erfolgt, sind festgestellte Eingaben; modelliert sind nur die Schwellen von 25 Prozent und zwölf Monaten an festgestellten Zahlen.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `zag-27-proper-business-organisation` | Eine ordnungsgemäße Geschäftsorganisation ist festgestellt. | Das Institut muss über eine ordnungsgemäße Geschäftsorganisation verfügen | 1 | 5 |
| `zag-27-proper-business-organisation-not-established` | Ob eine ordnungsgemäße Geschäftsorganisation besteht, ist nicht festgestellt. | — | 1 | 6 |
| `zag-28-loss-25-percent` | Ein Verlust von 25 Prozent der Eigenmittel ist festgestellt. | Unverzüglich anzuzeigen: Verlust von 25 Prozent der Eigenmittel | 0 | 6 |
| `zag-28-loss-24-percent` | Ein Verlust von 24 Prozent der Eigenmittel ist festgestellt. | — | 1 | 6 |
| `zag-53-risk-mitigation-controls` | Angemessene Risikominderungsmaßnahmen und Kontrollmechanismen sind eingerichtet, werden aufrechterhalten und angewandt. | Angemessene Risikominderungsmaßnahmen und Kontrollmechanismen sind einzurichten, aufrechtzuerhalten und anzuwenden | 1 | 5 |
| `zag-53-risk-mitigation-controls-not-established` | Ob Risikominderungsmaßnahmen und Kontrollmechanismen eingerichtet sind, ist nicht festgestellt. | — | 1 | 6 |
| `zag-53-annual-risk-assessment-12-months` | Die jährliche Risikobewertung ist übermittelt; zwölf Monate sind seit der letzten Bewertung vergangen. | Jährliche Bewertung der operationellen und sicherheitsrelevanten Risiken übermittelt; 12 Monate seit der letzten Bewertung | 1 | 5 |
| `zag-53-annual-risk-assessment-13-months` | Die jährliche Risikobewertung ist übermittelt; dreizehn Monate sind seit der letzten Bewertung vergangen. | — | 2 | 5 |
| `zag-54-serious-incident` | Ein schwerwiegender Betriebs- oder Sicherheitsvorfall ist eingetreten. | Die Bundesanstalt ist unverzüglich über einen schwerwiegenden Betriebs- oder Sicherheitsvorfall zu unterrichten | 1 | 5 |
| `zag-54-serious-incident-not-established` | Ob ein schwerwiegender Betriebs- oder Sicherheitsvorfall eingetreten ist, ist nicht festgestellt. | — | 1 | 6 |
| `zag-55-strong-authentication-required` | Ein Auslösetatbestand für die starke Kundenauthentifizierung ist festgestellt. | Starke Kundenauthentifizierung ist zu verlangen | 1 | 5 |
| `zag-55-strong-authentication-not-established` | Ob ein Auslösetatbestand für die starke Kundenauthentifizierung vorliegt, ist nicht festgestellt. | — | 1 | 6 |
| `zag-55-dynamic-linking-remote-payment` | Ein elektronischer Fernzahlungsvorgang liegt vor und die Elemente verknüpfen ihn dynamisch mit einem bestimmten Betrag und einem bestimmten Zahlungsempfänger. | Starke Kundenauthentifizierung mit dynamischer Verknüpfung mit einem bestimmten Betrag und einem bestimmten Zahlungsempfänger | 1 | 5 |
| `zag-55-dynamic-linking-not-established` | Ein elektronischer Fernzahlungsvorgang liegt vor; ob die dynamische Verknüpfung angewandt wird, ist nicht festgestellt. | — | 1 | 6 |

## Eigenmittel, vierteljährliche Meldung, Absicherung für Zahlungsauslösedienste und Sicherungsanforderungen nach §§ 15 bis 18 ZAG

[Quellenzuordnung](../sources/agg-packages/own-funds-and-safeguarding.json) · [Lean-Modul](../GermanLegalLean/Statutes/ZAG/OwnFundsAndSafeguarding.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 15 | 3 | 3 | 0 | 0 | Teilinventar |
| § 16 | 1 | 1 | 0 | 0 | Teilinventar |
| § 17 | 1 | 1 | 0 | 0 | Teilinventar |
| § 18 | 1 | 1 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Die Berechnung des Anfangskapitals nach § 12 Nummer 3 und des Betrags nach der Rechtsverordnung zu Absatz 3 sind Eingaben; modelliert ist nur, ob die festgestellten Eigenmittel den jeweils höheren Betrag erreichen.
- Die Angemessenheit der Eigenmittel im Übrigen, die Kreditverhältnisse nach § 15 Abs. 1 Satz 2, die Gruppen- und Korrekturpostenregeln sowie die Verordnungsermächtigung nach § 15 Abs. 3 sind nicht modelliert.
- Der andere Meldezeitraum nach einer Rechtsverordnung (§ 15 Abs. 2 Satz 2) ist nicht modelliert; modelliert ist nur die vierteljährliche Einreichung mit höchstens drei Monaten seit der Meldung.
- Die Bewertungsgrundlagen der Bundesanstalt für eine Abweichung nach § 15 Abs. 2 Satz 3 sind Eingabe; modelliert ist nur die 20-Prozent-Grenze bei festgestellter Vorschrift.
- Umfang, Gebiets- und Haftungserstreckung sowie die Mitteilungspflichten bei der Absicherung nach § 16 Abs. 1 Satz 2 bis Abs. 4 und die Verordnungsermächtigung sind nicht modelliert.
- Die inhaltlichen Anforderungen der Methoden 1 und 2 in § 17 Abs. 1 Satz 2, die Anteile nach § 17 Abs. 2 und der Nachweis nach § 17 Abs. 3 sind nicht modelliert; modelliert ist nur die Wahl einer der beiden Methoden bei festgestellter Entgegennahme.
- Die Gutschrift oder Bereitstellung auf dem Zahlungskonto im Sinne des § 18 und die entsprechende Geltung des § 17 sind nicht modelliert; modelliert ist nur die Fünf-Geschäftstage-Grenze bei Zahlung mittels Zahlungsinstrument.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `zag-15-own-funds-sufficient-ok` | Eigenmittel von 125000 Euro erreichen den maßgebenden höheren Betrag von 125000 Euro. | Eigenmittel von 125000 Euro erreichen den maßgebenden höheren Betrag von 125000 Euro | 1 | 4 |
| `zag-15-own-funds-below-required` | Eigenmittel von 124999 Euro liegen unter dem maßgebenden höheren Betrag von 125000 Euro. | — | 2 | 4 |
| `zag-15-quarterly-reporting-ok` | Die vierteljährlichen Angaben sind eingereicht; seit der Meldung sind drei Monate vergangen. | Eigenmittel von 0 Euro erreichen den maßgebenden höheren Betrag von 0 Euro · Vierteljährlich eingereichte Angaben zur Eigenmittelausstattung, vor 3 Monaten gemeldet | 1 | 3 |
| `zag-15-quarterly-reporting-too-old` | Die vierteljährlichen Angaben sind eingereicht; seit der Meldung sind vier Monate vergangen. | Eigenmittel von 0 Euro erreichen den maßgebenden höheren Betrag von 0 Euro | 2 | 3 |
| `zag-15-quarterly-reporting-not-established` | Ob die vierteljährlichen Angaben eingereicht wurden, ist nicht festgestellt. | Eigenmittel von 0 Euro erreichen den maßgebenden höheren Betrag von 0 Euro | 1 | 4 |
| `zag-15-deviation-20-percent-ok` | Die Bundesanstalt hat eine Abweichung von 20 Prozent von den Solvabilitätsgrundsätzen vorgeschrieben. | Eigenmittel von 0 Euro erreichen den maßgebenden höheren Betrag von 0 Euro · Von der Bundesanstalt vorgeschriebene Abweichung von 20 Prozent von den Solvabilitätsgrundsätzen | 1 | 3 |
| `zag-15-deviation-21-percent` | Die Bundesanstalt hat eine Abweichung von 21 Prozent von den Solvabilitätsgrundsätzen vorgeschrieben. | Eigenmittel von 0 Euro erreichen den maßgebenden höheren Betrag von 0 Euro | 2 | 3 |
| `zag-15-deviation-not-established` | Ob die Bundesanstalt eine Abweichung von den Solvabilitätsgrundsätzen vorgeschrieben hat, ist nicht festgestellt. | Eigenmittel von 0 Euro erreichen den maßgebenden höheren Betrag von 0 Euro | 1 | 4 |
| `zag-16-payment-initiation-insurance-ok` | Ein Zahlungsauslösedienst wird erbracht; eine Berufshaftpflichtversicherung oder gleichwertige Garantie ist abgeschlossen. | Eigenmittel von 0 Euro erreichen den maßgebenden höheren Betrag von 0 Euro · Berufshaftpflichtversicherung oder andere gleichwertige Garantie ist abzuschließen und aufrechtzuerhalten | 1 | 3 |
| `zag-16-payment-initiation-insurance-not-established` | Ob ein Zahlungsauslösedienst erbracht wird und eine Versicherung oder Garantie abgeschlossen ist, ist nicht festgestellt. | Eigenmittel von 0 Euro erreichen den maßgebenden höheren Betrag von 0 Euro | 1 | 4 |
| `zag-16-payment-initiation-no-insurance` | Ein Zahlungsauslösedienst wird erbracht; eine Berufshaftpflichtversicherung oder gleichwertige Garantie ist nicht abgeschlossen. | Eigenmittel von 0 Euro erreichen den maßgebenden höheren Betrag von 0 Euro | 2 | 3 |
| `zag-17-safeguarding-method-1` | Entgegengenommene Geldbeträge werden nach Methode 1 gesichert. | Eigenmittel von 0 Euro erreichen den maßgebenden höheren Betrag von 0 Euro · Entgegengenommene Geldbeträge sind nach Methode 1 zu sichern | 0 | 4 |
| `zag-17-safeguarding-method-2` | Entgegengenommene Geldbeträge werden nach Methode 2 gesichert. | Eigenmittel von 0 Euro erreichen den maßgebenden höheren Betrag von 0 Euro · Entgegengenommene Geldbeträge sind nach Methode 2 zu sichern | 0 | 4 |
| `zag-17-safeguarding-method-3` | Entgegengenommene Geldbeträge sollen nach Methode 3 gesichert werden. | Eigenmittel von 0 Euro erreichen den maßgebenden höheren Betrag von 0 Euro | 1 | 4 |
| `zag-17-safeguarding-method-0` | Entgegengenommene Geldbeträge sollen nach Methode 0 gesichert werden. | Eigenmittel von 0 Euro erreichen den maßgebenden höheren Betrag von 0 Euro | 1 | 4 |
| `zag-18-emoney-five-business-days-ok` | Geldbeträge für die Ausgabe von E-Geld über ein Zahlungsinstrument werden innerhalb von fünf Geschäftstagen gesichert. | Eigenmittel von 0 Euro erreichen den maßgebenden höheren Betrag von 0 Euro · Für die Ausgabe von E-Geld entgegengenommene Geldbeträge sind innerhalb von 5 Geschäftstagen zu sichern | 1 | 3 |
| `zag-18-emoney-six-business-days` | Geldbeträge für die Ausgabe von E-Geld über ein Zahlungsinstrument werden innerhalb von sechs Geschäftstagen gesichert. | Eigenmittel von 0 Euro erreichen den maßgebenden höheren Betrag von 0 Euro | 2 | 3 |
| `zag-18-emoney-not-established` | Ob Geldbeträge zum Zweck der Ausgabe von E-Geld durch Zahlung mittels eines Zahlungsinstruments entgegengenommen wurden, ist nicht festgestellt. | Eigenmittel von 0 Euro erreichen den maßgebenden höheren Betrag von 0 Euro | 1 | 4 |

## Versagung der Erlaubnis, Erlöschen und Aufhebung der Erlaubnis nach §§ 12, 13 ZAG

[Quellenzuordnung](../sources/agg-packages/refusal-and-expiry.json) · [Lean-Modul](../GermanLegalLean/Statutes/ZAG/RefusalAndExpiry.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 12 | 5 | 5 | 0 | 0 | Teilinventar |
| § 13 | 2 | 2 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Die übrigen Versagungsgründe des § 12 Nr. 2 und Nr. 4 bis 12 sind nicht modelliert; modelliert sind nur die Rechtsform nach § 12 Nr. 1 und das Anfangskapital nach § 12 Nr. 3 Buchstabe a bis d.
- Der höhere Betrag nach § 12 Nr. 3 Satz 2 für Institute im Sinne des Kreditwesengesetzes oder des Wertpapierinstitutsgesetzes ist nicht modelliert.
- Die Einstufung der Institutsart (nur Finanztransfergeschäft, nur Zahlungsauslösedienste, Zahlungsdienste nach § 1 Abs. 1 Satz 2 Nr. 1 bis 5 oder E-Geld-Geschäft) und das vorhandene Anfangskapital in Euro sind Eingaben; Mischformen sind nicht modelliert.
- Die Feststellung der Rechtsform, des Nichtgebrauchs innerhalb eines Jahres und der Aufhebung durch die Bundesanstalt ist Evidence-Eingabe; das Ermessen der Bundesanstalt nach § 13 Abs. 2 („kann“) wird nicht selbst geprüft.
- Verzicht und Umwandlung mit Sitzverlegung (§ 13 Abs. 1 Satz 2 und 3), die übrigen Aufhebungsgründe (§ 13 Abs. 2 Nr. 2 bis 5), § 13 Abs. 3 und die Bekanntmachung nach § 13 Abs. 4 sind nicht modelliert.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `zag-12-legal-form-refusal` | Der Antragsteller ist weder juristische Person noch Personenhandelsgesellschaft. | Erlaubnis zu versagen: keine juristische Person oder Personenhandelsgesellschaft · Anfangskapital ausreichend: mindestens 125000 Euro stehen zur Verfügung (vorhanden: 125000 Euro) | 2 | 0 |
| `zag-12-legal-form-established` | Der Antragsteller ist eine juristische Person. | Anfangskapital ausreichend: mindestens 125000 Euro stehen zur Verfügung (vorhanden: 125000 Euro) | 3 | 0 |
| `zag-12-initial-capital-money-transfer-sufficient` | Nur Finanztransfergeschäft: 20000 Euro Anfangskapital sind vorhanden. | Anfangskapital ausreichend: mindestens 20000 Euro stehen zur Verfügung (vorhanden: 20000 Euro) | 3 | 0 |
| `zag-12-initial-capital-money-transfer-too-low` | Nur Finanztransfergeschäft: nur 19999 Euro Anfangskapital sind vorhanden. | — | 4 | 0 |
| `zag-12-initial-capital-payment-initiation-sufficient` | Nur Zahlungsauslösedienste: 50000 Euro Anfangskapital sind vorhanden. | Anfangskapital ausreichend: mindestens 50000 Euro stehen zur Verfügung (vorhanden: 50000 Euro) | 3 | 0 |
| `zag-12-initial-capital-payment-initiation-too-low` | Nur Zahlungsauslösedienste: nur 49999 Euro Anfangskapital sind vorhanden. | — | 4 | 0 |
| `zag-12-initial-capital-payment-services-sufficient` | Zahlungsdienste nach § 1 Abs. 1 Satz 2 Nr. 1 bis 5: 125000 Euro Anfangskapital sind vorhanden. | Anfangskapital ausreichend: mindestens 125000 Euro stehen zur Verfügung (vorhanden: 125000 Euro) | 3 | 0 |
| `zag-12-initial-capital-payment-services-too-low` | Zahlungsdienste nach § 1 Abs. 1 Satz 2 Nr. 1 bis 5: nur 124999 Euro Anfangskapital sind vorhanden. | — | 4 | 0 |
| `zag-12-initial-capital-emoney-sufficient` | E-Geld-Geschäft: 350000 Euro Anfangskapital sind vorhanden. | Anfangskapital ausreichend: mindestens 350000 Euro stehen zur Verfügung (vorhanden: 350000 Euro) | 3 | 0 |
| `zag-12-initial-capital-emoney-too-low` | E-Geld-Geschäft: nur 349999 Euro Anfangskapital sind vorhanden. | — | 4 | 0 |
| `zag-13-licence-lapses` | Die Erlaubnis wird nicht innerhalb eines Jahres seit Erteilung genutzt; seit Erteilung sind 13 Monate vergangen. | Anfangskapital ausreichend: mindestens 125000 Euro stehen zur Verfügung (vorhanden: 125000 Euro) · Erlaubnis erlischt | 2 | 0 |
| `zag-13-licence-lapses-twelve-months` | Seit Erteilung der Erlaubnis sind erst 12 Monate vergangen. | Anfangskapital ausreichend: mindestens 125000 Euro stehen zur Verfügung (vorhanden: 125000 Euro) | 3 | 0 |
| `zag-13-licence-lapses-not-established` | Ob die Erlaubnis innerhalb eines Jahres seit Erteilung genutzt wurde, ist nicht festgestellt. | Anfangskapital ausreichend: mindestens 125000 Euro stehen zur Verfügung (vorhanden: 125000 Euro) | 2 | 1 |
| `zag-13-revocation-inactive-over-six-months` | Der Geschäftsbetrieb wird seit sieben Monaten nicht mehr ausgeübt. | Anfangskapital ausreichend: mindestens 125000 Euro stehen zur Verfügung (vorhanden: 125000 Euro) · Bundesanstalt kann aufheben | 2 | 0 |
| `zag-13-revocation-inactive-six-months` | Der Geschäftsbetrieb wird seit sechs Monaten nicht mehr ausgeübt. | Anfangskapital ausreichend: mindestens 125000 Euro stehen zur Verfügung (vorhanden: 125000 Euro) | 3 | 0 |
| `zag-13-revocation-inactive-not-established` | Ob die Bundesanstalt die Erlaubnis wegen Nichtausübung aufhebt, ist nicht festgestellt. | Anfangskapital ausreichend: mindestens 125000 Euro stehen zur Verfügung (vorhanden: 125000 Euro) | 2 | 1 |

## Aufsicht und Maßnahmen der Bundesanstalt nach §§ 4, 7, 19, 21 ZAG

[Quellenzuordnung](../sources/agg-packages/supervision-measures.json) · [Lean-Modul](../GermanLegalLean/Statutes/ZAG/SupervisionMeasures.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 4 | 2 | 0 | 0 | 0 | Teilinventar |
| § 7 | 1 | 0 | 0 | 0 | Teilinventar |
| § 19 | 1 | 0 | 0 | 0 | Teilinventar |
| § 21 | 2 | 2 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Die Zusammenarbeit mit der Deutschen Bundesbank, die Entscheidung in Zweifelsfällen und die übrigen Aufgaben und Befugnisse des § 4 Abs. 3 bis 5 sind nicht modelliert.
- Die Eignung und Erforderlichkeit der Anordnungen nach § 4 Abs. 2 ist eine festzustellende Eingabe (Evidence); ihre inhaltliche Prüfung ist nicht modelliert.
- Die Weisungen für die Abwicklung, die Bestellung eines Abwicklers und die Bekanntmachung nach § 7 Abs. 1 Satz 2 und 3 sowie die Absätze 2 bis 4 sind nicht modelliert; modelliert ist nur die Anordnung der Einstellung und Abwicklung.
- Die zur Auskunft verpflichteten Personen, die Vorlage von Unterlagen, die Prüfungsbefugnisse und die übrigen Regelungen des § 19 Abs. 1 Satz 2 bis 6 und der Absätze 2 bis 6 sind nicht modelliert; modelliert ist nur die Auskunft auf Verlangen.
- Die erforderliche Höhe der Eigenmittel selbst ist Eingabe; modelliert ist nur der Vergleich mit den festgestellten Eigenmitteln. Die Maßnahme des § 21 Abs. 1 Nr. 2 und die Absätze 2 bis 5 sind nicht modelliert.
- Die Ermessensentscheidung der Bundesanstalt nach § 21 ist eine festzustellende Eingabe (Evidence); ihre inhaltliche Prüfung ist nicht modelliert.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `zag-4-bafin-supervision` | Die Beispiel GmbH ist Zahlungsdienstleister und unterliegt der Aufsicht der Bundesanstalt. | Die Bundesanstalt übt die Aufsicht über das Institut aus | 1 | 3 |
| `zag-4-bafin-supervision-not-established` | Ob die Beispiel GmbH Zahlungsdienstleister oder E-Geld-Emittent ist, ist nicht festgestellt. | — | 1 | 4 |
| `zag-4-preventive-orders` | Die Anordnungen sind geeignet und erforderlich, um Verstöße zu verhindern oder zu unterbinden. | Die Bundesanstalt trifft die geeigneten und erforderlichen Anordnungen, um Verstöße zu verhindern oder zu unterbinden | 1 | 3 |
| `zag-4-preventive-orders-not-established` | Ob die Anordnungen geeignet und erforderlich sind, ist nicht festgestellt. | — | 1 | 4 |
| `zag-7-shutdown-unauthorised` | Zahlungsdienste werden ohne die erforderliche Erlaubnis erbracht. | Die Bundesanstalt kann die sofortige Einstellung des Geschäftsbetriebs und die unverzügliche Abwicklung anordnen | 1 | 3 |
| `zag-7-shutdown-not-established` | Ob Zahlungsdienste ohne die erforderliche Erlaubnis erbracht werden, ist nicht festgestellt. | — | 1 | 4 |
| `zag-19-information-duty` | Die Bundesanstalt verlangt Auskünfte über alle Geschäftsangelegenheiten. | Das Institut hat auf Verlangen Auskünfte über alle Geschäftsangelegenheiten zu erteilen | 1 | 3 |
| `zag-19-information-duty-not-established` | Ob Auskünfte auf Verlangen verlangt werden, ist nicht festgestellt. | — | 1 | 4 |
| `zag-21-own-funds-measures` | Eigenmittel von 40000 Euro stehen Anforderungen von 50000 Euro gegenüber und die Bundesanstalt hält die Maßnahme für geboten. | Bei Eigenmitteln von 40000 Euro gegenüber Anforderungen von 50000 Euro kann die Bundesanstalt Entnahmen und die Ausschüttung von Gewinnen untersagen oder beschränken | 0 | 4 |
| `zag-21-own-funds-equal-to-required` | Eigenmittel und Anforderungen betragen jeweils 50000 Euro. | — | 1 | 4 |
| `zag-21-own-funds-above-required` | Eigenmittel von 60000 Euro stehen Anforderungen von 50000 Euro gegenüber. | — | 1 | 4 |
| `zag-21-own-funds-measures-not-established` | Eigenmittel von 40000 Euro stehen Anforderungen von 50000 Euro gegenüber, aber ob die Maßnahme geboten ist, ist nicht festgestellt. | — | 0 | 5 |
