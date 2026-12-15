# Modellierungsstand der UWG-Normpakete

Die Quellenprüfung bindet jede Paketaussage an `uwg-gii-xml-20261119215525` und an ihren Textausschnitt. Absatz und Listennummer stammen aus dem XML. Satznummern bezeichnen die fachlich zugeordneten Sätze des Wortlauts. [Quellenmanifest](../sources/uwg-manifest.json) · [Maschinenlesbarer Bericht](uwg-pakete.json) · [Vollständige Fallbelege als JSON-Archiv](uwg-pakete-faelle.json.gz)

11 der 31 Paragraphen mit Quellentext haben mindestens eine verknüpfte ausführbare Regel. Die Normpakete enthalten 63 modellierte Aussagen. Der Prämissenstatus ist 0 Aussagen zugeordnet. Offen sind 0. Für 2 Paragraphen ist das Aussageninventar fachlich als vollständig ausgewiesen. Davon sind bei 2 Paragraphen alle inventarisierten Aussagen im jeweils angegebenen Umfang modelliert. Die Zähler beziehen sich auf das Aussageninventar. Offene Sachverhaltsmerkmale stehen bei den einzelnen Fällen. Der JSON-Bericht weist die Regelbindung jedes Paragraphen mit Quellentext unter `paragraphCoverage` einzeln aus.

Lean prüfte 46 Beweisterme und 77 Regelbezeichner. Der Bericht bestätigt die Quellenrückverweise aus 80 ausgeführten Fällen. Die JSON-Verknüpfungen zu auditierten Theoremen beziehen sich auf die dem Fall zugeordneten Aussagen. Den Beweisumfang bestimmt der jeweilige Satz in Lean.

Für 30 der 63 modellierten Paketaussagen enthalten die ausdrücklich zugeordneten Fälle sowohl einen gestützten als auch einen widerlegten Folgenbefund mit direktem Bezug auf dieselbe Aussage. Der JSON-Bericht nennt diese Fall-IDs und offene Befunde je Aussage in `caseEvidenceByStatus`. Die Übersicht macht sichtbar, wo ein dokumentierter widerlegender Fallbefund fehlt.

| Buch | Paragraphen mit Quellentext | Mit Regelbindung | Ohne Regelbindung |
|---|---:|---:|---:|
| 1 · Allgemeine Bestimmungen | 13 | 8 | 5 |
| 2 · Rechtsfolgen | 7 | 3 | 4 |
| 3 · Verfahrensvorschriften | 7 | 0 | 7 |
| 4 · Straf- und Bußgeldvorschriften | 4 | 0 | 4 |

## Beseitigung, Unterlassung, Schadensersatz und Gewinnabschöpfung (§§ 8–10 UWG)

[Quellenzuordnung](../sources/uwg-packages/claims-and-profit-skimming.json) · [Lean-Modul](../GermanLegalLean/Statutes/UWG/ClaimsAndProfitSkimming.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 8 | 7 | 0 | 0 | 0 | Teilinventar |
| § 9 | 4 | 4 | 0 | 0 | Teilinventar |
| § 10 | 2 | 0 | 0 | 0 | Teilinventar |

### Modellgrenzen

- § 8 Abs. 4 (Ruhen der Eintragung), Abs. 5 (Verweisung auf das Unterlassungsklagengesetz), § 9 zur Schadenshöhe und Kausalität im Einzelnen sowie § 10 Abs. 1 Satz 2 (freie Überzeugung), Abs. 3 bis 6 (Gesamtschuld, Auskunft, Aufwendungsersatz und Prozessfinanzierung) sind nicht modelliert.
- Die Unzulässigkeit nach § 3 oder § 7 bzw. nach § 3 (§ 9 Abs. 2), das Verschulden (Vorsatz, Fahrlässigkeit, grobe Fahrlässigkeit), die Wiederholungsgefahr, die drohende Zuwiderhandlung, der Ausschlusskatalog des § 9 Abs. 2 Satz 2 und die Gewinnfeststellung sind Evidence-Prämissen und werden nicht berechnet.
- Geldbeträge sind Eingaben in Cent; die Anrechnung nach § 10 Abs. 2 wird als natürliche Subtraktion abgebildet (Geldbetrag = erzielter Gewinn abzüglich anzurechnender Leistungen, mindestens 0).

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `uwg-8-removal-and-injunction` | Eine nach § 3 oder § 7 unzulässige geschäftliche Handlung liegt vor; Wiederholungsgefahr besteht. | Beseitigung und bei Wiederholungsgefahr Unterlassung (§ 8 Abs. 1 Satz 1) | 0 | 7 |
| `uwg-8-injunction-if-breach-imminent` | Eine Zuwiderhandlung gegen § 3 oder § 7 droht. | Unterlassung, wenn eine Zuwiderhandlung gegen § 3 oder § 7 droht (§ 8 Abs. 1 Satz 2) | 0 | 7 |
| `uwg-8-owner-liable` | Ein Mitarbeiter des Unternehmens hat die Zuwiderhandlung begangen; der Inhaber haftet mit. | Unterlassungs- und Beseitigungsanspruch auch gegen den Inhaber des Unternehmens (§ 8 Abs. 2) | 0 | 7 |
| `uwg-8-standing-competitor` | Ein Mitbewerber, der Waren in nicht unerheblichem Maße und nicht nur gelegentlich vertreibt, macht Ansprüche geltend. | Anspruchsberechtigung nach § 8 Abs. 3 | 0 | 7 |
| `uwg-8-standing-business-association` | Ein eingetragener qualifizierter Wirtschaftsverband macht Ansprüche geltend; die Interessen seiner Mitglieder sind berührt. | Anspruchsberechtigung nach § 8 Abs. 3 | 0 | 7 |
| `uwg-8-standing-consumer-association` | Ein in der Liste nach § 4 Unterlassungsklagengesetz eingetragener qualifizierter Verbraucherverband macht Ansprüche geltend. | Anspruchsberechtigung nach § 8 Abs. 3 | 0 | 7 |
| `uwg-8-standing-chamber-or-union` | Eine Industrie- und Handelskammer macht im Rahmen der Erfüllung ihrer Aufgaben Ansprüche geltend. | Anspruchsberechtigung nach § 8 Abs. 3 | 0 | 7 |
| `uwg-9-competitor-damages` | Vorsätzlich oder fahrlässig wurde eine nach § 3 oder § 7 unzulässige Handlung vorgenommen; Mitbewerber verlangen Schadensersatz. | Schadensersatz an Mitbewerber (§ 9 Abs. 1) | 0 | 7 |
| `uwg-9-competitor-damages-no-fault` | Die unzulässige Handlung wurde ohne Verschulden vorgenommen; ein Schadensersatzanspruch scheitert am fehlenden Verschulden. | — | 1 | 7 |
| `uwg-9-consumer-damages` | Verbraucher wurden zu einer andernfalls nicht getroffenen geschäftlichen Entscheidung veranlasst; der Ausschlusskatalog liegt nicht vor. | Schadensersatz an Verbraucher (§ 9 Abs. 2), ausgenommen Handlungen nach §§ 3a, 4 und 6 sowie Anhang Nrn. 23e und 32 (§ 9 Abs. 2 Satz 2) | 0 | 7 |
| `uwg-9-consumer-damages-excluded` | Die Handlung fällt unter den Ausschlusskatalog des § 9 Abs. 2 Satz 2 (§§ 3a, 4, 6; Anhang Nrn. 23e, 32). | — | 1 | 7 |
| `uwg-9-press-intentional` | Eine verantwortliche Person einer periodischen Druckschrift hat vorsätzlich zuwidergehandelt. | Schadensersatz an Mitbewerber (§ 9 Abs. 1) · Schadensersatz gegen verantwortliche Personen periodischer Druckschriften nur bei vorsätzlicher Zuwiderhandlung (§ 9 Abs. 3) | 0 | 6 |
| `uwg-9-press-negligent` | Eine verantwortliche Person einer periodischen Druckschrift hat nur fahrlässig zuwidergehandelt; Schadensersatz scheitert am fehlenden Vorsatz. | Schadensersatz an Mitbewerber (§ 9 Abs. 1) | 1 | 6 |
| `uwg-10-profit-skimming` | Zu Lasten einer Vielzahl von Abnehmern wurde ein Gewinn von 100.000 Cent erzielt; 25.000 Cent wurden an Dritte oder den Staat geleistet. | Herausgabe des Gewinns an den Bundeshaushalt in Höhe von 75000 Cent (erzielter Gewinn 100000 Cent abzüglich anzurechnender Leistungen 25000 Cent, § 10 Abs. 1 und 2) | 0 | 7 |
| `uwg-10-profit-open` | Ob durch die Zuwiderhandlung zu Lasten einer Vielzahl von Abnehmern ein Gewinn erzielt wurde, ist offen. | — | 0 | 8 |

## Mitbewerberschutz nach § 4 UWG (Herabsetzung, Kreditgefährdung, Nachahmung und gezielte Behinderung)

[Quellenzuordnung](../sources/uwg-packages/competitor-conduct.json) · [Lean-Modul](../GermanLegalLean/Statutes/UWG/CompetitorConduct.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 4 | 7 | 7 | 0 | 0 | Teilinventar |

### Modellgrenzen

- § 4 Nr. 2 Satz 2 (vertrauliche Mitteilungen mit berechtigtem Interesse des Mitteilenden oder des Empfängers; Unlauterkeit nur bei der Wahrheit zuwider behaupteten oder verbreiteten Tatsachen) ist nicht als eigenes Statement modelliert.
- „Gezielt“ (§ 4 Nr. 4), „unangemessen“ (§ 4 Nr. 3 lit. b), „unredlich“ (§ 4 Nr. 3 lit. c), die vermeidbare Täuschung über die betriebliche Herkunft (§ 4 Nr. 3 lit. a) und die Eignung zur Schädigung des Betriebs oder des Kredits (§ 4 Nr. 2) sind Evidence-Prämissen und werden nicht berechnet.
- Ob eine Herabsetzung oder Verunglimpfung, eine kreditgefährdende Tatsachenbehauptung oder eine gezielte Behinderung vorliegt, ist eine festgestellt vorausgesetzte Fallprämisse; eine Gesamtwürdigung der Umstände des Einzelfalls findet nicht statt.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `uwg-4-disparagement` | Das Unternehmen setzt die Dienstleistungen eines Mitbewerbers herab. | Unlauter handelt, wer die Kennzeichen, Waren, Dienstleistungen, Tätigkeiten oder persönlichen oder geschäftlichen Verhältnisse eines Mitbewerbers herabsetzt oder verunglimpft. | 3 | 0 |
| `uwg-4-no-disparagement` | Eine Herabsetzung oder Verunglimpfung eines Mitbewerbers liegt ausdrücklich nicht vor. | — | 4 | 0 |
| `uwg-4-credit-harm` | Über das Unternehmen eines Mitbewerbers werden kreditgefährdende Tatsachen verbreitet, die nicht erweislich wahr sind. | Unlauter handelt, wer über Waren, Dienstleistungen oder das Unternehmen eines Mitbewerbers oder über den Unternehmer oder ein Mitglied der Unternehmensleitung Tatsachen behauptet oder verbreitet, die geeignet sind, den Betrieb des Unternehmens oder den Kredit des Unternehmers zu schädigen, sofern die Tatsachen nicht erweislich wahr sind. | 3 | 0 |
| `uwg-4-credit-harm-provably-true` | Die verbreiteten Tatsachen sind erweislich wahr. | — | 4 | 0 |
| `uwg-4-credit-harm-open` | Ob die verbreiteten Tatsachen erweislich wahr sind, bleibt ungeklärt. | — | 3 | 1 |
| `uwg-4-imitation-avoidable-deception` | Die Nachahmung wird angeboten und führt zu einer vermeidbaren Täuschung der Abnehmer über die betriebliche Herkunft. | Unlauter handelt, wer Waren oder Dienstleistungen anbietet, die eine Nachahmung der Waren oder Dienstleistungen eines Mitbewerbers sind, und dabei eine vermeidbare Täuschung über die betriebliche Herkunft herbeiführt, die Wertschätzung unangemessen ausnutzt oder beeinträchtigt oder die erforderlichen Kenntnisse oder Unterlagen unredlich erlangt hat. | 3 | 0 |
| `uwg-4-imitation-exploitation` | Die Nachahmung nutzt die Wertschätzung der nachgeahmten Ware unangemessen aus. | Unlauter handelt, wer Waren oder Dienstleistungen anbietet, die eine Nachahmung der Waren oder Dienstleistungen eines Mitbewerbers sind, und dabei eine vermeidbare Täuschung über die betriebliche Herkunft herbeiführt, die Wertschätzung unangemessen ausnutzt oder beeinträchtigt oder die erforderlichen Kenntnisse oder Unterlagen unredlich erlangt hat. | 3 | 0 |
| `uwg-4-imitation-dishonest-knowledge` | Die für die Nachahmung erforderlichen Kenntnisse wurden unredlich erlangt. | Unlauter handelt, wer Waren oder Dienstleistungen anbietet, die eine Nachahmung der Waren oder Dienstleistungen eines Mitbewerbers sind, und dabei eine vermeidbare Täuschung über die betriebliche Herkunft herbeiführt, die Wertschätzung unangemessen ausnutzt oder beeinträchtigt oder die erforderlichen Kenntnisse oder Unterlagen unredlich erlangt hat. | 3 | 0 |
| `uwg-4-imitation-no-aggravator` | Eine Nachahmung wird angeboten, aber keiner der Erschwerungsgründe des § 4 Nr. 3 liegt vor. | — | 4 | 0 |
| `uwg-4-imitation-open` | Eine Nachahmung wird angeboten; ob eine vermeidbare Herkunftstäuschung vorliegt, bleibt ungeklärt. | — | 3 | 1 |
| `uwg-4-targeted-obstruction` | Der Mitbewerber wird gezielt behindert. | Unlauter handelt, wer Mitbewerber gezielt behindert. | 3 | 0 |
| `uwg-4-no-targeted-obstruction` | Eine gezielte Behinderung eines Mitbewerbers liegt ausdrücklich nicht vor. | — | 4 | 0 |

## Generalklausel und Rechtsbruch nach §§ 3, 3a UWG

[Quellenzuordnung](../sources/uwg-packages/general-clause-and-breach.json) · [Lean-Modul](../GermanLegalLean/Statutes/UWG/GeneralClauseAndBreach.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 3 | 4 | 4 | 0 | 0 | Teilinventar |
| § 3a | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- § 3 Abs. 4 Satz 2 (besonders schutzbedürftige Gruppe) ist nicht modelliert.
- Der Katalog des Anhangs zu § 3 UWG ist nicht modelliert; ob eine Handlung im Anhang aufgeführt ist (listedInAnnex), ist eine Evidence-Prämisse.
- Die Definition unternehmerischer Sorgfalt (§ 2 Abs. 1 Nr. 9 UWG) ist nicht modelliert; breachesEntrepreneurialCare ist eine Evidence-Prämisse.
- Eignung zur wesentlichen Beeinflussung (§ 3 Abs. 2) und Spürbarkeit (§ 3a) werden nicht berechnet; capableOfSubstantiallyInfluencingConsumer und capableOfNoticeablyHarmingInterests sind benannte Evidence-Prämissen.
- Die Unlauterkeit nach § 3 Abs. 1 (unfairAct) ist eine Evidence-Prämisse und wird nicht aus § 3 Abs. 2, Abs. 3 oder § 3a abgeleitet.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `uwg-3-inadmissible` | Die geschäftliche Handlung H ist unlauter. | Unlautere geschäftliche Handlung ist unzulässig (§ 3 Abs. 1). | 0 | 4 |
| `uwg-3-not-unfair` | Die geschäftliche Handlung H ist nicht unlauter. | — | 1 | 4 |
| `uwg-3-consumer-unfair` | Die Handlung richtet sich an Verbraucher, entspricht nicht der unternehmerischen Sorgfalt und ist geeignet, deren wirtschaftliches Verhalten wesentlich zu beeinflussen. | Geschäftliche Handlung ist unlauter (§ 3 Abs. 2). | 0 | 4 |
| `uwg-3-consumer-care-compliant` | Die Handlung entspricht der unternehmerischen Sorgfalt. | — | 1 | 4 |
| `uwg-3-consumer-influence-open` | Ob die Handlung geeignet ist, das wirtschaftliche Verhalten der Verbraucher wesentlich zu beeinflussen, ist ungeklärt. | — | 0 | 5 |
| `uwg-3-annex-always` | Die Handlung richtet sich an Verbraucher und ist im Anhang aufgeführt. | Im Anhang aufgeführte geschäftliche Handlung ist stets unzulässig (§ 3 Abs. 3). | 0 | 4 |
| `uwg-3-annex-not-listed` | Die Handlung ist nicht im Anhang aufgeführt. | — | 1 | 4 |
| `uwg-3-average-consumer` | Die Beurteilung erfolgt aus der Sicht des durchschnittlichen Verbrauchers. | Beurteilung aus der Sicht des durchschnittlichen Verbrauchers oder eines durchschnittlichen Mitglieds der angesprochenen Gruppe (§ 3 Abs. 4 Satz 1). | 0 | 4 |
| `uwg-3-average-consumer-no` | Die Beurteilung erfolgt nicht aus der Sicht des durchschnittlichen Verbrauchers. | — | 1 | 4 |
| `uwg-3a-rechtsbruch` | Die Handlung verstößt gegen eine Marktverhaltensregel und ist geeignet, Interessen spürbar zu beeinträchtigen. | Unlauterer Rechtsbruch (§ 3a). | 0 | 4 |
| `uwg-3a-rechtsbruch-harm-open` | Ob der Verstoß geeignet ist, Interessen spürbar zu beeinträchtigen, ist ungeklärt. | — | 0 | 5 |
| `uwg-3a-rechtsbruch-no-harm` | Der Verstoß ist nicht geeignet, Interessen spürbar zu beeinträchtigen. | — | 1 | 4 |

## Irreführende geschäftliche Handlungen nach § 5 UWG

[Quellenzuordnung](../sources/uwg-packages/misleading-acts.json) · [Lean-Modul](../GermanLegalLean/Statutes/UWG/MisleadingActs.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 5 | 11 | 2 | 0 | 0 | Teilinventar |

### Modellgrenzen

- § 5 Abs. 3 (Verwechslungsgefahr, identisch vermarktete Ware, irrelevante Vorteile und Umweltaussagen über künftige Umweltleistung), Abs. 4 und Abs. 6 (§ 312d Abs. 2 Satz 2 BGB) sind nicht modelliert.
- Ob Angaben unwahr oder zur Täuschung geeignet sind (Irreführung) und ob die Handlung geeignet ist, zu einer andernfalls nicht getroffenen geschäftlichen Entscheidung zu veranlassen (Eignung), sind Evidence-Prämissen und werden nicht aus dem Sachverhalt berechnet.
- Der Umstand aus dem Katalog des § 5 Abs. 2 Nr. 1 bis 7 ist eine Eingabe (Topic) und wird nicht aus den Angaben berechnet; Zeiträume und die Vermutung des § 5 Abs. 5 werden ebenfalls nicht aus Fristen berechnet.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `uwg-5-essential-features` | Unwahre Angaben über wesentliche Merkmale der Ware; die Handlung ist zu einer anderen Entscheidung geeignet. | Irreführende geschäftliche Handlung über wesentliche Merkmale der Ware oder Dienstleistung (§ 5 Abs. 2 Nr. 1); unlauter handelt, wer sie vornimmt | 0 | 1 |
| `uwg-5-sale-occasion-and-price` | Unwahre Angaben über Preis und Verkaufsanlass; die Handlung ist zu einer anderen Entscheidung geeignet. | Irreführende geschäftliche Handlung über Anlass des Verkaufs, Preis oder Liefer- und Leistungsbedingungen (§ 5 Abs. 2 Nr. 2); unlauter handelt, wer sie vornimmt | 0 | 1 |
| `uwg-5-entrepreneur-person-and-rights` | Unwahre Angaben über Person und Rechte des Unternehmers; die Handlung ist zu einer anderen Entscheidung geeignet. | Irreführende geschäftliche Handlung über Person, Eigenschaften oder Rechte des Unternehmers (§ 5 Abs. 2 Nr. 3); unlauter handelt, wer sie vornimmt | 0 | 1 |
| `uwg-5-sponsorship-and-approval-symbols` | Unwahre Angaben über Sponsoring oder Zulassung; die Handlung ist zu einer anderen Entscheidung geeignet. | Irreführende geschäftliche Handlung über Aussagen oder Symbole zu Sponsoring oder zur Zulassung (§ 5 Abs. 2 Nr. 4); unlauter handelt, wer sie vornimmt | 0 | 1 |
| `uwg-5-necessity-of-service-or-replacement` | Unwahre Angaben über die Notwendigkeit einer Reparatur; die Handlung ist zu einer anderen Entscheidung geeignet. | Irreführende geschäftliche Handlung über Notwendigkeit einer Leistung, eines Ersatzteils, eines Austauschs oder einer Reparatur (§ 5 Abs. 2 Nr. 5); unlauter handelt, wer sie vornimmt | 0 | 1 |
| `uwg-5-code-of-conduct-compliance` | Unwahre Angaben über die Einhaltung eines Verhaltenskodexes; die Handlung ist zu einer anderen Entscheidung geeignet. | Irreführende geschäftliche Handlung über Einhaltung eines verbindlichen Verhaltenskodexes (§ 5 Abs. 2 Nr. 6); unlauter handelt, wer sie vornimmt | 0 | 1 |
| `uwg-5-consumer-rights` | Unwahre Angaben über Rechte des Verbrauchers; die Handlung ist zu einer anderen Entscheidung geeignet. | Irreführende geschäftliche Handlung über Rechte des Verbrauchers (§ 5 Abs. 2 Nr. 7); unlauter handelt, wer sie vornimmt | 0 | 1 |
| `uwg-5-no-untrue-information` | Die Handlung enthält keine unwahren oder zur Täuschung geeigneten Angaben. | — | 1 | 1 |
| `uwg-5-capability-open` | Unwahre Angaben liegen vor; ob die Handlung zu einer anderen Entscheidung veranlassen kann, ist offen. | — | 0 | 2 |
| `uwg-5-price-presumption` | Mit einer Preisherabsetzung wird geworben; der Preis wurde nur kurze Zeit gefordert und der Zeitraum ist streitig. | Es wird vermutet, dass es irreführend ist, mit der Herabsetzung eines Preises zu werben; die Beweislast trifft den Werbenden, sofern streitig ist, ob und in welchem Zeitraum der Preis gefordert worden ist | 1 | 0 |
| `uwg-5-price-presumption-open` | Mit einer Preisherabsetzung wird geworben und der Preis wurde nur kurze Zeit gefordert; ob der Zeitraum streitig ist, ist offen. | — | 1 | 1 |

## Irreführung durch Unterlassen (§ 5a UWG)

[Quellenzuordnung](../sources/uwg-packages/misleading-omission.json) · [Lean-Modul](../GermanLegalLean/Statutes/UWG/MisleadingOmission.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 5a | 7 | 4 | 0 | 0 | Teilinventar |

### Modellgrenzen

- § 5a Abs. 1: Die Adressaten (Verbraucher oder sonstiger Marktteilnehmer) sind über die Prämissen abgebildet; eine eigenständige Adressatenprüfung der geschäftlichen Handlung ist nicht modelliert.
- § 5a Abs. 3 (Beurteilungsfaktoren: räumliche oder zeitliche Beschränkungen durch das Kommunikationsmittel sowie Bereitstellung der Informationen auf andere Weise) ist nicht modelliert.
- § 5a Abs. 4 Satz 2–3 (kein Entgelt oder keine ähnliche Gegenleistung; Vermutung des Erhalts oder Versprechens einer Gegenleistung) sind nicht modelliert.
- Wesentlichkeit der Information, ihr Bedarf für eine informierte geschäftliche Entscheidung, die unmittelbare Erkennbarkeit des kommerziellen Zwecks aus den Umständen und die Eignung, zu einer anderen geschäftlichen Entscheidung zu veranlassen, sind Evidence-Prämissen und werden nicht berechnet.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `uwg-5a-omission-supported` | Eine wesentliche Information wird vorenthalten, die der Verbraucher für eine informierte Entscheidung benötigt und deren Vorenthalten ihn zu einer anderen Entscheidung veranlassen kann. | Irreführung durch Vorenthalten einer wesentlichen Information. | 0 | 2 |
| `uwg-5a-omission-refuted` | Die vorenthaltene Information wird für eine informierte geschäftliche Entscheidung nicht benötigt. | — | 1 | 2 |
| `uwg-5a-omission-open` | Ob das Vorenthalten zu einer anderen geschäftlichen Entscheidung veranlassen kann, bleibt offen. | — | 0 | 3 |
| `uwg-5a-concealing` | Wesentliche Informationen werden verheimlicht. | Vorenthalten liegt auch in dieser Form vor. | 0 | 2 |
| `uwg-5a-unclear-information` | Wesentliche Informationen werden in unklarer, unverständlicher oder zweideutiger Weise bereitgestellt. | Vorenthalten liegt auch in dieser Form vor. | 0 | 2 |
| `uwg-5a-late-information` | Wesentliche Informationen werden nicht rechtzeitig bereitgestellt. | Vorenthalten liegt auch in dieser Form vor. | 0 | 2 |
| `uwg-5a-commercial-purpose-supported` | Der kommerzielle Zweck wird nicht kenntlich gemacht, ergibt sich nicht aus den Umständen und kann zu einer anderen Entscheidung veranlassen. | Unlauter handelt, wer den kommerziellen Zweck einer geschäftlichen Handlung nicht kenntlich macht. | 0 | 2 |
| `uwg-5a-commercial-purpose-refuted` | Der kommerzielle Zweck ergibt sich unmittelbar aus den Umständen. | — | 1 | 2 |

## Zweck, Anwendungsbereich und Begriffsbestimmungen nach §§ 1, 2 UWG

[Quellenzuordnung](../sources/uwg-packages/scope-and-definitions.json) · [Lean-Modul](../GermanLegalLean/Statutes/UWG/ScopeAndDefinitions.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 1 | 3 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 2 | 5 | 1 | 0 | 0 | Teilinventar |

### Modellgrenzen

- § 2 Abs. 1 Nr. 5–11 und Abs. 2 (insbesondere die Umweltbegriffe) sowie die Erläuterungen zu Waren und Dienstleistungen in § 2 Abs. 1 Nr. 2 sind nicht modelliert.
- Der Verbraucherstatus nach § 13 BGB ist eine Evidence-Prämisse (`isConsumerBgb13`); § 13 BGB selbst wird nicht modelliert.
- Alle Klassifikationsmerkmale (geschäftliche Handlung, geschäftliche Entscheidung, Mitbewerber, Marktteilnehmer, besondere Vorschrift) sind Evidence-Prämissen; es findet keine rechtliche Subsumtion und keine eigenständige Prüfung der Unlauterkeit statt. Die Zweckbestimmung des § 1 Abs. 1 ist an das Vorliegen einer geschäftlichen Handlung gebunden.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `uwg-2-business-act-yes` | Das Verhalten der A-GmbH dient dem eigenen Unternehmen und hängt unmittelbar und objektiv mit dem Abschluss eines Vertrags zusammen. | Es liegt eine geschäftliche Handlung im Sinne des § 2 Abs. 1 Nr. 2 UWG vor. · Das UWG schützt Mitbewerber, Verbraucher und sonstige Marktteilnehmer vor unlauteren geschäftlichen Handlungen und zugleich das Interesse der Allgemeinheit an einem unverfälschten Wettbewerb. | 0 | 5 |
| `uwg-2-business-act-no` | Das Verhalten dient nicht dem eigenen oder einem fremden Unternehmen. | — | 2 | 5 |
| `uwg-2-business-act-unknown` | Ob ein unmittelbarer und objektiver Zusammenhang besteht, ist ungeklärt. | — | 0 | 7 |
| `uwg-2-business-decision-yes` | Die Verbraucherin V entscheidet, ob sie die Ware behalten will. | Es liegt eine geschäftliche Entscheidung im Sinne des § 2 Abs. 1 Nr. 1 UWG vor. | 0 | 6 |
| `uwg-2-competitor-yes` | M ist Unternehmer und steht mit einem anderen Unternehmer in einem konkreten Wettbewerbsverhältnis. | Die Person ist Mitbewerber im Sinne des § 2 Abs. 1 Nr. 4 UWG. · Die Person ist Marktteilnehmer im Sinne des § 2 Abs. 1 Nr. 3 UWG. | 0 | 5 |
| `uwg-2-consumer-yes` | V ist Verbraucher entsprechend § 13 BGB. | Die Person ist Verbraucher entsprechend § 13 BGB im Sinne des § 2 Abs. 3 Nr. 4 UWG. · Die Person ist Marktteilnehmer im Sinne des § 2 Abs. 1 Nr. 3 UWG. | 0 | 5 |
| `uwg-2-market-participant-other-yes` | A ist als Anbieter von Waren tätig, ohne Mitbewerber oder Verbraucher zu sein. | Die Person ist Marktteilnehmer im Sinne des § 2 Abs. 1 Nr. 3 UWG. | 0 | 6 |
| `uwg-1-purpose-protection-yes` | Die Kampagne der A-GmbH ist eine geschäftliche Handlung; das Gesetz schützt die genannten Marktteilnehmer und das öffentliche Interesse an unverfälschtem Wettbewerb. | Es liegt eine geschäftliche Handlung im Sinne des § 2 Abs. 1 Nr. 2 UWG vor. · Das UWG schützt Mitbewerber, Verbraucher und sonstige Marktteilnehmer vor unlauteren geschäftlichen Handlungen und zugleich das Interesse der Allgemeinheit an einem unverfälschten Wettbewerb. | 0 | 5 |
| `uwg-1-special-precedence-yes` | Eine Vorschrift über einen besonderen Aspekt unlauterer geschäftlicher Handlungen regelt den Sachverhalt und geht dem UWG vor. | Vorschriften zur Regelung besonderer Aspekte unlauterer geschäftlicher Handlungen gehen den Regelungen dieses Gesetzes vor. | 0 | 6 |
| `uwg-1-special-precedence-no` | Eine Vorschrift zur Regelung besonderer Aspekte liegt nicht vor. | — | 1 | 6 |

## Unzumutbare Belästigungen (§ 7 UWG)

[Quellenzuordnung](../sources/uwg-packages/unreasonable-harassment.json) · [Lean-Modul](../GermanLegalLean/Statutes/UWG/UnreasonableHarassment.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 7 | 12 | 6 | 0 | 0 | Teilinventar |

### Modellgrenzen

- § 7a UWG (Telefonwerbung und Einwilligung) ist nicht modelliert; die Einwilligungsvoraussetzungen des § 7 Abs. 2 werden als Evidence-Prämissen abgebildet.
- § 6 Abs. 1 des Digitale-Dienste-Gesetzes ist nicht modelliert; ein Verstoß nach § 7 Abs. 2 Nr. 3 Buchst. b ist eine benannte Evidence-Prämisse.
- Die Zumutbarkeit der Belästigung, die Erkennbarkeit des Nichtwünschens der Werbung und die übrigen normativen Merkmale sind Eingaben (Evidence) und werden nicht berechnet.
- Der Ausnahme-Zweig des § 7 Abs. 3 negiert den Per-se-Zweig des § 7 Abs. 2 Nr. 2 im Modell nicht; beide Feststellungen können nebeneinander bestehen.
- Der Kanal automaticOrFaxOrEmail fasst automatische Anrufmaschine, Faxgerät und elektronische Post zusammen; die Ausnahme des § 7 Abs. 3 setzt im Modell diesen Kanal voraus.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `uwg-7-general-unreasonable` | Ein Marktteilnehmer wird durch die geschäftliche Handlung in unzumutbarer Weise belästigt. | Die geschäftliche Handlung ist unzulässig | 4 | 1 |
| `uwg-7-general-open` | Ob eine unzumutbare Belästigung vorliegt, ist offen. | — | 4 | 2 |
| `uwg-7-unwanted-advertising` | Werbung wird versandt, obwohl erkennbar ist, dass der angesprochene Marktteilnehmer diese Werbung nicht wünscht. | Dies gilt insbesondere für Werbung, obwohl erkennbar ist, dass der angesprochene Marktteilnehmer diese Werbung nicht wünscht | 4 | 1 |
| `uwg-7-phone-consumer-no-consent` | Telefonwerbung gegenüber einem Verbraucher ohne vorherige ausdrückliche Einwilligung. | Unzumutbare Belästigung ist stets anzunehmen (§7 Abs2 Nr1) | 3 | 2 |
| `uwg-7-phone-other-no-presumed-consent` | Telefonwerbung gegenüber einem sonstigen Marktteilnehmer ohne zumindest mutmaßliche Einwilligung. | Unzumutbare Belästigung ist stets anzunehmen (§7 Abs2 Nr1) | 3 | 2 |
| `uwg-7-phone-with-consent` | Telefonwerbung gegenüber einem Verbraucher mit vorheriger ausdrücklicher Einwilligung. | — | 4 | 2 |
| `uwg-7-automatic-without-consent` | Werbung unter Verwendung einer automatischen Anrufmaschine ohne vorherige ausdrückliche Einwilligung des Adressaten. | Unzumutbare Belästigung ist stets anzunehmen (§7 Abs2 Nr2) | 2 | 3 |
| `uwg-7-message-sender-concealed` | Nachrichtenwerbung, bei der die Identität des Absenders verschleiert oder verheimlicht wird. | Unzumutbare Belästigung ist stets anzunehmen (§7 Abs2 Nr3) | 3 | 2 |
| `uwg-7-message-ddg-violation` | Nachrichtenwerbung, bei der gegen § 6 Abs. 1 DDG verstoßen wird. | Unzumutbare Belästigung ist stets anzunehmen (§7 Abs2 Nr3) | 3 | 2 |
| `uwg-7-message-no-valid-reply-address` | Nachrichtenwerbung ohne gültige Adresse zur Aufforderung zur Einstellung solcher Nachrichten. | Unzumutbare Belästigung ist stets anzunehmen (§7 Abs2 Nr3) | 3 | 2 |
| `uwg-7-email-existing-customer-exception` | Werbung unter Verwendung elektronischer Post an einen Bestandskunden; alle Voraussetzungen des § 7 Abs. 3 liegen vor. | Unzumutbare Belästigung ist stets anzunehmen (§7 Abs2 Nr2) · Unzumutbare Belästigung ist bei elektronischer Post nicht anzunehmen (Ausnahme §7 Abs3) | 2 | 2 |
| `uwg-7-email-existing-customer-objected` | Der Kunde hat der Verwendung seiner elektronischen Postadresse widersprochen. | Unzumutbare Belästigung ist stets anzunehmen (§7 Abs2 Nr2) | 3 | 2 |
