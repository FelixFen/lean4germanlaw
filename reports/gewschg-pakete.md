# Modellierungsstand der GewSchG-Normpakete

Die Quellenprüfung bindet jede Paketaussage an `gewschg-gii-xml-20260904215504` und an ihren Textausschnitt. Absatz und Listennummer stammen aus dem XML. Satznummern bezeichnen die fachlich zugeordneten Sätze des Wortlauts. [Quellenmanifest](../sources/gewschg-manifest.json) · [Maschinenlesbarer Bericht](gewschg-pakete.json) · [Vollständige Fallbelege als JSON-Archiv](gewschg-pakete-faelle.json.gz)

5 der 5 Paragraphen mit Quellentext haben mindestens eine verknüpfte ausführbare Regel. Die Normpakete enthalten 44 modellierte Aussagen. Der Prämissenstatus ist 0 Aussagen zugeordnet. Offen sind 0. Für 0 Paragraphen ist das Aussageninventar fachlich als vollständig ausgewiesen. Davon sind bei 0 Paragraphen alle inventarisierten Aussagen im jeweils angegebenen Umfang modelliert. Die Zähler beziehen sich auf das Aussageninventar. Offene Sachverhaltsmerkmale stehen bei den einzelnen Fällen. Der JSON-Bericht weist die Regelbindung jedes Paragraphen mit Quellentext unter `paragraphCoverage` einzeln aus.

Lean prüfte 41 Beweisterme und 53 Regelbezeichner. Der Bericht bestätigt die Quellenrückverweise aus 54 ausgeführten Fällen. Die JSON-Verknüpfungen zu auditierten Theoremen beziehen sich auf die dem Fall zugeordneten Aussagen. Den Beweisumfang bestimmt der jeweilige Satz in Lean.

Für 33 der 44 modellierten Paketaussagen enthalten die ausdrücklich zugeordneten Fälle sowohl einen gestützten als auch einen widerlegten Folgenbefund mit direktem Bezug auf dieselbe Aussage. Der JSON-Bericht nennt diese Fall-IDs und offene Befunde je Aussage in `caseEvidenceByStatus`. Die Übersicht macht sichtbar, wo ein dokumentierter widerlegender Fallbefund fehlt.

| Buch | Paragraphen mit Quellentext | Mit Regelbindung | Ohne Regelbindung |
|---|---:|---:|---:|
| 1 · Gewaltschutzgesetz | 5 | 5 | 0 |

## Anspruchsgrundlagen: Verletzung, Drohung, Eindringen, Nachstellung und selbst herbeigeführte Schuldunfähigkeit (§ 1 GewSchG)

[Quellenzuordnung](../sources/gewschg-packages/claim-basis.json) · [Lean-Modul](../GermanLegalLean/Statutes/GewSchG/ClaimBasis.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 1 | 8 | 7 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Welche konkrete Tat vorliegt, welches Rechtsgut betroffen ist und ob Vorsatz, Widerrechtlichkeit, Unzumutbarkeit sowie die Voraussetzungen der Nachstellung vorliegen, sind Evidence-Eingaben; die Beweiswürdigung ist nicht modelliert.
- Die Erforderlichkeit der einzelnen Anordnung und ihre konkrete Ausgestaltung sind Eingaben (Erforderlichkeit zur Abwendung weiterer Verletzungen bei Abs. 1, Antrag der verletzten Person als Evidence-Prämisse auch bei Abs. 2). Der Maßnahmenkatalog des § 1 Abs. 1 Satz 3 Nr. 1–5 wird in einem eigenen Paket modelliert und ist hier nicht abgebildet.
- Für die Drohung nach § 1 Abs. 2 Satz 1 Nr. 1 wird kein eigenes Vorsatzmerkmal modelliert, weil der Wortlaut nur die widerrechtliche Drohung nennt.
- Die konkrete Fristdauer der befristeten Anordnung ist nicht modelliert; § 1 Abs. 1 Satz 2 nennt keine Dauer, nur Befristung und Verlängerbarkeit (Bool-Eingabe timeLimited).
- Die Fälle des § 1 Abs. 3 werden am Beispiel der vorsätzlichen widerrechtlichen Verletzung nach Abs. 1 modelliert; eine Tat nach Abs. 2 im Zustand der Schuldunfähigkeit ist nicht als eigener Fall ausgeführt.
- Das Verfahren nach dem FamFG (Zuständigkeit, Antragstellung im Einzelnen, einstweilige Anordnungen), die Vollstreckung und Rechtsbehelfe sind nicht modelliert.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `gewschg-1-injury` | Vorsätzliche widerrechtliche Verletzung mit Antrag der verletzten Person; die Maßnahmen sind zur Abwendung weiterer Verletzungen erforderlich und die Anordnung ist befristet. | Das Gericht trifft auf Antrag der verletzten Person die zur Abwendung weiterer Verletzungen erforderlichen Maßnahmen. · Die Anordnung soll befristet werden; die Frist kann verlängert werden. | 5 | 0 |
| `gewschg-1-threat` | Widerrechtliche Drohung mit einer Verletzung des Lebens, des Körpers, der Gesundheit, der Freiheit oder der sexuellen Selbstbestimmung; Antrag der verletzten Person. | Absatz 1 gilt entsprechend: Das Gericht trifft auf Antrag der verletzten Person die erforderlichen Maßnahmen. | 6 | 0 |
| `gewschg-1-entry` | Widerrechtliches und vorsätzliches Eindringen in Wohnung oder befriedetes Besitztum; Antrag der verletzten Person. | Absatz 1 gilt entsprechend: Das Gericht trifft auf Antrag der verletzten Person die erforderlichen Maßnahmen. | 6 | 0 |
| `gewschg-1-stalking` | Unzumutbare Belästigung durch wiederholtes Nachstellen gegen den ausdrücklich erklärten Willen; berechtigte Interessen dienen der Handlung nicht. | Absatz 1 gilt entsprechend: Das Gericht trifft auf Antrag der verletzten Person die erforderlichen Maßnahmen. | 6 | 0 |
| `gewschg-1-stalking-legitimate-interests` | Die Handlung dient der Wahrnehmung berechtigter Interessen; eine unzumutbare Belästigung liegt nicht vor. | Keine unzumutbare Belästigung, weil die Handlung der Wahrnehmung berechtigter Interessen dient. | 6 | 0 |
| `gewschg-1-incapacity` | Die Tat wurde in einem die freie Willensbestimmung ausschließenden Zustand krankhafter Störung der Geistestätigkeit begangen, in den sich die Person durch geistige Getränke oder ähnliche Mittel vorübergehend versetzt hat. | Das Gericht trifft auf Antrag der verletzten Person die zur Abwendung weiterer Verletzungen erforderlichen Maßnahmen. · Die Anordnung soll befristet werden; die Frist kann verlängert werden. · Das Gericht kann die Maßnahmen nach Absatz 1 auch dann anordnen, wenn die Tat in einem die freie Willensbestimmung ausschließenden Zustand krankhafter Störung der Geistestätigkeit begangen wurde, in den sich die Person durch geistige Getränke oder ähnliche Mittel vorübergehend versetzt hat. | 4 | 0 |
| `gewschg-1-injury-no-application` | Die verletzte Person hat keine Maßnahmen beantragt. | — | 7 | 0 |
| `gewschg-1-threat-open` | Ob die widerrechtliche Drohung erfolgte, ist ungeklärt. | — | 6 | 1 |

## Strafbarkeit nach § 4 GewSchG: Freiheitsstrafe bis zu zwei Jahren oder Geldstrafe bei Zuwiderhandlung gegen bestimmte vollstreckbare Anordnungen oder bestätigte Vergleiche

[Quellenzuordnung](../sources/gewschg-packages/criminal-liability.json) · [Lean-Modul](../GermanLegalLean/Statutes/GewSchG/CriminalLiability.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 4 | 4 | 4 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Die Bestätigung eines Vergleichs nach § 214a Satz 1 FamFG in Verbindung mit § 1 wird nur als Evidence-Prämisse aus dem Wortlaut des § 4 Nr. 2 übernommen; das Verfahren nach § 214a FamFG selbst ist nicht modelliert.
- Höhe und Tagessätze einer Geldstrafe sind in § 4 nicht geregelt und nicht modelliert; fineImposed ist nur eine Bool-Eingabe, die Höhe der Geldstrafe bleibt offen.
- Bestimmtheit und Vollstreckbarkeit der Anordnung, Vorsatz, Zuwiderhandlung und die Voraussetzungen einer Anordnung nach § 1 sind Evidence-Eingaben und werden nicht aus § 1 abgeleitet.
- Die Strafzumessung bleibt offen; prisonMonths ist eine eingegebene Freiheitsstrafe in Monaten und wird nur gegen das Höchstmaß von zwei Jahren (24 Monaten) geprüft.
- Welche Strafbarkeit nach anderen Vorschriften in Betracht kommt, ist nicht modelliert; § 4 Satz 2 wird nur als Vorbehalt ohne Ausschluss anderer Vorschriften abgebildet.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `gewschg-4-order-supported` | Zuwiderhandlung gegen eine bestimmte vollstreckbare Anordnung mit 24 Monaten Freiheitsstrafe. | Mit Freiheitsstrafe bis zu zwei Jahren oder mit Geldstrafe wird bestraft: Freiheitsstrafe von 24 Monaten — Zuwiderhandlung gegen eine bestimmte vollstreckbare Anordnung nach § 1 · Die Strafbarkeit nach anderen Vorschriften bleibt unberührt. | 1 | 0 |
| `gewschg-4-order-fine` | Zuwiderhandlung gegen eine bestimmte vollstreckbare Anordnung mit Geldstrafe statt Freiheitsstrafe. | Mit Freiheitsstrafe bis zu zwei Jahren oder mit Geldstrafe wird bestraft: Geldstrafe — Zuwiderhandlung gegen eine bestimmte vollstreckbare Anordnung nach § 1 · Die Strafbarkeit nach anderen Vorschriften bleibt unberührt. | 1 | 0 |
| `gewschg-4-order-frame-exceeded` | Zuwiderhandlung gegen eine bestimmte vollstreckbare Anordnung, aber 25 Monate überschreiten den Strafrahmen. | Die Strafbarkeit nach anderen Vorschriften bleibt unberührt. | 2 | 0 |
| `gewschg-4-order-refuted` | Eine Zuwiderhandlung gegen eine bestimmte vollstreckbare Anordnung ist nicht festgestellt. | — | 3 | 0 |
| `gewschg-4-settlement-supported` | Zuwiderhandlung gegen einen nach § 214a FamFG bestätigten Vergleich mit 18 Monaten Freiheitsstrafe. | Mit Freiheitsstrafe bis zu zwei Jahren oder mit Geldstrafe wird bestraft: Freiheitsstrafe von 18 Monaten — Zuwiderhandlung gegen eine nach § 214a FamFG bestätigte Vergleichsverpflichtung · Die Strafbarkeit nach anderen Vorschriften bleibt unberührt. | 1 | 0 |
| `gewschg-4-settlement-refuted` | Der Vergleich ist nicht nach § 214a FamFG bestätigt. | — | 3 | 0 |
| `gewschg-4-settlement-open` | Die Bestätigung des Vergleichs nach § 214a FamFG ist offen. | — | 1 | 2 |

## Überlassung einer gemeinsam genutzten Wohnung nach § 2 GewSchG

[Quellenzuordnung](../sources/gewschg-packages/dwelling-claim.json) · [Lean-Modul](../GermanLegalLean/Statutes/GewSchG/DwellingClaim.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 2 | 6 | 6 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Ob eine Tat nach § 1 Abs. 1 oder Abs. 3 oder eine Drohung nach § 1 Abs. 2 Satz 1 Nr. 1, auch in Verbindung mit Abs. 3, vorliegt, ist Evidence-Eingabe und wird nicht aus § 1 abgeleitet.
- Dauerhaftigkeit des gemeinsamen Haushalts, Erforderlichkeit zur Vermeidung einer unbilligen Härte, Beeinträchtigung des Kindeswohls und die entsprechende Anwendung der Absätze 2 bis 5 sind Evidence-Eingaben; eine wertende Prüfung erfolgt nicht.
- Befristung, Ausschluss und weitere Folgen nach § 2 Abs. 2 bis 5 werden in diesem Paket nicht als inhaltliche Grenzen modelliert; sie sind Gegenstand des Pakets dwelling-limits. Hier ist nur der Verweis in Abs. 6 Satz 3 als eigener Zweig abgebildet.
- Eigentum, Erbbaurecht, Nießbrauch, Miete, Wohnungseigentum, Dauerwohnrecht und dingliches Wohnrecht werden nicht modelliert.
- Verfahren, Zuständigkeit und Vollstreckung nach dem FamFG sowie landesrechtliche Zuständigkeiten werden nicht modelliert.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `gewschg-2-injury-supported` | Tat nach § 1 Abs. 1 und auf Dauer angelegter gemeinsamer Haushalt sind festgestellt. | Die verletzte Person kann die gemeinsam genutzte Wohnung zur alleinigen Benutzung verlangen. | 0 | 3 |
| `gewschg-2-injury-no-household` | Ein auf Dauer angelegter gemeinsamer Haushalt zum Tatzeitpunkt ist nicht festgestellt. | — | 4 | 0 |
| `gewschg-2-threat-supported` | Drohung nach § 1 Abs. 2 Satz 1 Nr. 1, gemeinsamer Haushalt und Erforderlichkeit zur Vermeidung einer unbilligen Härte sind festgestellt. | Die bedrohte Person kann die Überlassung der gemeinsam genutzten Wohnung verlangen, wenn dies erforderlich ist, um eine unbillige Härte zu vermeiden. | 0 | 3 |
| `gewschg-2-threat-hardship-open` | Die Erforderlichkeit zur Vermeidung einer unbilligen Härte ist nicht festgestellt. | — | 0 | 4 |
| `gewschg-2-threat-refuted` | Eine Drohung nach § 1 Abs. 2 Satz 1 Nr. 1 ist nicht festgestellt. | — | 3 | 1 |
| `gewschg-2-child-supported` | Das Wohl von im Haushalt lebenden Kindern ist beeinträchtigt; die allgemeine Härterfordernis ist nicht gesondert festgestellt. | Unbillige Härte kann auch wegen Beeinträchtigung des Kindeswohls gegeben sein. | 0 | 3 |
| `gewschg-2-corresponding-supported` | Drohung und gemeinsamer Haushalt sind festgestellt; die Absätze 2 bis 5 sind entsprechend anzuwenden. | Die bedrohte Person kann die Überlassung der gemeinsam genutzten Wohnung verlangen, wenn dies erforderlich ist, um eine unbillige Härte zu vermeiden. · Die Absätze 2 bis 5 gelten entsprechend. | 0 | 2 |

## Befristung und Verlängerung der Wohnungsüberlassung, Ausschlussgründe, Unterlassungspflicht und Vergütung nach § 2 Abs. 2 bis 5 GewSchG

[Quellenzuordnung](../sources/gewschg-packages/dwelling-limits.json) · [Lean-Modul](../GermanLegalLean/Statutes/GewSchG/DwellingLimits.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 2 | 11 | 5 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Gerichtliches Ermessen ("kann", "es sei denn") sowie die Billigkeit, überwiegende und besonders schwerwiegende Belange sind Evidence-Eingaben; ihre gerichtliche Bewertung ist nicht modelliert.
- Die Monatszahlen (erste Frist, Verlängerung, Monate bis zum schriftlichen Verlangen) sind Eingaben; Fristbeginn, Kalenderberechnung und Zustellung sind nicht modelliert.
- Der Anspruch nach § 2 Abs. 1 (gemeinsamer Haushalt und Tat nach § 1) wird in diesem Paket nicht geprüft; die Ausschlussgründe in Abs. 3 werden nur als eigenständige Zweige modelliert.
- Die entsprechende Anwendung auf die Fälle des Abs. 6 ist nicht Gegenstand dieses Pakets; § 2 Abs. 2 Satz 4 (Abs. 4) wird nur modelliert.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `dwelling-2-limit-joint` | Gemeinsames Eigentum oder gemeinsame Miete: Die Dauer ist zu befristen. | Die Dauer der Überlassung der Wohnung ist zu befristen. | 1 | 7 |
| `dwelling-2-six-months` | Recht des Täters oder eines Dritten: Befristung auf sechs Monate. | Das Gericht hat die Wohnungsüberlassung an die verletzte Person auf die Dauer von höchstens sechs Monaten zu befristen (hier 6 Monate). | 1 | 7 |
| `dwelling-2-six-months-too-long` | Sieben Monate überschreiten die Grenze von sechs Monaten. | — | 2 | 7 |
| `dwelling-2-extension` | Kein anderer angemessener Wohnraum: Verlängerung um weitere sechs Monate. | Das Gericht kann die Frist um höchstens weitere sechs Monate verlängern (hier 6 Monate, insgesamt 12 Monate). | 1 | 7 |
| `dwelling-2-extension-too-long` | Sieben Monate Verlängerung überschreiten die Grenze von weiteren sechs Monaten. | — | 2 | 7 |
| `dwelling-2-corresponding-rights` | Wohnungseigentum, Dauerwohnrecht oder dingliches Wohnrecht: Sätze 1 bis 3 gelten entsprechend. | Die Sätze 1 bis 3 gelten entsprechend für das Wohnungseigentum, das Dauerwohnrecht und das dingliche Wohnrecht. | 1 | 7 |
| `dwelling-2-exclusion-no-further-injuries` | Weitere Verletzungen sind nicht zu besorgen und das Zusammenleben ist zumutbar. | Der Anspruch nach Absatz 1 ist ausgeschlossen, wenn weitere Verletzungen nicht zu besorgen sind, es sei denn, dass der verletzten Person das weitere Zusammenleben mit dem Täter wegen der Schwere der Tat nicht zuzumuten ist. | 1 | 7 |
| `dwelling-2-exclusion-severity-exception` | Wegen der Schwere der Tat ist das weitere Zusammenleben nicht zuzumuten. | — | 2 | 7 |
| `dwelling-2-exclusion-late-demand` | Das schriftliche Verlangen erfolgte erst nach vier Monaten. | Der Anspruch nach Absatz 1 ist ausgeschlossen, weil die Überlassung der Wohnung nicht innerhalb von drei Monaten schriftlich verlangt wurde (hier 4 Monate). | 0 | 8 |
| `dwelling-2-exclusion-no-written-demand` | Ein schriftliches Verlangen liegt nicht vor. | Der Anspruch nach Absatz 1 ist ausgeschlossen, weil die Überlassung der Wohnung nicht innerhalb von drei Monaten schriftlich verlangt wurde (hier 1 Monate). | 0 | 8 |
| `dwelling-2-timely-demand` | Das schriftliche Verlangen erfolgte innerhalb von drei Monaten. | — | 1 | 8 |
| `dwelling-2-exclusion-serious-interests` | Besonders schwerwiegende Belange des Täters stehen der Überlassung entgegen. | Der Anspruch nach Absatz 1 ist ausgeschlossen, soweit der Überlassung der Wohnung an die verletzte Person besonders schwerwiegende Belange des Täters entgegenstehen. | 1 | 7 |
| `dwelling-2-no-obstruct` | Die Wohnung ist zur Benutzung überlassen; eine Behinderung ist geeignet, die Nutzung zu vereiteln. | Der Täter hat alles zu unterlassen, was geeignet ist, die Ausübung dieses Nutzungsrechts zu erschweren oder zu vereiteln. | 1 | 7 |
| `dwelling-2-compensation` | Die Vergütung für die Nutzung entspricht der Billigkeit. | Der Täter kann von der verletzten Person eine Vergütung für die Nutzung verlangen, soweit dies der Billigkeit entspricht. | 1 | 7 |
| `dwelling-2-compensation-open` | Ob eine Vergütung der Billigkeit entspricht, ist offen. | — | 1 | 8 |

## Anordnungen nach § 1 Abs. 1 Satz 3 GewSchG

[Quellenzuordnung](../sources/gewschg-packages/order-catalogue.json) · [Lean-Modul](../GermanLegalLean/Statutes/GewSchG/OrderCatalogue.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 1 | 7 | 7 | 0 | 0 | Teilinventar |

### Modellgrenzen

- „Insbesondere“ in § 1 Abs. 1 Satz 3 ist nicht abschließend: Der Katalog der Nummern 1 bis 5 ist nicht die Grenze möglicher Anordnungen; andere Anordnungen sind nicht modelliert.
- Die Voraussetzungen einer gerichtlichen Maßnahme nach § 1 Abs. 1 Satz 1 (Tat, Antrag und Erforderlichkeit) sind nur eine Evidence-Prämisse (courtMeasureBasis) und in diesem Paket nicht modelliert; ebenso sind die Erforderlichkeit der konkreten Anordnungsart (kindRequired) und die Erforderlichkeit zur Wahrnehmung berechtigter Interessen (legitimateInterestRequired) Eingaben.
- Der konkrete Umkreis bei Nummer 2 (radiusMeters) und die zu bestimmenden anderen Orte bei Nummer 3 sind Eingaben; das Gesetz nennt keine Meterzahl und keine Orte. Für Nummer 2 verlangt das Modell einen Umkreis über 0 Metern, die konkrete Zahl ist nur illustrativ.
- Die Befristung und Verlängerung von Anordnungen (§ 1 Abs. 1 Satz 2) sowie § 1 Abs. 2 und Abs. 3 und § 2 sind nicht Gegenstand dieses Pakets.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `gewschg-1-no-entering-dwelling` | Das Gericht ordnet nach Nummer 1 an, die Wohnung nicht zu betreten. | Das Gericht kann insbesondere anordnen, dass Tim Täter es unterlässt, die Wohnung der verletzten Person zu betreten. | 5 | 0 |
| `gewschg-1-no-staying-near-dwelling` | Das Gericht ordnet nach Nummer 2 an, sich nicht in einem Umkreis von 50 Metern um die Wohnung aufzuhalten. | Das Gericht kann insbesondere anordnen, dass Tim Täter es unterlässt, sich in einem bestimmten Umkreis von 50 Metern um die Wohnung von Anna verletzt aufzuhalten. | 5 | 0 |
| `gewschg-1-no-going-to-other-places` | Das Gericht ordnet nach Nummer 3 an, bestimmte andere regelmäßige Aufenthaltsorte nicht aufzusuchen. | Das Gericht kann insbesondere anordnen, dass Tim Täter es unterlässt, zu bestimmende andere Orte aufzusuchen, an denen sich die verletzte Person regelmäßig aufhält. | 5 | 0 |
| `gewschg-1-no-contact` | Das Gericht ordnet nach Nummer 4 an, keine Verbindung aufzunehmen. | Das Gericht kann insbesondere anordnen, dass Tim Täter es unterlässt, Verbindung zur verletzten Person, auch unter Verwendung von Fernkommunikationsmitteln, aufzunehmen. | 5 | 0 |
| `gewschg-1-no-bringing-about-meeting` | Das Gericht ordnet nach Nummer 5 an, kein Zusammentreffen herbeizuführen. | Das Gericht kann insbesondere anordnen, dass Tim Täter es unterlässt, Zusammentreffen mit der verletzten Person herbeizuführen. | 5 | 0 |
| `gewschg-1-legitimate-interest-required` | Die Anordnung ist zur Wahrnehmung berechtigter Interessen erforderlich; der Katalog greift nicht, die Ausnahme trägt. | Anordnung unterbleibt insoweit, als sie zur Wahrnehmung berechtigter Interessen erforderlich ist. | 5 | 0 |
| `gewschg-1-basis-unknown` | Die Voraussetzungen der gerichtlichen Maßnahme sind offen; die Anordnung nach Nummer 1 ist weder belegt noch widerlegt. | — | 5 | 1 |
| `gewschg-1-kind-not-required` | Die Anordnung nach Nummer 1 ist nicht erforderlich; sie wird widerlegt. | — | 6 | 0 |

## Geltungsbereich, Konkurrenzen und Koordinierungsstelle nach §§ 3, 1b GewSchG

[Quellenzuordnung](../sources/gewschg-packages/scope-coordination.json) · [Lean-Modul](../GermanLegalLean/Statutes/GewSchG/ScopeCoordination.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 3 | 3 | 2 | 0 | 0 | Teilinventar |
| § 1b | 5 | 2 | 0 | 0 | Teilinventar |

### Modellgrenzen

- § 1a hat im gepinnten Normstand keinen Normtext (zukünftig, Inkrafttreten 1.7.2027 laut Fußnote); § 1b Abs. 1–2 betreffen diese zukünftige Anordnung, während § 1b Abs. 3 früher wirksam ist — die zeitliche Anwendbarkeit wird nicht modelliert und das Bestehen einer Anordnung nach § 1a ist nur eine Evidence-Prämisse (order1aExists).
- Landesrecht, Gerichtssitz und die Zuständigkeit der Koordinierungsstellen sowie ihre Bestimmung durch Rechtsverordnung sind Evidence-Eingaben; die einschlägigen Landesvorschriften selbst sind nicht modelliert.
- Die im Verhältnis zu Eltern und sorgeberechtigten Personen maßgebenden Sorgerechts-, Vormundschafts- oder Pflegschaftsvorschriften (§ 3 Abs. 1) sind selbst nicht modelliert.
- Die Fristen nach § 1a Abs. 4 Satz 1 und 2, auf deren Ablauf § 1b Abs. 2 hinweist, sind im gepinnten Text nicht enthalten und nicht modelliert; modelliert ist nur der Mindestvorlauf von drei Wochen als Nat-Feld noticeLeadWeeks.
- Weitergehende Ansprüche (§ 3 Abs. 2) werden nur als durch dieses Gesetz unberührt festgestellt, nicht inhaltlich ausgestaltet; Koordination, Überwachung und Übertragung sind Evidence-Eingaben der Koordinierungsstelle.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `scope-coordination-3-care-displacement` | Die verletzte Person stand bei der Tat unter elterlicher Sorge; das Verhältnis zu den Eltern ist festgestellt. | An die Stelle von §§ 1 und 2 treten im Verhältnis zu Eltern/sorgeberechtigten Personen die maßgebenden Sorgerechts-/Vormundschafts-/Pflegschaftsvorschriften. | 1 | 5 |
| `scope-coordination-3-care-refuted` | Die verletzte Person stand bei der Tat nicht unter elterlicher Sorge, Vormundschaft oder Pflegschaft. | — | 2 | 5 |
| `scope-coordination-3-care-open` | Ob die verletzte Person bei der Tat unter elterlicher Sorge stand, ist nicht festgestellt. | — | 1 | 6 |
| `scope-coordination-3-further-claims` | Weitergehende Ansprüche der verletzten Person bestehen. | Weitergehende Ansprüche werden durch dieses Gesetz nicht berührt. | 1 | 5 |
| `scope-coordination-1b-office-coordination` | Eine Anordnung nach § 1a liegt vor; die landesrechtlich zuständige Stelle koordiniert und überwacht. | Die Koordinierungsstelle(n) führen die Anordnung nach § 1a durch. · Die Koordinierungsstelle koordiniert die Durchführung der Anordnung mit Gericht, beteiligten Stellen und Beteiligten und überwacht die Einhaltung der Anordnung durch den Täter. | 1 | 4 |
| `scope-coordination-1b-three-weeks-refuted` | Die geschützte Person wird mit nur zwei Wochen Vorlauf auf den Ablauf der § 1a-Fristen hingewiesen. | — | 1 | 6 |
| `scope-coordination-1b-three-weeks` | Die geschützte Person wird mit drei Wochen Vorlauf auf den Ablauf der § 1a-Fristen hingewiesen. | Hinweis mit einem Vorlauf von 3 Wochen (mindestens drei Wochen). | 0 | 6 |
| `scope-coordination-1b-transfer` | Die Aufgaben der Koordinierungsstelle sind auf andere Stellen übertragen. | Aufgaben können ganz/teilweise auf andere Stellen übertragen werden. | 1 | 5 |
| `scope-coordination-1b-regulation` | Die zuständigen Stellen sind durch Rechtsverordnung der Landesregierung bestimmt. | Die Landesregierungen werden ermächtigt, durch Rechtsverordnung die zuständigen Stellen zu bestimmen. | 1 | 5 |
