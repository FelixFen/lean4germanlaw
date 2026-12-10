# Modellierungsstand der StGB-Normpakete

Die Quellenprüfung bindet jede Paketaussage an `stgb-gii-xml-20260928220002` und an ihren Textausschnitt. Absatz und Listennummer stammen aus dem XML. Satznummern bezeichnen die fachlich zugeordneten Sätze des Wortlauts. [Quellenmanifest](../sources/stgb-manifest.json) · [Maschinenlesbarer Bericht](stgb-pakete.json) · [Vollständige Fallbelege als JSON-Archiv](stgb-pakete-faelle.json.gz)

15 der 546 Paragraphen mit Quellentext haben mindestens eine verknüpfte ausführbare Regel. Die Normpakete enthalten 30 modellierte Aussagen. Der Prämissenstatus ist 0 Aussagen zugeordnet. Offen sind 0. Für 15 Paragraphen ist das Aussageninventar fachlich als vollständig ausgewiesen. Davon sind bei 15 Paragraphen alle inventarisierten Aussagen im jeweils angegebenen Umfang modelliert. Die Zähler beziehen sich auf das Aussageninventar. Offene Sachverhaltsmerkmale stehen bei den einzelnen Fällen. Der JSON-Bericht weist die Regelbindung jedes Paragraphen mit Quellentext unter `paragraphCoverage` einzeln aus.

Lean prüfte 34 Beweisterme und 39 Regelbezeichner. Der Bericht bestätigt die Quellenrückverweise aus 40 ausgeführten Fällen. Die JSON-Verknüpfungen zu auditierten Theoremen beziehen sich auf die dem Fall zugeordneten Aussagen. Den Beweisumfang bestimmt der jeweilige Satz in Lean.

Für 29 der 30 modellierten Paketaussagen enthalten die ausdrücklich zugeordneten Fälle sowohl einen gestützten als auch einen widerlegten Folgenbefund mit direktem Bezug auf dieselbe Aussage. Der JSON-Bericht nennt diese Fall-IDs und offene Befunde je Aussage in `caseEvidenceByStatus`. Die Übersicht macht sichtbar, wo ein dokumentierter widerlegender Fallbefund fehlt.

| Buch | Paragraphen mit Quellentext | Mit Regelbindung | Ohne Regelbindung |
|---|---:|---:|---:|
| 1 · Allgemeiner Teil | 140 | 15 | 125 |
| 2 · Besonderer Teil | 406 | 0 | 406 |

## Verbrechen und Vergehen, Versuch und Rücktritt nach §§ 12, 22–24 StGB

[Quellenzuordnung](../sources/stgb-packages/attempt-and-withdrawal.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/AttemptAndWithdrawal.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 12 | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |
| § 22 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 23 | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |
| § 24 | 4 | 4 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Die Einteilung nach § 12 wird aus dem Mindestmaß der Freiheitsstrafe im Regelstrafrahmen und einer etwaigen Geldstrafenalternative berechnet. Sonderstrafrahmen für besonders schwere oder minder schwere Fälle und Milderungen des Allgemeinen Teils bleiben nach § 12 Abs. 3 außer Betracht.
- Tatentschluss, unmittelbares Ansetzen, grober Unverstand, Abschluss des Versuchs (unbeendet oder beendet) und Freiwilligkeit sind festgestellte Wertungen. Der fehlgeschlagene Versuch und der Rücktritt vom vorbereitenden Verhalten sind nicht eigens modelliert.
- Ob das Gesetz die Versuchsstrafbarkeit eines Vergehens bestimmt, wird je Tatbestand festgestellt. Die Bemessung einer gemilderten Strafe und das Absehen von Strafe bleiben dem Gericht vorbehalten.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-12-robbery` | Raub ist im Regelstrafrahmen mit Freiheitsstrafe nicht unter einem Jahr bedroht; der minder schwere Fall bleibt außer Betracht. | Die Tat ist ein Verbrechen | 1 | 0 |
| `stgb-12-theft` | Diebstahl ist mit Freiheitsstrafe oder Geldstrafe bedroht. | Die Tat ist ein Vergehen | 1 | 0 |
| `stgb-23-theft-attempt` | Der Täter greift bereits in die fremde Jackentasche, wird aber gestört. | Der Versuch ist strafbar · Der Versuch kann nach § 49 Abs. 1 milder bestraft werden als die vollendete Tat | 1 | 0 |
| `stgb-23-trespass-attempt` | Versuchter Hausfriedensbruch; das Gesetz bestimmt die Versuchsstrafbarkeit nicht. | — | 3 | 0 |
| `stgb-22-preparation` | Der Täter beschafft nur Werkzeug und setzt noch nicht unmittelbar an. | — | 3 | 0 |
| `stgb-23-3-voodoo` | Die Täterin will durch einen Zauberspruch töten. | Der Versuch ist strafbar · Der Versuch kann nach § 49 Abs. 1 milder bestraft werden als die vollendete Tat · Das Gericht kann von Strafe absehen oder sie nach § 49 Abs. 2 mildern | 0 | 0 |
| `stgb-24-abandoned` | Der Täter lässt von der Tasche ab, obwohl er ungestört weitermachen könnte. | Der Versuch ist strafbar · Der Versuch kann nach § 49 Abs. 1 milder bestraft werden als die vollendete Tat · Der Zurücktretende wird wegen Versuchs nicht bestraft | 1 | 0 |
| `stgb-24-not-voluntary` | Der Täter gibt nur auf, weil eine Polizeistreife naht. | Der Versuch ist strafbar · Der Versuch kann nach § 49 Abs. 1 milder bestraft werden als die vollendete Tat | 2 | 0 |
| `stgb-24-rescue` | Nach dem tödlich gemeinten Stich ruft die Täterin aus eigenem Antrieb den Notarzt; das Opfer überlebt. | Der Versuch ist strafbar · Der Versuch kann nach § 49 Abs. 1 milder bestraft werden als die vollendete Tat · Der Zurücktretende wird wegen Versuchs nicht bestraft | 1 | 0 |
| `stgb-24-voluntariness-open` | Warum der Täter aufgehört hat, ist nicht festgestellt. | Der Versuch ist strafbar · Der Versuch kann nach § 49 Abs. 1 milder bestraft werden als die vollendete Tat | 1 | 1 |
| `stgb-24-2-accomplice-leaves` | Ein Mittäter beim Raub geht einfach nach Hause, die anderen machen weiter. | Der Versuch ist strafbar · Der Versuch kann nach § 49 Abs. 1 milder bestraft werden als die vollendete Tat | 2 | 0 |
| `stgb-24-2-accomplice-prevents` | Der Mittäter warnt die Polizei, die den Raub verhindert. | Der Versuch ist strafbar · Der Versuch kann nach § 49 Abs. 1 milder bestraft werden als die vollendete Tat · Der Zurücktretende wird wegen Versuchs nicht bestraft | 1 | 0 |

## Vorsatz, Irrtum und Schuldfähigkeit nach §§ 15–21 StGB

[Quellenzuordnung](../sources/stgb-packages/intent-mistake-and-culpability.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/IntentMistakeAndCulpability.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 15 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 16 | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |
| § 17 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 18 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 19 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 20 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 21 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Vorsatz, Fahrlässigkeit, Vermeidbarkeit eines Irrtums, seelische Störung sowie Aufhebung oder erhebliche Verminderung der Einsichts- und Steuerungsfähigkeit sind festgestellte Fallprämissen. Das Modell leitet nur die Rechtsfolgen aus ihnen ab.
- Das Alter nach § 19 wird aus Geburts- und Tattag nach § 187 Abs. 2 Satz 2 und § 188 Abs. 2 BGB berechnet. Fehlt das Geburtsdatum, bleibt die Schuldunfähigkeit offen. Die Strafmündigkeit nach dem JGG ist nicht Teil des Pakets.
- Ob eine Fahrlässigkeitsstrafbarkeit ausdrücklich angeordnet ist, wird je Tatbestand festgestellt; das Paket führt keinen Katalog der Fahrlässigkeitsdelikte.
- Der Erlaubnistatbestandsirrtum, die actio libera in causa und § 323a sind nicht modelliert. § 21 wird nur geprüft, wenn die Fähigkeit nicht nach § 20 aufgehoben ist.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-16-hunter` | Ein Jäger hält eine Person im Gebüsch für ein Wildschwein; fahrlässige Tötung ist strafbar. | Eine Strafbarkeit wegen fahrlässiger Begehung kommt in Betracht | 2 | 0 |
| `stgb-15-negligence-not-punishable` | Der Täter hält einen fremden Schirm für seinen eigenen; fahrlässige Zueignung ist nicht strafbar. | — | 2 | 0 |
| `stgb-16-2-milder-law` | Der Täter nimmt irrig Umstände an, die nur ein milderes Delikt verwirklichen würden. | Der Täter handelt vorsätzlich · Wegen vorsätzlicher Begehung kann nur nach dem milderen Gesetz bestraft werden | 1 | 0 |
| `stgb-17-unavoidable` | Der Täter verlässt sich auf eine falsche Auskunft der zuständigen Behörde. | Der Täter handelt wegen unvermeidbaren Verbotsirrtums ohne Schuld | 1 | 0 |
| `stgb-17-avoidable` | Der Täter hätte das Verbot durch eine einfache Nachfrage erkennen können. | Die Strafe kann nach § 49 Abs. 1 gemildert werden | 1 | 0 |
| `stgb-17-avoidability-open` | Ob der Täter den Irrtum vermeiden konnte, ist nicht festgestellt. | — | 0 | 2 |
| `stgb-18-negligent-death` | Der Tod des Opfers war für den Täter vorhersehbar. | Die schwerere Strafe für die besondere Tatfolge trifft den Täter | 0 | 0 |
| `stgb-18-unforeseeable-death` | Der Tod beruht auf einer für niemanden erkennbaren Vorerkrankung. | — | 1 | 0 |
| `stgb-19-day-before-birthday` | Die Tat geschieht am Tag vor dem vierzehnten Geburtstag. | Der Täter ist als Kind schuldunfähig | 2 | 0 |
| `stgb-19-on-birthday` | Die Tat geschieht am vierzehnten Geburtstag. | — | 3 | 0 |
| `stgb-19-birthday-unknown` | Das Geburtsdatum des Täters ist nicht festgestellt. | — | 2 | 1 |
| `stgb-20-psychosis` | Die Täterin kann im akuten Wahn das Unrecht der Tat nicht einsehen. | Der Täter handelt wegen einer seelischen Störung ohne Schuld | 2 | 0 |
| `stgb-21-diminished` | Die Steuerungsfähigkeit der Täterin ist durch Alkohol erheblich vermindert, aber nicht aufgehoben. | Die Strafe kann wegen erheblich verminderter Schuldfähigkeit nach § 49 Abs. 1 gemildert werden | 2 | 0 |

## Notwehr und Notstand nach §§ 32–35 StGB

[Quellenzuordnung](../sources/stgb-packages/self-defence-and-necessity.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/SelfDefenceAndNecessity.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 32 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 33 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 34 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 35 | 4 | 3 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Gegenwärtigkeit, Rechtswidrigkeit, Erforderlichkeit, Gebotenheit, Interessenabwägung und Zumutbarkeit sind Wertungen am Einzelfall und gehen als festgestellte Fallprämissen ein. Das Modell leitet nur ab, was aus ihnen nach dem Wortlaut folgt.
- § 33 ist für das Überschreiten der Erforderlichkeit bei bestehender Notwehrlage modelliert. Ob auch der zeitliche (extensive) Exzess und das Überschreiten der Gebotenheit erfasst sind, ist streitig und hier nicht entschieden.
- Tatbestand, Vorsatz, Verteidigungs- und Rettungswille als subjektives Element, Erlaubnistatbestandsirrtum zu §§ 32 und 34 sowie die Strafzumessung nach § 49 Abs. 1 liegen außerhalb des Pakets.
- Ob die Rechtfertigung nach § 32 an der Gebotenheit oder die Entschuldigung nach § 35 an der Zumutbarkeit scheitert, wird getrennt ausgewiesen. Eine Strafmilderung nach § 35 Abs. 1 Satz 2 erscheint nur, wenn die Hinnahmepflicht nicht auf einem besonderen Rechtsverhältnis beruht.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-32-self-defence` | Ein gegenwärtiger rechtswidriger Angriff wird durch einen erforderlichen und gebotenen Faustschlag abgewehrt. | Die Tat ist durch Notwehr gerechtfertigt und nicht rechtswidrig | 0 | 0 |
| `stgb-32-not-present` | Der Angriff ist bereits beendet, als der Täter zuschlägt. | — | 1 | 0 |
| `stgb-32-necessity-open` | Ob ein milderes gleich wirksames Mittel zur Verfügung stand, ist nicht festgestellt. | — | 0 | 1 |
| `stgb-32-not-commanded` | Die erforderliche Verteidigung ist nach den Umständen nicht geboten. | — | 1 | 0 |
| `stgb-33-excess-from-fear` | Aus Furcht verteidigt sich der Täter mit einem nicht erforderlichen Messerstich. | Der Täter wird wegen Überschreitung der Notwehr aus Verwirrung, Furcht oder Schrecken nicht bestraft | 1 | 0 |
| `stgb-33-excess-from-anger` | Der Täter überschreitet die Erforderlichkeit aus Wut, nicht aus Verwirrung, Furcht oder Schrecken. | — | 2 | 0 |
| `stgb-34-justified` | Zur Rettung eines Hundes aus einem überhitzten Auto wird die Scheibe eingeschlagen. | Die Tat ist durch Notstand gerechtfertigt und nicht rechtswidrig | 0 | 0 |
| `stgb-34-inadequate-means` | Das geschützte Interesse überwiegt wesentlich, die Tat ist aber kein angemessenes Mittel. | — | 1 | 0 |
| `stgb-34-otherwise-avertable` | Die Gefahr hätte sich auf andere Weise abwenden lassen. | — | 1 | 0 |
| `stgb-35-excused` | Um das eigene Leben zu retten, stößt die Täterin einen Dritten vom einzigen Rettungsboot. | Der Täter handelt nach § 35 Abs. 1 ohne Schuld | 1 | 0 |
| `stgb-35-property-only` | Die Gefahr droht nur dem Eigentum der Täterin. | — | 2 | 0 |
| `stgb-35-special-relationship` | Ein Feuerwehrmann hat die Gefahr aufgrund seines Dienstverhältnisses hinzunehmen. | — | 2 | 0 |
| `stgb-35-self-caused` | Die Täterin hat die Gefahr selbst verursacht und hätte sie hinnehmen müssen. | Die Strafe kann nach § 49 Abs. 1 gemildert werden | 1 | 0 |
| `stgb-35-2-unavoidable-mistake` | Die Täterin nimmt eine Rettungslage unvermeidbar irrig an. | Der Täter wird wegen unvermeidbaren Irrtums über entschuldigende Umstände nicht bestraft | 1 | 0 |
| `stgb-35-2-avoidable-mistake` | Die Täterin hätte bei gebotener Prüfung erkannt, dass keine Gefahr bestand. | Der Täter wird bestraft, die Strafe ist nach § 49 Abs. 1 zu mildern | 1 | 0 |
