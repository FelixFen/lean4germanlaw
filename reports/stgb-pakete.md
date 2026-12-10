# Modellierungsstand der StGB-Normpakete

Die Quellenprüfung bindet jede Paketaussage an `stgb-gii-xml-20260928220002` und an ihren Textausschnitt. Absatz und Listennummer stammen aus dem XML. Satznummern bezeichnen die fachlich zugeordneten Sätze des Wortlauts. [Quellenmanifest](../sources/stgb-manifest.json) · [Maschinenlesbarer Bericht](stgb-pakete.json) · [Vollständige Fallbelege als JSON-Archiv](stgb-pakete-faelle.json.gz)

4 der 546 Paragraphen mit Quellentext haben mindestens eine verknüpfte ausführbare Regel. Die Normpakete enthalten 9 modellierte Aussagen. Der Prämissenstatus ist 0 Aussagen zugeordnet. Offen sind 0. Für 4 Paragraphen ist das Aussageninventar fachlich als vollständig ausgewiesen. Davon sind bei 4 Paragraphen alle inventarisierten Aussagen im jeweils angegebenen Umfang modelliert. Die Zähler beziehen sich auf das Aussageninventar. Offene Sachverhaltsmerkmale stehen bei den einzelnen Fällen. Der JSON-Bericht weist die Regelbindung jedes Paragraphen mit Quellentext unter `paragraphCoverage` einzeln aus.

Lean prüfte 13 Beweisterme und 15 Regelbezeichner. Der Bericht bestätigt die Quellenrückverweise aus 15 ausgeführten Fällen. Die JSON-Verknüpfungen zu auditierten Theoremen beziehen sich auf die dem Fall zugeordneten Aussagen. Den Beweisumfang bestimmt der jeweilige Satz in Lean.

Für 8 der 9 modellierten Paketaussagen enthalten die ausdrücklich zugeordneten Fälle sowohl einen gestützten als auch einen widerlegten Folgenbefund mit direktem Bezug auf dieselbe Aussage. Der JSON-Bericht nennt diese Fall-IDs und offene Befunde je Aussage in `caseEvidenceByStatus`. Die Übersicht macht sichtbar, wo ein dokumentierter widerlegender Fallbefund fehlt.

| Buch | Paragraphen mit Quellentext | Mit Regelbindung | Ohne Regelbindung |
|---|---:|---:|---:|
| 1 · Allgemeiner Teil | 140 | 4 | 136 |
| 2 · Besonderer Teil | 406 | 0 | 406 |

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
