# Modellierungsstand der ProdHaftG-Normpakete

Die Quellenprüfung bindet jede Paketaussage an `prodhaftg-gii-xml-20261027220026` und an ihren Textausschnitt. Absatz und Listennummer stammen aus dem XML. Satznummern bezeichnen die fachlich zugeordneten Sätze des Wortlauts. [Quellenmanifest](../sources/prodhaftg-manifest.json) · [Maschinenlesbarer Bericht](prodhaftg-pakete.json) · [Vollständige Fallbelege als JSON-Archiv](prodhaftg-pakete-faelle.json.gz)

19 der 19 Paragraphen mit Quellentext haben mindestens eine verknüpfte ausführbare Regel. Die Normpakete enthalten 55 modellierte Aussagen. Der Prämissenstatus ist 3 Aussagen zugeordnet. Offen sind 0. Für 19 Paragraphen ist das Aussageninventar fachlich als vollständig ausgewiesen. Davon sind bei 16 Paragraphen alle inventarisierten Aussagen im jeweils angegebenen Umfang modelliert. Die Zähler beziehen sich auf das Aussageninventar. Offene Sachverhaltsmerkmale stehen bei den einzelnen Fällen. Der JSON-Bericht weist die Regelbindung jedes Paragraphen mit Quellentext unter `paragraphCoverage` einzeln aus.

Lean prüfte 24 Beweisterme und 65 Regelbezeichner. Der Bericht bestätigt die Quellenrückverweise aus 56 ausgeführten Fällen. Die JSON-Verknüpfungen zu auditierten Theoremen beziehen sich auf die dem Fall zugeordneten Aussagen. Den Beweisumfang bestimmt der jeweilige Satz in Lean.

Für 29 der 55 modellierten Paketaussagen enthalten die ausdrücklich zugeordneten Fälle sowohl einen gestützten als auch einen widerlegten Folgenbefund mit direktem Bezug auf dieselbe Aussage. Der JSON-Bericht nennt diese Fall-IDs und offene Befunde je Aussage in `caseEvidenceByStatus`. Die Übersicht macht sichtbar, wo ein dokumentierter widerlegender Fallbefund fehlt.

| Buch | Paragraphen mit Quellentext | Mit Regelbindung | Ohne Regelbindung |
|---|---:|---:|---:|
| 1 · Produkthaftungsgesetz | 19 | 19 | 0 |

## Schadensumfang, Höchstbetrag und Selbstbehalt nach §§ 6–11 ProdHaftG

[Quellenzuordnung](../sources/prodhaftg-packages/damages-scope.json) · [Lean-Modul](../GermanLegalLean/Statutes/ProdHaftG/DamagesScope.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 6 | 4 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 7 | 6 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 8 | 2 | 0 | 0 | 0 | als vollständig ausgewiesen |
| § 9 | 1 | 0 | 1 | 0 | als vollständig ausgewiesen |
| § 10 | 2 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 11 | 1 | 0 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Die Mitverschuldensquote (§ 254 BGB über § 6 Abs. 1) und die Angemessenheit von Entschädigungen (§ 7 Abs. 3, § 8 Satz 2) sind festgestellte Prämissen; eine Quoten- oder Billigkeitsberechnung findet nicht statt.
- Berechenbar sind nur der Höchstbetrag von 85 Mio. EUR mit anteiliger Kürzung (§ 10, ganzzahlige Division in EUR) und der Selbstbehalt von 500 EUR bei Sachschaden (§ 11: min(Schaden; 500)).
- § 843 Abs. 2 bis 4 BGB (§ 9 Abs. 2) wird nur als Prämisse einbezogen; die Geldrente selbst (Beginn, Höhe, Abfindung) wird nicht nachgerechnet.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `prodhaftg-6-contributory-fault` | Ein Mitverschulden des Geschädigten hat mitgewirkt; die Quote ist festgestellt. | Mitverschulden des Geschädigten mindert nach § 254 BGB (Höhe als Prämisse festgestellt) | 14 | 0 |
| `prodhaftg-6-holder-fault-property` | Sachbeschädigung; das Verschulden des Gewaltinhabers hat mitgewirkt. | Bei Sachbeschädigung steht das Verschulden des Gewaltinhabers dem Verschulden des Geschädigten gleich (§ 6 Abs. 1 Satz 2 ProdHaftG) | 14 | 0 |
| `prodhaftg-6-third-party-no-reduction` | Fehler und Handlung eines Dritten verursachten den Schaden zugleich. | Keine Haftungsminderung bei Fehler- und Drittursache; § 5 Satz 2 gilt entsprechend (§ 6 Abs. 2 ProdHaftG) | 14 | 0 |
| `prodhaftg-7-death-scope` | Tötung mit Heilungsversuch, Beerdigungspflicht und nahestehendem Ehegatten. | Bei Tötung: Heilungskosten und Vermögensnachteil während der Krankheit (§ 7 Abs. 1 Satz 1 ProdHaftG) · Beerdigungskosten sind der kostenpflichtigen Person zu ersetzen (§ 7 Abs. 1 Satz 2 ProdHaftG) · Angemessene Geldentschädigung für seelisches Leid eines Hinterbliebenen in besonderem Näheverhältnis (§ 7 Abs. 3 Satz 1 ProdHaftG) · Besonderes persönliches Näheverhältnis wird vermutet (Ehegatte, Lebenspartner, Elternteil oder Kind) (§ 7 Abs. 3 Satz 2 ProdHaftG) | 11 | 0 |
| `prodhaftg-7-maintenance-unborn` | Unterhaltsrecht eines gezeugten, noch nicht geborenen Dritten ist entzogen. | Unterhaltsschaden eines Dritten nach Tötung (§ 7 Abs. 2 Satz 1 ProdHaftG) · Unterhaltsersatz auch für zur Zeit der Verletzung gezeugten, noch nicht geborenen Dritten (§ 7 Abs. 2 Satz 2 ProdHaftG) | 13 | 0 |
| `prodhaftg-7-close-other-person` | Enge Person außerhalb der Vermutungskategorien mit seelischem Leid. | Angemessene Geldentschädigung für seelisches Leid eines Hinterbliebenen in besonderem Näheverhältnis (§ 7 Abs. 3 Satz 1 ProdHaftG) | 14 | 0 |
| `prodhaftg-8-9-bodily-annuity` | Körperverletzung mit immateriellem Schaden und zukünftigem Erwerbsausfall. | Bei Körper- oder Gesundheitsverletzung: Heilungskosten und Vermögensnachteil (§ 8 Satz 1 ProdHaftG) · Billige Entschädigung in Geld für Schaden, der nicht Vermögensschaden ist (§ 8 Satz 2 ProdHaftG) · Zukünftiger Ersatz wegen Erwerbsminderung, vermehrter Bedürfnisse oder § 7-Abs.-2-Unterhalt durch Geldrente (§ 9 Abs. 1 ProdHaftG) | 12 | 0 |
| `prodhaftg-10-cap-proportional` | Mehrere Personenschäden übersteigen insgesamt 85 Mio. EUR. | Personenschäden haften nur bis 85000000 EUR (Höchstbetrag 85 Mio. EUR, § 10 Abs. 1 ProdHaftG) · Einzelentschädigung verringert sich auf 42500000 EUR (§ 10 Abs. 2 ProdHaftG) | 13 | 0 |
| `prodhaftg-10-cap-not-exceeded` | Die Personenschäden bleiben unter dem Höchstbetrag. | Personenschäden haften nur bis 10000000 EUR (Höchstbetrag 85 Mio. EUR, § 10 Abs. 1 ProdHaftG) | 14 | 0 |
| `prodhaftg-11-property-1500` | Sachschaden von 1.500 EUR; 500 EUR sind selbst zu tragen. | Sachschaden: 500 EUR selbst zu tragen, 1000 EUR ersatzfähig (§ 11 ProdHaftG) | 14 | 0 |
| `prodhaftg-11-property-500-boundary` | Sachschaden von genau 500 EUR bleibt vollständig beim Geschädigten. | Sachschaden: 500 EUR selbst zu tragen, 0 EUR ersatzfähig (§ 11 ProdHaftG) | 14 | 0 |
| `prodhaftg-6-fault-open` | Ob ein Mitverschulden mitgewirkt hat, ist offen. | — | 14 | 1 |

## Haftung, Produkt und Fehler nach §§ 1–3 ProdHaftG

[Quellenzuordnung](../sources/prodhaftg-packages/liability-and-defences.json) · [Lean-Modul](../GermanLegalLean/Statutes/ProdHaftG/LiabilityAndDefences.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 1 | 11 | 9 | 0 | 0 | als vollständig ausgewiesen |
| § 2 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 3 | 5 | 5 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Fehler (§ 3), Kausalität, Schaden und die Ausschlussgründe des § 1 Abs. 2 Nr. 2 bis 5 sowie Abs. 3 sind festgestellte Evidence-Prämissen; ihre Beweiswürdigung wird nicht abgebildet.
- Die Produktart (§ 2) ist eine berechenbare Aufzählung (bewegliche Sache, Teil einer Sache, Elektrizität); Umdeutungen und Software-/Produktbegriffe außerhalb des Wortlauts sind nicht modelliert.
- Die Vermutungen der §§ 3, 4 (Darbietung, erwartbarer Gebrauch, Inverkehrbringenszeitpunkt) sind als berücksichtigte Umstände bereits in die Fehler-Prämisse eingearbeitet; eine eigenständige Abwägung findet nicht statt.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `prodhaftg-1-person-liable` | Tötung oder Körperverletzung durch fehlerhaftes Produkt, kein Ausschluss festgestellt. | Produkt im Sinne des § 2 ProdHaftG (bewegliche Sache oder Elektrizität) · Das Produkt hat einen Fehler (§ 3 Abs. 1 ProdHaftG) · Der Hersteller ersetzt den Schaden (§ 1 Abs. 1 ProdHaftG) · Der Geschädigte trägt die Beweislast für Fehler, Schaden und Kausalität (§ 1 Abs. 4 Satz 1 ProdHaftG) | 10 | 0 |
| `prodhaftg-1-property-liable` | Eine andere, privat bestimmte und hauptsächlich verwendete Sache ist beschädigt. | Produkt im Sinne des § 2 ProdHaftG (bewegliche Sache oder Elektrizität) · Das Produkt hat einen Fehler (§ 3 Abs. 1 ProdHaftG) · Der Hersteller ersetzt den Schaden (§ 1 Abs. 1 ProdHaftG) · Der Geschädigte trägt die Beweislast für Fehler, Schaden und Kausalität (§ 1 Abs. 4 Satz 1 ProdHaftG) | 10 | 0 |
| `prodhaftg-1-property-not-private` | Die andere Sache ist beschädigt, aber nicht ihrer Art nach privat bestimmt. | Produkt im Sinne des § 2 ProdHaftG (bewegliche Sache oder Elektrizität) · Das Produkt hat einen Fehler (§ 3 Abs. 1 ProdHaftG) · Kein Sachschadenersatz nach § 1 Abs. 1 Satz 2, weil private Bestimmung oder hauptsächlich Verwendung fehlt · Der Geschädigte trägt die Beweislast für Fehler, Schaden und Kausalität (§ 1 Abs. 4 Satz 1 ProdHaftG) | 10 | 0 |
| `prodhaftg-1-2-nr1` | Der Hersteller hat das Produkt nicht in Verkehr gebracht. | Produkt im Sinne des § 2 ProdHaftG (bewegliche Sache oder Elektrizität) · Das Produkt hat einen Fehler (§ 3 Abs. 1 ProdHaftG) · Ersatzpflicht ausgeschlossen (§ 1 Abs. 2 Nr. 1 ProdHaftG) · Der Geschädigte trägt die Beweislast für Fehler, Schaden und Kausalität (§ 1 Abs. 4 Satz 1 ProdHaftG) | 10 | 0 |
| `prodhaftg-1-2-nr2` | Der Fehler entstand erst nach dem Inverkehrbringen. | Produkt im Sinne des § 2 ProdHaftG (bewegliche Sache oder Elektrizität) · Das Produkt hat einen Fehler (§ 3 Abs. 1 ProdHaftG) · Ersatzpflicht ausgeschlossen (§ 1 Abs. 2 Nr. 2 ProdHaftG) · Der Geschädigte trägt die Beweislast für Fehler, Schaden und Kausalität (§ 1 Abs. 4 Satz 1 ProdHaftG) | 10 | 0 |
| `prodhaftg-1-2-nr3` | Keine Herstellung oder Vertreibung mit wirtschaftlichem Zweck oder beruflich. | Produkt im Sinne des § 2 ProdHaftG (bewegliche Sache oder Elektrizität) · Das Produkt hat einen Fehler (§ 3 Abs. 1 ProdHaftG) · Ersatzpflicht ausgeschlossen (§ 1 Abs. 2 Nr. 3 ProdHaftG) · Der Geschädigte trägt die Beweislast für Fehler, Schaden und Kausalität (§ 1 Abs. 4 Satz 1 ProdHaftG) | 10 | 0 |
| `prodhaftg-1-2-nr4` | Der Fehler beruht auf zwingenden Rechtsvorschriften bei Inverkehrbringen. | Produkt im Sinne des § 2 ProdHaftG (bewegliche Sache oder Elektrizität) · Das Produkt hat einen Fehler (§ 3 Abs. 1 ProdHaftG) · Ersatzpflicht ausgeschlossen (§ 1 Abs. 2 Nr. 4 ProdHaftG) · Der Geschädigte trägt die Beweislast für Fehler, Schaden und Kausalität (§ 1 Abs. 4 Satz 1 ProdHaftG) | 10 | 0 |
| `prodhaftg-1-2-nr5` | Der Fehler war nach Stand von Wissenschaft und Technik nicht erkennbar. | Produkt im Sinne des § 2 ProdHaftG (bewegliche Sache oder Elektrizität) · Das Produkt hat einen Fehler (§ 3 Abs. 1 ProdHaftG) · Ersatzpflicht ausgeschlossen (§ 1 Abs. 2 Nr. 5 ProdHaftG) · Der Geschädigte trägt die Beweislast für Fehler, Schaden und Kausalität (§ 1 Abs. 4 Satz 1 ProdHaftG) | 10 | 0 |
| `prodhaftg-1-3-component` | Der Fehler wurde durch Konstruktion oder Anleitung des Endprodukts verursacht. | Produkt im Sinne des § 2 ProdHaftG (bewegliche Sache oder Elektrizität) · Das Produkt hat einen Fehler (§ 3 Abs. 1 ProdHaftG) · Ersatzpflicht des Teilproduktherstellers ausgeschlossen (§ 1 Abs. 3 Satz 1 ProdHaftG) · Der Geschädigte trägt die Beweislast für Fehler, Schaden und Kausalität (§ 1 Abs. 4 Satz 1 ProdHaftG) | 10 | 0 |
| `prodhaftg-1-3-raw-material` | Wie beim Teilprodukt, aber der Hersteller eines Grundstoffs ist verpflichtet. | Produkt im Sinne des § 2 ProdHaftG (bewegliche Sache oder Elektrizität) · Das Produkt hat einen Fehler (§ 3 Abs. 1 ProdHaftG) · Ersatzpflicht des Teilproduktherstellers ausgeschlossen (§ 1 Abs. 3 Satz 1 ProdHaftG) · Teilproduktausschluss gilt entsprechend für den Grundstoffhersteller (§ 1 Abs. 3 Satz 2 ProdHaftG) · Der Geschädigte trägt die Beweislast für Fehler, Schaden und Kausalität (§ 1 Abs. 4 Satz 1 ProdHaftG) | 9 | 0 |
| `prodhaftg-3-later-improved-only` | Nur ein später verbessertes Produkt kam heraus; ein Fehler ist verneint. | Produkt im Sinne des § 2 ProdHaftG (bewegliche Sache oder Elektrizität) · Kein Fehler allein wegen eines später verbesserten Produkts (§ 3 Abs. 2 ProdHaftG) | 12 | 0 |
| `prodhaftg-1-4-manufacturer-burden` | Streitig ist, ob ein Ausschluss nach Abs. 2 oder 3 eingreift. | Produkt im Sinne des § 2 ProdHaftG (bewegliche Sache oder Elektrizität) · Das Produkt hat einen Fehler (§ 3 Abs. 1 ProdHaftG) · Der Hersteller ersetzt den Schaden (§ 1 Abs. 1 ProdHaftG) · Der Geschädigte trägt die Beweislast für Fehler, Schaden und Kausalität (§ 1 Abs. 4 Satz 1 ProdHaftG) · Der Hersteller trägt die Beweislast für den Ausschluss nach § 1 Abs. 2 oder 3 (§ 1 Abs. 4 Satz 2 ProdHaftG) | 9 | 0 |
| `prodhaftg-1-open-defect` | Ob ein Fehler vorliegt, ist offen; die übrigen Grundlagen sind festgestellt. | Produkt im Sinne des § 2 ProdHaftG (bewegliche Sache oder Elektrizität) | 10 | 3 |

## Verjährung und Erlöschen nach §§ 12, 13 ProdHaftG

[Quellenzuordnung](../sources/prodhaftg-packages/limitation-periods.json) · [Lean-Modul](../GermanLegalLean/Statutes/ProdHaftG/LimitationPeriods.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 12 | 2 | 2 | 1 | 0 | als vollständig ausgewiesen |
| § 13 | 4 | 4 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Die Fristen werden als Jahres-Ticks gerechnet (prüfbar: Anspruchs-Tick ≤ Kenntnis-/Inverkehrbringens-Tick + 3 bzw. + 10). Die kalendermäßige Fristberechnung nach §§ 187, 188 BGB und der Jahresend-Stichtag des § 12 Abs. 1 werden nicht nachgebildet.
- Kenntnis oder Kennenmüssen von Schaden, Fehler und Ersatzpflichtigem (§ 12 Abs. 1), schwebende Verhandlungen und deren Verweigerung (§ 12 Abs. 2) sowie die Ausnahmen des § 13 sind festgestellte Evidence-Prämissen.
- Nach Verweigerung der Verhandlungsfortsetzung wird die wiederaufgenommene Frist nicht nachgerechnet; die Hemmung ist ein eigenständiger, nicht zeitlich nachgerechneter Zustand. Die übrigen BGB-Verjährungsregeln (§ 12 Abs. 3) werden nur als Prämisse einbezogen.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `prodhaftg-12-within-three-years` | Anspruch zwei Jahre nach Kenntnis geltend gemacht. | Anspruch noch nicht verjährt: höchstens drei Jahres-Ticks ab Kenntnis (§ 12 Abs. 1 ProdHaftG) · Anspruch noch nicht erloschen: höchstens zehn Jahres-Ticks ab Inverkehrbringen (§ 13 Abs. 1 Satz 1 ProdHaftG) | 6 | 0 |
| `prodhaftg-12-boundary-three-years` | Anspruch genau drei Jahres-Ticks nach Kenntnis (Modellgrenze). | Anspruch noch nicht verjährt: höchstens drei Jahres-Ticks ab Kenntnis (§ 12 Abs. 1 ProdHaftG) · Anspruch noch nicht erloschen: höchstens zehn Jahres-Ticks ab Inverkehrbringen (§ 13 Abs. 1 Satz 1 ProdHaftG) | 6 | 0 |
| `prodhaftg-12-after-three-years` | Anspruch vier Jahre nach Kenntnis, keine Verhandlungen. | Anspruch nach drei Jahren ab Kenntnis verjährt, ohne schwebende Verhandlungen (§ 12 Abs. 1, 2 ProdHaftG) · Anspruch noch nicht erloschen: höchstens zehn Jahres-Ticks ab Inverkehrbringen (§ 13 Abs. 1 Satz 1 ProdHaftG) | 6 | 0 |
| `prodhaftg-12-negotiations-pending` | Verhandlungen schweben und wurden nicht verweigert. | Verjährung ist gehemmt, bis die Fortsetzung der Verhandlungen verweigert wird (§ 12 Abs. 2 ProdHaftG) · Anspruch noch nicht erloschen: höchstens zehn Jahres-Ticks ab Inverkehrbringen (§ 13 Abs. 1 Satz 1 ProdHaftG) | 6 | 0 |
| `prodhaftg-12-negotiations-refused` | Die Fortsetzung der Verhandlungen wurde verweigert; die Wiederaufnahme der Frist wird nicht nachgerechnet. | Anspruch noch nicht erloschen: höchstens zehn Jahres-Ticks ab Inverkehrbringen (§ 13 Abs. 1 Satz 1 ProdHaftG) | 7 | 0 |
| `prodhaftg-13-within-ten-years` | Anspruch neun Jahre nach Inverkehrbringen. | Anspruch nach drei Jahren ab Kenntnis verjährt, ohne schwebende Verhandlungen (§ 12 Abs. 1, 2 ProdHaftG) · Anspruch noch nicht erloschen: höchstens zehn Jahres-Ticks ab Inverkehrbringen (§ 13 Abs. 1 Satz 1 ProdHaftG) | 6 | 0 |
| `prodhaftg-13-after-ten-years` | Anspruch elf Jahre nach Inverkehrbringen ohne Ausnahme. | Anspruch nach drei Jahren ab Kenntnis verjährt, ohne schwebende Verhandlungen (§ 12 Abs. 1, 2 ProdHaftG) · Anspruch zehn Jahre nach Inverkehrbringen erloschen, ohne Ausnahme (§ 13 Abs. 1, 2 ProdHaftG) | 6 | 0 |
| `prodhaftg-13-litigation-pending` | Elf Jahre nach Inverkehrbringen, aber Rechtsstreit anhängig. | Anspruch nach drei Jahren ab Kenntnis verjährt, ohne schwebende Verhandlungen (§ 12 Abs. 1, 2 ProdHaftG) · Zehn-Jahres-Erlöschen gilt nicht bei anhängigem Rechtsstreit oder Mahnverfahren (§ 13 Abs. 1 Satz 2 ProdHaftG) | 6 | 0 |
| `prodhaftg-13-title` | Elf Jahre nach Inverkehrbringen, aber Anspruch ist tituliert. | Anspruch nach drei Jahren ab Kenntnis verjährt, ohne schwebende Verhandlungen (§ 12 Abs. 1, 2 ProdHaftG) · Zehn-Jahres-Erlöschen gilt nicht für titulierte Ansprüche (§ 13 Abs. 2 Satz 1 ProdHaftG) | 6 | 0 |
| `prodhaftg-13-settlement` | Elf Jahre nach Inverkehrbringen, aber Anspruch wurde anerkannt. | Anspruch nach drei Jahren ab Kenntnis verjährt, ohne schwebende Verhandlungen (§ 12 Abs. 1, 2 ProdHaftG) · Zehn-Jahres-Erlöschen gilt nicht bei Vergleich oder Anerkennung (§ 13 Abs. 2 Satz 2 ProdHaftG) | 6 | 0 |
| `prodhaftg-12-knowledge-open` | Die Kenntnis von Schaden, Fehler und Ersatzpflichtigem ist offen. | Anspruch noch nicht erloschen: höchstens zehn Jahres-Ticks ab Inverkehrbringen (§ 13 Abs. 1 Satz 1 ProdHaftG) | 6 | 1 |

## Herstellerbegriff, Lieferantenhaftung und Gesamtschuld nach §§ 4, 5 ProdHaftG

[Quellenzuordnung](../sources/prodhaftg-packages/manufacturer-status.json) · [Lean-Modul](../GermanLegalLean/Statutes/ProdHaftG/ManufacturerStatus.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 4 | 5 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 5 | 2 | 0 | 1 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Die Monatsfrist des § 4 Abs. 3 Satz 1 (Benennung innerhalb eines Monats nach Zugang der Aufforderung) wird als festgestellte Rechtzeitigkeit modelliert und nicht kalendarisch nachgerechnet.
- Ob jemand Hersteller, Markeninhaber, Einführer in den EWR oder Lieferant ist, sind festgestellte Evidence-Prämissen; die Abgrenzung im Einzelfall ist nicht abgebildet.
- Die BGB-Gesamtschuldregeln (§§ 421 bis 425, 426 Abs. 1 Satz 2 und Abs. 2 BGB) werden im Innenverhältnis nur als Prämisse einbezogen (§ 5 Satz 2, 2. Teilsatz); ein Ausgleichsverfahren wird nicht modelliert.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `prodhaftg-4-maker-end` | Die Person hat das Endprodukt hergestellt. | Hersteller nach § 4 Abs. 1 Satz 1 ProdHaftG (Endprodukt, Grundstoff oder Teilprodukt) | 6 | 0 |
| `prodhaftg-4-maker-part` | Die Person hat ein Teilprodukt hergestellt. | Hersteller nach § 4 Abs. 1 Satz 1 ProdHaftG (Endprodukt, Grundstoff oder Teilprodukt) | 6 | 0 |
| `prodhaftg-4-brand-holder` | Die Person bringt Marke und Namen an und gibt sich als Hersteller aus. | Hersteller kraft Marke oder Kennzeichen (§ 4 Abs. 1 Satz 2 ProdHaftG) | 6 | 0 |
| `prodhaftg-4-importer-eea` | Geschäftliches Einführen zum Verkauf in den EWR. | Hersteller als Einführer in den EWR (§ 4 Abs. 2 ProdHaftG) | 6 | 0 |
| `prodhaftg-4-supplier-unknown-maker` | Hersteller nicht feststellbar; der Lieferant benennt innerhalb eines Monats niemanden. | Lieferant gilt als Hersteller, weil der Hersteller nicht feststellbar ist und keine fristgerechte Benennung erfolgte (§ 4 Abs. 3 Satz 1 ProdHaftG) | 6 | 0 |
| `prodhaftg-4-supplier-timely-naming` | Der Lieferant benennt fristgerecht den Vorlieferanten; die Lieferantenhaftung entfällt. | — | 7 | 0 |
| `prodhaftg-4-imported-importer-unknown` | Eingeführtes Produkt, Einführer nicht feststellbar, auch wenn der Herstellername bekannt ist. | Lieferant eines eingeführten Produkts gilt als Hersteller, weil die Person nach § 4 Abs. 2 nicht feststellbar ist (§ 4 Abs. 3 Satz 2 ProdHaftG) | 6 | 0 |
| `prodhaftg-5-joint-debtors` | Zwei Hersteller sind für denselben Schaden ersatzpflichtig; ein Teil verursachte vorwiegend. | Mehrere Hersteller haften als Gesamtschuldner (§ 5 Satz 1 ProdHaftG) · Innenverhältnis nach dem vorwiegenden Verursachungsanteil (§ 5 Satz 2 ProdHaftG) | 5 | 0 |
| `prodhaftg-4-status-open` | Ob die Person Hersteller ist, ist offen. | — | 6 | 1 |

## Anwendungsbereich, Übergang und Außerkrafttreten nach §§ 14–19 ProdHaftG

[Quellenzuordnung](../sources/prodhaftg-packages/scope-and-transitions.json) · [Lean-Modul](../GermanLegalLean/Statutes/ProdHaftG/ScopeAndTransitions.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 14 | 2 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 15 | 2 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 16 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 17 | 1 | 0 | 0 | 0 | als vollständig ausgewiesen |
| § 18 | 2 | 0 | 0 | 0 | als vollständig ausgewiesen |
| § 19 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Der gepinnte XML-Stand (Provider-Stand: zuletzt geändert durch Art. 2 G v. 22.10.2026 I Nr. 321; Aufhebung durch § 19 mit Wirkung zum 9.12.2026) wird modelliert, wie er im Archiv steht; § 19 wird mit einem YYYYMMDD-Datumscode berechenbar geprüft (Zeitkomponenten nicht modelliert).
- Arzneimittel-Eigenschaften (§ 15 Abs. 1), andere Haftungsgrundlagen (§ 15 Abs. 2), die Erforderlichkeit für eine EG-Richtlinie (§ 17) und die Maßgaben des Dritten Überleitungsgesetzes (§ 18) sind festgestellte Evidence-Prämissen; der Erlass einer Rechtsverordnung oder die Arzneimittelzulassung wird nicht abgebildet.
- Die Übergangsvorschrift (§ 16) wird mit synthetischen Jahres-Ticks (Inverkehrbringen < Inkrafttreten) gerechnet; das konkrete Inkrafttretensdatum steht nicht im Wortlaut des § 16 und wird als Prämisse vorausgesetzt.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `prodhaftg-14-prior-agreement` | Eine Klausel schließt die ProdHaftG-Ersatzpflicht im Voraus aus. | Die Ersatzpflicht darf im Voraus nicht ausgeschlossen oder beschränkt werden (§ 14 Satz 1 ProdHaftG) · Entgegenstehende Vereinbarungen sind nichtig (§ 14 Satz 2 ProdHaftG) · Der Arzneimittelausschluss des § 15 Abs. 1 ist nicht festgestellt · Das Produkt wurde nicht vor Inkrafttreten in Verkehr gebracht; § 16 steht der Anwendung nicht entgegen · Das Gesetz ist an diesem Datum (YYYYMMDD) noch nicht außer Kraft getreten (§ 19 ProdHaftG: 9.12.2026) | 7 | 0 |
| `prodhaftg-14-no-agreement` | Keine entgegenstehende Vereinbarung ist festgestellt. | Der Arzneimittelausschluss des § 15 Abs. 1 ist nicht festgestellt · Das Produkt wurde nicht vor Inkrafttreten in Verkehr gebracht; § 16 steht der Anwendung nicht entgegen · Das Gesetz ist an diesem Datum (YYYYMMDD) noch nicht außer Kraft getreten (§ 19 ProdHaftG: 9.12.2026) | 9 | 0 |
| `prodhaftg-15-medicinal-excluded` | Humanarzneimittel im Arzneimittelgesetz-Bereich mit Zulassung; Person verletzt. | ProdHaftG-Vorschriften sind nicht anzuwenden (Arzneimittel, § 15 Abs. 1 ProdHaftG) · Das Produkt wurde nicht vor Inkrafttreten in Verkehr gebracht; § 16 steht der Anwendung nicht entgegen · Das Gesetz ist an diesem Datum (YYYYMMDD) noch nicht außer Kraft getreten (§ 19 ProdHaftG: 9.12.2026) | 9 | 0 |
| `prodhaftg-15-ordinary-product` | Kein Humanarzneimittel; der Ausschluss des § 15 Abs. 1 ist nicht festgestellt. | Der Arzneimittelausschluss des § 15 Abs. 1 ist nicht festgestellt · Das Produkt wurde nicht vor Inkrafttreten in Verkehr gebracht; § 16 steht der Anwendung nicht entgegen · Das Gesetz ist an diesem Datum (YYYYMMDD) noch nicht außer Kraft getreten (§ 19 ProdHaftG: 9.12.2026) | 9 | 0 |
| `prodhaftg-15-other-liability` | Eine Haftung aus anderen Vorschriften ist festgestellt. | Der Arzneimittelausschluss des § 15 Abs. 1 ist nicht festgestellt · Haftung aufgrund anderer Vorschriften bleibt unberührt (§ 15 Abs. 2 ProdHaftG) · Das Produkt wurde nicht vor Inkrafttreten in Verkehr gebracht; § 16 steht der Anwendung nicht entgegen · Das Gesetz ist an diesem Datum (YYYYMMDD) noch nicht außer Kraft getreten (§ 19 ProdHaftG: 9.12.2026) | 8 | 0 |
| `prodhaftg-16-pre-commencement` | Das Produkt kam vor Inkrafttreten in Verkehr (synthetische Ticks). | Der Arzneimittelausschluss des § 15 Abs. 1 ist nicht festgestellt · Gesetz nicht anwendbar auf Produkte, die vor seinem Inkrafttreten in Verkehr gebracht wurden (§ 16 ProdHaftG) · Das Gesetz ist an diesem Datum (YYYYMMDD) noch nicht außer Kraft getreten (§ 19 ProdHaftG: 9.12.2026) | 9 | 0 |
| `prodhaftg-16-post-commencement` | Das Produkt kam nach Inkrafttreten in Verkehr. | Der Arzneimittelausschluss des § 15 Abs. 1 ist nicht festgestellt · Das Produkt wurde nicht vor Inkrafttreten in Verkehr gebracht; § 16 steht der Anwendung nicht entgegen · Das Gesetz ist an diesem Datum (YYYYMMDD) noch nicht außer Kraft getreten (§ 19 ProdHaftG: 9.12.2026) | 9 | 0 |
| `prodhaftg-17-directive-required` | Die bezeichnete EG-Richtlinie erfordert eine Betragsänderung. | Der Arzneimittelausschluss des § 15 Abs. 1 ist nicht festgestellt · Das Produkt wurde nicht vor Inkrafttreten in Verkehr gebracht; § 16 steht der Anwendung nicht entgegen · Das Bundesjustizministerium ist ermächtigt, die Beträge der §§ 10, 11 zu ändern oder das Außerkrafttreten des § 10 anzuordnen, soweit eine EG-Richtlinie dies erfordert (§ 17 ProdHaftG) · Das Gesetz ist an diesem Datum (YYYYMMDD) noch nicht außer Kraft getreten (§ 19 ProdHaftG: 9.12.2026) | 8 | 0 |
| `prodhaftg-18-berlin` | Die Maßgaben des Dritten Überleitungsgesetzes sind festgestellt. | Der Arzneimittelausschluss des § 15 Abs. 1 ist nicht festgestellt · Das Produkt wurde nicht vor Inkrafttreten in Verkehr gebracht; § 16 steht der Anwendung nicht entgegen · Das Gesetz gilt nach Maßgabe des § 13 Abs. 1 Dritten Überleitungsgesetzes auch in Berlin (§ 18 Satz 1 ProdHaftG) · Rechtsverordnungen gelten nach Maßgabe des § 14 Dritten Überleitungsgesetzes auch in Berlin (§ 18 Satz 2 ProdHaftG) · Das Gesetz ist an diesem Datum (YYYYMMDD) noch nicht außer Kraft getreten (§ 19 ProdHaftG: 9.12.2026) | 7 | 0 |
| `prodhaftg-19-before-repeal` | Bewertung am 8.12.2026 (Datumscode). | Der Arzneimittelausschluss des § 15 Abs. 1 ist nicht festgestellt · Das Produkt wurde nicht vor Inkrafttreten in Verkehr gebracht; § 16 steht der Anwendung nicht entgegen · Das Gesetz ist an diesem Datum (YYYYMMDD) noch nicht außer Kraft getreten (§ 19 ProdHaftG: 9.12.2026) | 9 | 0 |
| `prodhaftg-19-repeal-date` | Bewertung am 9.12.2026 (Datumscode). | Der Arzneimittelausschluss des § 15 Abs. 1 ist nicht festgestellt · Das Produkt wurde nicht vor Inkrafttreten in Verkehr gebracht; § 16 steht der Anwendung nicht entgegen · Das Gesetz tritt am 9.12.2026 außer Kraft (§ 19 ProdHaftG) | 9 | 0 |
