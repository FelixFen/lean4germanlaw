# Modellierungsstand der StGB-Normpakete

Die Quellenprüfung bindet jede Paketaussage an `stgb-gii-xml-20260928220002` und an ihren Textausschnitt. Absatz und Listennummer stammen aus dem XML. Satznummern bezeichnen die fachlich zugeordneten Sätze des Wortlauts. [Quellenmanifest](../sources/stgb-manifest.json) · [Maschinenlesbarer Bericht](stgb-pakete.json) · [Vollständige Fallbelege als JSON-Archiv](stgb-pakete-faelle.json.gz)

339 der 546 Paragraphen mit Quellentext haben mindestens eine verknüpfte ausführbare Regel. Die Normpakete enthalten 1625 modellierte Aussagen. Der Prämissenstatus ist 0 Aussagen zugeordnet. Offen sind 0. Für 267 Paragraphen ist das Aussageninventar fachlich als vollständig ausgewiesen. Davon sind bei 267 Paragraphen alle inventarisierten Aussagen im jeweils angegebenen Umfang modelliert. Die Zähler beziehen sich auf das Aussageninventar. Offene Sachverhaltsmerkmale stehen bei den einzelnen Fällen. Der JSON-Bericht weist die Regelbindung jedes Paragraphen mit Quellentext unter `paragraphCoverage` einzeln aus.

Lean prüfte 470 Beweisterme und 2143 Regelbezeichner. Der Bericht bestätigt die Quellenrückverweise aus 2016 ausgeführten Fällen. Die JSON-Verknüpfungen zu auditierten Theoremen beziehen sich auf die dem Fall zugeordneten Aussagen. Den Beweisumfang bestimmt der jeweilige Satz in Lean.

Für 1461 der 1625 modellierten Paketaussagen enthalten die ausdrücklich zugeordneten Fälle sowohl einen gestützten als auch einen widerlegten Folgenbefund mit direktem Bezug auf dieselbe Aussage. Der JSON-Bericht nennt diese Fall-IDs und offene Befunde je Aussage in `caseEvidenceByStatus`. Die Übersicht macht sichtbar, wo ein dokumentierter widerlegender Fallbefund fehlt.

| Buch | Paragraphen mit Quellentext | Mit Regelbindung | Ohne Regelbindung |
|---|---:|---:|---:|
| 1 · Allgemeiner Teil | 140 | 77 | 63 |
| 2 · Besonderer Teil | 406 | 262 | 144 |

## Menschenraub, Verschleppung, Entziehung Minderjähriger und Kinderhandel nach §§ 234, 234a, 235, 236 StGB

[Quellenzuordnung](../sources/stgb-packages/abduction.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/Abduction.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 234 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 234a | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |
| § 235 | 10 | 10 | 0 | 0 | als vollständig ausgewiesen |
| § 236 | 4 | 4 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Modelliert sind § 234 Abs. 1 und 2, § 234a Abs. 1 bis 3 und § 235 Abs. 1 bis 7 mit allen Nummern; kein Satz und keine Nummer dieser Paragraphen ist übersprungen.
- Von § 236 sind nur Abs. 1 Satz 1 und 2 sowie Abs. 4 Nr. 1 und 2 modelliert; Abs. 2 (Adoptionsvermittlung), Abs. 3 (Versuch) und Abs. 5 (Absehen von Strafe) fehlen.
- Gewalt, Drohung, List, Bemächtigen, Entziehen oder Vorenthalten, Auslandsbezug, Gefährdung, Entgelt, Gewerbsmäßigkeit, Tod und minder schwerer Fall sind Eingaben und werden nicht hergeleitet. Das Alter geht in Jahren ein; Kind ist unter vierzehn, Minderjährige sind unter achtzehn. Angehörige sind ein Eingabefeld ohne Prüfung des § 11 Abs. 1 Nr. 1.
- Abs. 7 ist als Verfolgbarkeit modelliert: Strafantrag oder bejahtes besonderes öffentliches Interesse genügen; Antragsberechtigung, Frist und Rücknahme (§§ 77 ff.) werden hier nicht geprüft. Die Qualifikationen des § 235 Abs. 4 und 5 knüpfen im Modell an die vollendete Tat an; der Versuch der Qualifikation, Konkurrenzen und der Rechtsfolgenrahmen von Abs. 4 bei gleichzeitigem Abs. 5 werden nicht entschieden.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-235-parent-guile` | Der Vater lockt das achtjährige Kind mit einer Lüge vom Wohnsitz der Mutter fort und behält es bei sich. | Entziehung Minderjähriger: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 18 | 0 |
| `stgb-235-parent-no-means` | Der Vater holt das Kind ohne Gewalt, Drohung oder List ab und behält es. | — | 19 | 0 |
| `stgb-235-stranger-child` | Ein Fremder nimmt das achtjährige Kind ohne Täuschung mit und enthält es den Eltern vor. | Entziehung Minderjähriger: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 18 | 0 |
| `stgb-235-teen-no-means` | Ein Fremder nimmt die Sechzehnjährige, die freiwillig mitgeht, ohne Gewalt, Drohung oder List bei sich auf. | — | 19 | 0 |
| `stgb-235-abroad` | Der Vater entzieht das Kind der Mutter, um es ins Ausland zu bringen. | Entziehung zur Verbringung ins Ausland: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 18 | 0 |
| `stgb-235-abroad-teen` | Der Vater bringt den Fünfzehnjährigen ins Ausland; ein Kind im Sinne der Vorschrift ist er nicht. | — | 19 | 0 |
| `stgb-235-withheld-abroad` | Der Vater behält das ins Ausland gebrachte Kind dort zurück, nachdem es dorthin verbracht worden ist. | Vorenthalten im Ausland: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 18 | 0 |
| `stgb-235-attempt-nr2` | Ein Fremder greift nach dem Kind, scheitert aber am Eingreifen der Mutter. | Der Versuch ist strafbar | 18 | 0 |
| `stgb-235-attempt-nr1` | Der Vater versucht, das Kind mit List fortzulocken, scheitert aber; Versuch nach Nr. 1 ist nicht strafbar. | — | 19 | 0 |
| `stgb-235-complaint-missing` | Die Mutter stellt keinen Strafantrag; die Behörde bejaht auch kein besonderes öffentliches Interesse. | Entziehung Minderjähriger: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 18 | 0 |
| `stgb-235-complaint-filed` | Die Mutter stellt rechtzeitig Strafantrag. | Entziehung Minderjähriger: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat ist verfolgbar (Antrag oder besonderes öffentliches Interesse) | 17 | 0 |
| `stgb-235-public-interest` | Die Mutter stellt keinen Antrag, die Behörde bejaht aber das besondere öffentliche Interesse. | Entziehung Minderjähriger: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat ist verfolgbar (Antrag oder besonderes öffentliches Interesse) | 17 | 0 |
| `stgb-235-danger` | Der Täter lässt das Kind tagelang in einem kalten Keller; es erleidet eine schwere Gesundheitsschädigung. | Entziehung Minderjähriger: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Entziehung Minderjähriger mit Gefährdung: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 17 | 0 |
| `stgb-235-gain` | Der Täter entzieht das Kind den Eltern gegen Bezahlung. | Entziehung Minderjähriger: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Entziehung Minderjähriger gegen Entgelt: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 17 | 0 |
| `stgb-235-death` | Das entzogene Kind stirbt in der Gewalt des Täters. | Entziehung Minderjähriger: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Entziehung Minderjähriger mit Todesfolge: Freiheitsstrafe von 3 Jahren bis 15 Jahren | 17 | 0 |
| `stgb-235-less-qualified` | Der Täter handelt gegen Entgelt, die Umstände sind außergewöhnlich entlastend. | Entziehung Minderjähriger: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Entziehung Minderjähriger gegen Entgelt: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Minder schwerer Fall des Abs. 4 (sechs Monate bis fünf Jahre) oder des Abs. 5 (ein Jahr bis zehn Jahre) | 16 | 0 |
| `stgb-234-abduction` | Die Täterin überwältigt ein Opfer, um es in hilfloser Lage auszusetzen. | Menschenraub: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 18 | 0 |
| `stgb-234-no-purpose` | Die Täterin überwältigt ein Opfer ohne die erforderliche Absicht. | — | 19 | 0 |
| `stgb-234-less` | Die Täterin gibt das überwältigte Opfer nach kurzer Zeit frei, minder schwerer Fall. | Menschenraub: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Menschenraub, minder schwerer Fall: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 17 | 0 |
| `stgb-234a-persecution` | Die Täterin täuscht ein Opfer und bringt es in einen Staat, in dem ihm politische Verfolgung droht. | Verschleppung: Freiheitsstrafe von 1 Jahr bis 15 Jahren | 18 | 0 |
| `stgb-234a-no-danger` | Die Täterin bringt ein Opfer mit List in einen Staat, in dem keine politische Verfolgung droht. | — | 19 | 0 |
| `stgb-234a-less` | Die Täterin bringt ein Opfer in einen Staat mit geringer Verfolgungsgefahr, minder schwerer Fall. | Verschleppung: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Verschleppung, minder schwerer Fall: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 17 | 0 |
| `stgb-234a-preparation` | Die Täterin beschafft Papiere für eine Verschleppung. | Verschleppung: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Vorbereitung einer Verschleppung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 17 | 0 |
| `stgb-236-leaving` | Die Mutter überlässt ihr Kind unter grober Vernachlässigung der Fürsorgepflicht auf Dauer gegen Geld einem Fremden. | Kinderhandel: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 18 | 0 |
| `stgb-236-no-payment` | Die Mutter überlässt ihr Kind ohne Entgelt auf Dauer einer Bekannten. | — | 19 | 0 |
| `stgb-236-taking-in` | Das Paar nimmt ein Kind auf Dauer bei sich auf und zahlt dafür Geld. | Kinderhandel (Aufnahme gegen Entgelt): Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 18 | 0 |
| `stgb-236-commercial` | Der Täter handelt gewerbsmäßig im Kinderhandel. | Kinderhandel: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Kinderhandel, gewerbsmäßig oder als Bande: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 17 | 0 |
| `stgb-236-danger` | Das Kind gerät durch die Weggabe in die Gefahr einer erheblichen Entwicklungsschädigung. | Kinderhandel: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Kinderhandel mit Entwicklungsgefahr: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 17 | 0 |

## Brandstiftung, schwere und besonders schwere Brandstiftung, Todesfolge und fahrlässige Brandstiftung nach §§ 306–306d StGB

[Quellenzuordnung](../sources/stgb-packages/arson.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/Arson.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 306 | 2 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 306a | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |
| § 306b | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 306c | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 306d | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Vorsatz, Fahrlässigkeit, Leichtfertigkeit, Kausalität der Folgen (Gesundheitsgefahr, schwere Gesundheitsschädigung, Tod) sowie die Auslegung von Inbrandsetzen, Zerstörung durch Brandlegung und der Räumlichkeiten nach § 306a Abs. 1 sind Eingaben; die Nummern des § 306 Abs. 1 und des § 306b Abs. 2 sind nicht einzeln geführt.
- § 306a Abs. 1 und 2 verlangen keine fremde Sache; für Abs. 2 ist das eine Modellannahme (Meinungsstand). § 306b Abs. 1 und § 306c knüpfen an jede der Grundtaten an; § 306b Abs. 2 nur an § 306a Abs. 1 und 2.
- § 306c droht lebenslange Freiheitsstrafe oder nicht unter zehn Jahren an; modelliert ist der zeitige Rahmen von 10 bis 15 Jahren, die lebenslange Strafe steht im Text des Befunds. Das Höchstmaß der zeitigen Freiheitsstrafe ist 15 Jahre (§ 38 Abs. 2).
- § 306e (tätige Reue) und § 306f (Herbeiführen einer Brandgefahr) sind nicht modelliert.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-306-barn` | Der Täter zündet die fremde Scheune an. | Brandstiftung: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 7 | 0 |
| `stgb-306-less-severe` | Ein Jugendlicher zündet einen fremden Gartenschuppen an, der am Rand des Dorfes steht, minder schwerer Fall. | Brandstiftung: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 7 | 0 |
| `stgb-306-own-car` | Der Täter zündet sein eigenes Auto an. | — | 8 | 0 |
| `stgb-306-no-fire` | Der Täter hält ein Feuerzeug an die fremde Scheune, doch nichts fängt Feuer. | — | 8 | 0 |
| `stgb-306-destroyed` | Das Warenlager brennt durch die Brandlegung ganz nieder. | Brandstiftung: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 7 | 0 |
| `stgb-306a-1-own-house` | Der Eigentümer zündet nachts sein bewohntes Haus an. | Schwere Brandstiftung nach Absatz 1: Freiheitsstrafe von 1 Jahr bis 15 Jahren | 7 | 0 |
| `stgb-306a-1-church` | Der Täter legt vor dem Gottesdienst Feuer in der Kirche. | Brandstiftung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Schwere Brandstiftung nach Absatz 1: Freiheitsstrafe von 1 Jahr bis 15 Jahren | 6 | 0 |
| `stgb-306a-1-holiday-home-empty` | Das fremde Ferienhaus brennt außerhalb der Saison, niemand pflegt sich dort aufzuhalten. | Brandstiftung: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 7 | 0 |
| `stgb-306a-2-danger` | Der Täter zündet die fremde Lagerhalle an, der Nachbar gerät in Gefahr einer Rauchvergiftung. | Brandstiftung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Schwere Brandstiftung nach Absatz 2: Freiheitsstrafe von 1 Jahr bis 15 Jahren | 6 | 0 |
| `stgb-306a-3-less-severe` | Der Täter zündet einen bewohnten Wohnwagen an, alle sind rechtzeitig draußen, minder schwerer Fall. | Brandstiftung: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Schwere Brandstiftung nach Absatz 1: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 6 | 0 |
| `stgb-306b-1-severe-harm` | Eine Bewohnerin erleidet im brennenden Haus schwere Brandverletzungen. | Brandstiftung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Schwere Brandstiftung nach Absatz 1: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Besonders schwere Brandstiftung nach Absatz 1: Freiheitsstrafe von 2 Jahren bis 15 Jahren | 5 | 0 |
| `stgb-306b-2-death-danger` | Der Bewohner kann sich nur durch einen Sprung aus dem Fenster retten, Lebensgefahr. | Brandstiftung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Schwere Brandstiftung nach Absatz 1: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Besonders schwere Brandstiftung nach Absatz 2: Freiheitsstrafe von 5 Jahren bis 15 Jahren | 5 | 0 |
| `stgb-306b-2-concealing` | Der Täter zündet das bewohnte Haus an, um einen Einbruch zu verdecken. | Brandstiftung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Schwere Brandstiftung nach Absatz 1: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Besonders schwere Brandstiftung nach Absatz 2: Freiheitsstrafe von 5 Jahren bis 15 Jahren | 5 | 0 |
| `stgb-306b-2-no-residence` | Lebensgefahr in einer leeren Scheune genügt für § 306b Abs. 2 nicht. | Brandstiftung: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 7 | 0 |
| `stgb-306c-death` | Der Bewohner erstickt im brennenden Haus, der Täter nahm den Tod leichtfertig in Kauf. | Brandstiftung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Schwere Brandstiftung nach Absatz 1: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Brandstiftung mit Todesfolge: lebenslange Freiheitsstrafe oder Freiheitsstrafe von 10 Jahren bis 15 Jahren | 5 | 0 |
| `stgb-306c-not-negligent` | Die Bewohnerin stirbt aus eigenem, unvorhersehbarem Entschluss bei der Rettung eines Haustiers. | Brandstiftung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Schwere Brandstiftung nach Absatz 1: Freiheitsstrafe von 1 Jahr bis 15 Jahren | 6 | 0 |
| `stgb-306d-1-negligent` | Der Handwerker lässt beim Flämmen fahrlässig die fremde Scheune in Brand geraten. | Fahrlässige Brandstiftung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 0 |
| `stgb-306d-2-negligent-danger` | Der Funke eines Schweißgeräts setzt die fremde Halle fahrlässig in Brand und gefährdet einen Arbeiter fahrlässig. | Fahrlässige Brandstiftung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Fahrlässige Brandstiftung mit fahrlässiger Gefahr: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 6 | 0 |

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

## Aussetzung, Misshandlung von Schutzbefohlenen, Verstümmelung weiblicher Genitalien, Körperverletzung mit Todesfolge, Einwilligung und Beteiligung an einer Schlägerei nach §§ 221, 225, 226a, 227, 228, 231 StGB

[Quellenzuordnung](../sources/stgb-packages/bodily-harm-two.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/BodilyHarmTwo.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 221 | 10 | 10 | 0 | 0 | als vollständig ausgewiesen |
| § 225 | 14 | 14 | 0 | 0 | als vollständig ausgewiesen |
| § 226a | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |
| § 227 | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |
| § 228 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 231 | 4 | 4 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Modelliert sind §§ 221, 225, 226a, 227, 228 und 231 StGB. Nicht modelliert ist § 217 (geschäftsmäßige Förderung der Selbsttötung): Das Bundesverfassungsgericht hat die Vorschrift mit Urteil vom 26.02.2020 (2 BvR 2347/15 u. a.) für nichtig erklärt. Die übrigen Paragraphen der Gruppe sind in anderen Paketen erfasst oder weggefallen. Jeder Satz und jede Nummer der sechs Paragraphen hat eine Aussage (inventoryComplete).
- Vorsatz, wenigstens Fahrlässigkeit hinsichtlich der schweren Folge (§ 18), hilflose Lage, Obhut, Beistandspflicht, Gefahr, Schutzverhältnis, Misshandlung, Vernachlässigung, Verstümmelung, Körperverletzung, Gefahrzusammenhang, Einwilligung, Sittenwidrigkeit, Vorwerfbarkeit und minder schwerer Fall sind Eingaben (`Evidence`) mit Voreinstellung unbekannt und werden nicht hergeleitet; eine unbekannte oder bestrittene Tatsache stellt keinen Befund fest. Strafrahmen sind als `Mitigation.Range` ausgegeben.
- §§ 221, 225, 227: Die Erfolgs- und Gefährdungsqualifikationen (§ 221 Abs. 2 Nr. 2 und Abs. 3, § 225 Abs. 3, § 227 Abs. 1) verlangen als Eingabe wenigstens Fahrlässigkeit hinsichtlich der schweren Folge (§ 18); Nummer 1 des § 221 Abs. 2 verlangt sie nicht. Die minder schweren Fälle (§ 221 Abs. 4, § 225 Abs. 4, § 226a Abs. 2, § 227 Abs. 2) sind als Eingabe `lesser` auf der Grundlage des jeweils erfüllten Absatzes modelliert; die Gesamtwürdigung selbst wird nicht hergeleitet. § 225 Abs. 1 ist mit Schutzverhältnis nach den Nummern 1 bis 4 (alternativ), Opfer unter achtzehn oder wehrlos und Quälen, rohem Misshandeln oder böswilliger Vernachlässigung mit Gesundheitsschädigung modelliert. Der Versuch (§ 225 Abs. 2) verlangt Tatentschluss, unmittelbares Ansetzen und festgestelltes Fehlen der Vollendung; ist die Vollendung offen, entsteht kein Versuchsbefund. Der Versuch der Verbrechen nach § 221 Abs. 2 und 3, § 226a und § 227 (§ 23 Abs. 1) sowie die Versuchsstrafbarkeit des Erfolgsqualifizierten Versuchs sind nicht modelliert.
- § 227 Abs. 1 verlangt eine vorsätzliche Körperverletzung (Eingabe `harm`, Tat nach §§ 223 bis 226a), die nicht nach § 228 gerechtfertigt ist (Einwilligung festgestellt fehlend oder sittenwidrig), den Tod der verletzten Person und den Gefahrzusammenhang. § 228 ist als zwei Befunde gelesen: die Einwilligung rechtfertigt, wenn die Tat nicht gegen die guten Sitten verstößt; sie rechtfertigt nicht, wenn sie dagegen verstößt. Fehlende Einwilligung (festgestellt `nein`) bleibt außerhalb des § 228. Die Wirksamkeit der Einwilligung im Übrigen (Einwilligungsfähigkeit, Freiheit von Willensmängeln, Zeitpunkt) und das Verhältnis zu § 226a sind nicht modelliert.
- § 231: Die schwere Folge (Tod oder schwere Körperverletzung nach § 226) ist als objektive Bedingung der Strafbarkeit ohne Vorsatz und ohne Verschuldenserfordernis modelliert; Schlägerei oder Angriff mehrerer sind alternativ, die Beteiligung ist Eingabe. Absatz 2 ist als Ausnahme modelliert: Die Strafbarkeit verlangt festgestellt `nein` bei der Eingabe `blameless`; bei offener Vorwerfbarkeit entsteht kein Strafbarkeitsbefund. Der Strafrahmen (bis zu drei Jahre oder Geldstrafe) ist als `Mitigation.Range` ausgegeben. Die Zurechnung der Folge zur Schlägerei im Einzelnen und die Abgrenzung zur Notwehr oder zur Teilnahme an einer Körperverletzung sind nicht modelliert.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-221-expose` | Der Täter versetzt einen Menschen in eine hilflose Lage und setzt ihn der Lebensgefahr aus. | Versetzen in eine hilflose Lage · Aussetzung: Gefahr des Todes oder einer schweren Gesundheitsschädigung · Aussetzung: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 16 | 18 |
| `stgb-221-no-danger` | Es entsteht keine Gefahr des Todes oder einer schweren Gesundheitsschädigung. | Versetzen in eine hilflose Lage | 18 | 18 |
| `stgb-221-abandon` | Der Täter lässt den Hilflosen trotz seiner Obhut im Stich. | Im Stich lassen trotz Obhut oder Beistandspflicht · Aussetzung: Gefahr des Todes oder einer schweren Gesundheitsschädigung · Aussetzung: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 16 | 18 |
| `stgb-221-no-duty` | Der Täter hat den Hilflosen weder in Obhut noch eine Beistandspflicht. | — | 19 | 18 |
| `stgb-221-own-child` | Die Tat richtet sich gegen das eigene Kind. | Versetzen in eine hilflose Lage · Aussetzung: Gefahr des Todes oder einer schweren Gesundheitsschädigung · Aussetzung: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Aussetzung in einem qualifizierten Fall: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Tat gegen das eigene Kind oder einen Anvertrauten | 14 | 18 |
| `stgb-221-serious-harm` | Das Opfer erleidet eine schwere Gesundheitsschädigung, die der Täter fahrlässig verursacht. | Versetzen in eine hilflose Lage · Aussetzung: Gefahr des Todes oder einer schweren Gesundheitsschädigung · Aussetzung: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Aussetzung in einem qualifizierten Fall: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Verursachung einer schweren Gesundheitsschädigung | 11 | 21 |
| `stgb-221-death` | Das Opfer stirbt, der Täter handelt hinsichtlich des Todes fahrlässig. | Versetzen in eine hilflose Lage · Aussetzung: Gefahr des Todes oder einer schweren Gesundheitsschädigung · Aussetzung: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Aussetzung mit Todesfolge: Freiheitsstrafe von 3 Jahren bis 15 Jahren · Tod oder schwere Körperverletzung durch die Schlägerei oder den Angriff | 10 | 22 |
| `stgb-221-death-no-fault` | Das Opfer stirbt, ohne dass der Täter hinsichtlich des Todes fahrlässig handelt. | Versetzen in eine hilflose Lage · Aussetzung: Gefahr des Todes oder einer schweren Gesundheitsschädigung · Aussetzung: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Tod oder schwere Körperverletzung durch die Schlägerei oder den Angriff | 16 | 17 |
| `stgb-221-death-mild` | Das Opfer stirbt, es liegt ein minder schwerer Fall vor. | Versetzen in eine hilflose Lage · Aussetzung: Gefahr des Todes oder einer schweren Gesundheitsschädigung · Aussetzung: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Aussetzung mit Todesfolge: Freiheitsstrafe von 3 Jahren bis 15 Jahren · Minder schwerer Fall der Aussetzung nach Absatz 3: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Tod oder schwere Körperverletzung durch die Schlägerei oder den Angriff | 5 | 26 |
| `stgb-221-child-mild` | Die Tat gegen das eigene Kind ist ein minder schwerer Fall. | Versetzen in eine hilflose Lage · Aussetzung: Gefahr des Todes oder einer schweren Gesundheitsschädigung · Aussetzung: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Aussetzung in einem qualifizierten Fall: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Tat gegen das eigene Kind oder einen Anvertrauten · Minder schwerer Fall der Aussetzung nach Absatz 2: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 11 | 20 |
| `stgb-225-torment` | Der Täter quält ein Kind, das seiner Fürsorge untersteht. | Opfer ist unter achtzehn oder wehrlos · Schutzverhältnis: Fürsorge oder Obhut · Quälen oder rohes Misshandeln eines Schutzbefohlenen · Misshandlung von Schutzbefohlenen: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 18 | 15 |
| `stgb-225-adult` | Das Opfer ist volljährig und nicht wehrlos. | — | 22 | 15 |
| `stgb-225-defenceless` | Das Opfer ist wegen Krankheit wehrlos. | Opfer ist unter achtzehn oder wehrlos · Schutzverhältnis: Fürsorge oder Obhut · Quälen oder rohes Misshandeln eines Schutzbefohlenen · Misshandlung von Schutzbefohlenen: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 18 | 15 |
| `stgb-225-no-relation` | Es besteht kein Schutzverhältnis. | — | 22 | 15 |
| `stgb-225-subordinate` | Das Opfer ist dem Täter im Arbeitsverhältnis untergeordnet. | Opfer ist unter achtzehn oder wehrlos · Schutzverhältnis: Dienst- oder Arbeitsverhältnis · Quälen oder rohes Misshandeln eines Schutzbefohlenen · Misshandlung von Schutzbefohlenen: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 18 | 15 |
| `stgb-225-neglect` | Der Täter schädigt das Kind durch böswillige Vernachlässigung an der Gesundheit. | Opfer ist unter achtzehn oder wehrlos · Schutzverhältnis: Fürsorge oder Obhut · Gesundheitsschädigung durch böswillige Vernachlässigung · Misshandlung von Schutzbefohlenen: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 18 | 15 |
| `stgb-225-no-conduct` | Der Täter quält und misshandelt nicht. | Opfer ist unter achtzehn oder wehrlos · Schutzverhältnis: Fürsorge oder Obhut | 20 | 15 |
| `stgb-225-attempt` | Der Täter setzt zur Misshandlung an, sie gelingt nicht. | Opfer ist unter achtzehn oder wehrlos · Schutzverhältnis: Fürsorge oder Obhut · Quälen oder rohes Misshandeln eines Schutzbefohlenen · Misshandlung von Schutzbefohlenen: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Der Versuch ist strafbar | 17 | 15 |
| `stgb-225-danger` | Der Täter bringt das Kind in Lebensgefahr, ihm ist wenigstens Fahrlässigkeit vorzuwerfen. | Opfer ist unter achtzehn oder wehrlos · Schutzverhältnis: Fürsorge oder Obhut · Quälen oder rohes Misshandeln eines Schutzbefohlenen · Misshandlung von Schutzbefohlenen: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Gefährdung des Schutzbefohlenen: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Gefahr des Todes oder einer schweren Gesundheitsschädigung | 12 | 19 |
| `stgb-225-danger-no-fault` | Die Lebensgefahr ist dem Täter nicht einmal als Fahrlässigkeit vorzuwerfen. | Opfer ist unter achtzehn oder wehrlos · Schutzverhältnis: Fürsorge oder Obhut · Quälen oder rohes Misshandeln eines Schutzbefohlenen · Misshandlung von Schutzbefohlenen: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 18 | 15 |
| `stgb-225-development` | Der Täter bringt das Kind in die Gefahr einer erheblichen Entwicklungsschädigung. | Opfer ist unter achtzehn oder wehrlos · Schutzverhältnis: Fürsorge oder Obhut · Quälen oder rohes Misshandeln eines Schutzbefohlenen · Misshandlung von Schutzbefohlenen: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Gefährdung des Schutzbefohlenen: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Gefahr einer erheblichen Entwicklungsschädigung | 12 | 19 |
| `stgb-225-mild` | Die Misshandlung ist ein minder schwerer Fall. | Opfer ist unter achtzehn oder wehrlos · Schutzverhältnis: Fürsorge oder Obhut · Quälen oder rohes Misshandeln eines Schutzbefohlenen · Misshandlung von Schutzbefohlenen: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Minder schwerer Fall der Misshandlung nach Absatz 1: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 15 | 17 |
| `stgb-225-household` | Das Opfer gehört dem Hausstand des Täters an. | Opfer ist unter achtzehn oder wehrlos · Schutzverhältnis: Hausstand · Quälen oder rohes Misshandeln eines Schutzbefohlenen · Misshandlung von Schutzbefohlenen: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 18 | 15 |
| `stgb-225-handed-over` | Das Opfer ist dem Täter vom Fürsorgepflichtigen überlassen worden. | Opfer ist unter achtzehn oder wehrlos · Schutzverhältnis: der Gewalt überlassen · Quälen oder rohes Misshandeln eines Schutzbefohlenen · Misshandlung von Schutzbefohlenen: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 18 | 15 |
| `stgb-225-danger-mild` | Gefährdung des Kindes in einem minder schweren Fall. | Opfer ist unter achtzehn oder wehrlos · Schutzverhältnis: Fürsorge oder Obhut · Quälen oder rohes Misshandeln eines Schutzbefohlenen · Misshandlung von Schutzbefohlenen: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Gefährdung des Schutzbefohlenen: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Gefahr des Todes oder einer schweren Gesundheitsschädigung · Minder schwerer Fall der Misshandlung nach Absatz 1: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Minder schwerer Fall der Misshandlung nach Absatz 3: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 6 | 23 |
| `stgb-226a-mutilation` | Der Täter verstümmelt die äußeren Genitalien einer Frau. | Verstümmelung weiblicher Genitalien · Verstümmelung weiblicher Genitalien: Freiheitsstrafe von 1 Jahr bis 15 Jahren | 6 | 29 |
| `stgb-226a-no-genitals` | Die Tat betrifft nicht die äußeren Genitalien. | — | 8 | 29 |
| `stgb-226a-mild` | Es liegt ein minder schwerer Fall vor. | Verstümmelung weiblicher Genitalien · Verstümmelung weiblicher Genitalien: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Minder schwerer Fall der Genitalverstümmelung: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 0 | 34 |
| `stgb-227-death` | Das Opfer stirbt an den Folgen der vorsätzlichen Körperverletzung. | Körperverletzung mit Todesfolge · Körperverletzung mit Todesfolge: Freiheitsstrafe von 3 Jahren bis 15 Jahren · Tod oder schwere Körperverletzung durch die Schlägerei oder den Angriff | 9 | 25 |
| `stgb-227-no-link` | Der Tod beruht nicht auf der Körperverletzung. | Tod oder schwere Körperverletzung durch die Schlägerei oder den Angriff | 11 | 25 |
| `stgb-227-no-fault` | Hinsichtlich des Todes fehlt es an Fahrlässigkeit. | Tod oder schwere Körperverletzung durch die Schlägerei oder den Angriff | 16 | 20 |
| `stgb-227-justified` | Das Opfer hatte wirksam eingewilligt, die Tat ist nicht sittenwidrig. | Körperverletzung mit Einwilligung der verletzten Person · Gerechtfertigt: die Einwilligung trägt, kein Verstoß gegen die guten Sitten · Tod oder schwere Körperverletzung durch die Schlägerei oder den Angriff | 9 | 25 |
| `stgb-227-immoral` | Das Opfer hatte eingewilligt, die Tat ist aber sittenwidrig. | Körperverletzung mit Todesfolge · Körperverletzung mit Todesfolge: Freiheitsstrafe von 3 Jahren bis 15 Jahren · Körperverletzung mit Einwilligung der verletzten Person · Rechtswidrig: die Tat verstößt trotz der Einwilligung gegen die guten Sitten · Tod oder schwere Körperverletzung durch die Schlägerei oder den Angriff | 7 | 25 |
| `stgb-227-mild` | Es liegt ein minder schwerer Fall vor. | Körperverletzung mit Todesfolge · Körperverletzung mit Todesfolge: Freiheitsstrafe von 3 Jahren bis 15 Jahren · Minder schwerer Fall der Körperverletzung mit Todesfolge: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Tod oder schwere Körperverletzung durch die Schlägerei oder den Angriff | 3 | 30 |
| `stgb-228-justified` | Das Opfer willigt in die Körperverletzung ein, kein Verstoß gegen die guten Sitten. | Körperverletzung mit Einwilligung der verletzten Person · Gerechtfertigt: die Einwilligung trägt, kein Verstoß gegen die guten Sitten | 4 | 31 |
| `stgb-228-immoral` | Das Opfer willigt ein, die Tat verstößt aber gegen die guten Sitten. | Körperverletzung mit Einwilligung der verletzten Person · Rechtswidrig: die Tat verstößt trotz der Einwilligung gegen die guten Sitten | 1 | 34 |
| `stgb-228-no-consent` | Das Opfer hat nicht eingewilligt. | — | 3 | 34 |
| `stgb-228-open` | Ob die Tat gegen die guten Sitten verstößt, ist offen. | Körperverletzung mit Einwilligung der verletzten Person | 0 | 36 |
| `stgb-231-brawl` | Der Täter beteiligt sich an einer Schlägerei, in der ein Mensch stirbt. | Beteiligung an einer Schlägerei oder einem von mehreren verübten Angriff · Tod oder schwere Körperverletzung durch die Schlägerei oder den Angriff · Beteiligung an einer Schlägerei: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 1 | 33 |
| `stgb-231-group-attack` | Der Täter beteiligt sich an einem von mehreren verübten Angriff. | Beteiligung an einer Schlägerei oder einem von mehreren verübten Angriff · Tod oder schwere Körperverletzung durch die Schlägerei oder den Angriff · Beteiligung an einer Schlägerei: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 1 | 33 |
| `stgb-231-serious-harm` | Durch die Schlägerei entsteht eine schwere Körperverletzung. | Beteiligung an einer Schlägerei oder einem von mehreren verübten Angriff · Tod oder schwere Körperverletzung durch die Schlägerei oder den Angriff · Beteiligung an einer Schlägerei: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 6 | 28 |
| `stgb-231-no-result` | Durch die Schlägerei entsteht weder Tod noch schwere Körperverletzung. | Beteiligung an einer Schlägerei oder einem von mehreren verübten Angriff | 8 | 28 |
| `stgb-231-no-brawl` | Es liegt weder Schlägerei noch Angriff mehrerer vor. | Tod oder schwere Körperverletzung durch die Schlägerei oder den Angriff | 3 | 33 |
| `stgb-231-blameless` | Die Beteiligung ist dem Täter nicht vorzuwerfen. | Beteiligung an einer Schlägerei oder einem von mehreren verübten Angriff · Tod oder schwere Körperverletzung durch die Schlägerei oder den Angriff · Nicht strafbar: die Beteiligung ist nicht vorzuwerfen | 1 | 33 |

## Körperverletzung, gefährliche und schwere Körperverletzung, fahrlässige Körperverletzung und Strafantrag nach §§ 223, 224, 226, 229, 230 StGB

[Quellenzuordnung](../sources/stgb-packages/bodily-harm.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/BodilyHarm.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 223 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 224 | 1 | 0 | 0 | 0 | als vollständig ausgewiesen |
| § 226 | 3 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 229 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 230 | 2 | 2 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Vorsatz, Fahrlässigkeit, Begehungsweisen des § 224 und Folgen des § 226 sind Eingaben; die Folgen werden nur nach Nummern unterschieden.
- Die Fahrlässigkeit hinsichtlich der schweren Folge (§ 18) ist Eingabe; Körperverletzung mit Todesfolge (§ 227), Einwilligung (§ 228) und Misshandlung von Schutzbefohlenen (§ 225) sind nicht modelliert.
- Der Übergang des Antragsrechts beim Tod (§ 230 Abs. 1 Satz 2) und kirchliche Amtsträger (§ 230 Abs. 2 Satz 2) sind nicht modelliert.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-223-slap` | Ohrfeige mit Rötung. | Körperverletzung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt | 4 | 0 |
| `stgb-230-public-interest` | Ohrfeige, die Staatsanwaltschaft bejaht das öffentliche Interesse. | Körperverletzung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 5 | 0 |
| `stgb-230-2-police` | Ohrfeige gegen einen Polizeibeamten im Dienst. | Körperverletzung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt · Auch der Dienstvorgesetzte kann den Antrag stellen | 3 | 0 |
| `stgb-223-attempt` | Der Schlag verfehlt das Opfer. | Körperverletzung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt | 4 | 0 |
| `stgb-224-knife` | Stich mit einem Messer in den Arm. | Körperverletzung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Gefährliche Körperverletzung: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 4 | 0 |
| `stgb-224-less-severe` | Schlag mit einem Stock, minder schwerer Fall. | Körperverletzung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Gefährliche Körperverletzung: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 4 | 0 |
| `stgb-226-eye` | Messerstich, das Opfer verliert das Sehvermögen auf einem Auge. | Körperverletzung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Gefährliche Körperverletzung: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Schwere Körperverletzung: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 3 | 0 |
| `stgb-226-2-intended` | Der Täter sticht gezielt ins Auge, um es zu zerstören. | Körperverletzung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Gefährliche Körperverletzung: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Schwere Körperverletzung: Freiheitsstrafe von 3 Jahren bis 15 Jahren | 3 | 0 |
| `stgb-226-unforeseeable` | Die Erblindung war für den Täter nicht vorhersehbar. | Körperverletzung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Gefährliche Körperverletzung: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 4 | 0 |
| `stgb-229-cyclist` | Ein Radfahrer übersieht einen Fußgänger und verletzt ihn. | Fahrlässige Körperverletzung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt | 4 | 0 |

## Untreue nach § 266 StGB

[Quellenzuordnung](../sources/stgb-packages/breach-of-trust.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/Breach.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 266 | 4 | 4 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Modelliert sind § 266 Abs. 1 (Mißbrauchs- und Treubruchstatbestand mit Vermögensbetreuungspflicht und Nachteil) und Abs. 2 (§ 243 Abs. 2, §§ 247, 248a, 263 Abs. 3 entsprechend).
- Vermögensbetreuungspflicht, Befugnis, Pflichtverletzung, Einverständnis, Nachteil (Gesamtsaldierung), Geringwertigkeit und Regelbeispiele werden nicht ausgelegt, sondern eingegeben.
- Die Verbindung von Mißbrauchs- und Treubruchstatbestand wird als Alternative geprüft; ein Konkurrenzverhältnis oder Gefährdungsschaden wird nicht modelliert.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-266-attorney` | Dirk Maurer überweist als Generalbevollmächtigter Vermögen seines Auftraggebers auf ein eigenes Konto. | Untreue (Mißbrauchstatbestand): Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 3 | 0 |
| `stgb-266-manager` | Ines Vogt, Geschäftsführerin, zahlt Gesellschaftsgeld für private Zwecke aus. | Untreue (Treubruchstatbestand): Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 3 | 0 |
| `stgb-266-ordinary-debtor` | Dirk Maurer zahlt eine Kaufpreisschuld nicht; er ist bloßer Vertragsschuldner ohne Betreuungspflicht. | — | 4 | 0 |
| `stgb-266-no-disadvantage` | Ines Vogt entnimmt Geld, legt aber den vollen Gegenwert sofort zurück; es entsteht kein Nachteil. | — | 4 | 0 |
| `stgb-266-consent` | Alle Gesellschafter haben der Auszahlung zugestimmt. | — | 4 | 0 |
| `stgb-266-large-scale` | Ines Vogt verursacht einen Vermögensverlust großen Ausmaßes bei der Gesellschaft. | Untreue (Treubruchstatbestand): Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall der Untreue: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 2 | 0 |
| `stgb-266-petty-no-serious` | Ein Regelbeispiel läge vor, der Schaden ist aber geringwertig; die Strafzumessungsregel entfällt. | Untreue (Treubruchstatbestand): Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt | 2 | 0 |
| `stgb-266-relative` | Ines Vogt schädigt das Vermögen ihrer Mutter, die sie als Betreuerin vertritt. | Untreue (Treubruchstatbestand): Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt | 2 | 0 |
| `stgb-266-petty-complaint` | Geringwertiger Nachteil; die Staatsanwaltschaft verneint das öffentliche Interesse. | Untreue (Treubruchstatbestand): Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt | 2 | 0 |
| `stgb-266-no-authority` | Dirk Maurer handelt ohne Vertretungsmacht; die Befugnis fehlt, und eine Pflichtverletzung ist nicht festgestellt. | — | 4 | 0 |

## Vorteilsannahme, Bestechlichkeit, Vorteilsgewährung und Bestechung nach §§ 331 bis 335 StGB

[Quellenzuordnung](../sources/stgb-packages/bribery.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/Bribery.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 331 | 3 | 2 | 0 | 0 | Teilinventar |
| § 332 | 7 | 7 | 0 | 0 | Teilinventar |
| § 333 | 3 | 2 | 0 | 0 | Teilinventar |
| § 334 | 8 | 8 | 0 | 0 | Teilinventar |
| § 335 | 7 | 7 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Modelliert sind § 331 Abs. 1 bis 3, § 332 Abs. 1 bis 3, § 333 Abs. 1 bis 3, § 334 Abs. 1 bis 3 und § 335 mit den Regelbeispielen; die Sätze zum strafbaren Versuch (§ 331 Abs. 2 Satz 2, § 332 Abs. 1 Satz 3, § 334 Abs. 2 Satz 2) sind nicht abgebildet.
- Amtsträger, Europäischer Amtsträger, besonders Verpflichteter, Soldat, Richter und Schiedsrichter sind Eingaben und werden nicht aus § 11 hergeleitet; ebenso Vorteil, Unrechtsvereinbarung (Gegenleistung), Diensthandlung, richterliche Handlung und Pflichtverletzung.
- Dienstausübung (§§ 331 Abs. 1, 333 Abs. 1) und Unrechtsvereinbarung für eine bestimmte Handlung (§§ 332, 334) sind getrennte Eingaben; die Konkurrenz mehrerer Tatbestände und die Abgrenzung zu §§ 299, 108e, 120 wird nicht berechnet.
- Genehmigung nach § 331 Abs. 3 und § 333 Abs. 3 wird nur als Tatsache (vorherige Genehmigung oder Anzeige mit Genehmigung) abgebildet; die Zuständigkeit der Behörde und die Befugnisse sind Eingaben. § 331 Abs. 3 gilt nur für nicht geforderte Vorteile, § 333 Abs. 3 kennt diese Einschränkung nicht.
- Besonders schwere Fälle (§ 335) sind nur über die vier Regelbeispiele mit widerlegbarer Regelwirkung abgebildet; sonstige besonders schwere Fälle und minder schwere Fälle sind Eingaben, die Strafrahmen werden nicht verrechnet.
- § 332 Abs. 3 und § 334 Abs. 3 ersetzen bei künftigen Handlungen die tatsächliche Pflichtverletzung durch gezeigte Bereitschaft beziehungsweise den Versuch, den anderen zu bestimmen; die Nr. 2 verlangt zusätzlich, dass die Handlung im Ermessen steht.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-331-1-service` | Der Amtsträger Berger lässt sich zu Weihnachten vom Bauunternehmer 500 Euro für seine allgemeine Amtsführung schenken. | Vorteilsannahme: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 15 | 0 |
| `stgb-331-1-lawful-act` | Der Amtsträger Berger nimmt 500 Euro für eine pflichtgemäße Baugenehmigung an; der Vorteil gilt der Handlung, aber nicht einer Pflichtverletzung. | Vorteilsannahme: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 15 | 0 |
| `stgb-331-1-private` | Der Angestellte eines Privatunternehmens nimmt 500 Euro an; er ist weder Amtsträger noch besonders Verpflichteter. | — | 16 | 0 |
| `stgb-331-3-approved-before` | Der Amtsträger Berger nimmt ein von der Behörde zuvor genehmigtes Geschenk an. | Keine Strafbarkeit nach § 331 Abs. 1: Annahme genehmigt | 15 | 0 |
| `stgb-331-3-reported-approved` | Der Amtsträger Berger meldet das Geschenk sofort, und die Behörde genehmigt es. | Keine Strafbarkeit nach § 331 Abs. 1: Annahme genehmigt | 15 | 0 |
| `stgb-331-3-reported-refused` | Der Amtsträger Berger meldet das Geschenk sofort, die Behörde lehnt die Genehmigung aber ab. | Vorteilsannahme: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 15 | 0 |
| `stgb-331-3-demanded` | Der Amtsträger Berger fordert das Geschenk; eine Genehmigung hilft nach § 331 Abs. 3 nicht, weil der Vorteil gefordert war. | Vorteilsannahme: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 15 | 0 |
| `stgb-331-2-judge` | Richter Keller nimmt nach einem Urteil Geld von einer Partei an, ohne dass eine Pflichtverletzung feststeht. | Vorteilsannahme durch Richter: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 15 | 0 |
| `stgb-332-1-breach` | Der Amtsträger Berger nimmt 5.000 Euro dafür an, einen Bauantrag unter Verletzung seiner Dienstpflichten zu genehmigen. | Bestechlichkeit: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 15 | 0 |
| `stgb-332-1-minor` | Der Amtsträger Berger lässt sich für eine kleine pflichtwidrige Gebührenermäßigung 50 Euro geben. | Bestechlichkeit, minder schwerer Fall: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 15 | 0 |
| `stgb-332-2-judge` | Richter Keller nimmt 20.000 Euro dafür an, ein Verfahren pflichtwidrig einzustellen. | Vorteilsannahme durch Richter: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Bestechlichkeit eines Richters: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 14 | 0 |
| `stgb-332-2-judge-minor` | Richter Keller nimmt 200 Euro dafür an, eine Terminierung geringfügig pflichtwidrig zu beschleunigen. | Vorteilsannahme durch Richter: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Bestechlichkeit eines Richters, minder schwerer Fall: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 14 | 0 |
| `stgb-332-3-discretion` | Der Amtsträger Berger lässt sich Geld für eine künftige Ermessensentscheidung versprechen und zeigt, dass er sich davon leiten lässt. | Bestechlichkeit: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 15 | 0 |
| `stgb-332-3-discretion-unmoved` | Der Amtsträger Berger lässt sich Geld für eine künftige Ermessensentscheidung versprechen, lässt aber erkennen, dass er unbeeinflusst entscheidet. | — | 16 | 0 |
| `stgb-332-3-readiness` | Der Amtsträger Berger sagt eine künftige gebundene Entscheidung gegen Geld pflichtwidrig zu. | Bestechlichkeit: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 15 | 0 |
| `stgb-333-1-service` | Der Bauunternehmer Lorenz schenkt dem Amtsträger zu Weihnachten 500 Euro für die gute Zusammenarbeit. | Vorteilsgewährung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 15 | 0 |
| `stgb-333-1-soldier` | Der Bauunternehmer Lorenz bietet einem Soldaten der Bundeswehr einen Gutschein für dessen Dienstausübung an. | Vorteilsgewährung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 15 | 0 |
| `stgb-333-3-approved` | Der Bauunternehmer Lorenz gewährt ein Geschenk, dessen Annahme die Behörde vorher genehmigt hat. | Keine Strafbarkeit nach § 333 Abs. 1: Annahme genehmigt | 15 | 0 |
| `stgb-333-2-judge` | Der Unternehmer Lorenz gibt dem Richter Geld für ein günstiges Urteil, das schon ergangen ist. | Vorteilsgewährung an Richter: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 15 | 0 |
| `stgb-334-1-breach` | Der Bauunternehmer Lorenz zahlt dem Amtsträger 5.000 Euro für eine pflichtwidrige Genehmigung. | Bestechung: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 15 | 0 |
| `stgb-334-1-minor` | Der Bauunternehmer Lorenz gibt dem Amtsträger 50 Euro für eine kleine pflichtwidrige Gebührenermäßigung. | Bestechung, minder schwerer Fall: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 15 | 0 |
| `stgb-334-2-judge-past` | Der Unternehmer Lorenz zahlt Richter Keller nach einem pflichtwidrig eingestellten Verfahren 20.000 Euro. | Vorteilsgewährung an Richter: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Bestechung eines Richters für eine vorgenommene Handlung: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 14 | 0 |
| `stgb-334-2-judge-future` | Der Unternehmer Lorenz bietet Richter Keller Geld an, damit er ein künftiges Verfahren pflichtwidrig einstellt. | Vorteilsgewährung an Richter: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Bestechung eines Richters für eine künftige Handlung: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 14 | 0 |
| `stgb-334-3-attempt-to-induce` | Der Bauunternehmer Lorenz bietet für eine künftige Entscheidung Geld an und versucht, den Amtsträger zur Pflichtverletzung zu bestimmen. | Bestechung: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 15 | 0 |
| `stgb-334-3-no-attempt` | Der Bauunternehmer Lorenz bietet für eine künftige Entscheidung Geld an, ohne irgendeine Einflussnahme zu versuchen. | — | 16 | 0 |
| `stgb-335-1-large-scale` | Der Amtsträger Berger nimmt für pflichtwidrige Vergaben 400.000 Euro an. | Bestechlichkeit: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Besonders schwerer Fall nach § 335 Abs. 1 Nr. 1: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 14 | 0 |
| `stgb-335-1-rebutted` | Der Amtsträger Berger nimmt einen hohen Betrag an, doch die Tat wird durch besondere mildernde Umstände trotz Regelbeispiel als Normalfall gewertet. | Bestechlichkeit: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 15 | 0 |
| `stgb-335-1-continued` | Der Amtsträger Berger lässt sich über Monate Raten für eine künftige pflichtwidrige Diensthandlung zahlen, die er gefordert hat. | Bestechlichkeit: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Besonders schwerer Fall nach § 335 Abs. 1 Nr. 1: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 14 | 0 |
| `stgb-335-1-band` | Der Amtsträger Berger handelt als Mitglied einer Bande, die sich zur Bestechlichkeit verbunden hat. | Bestechlichkeit: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Besonders schwerer Fall nach § 335 Abs. 1 Nr. 1: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 14 | 0 |
| `stgb-335-1-commercial-giver` | Der Bauunternehmer Lorenz besticht gewerbsmäßig mehrere Amtsträger. | Bestechung: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Besonders schwerer Fall nach § 335 Abs. 1 Nr. 1: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 14 | 0 |
| `stgb-335-1-judge` | Richter Keller nimmt 300.000 Euro für eine pflichtwidrige Entscheidung an. | Vorteilsannahme durch Richter: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Bestechlichkeit eines Richters: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Besonders schwerer Fall nach § 335 Abs. 1 Nr. 2: Freiheitsstrafe von 2 Jahren bis 15 Jahren | 13 | 0 |

## Absprachen bei Ausschreibungen, Bestechlichkeit und Bestechung, Strafantrag, gemeinschädliche Sachbeschädigung und Zerstörungstaten nach §§ 298 bis 305a StGB

[Quellenzuordnung](../sources/stgb-packages/commercial-corruption.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/CommercialCorruption.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 298 | 4 | 4 | 0 | 0 | als vollständig ausgewiesen |
| § 299 | 6 | 5 | 0 | 0 | als vollständig ausgewiesen |
| § 299a | 5 | 5 | 0 | 0 | als vollständig ausgewiesen |
| § 299b | 5 | 5 | 0 | 0 | als vollständig ausgewiesen |
| § 300 | 4 | 4 | 0 | 0 | als vollständig ausgewiesen |
| § 301 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 304 | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |
| § 305 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 305a | 6 | 5 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Modelliert sind §§ 298, 299, 299a, 299b, 300, 301, 304, 305 und 305a StGB; in diesen Paragraphen ist kein Absatz, Satz und keine Nummer übersprungen. Nicht modelliert ist § 297 Gefährdung von Schiffen, Kraft- und Luftfahrzeugen durch Bannware; § 302 ist weggefallen, § 303 siehe eigenes Paket.
- Ausschreibung, rechtswidrige Absprache, Zielrichtung auf einen bestimmten Zuschlag, Angestellten- oder Beauftragteneigenschaft, geschäftlicher Verkehr, Vorteil, Unrechtsvereinbarung (Gegenleistung), unlautere Bevorzugung im Wettbewerb, fehlende Einwilligung, Pflichtverletzung, Heilberuf mit staatlich geregelter Ausbildung, Berufszusammenhang und die Art des Gegenstands sind Eingaben und werden nicht hergeleitet; die Sozialadäquanz geringfügiger Zuwendungen wird nicht geprüft. Die Alternativen Fordern, Sich-versprechen-lassen und Annehmen sowie Anbieten, Versprechen und Gewähren sind Alternativen.
- Die Regelbeispiele des § 300 Satz 2 setzen im Modell die vollendete Grundtat nach § 299, 299a oder 299b voraus und führen nicht von selbst zum besonders schweren Fall; dieser ist eine eigene Eingabe. Gegenindizien und die Rechtsfolgenwahl im Einzelfall werden nicht entschieden; der Strafrahmen folgt nur aus der Eingabe des besonders schweren Falles. Ob ein Vorteil großen Ausmaßes vorliegt und ob eine Bande besteht, ist Eingabe.
- Der Rücktritt nach § 298 Abs. 3 ist modelliert als Eingabe (freiwilliges Verhindern, bzw. ohne Zutun ausbleibende Annahme und ernsthaftes Bemühen). § 301 gilt nur für § 299; der Strafantrag und die Bejahung des besonderen öffentlichen Interesses durch die Strafverfolgungsbehörde sind Eingaben, Frist und Rücknahme (§§ 77 ff.) werden nicht geprüft. Das Antragsrecht der Verbände und Kammern nach § 8 Abs. 3 Nr. 2 und 4 UWG ist als Eingabe der Verbandseigenschaft modelliert, ohne diese Vorschrift zu prüfen.
- Der Versuch nach §§ 304 Abs. 3, 305 Abs. 2, 305a Abs. 2 ist als unmittelbares Ansetzen eine Eingabe; bei § 304 Abs. 3 gilt der Versuch für Abs. 1 und 2 (Rechtswidrigkeit oder Unbefugtheit). § 305a Abs. 1 Nr. 1 verweist auf § 316b Abs. 1 Nr. 1 oder 2; die dort genannten Anlagen werden nicht geprüft, die wesentliche Bedeutung ist Eingabe. Fremdheit verlangen im Modell nur § 305 und § 305a Nr. 1; § 304 verlangt sie nach dem Wortlaut nicht.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-298-bid` | Mehrere Bauunternehmen sprechen ab, wer bei der Ausschreibung das Angebot zum Zuschlag bringt; eines gibt das abgesprochene Angebot ab. | Wettbewerbsbeschränkende Absprache bei Ausschreibung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Absprache strafbar, kein Rücktritt: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 36 | 0 |
| `stgb-298-negotiated` | Das abgesprochene Angebot wird in einer freihändigen Vergabe nach Teilnahmewettbewerb abgegeben. | Freihändige Vergabe nach Teilnahmewettbewerb steht der Ausschreibung gleich · Absprache strafbar, kein Rücktritt: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 36 | 0 |
| `stgb-298-no-agreement` | Das Unternehmen bietet ohne rechtswidrige Absprache an. | — | 38 | 0 |
| `stgb-298-prevented` | Der Bieter verhindert freiwillig, dass der Veranstalter das abgesprochene Angebot annimmt. | Wettbewerbsbeschränkende Absprache bei Ausschreibung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Straflos: Annahme des Angebots freiwillig verhindert | 36 | 0 |
| `stgb-298-effort` | Der Veranstalter lehnt ohne Zutun des Bieters ab; der Bieter hatte sich freiwillig und ernsthaft bemüht. | Wettbewerbsbeschränkende Absprache bei Ausschreibung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Straflos: freiwilliges und ernsthaftes Bemühen, wenn ohne Zutun keine Annahme | 36 | 0 |
| `stgb-299-taking-preference` | Die Einkäuferin lässt sich eine Reise schenken und bestellt dafür beim Geber statt bei einem Konkurrenten. | Täter ist Angestellter oder Beauftragter im geschäftlichen Verkehr · Bestechlichkeit, unlautere Bevorzugung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 36 | 0 |
| `stgb-299-taking-breach` | Der Einkäufer verlangt ohne Wissen der Firma Geld dafür, einen schlechteren Lieferanten zu bestellen. | Täter ist Angestellter oder Beauftragter im geschäftlichen Verkehr · Bestechlichkeit, Pflichtverletzung ohne Einwilligung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 36 | 0 |
| `stgb-299-giving-preference` | Der Lieferant schenkt dem Einkäufer ein Gerät, damit dieser ihn bei der Bestellung bevorzugt. | Empfänger ist Angestellter oder Beauftragter im geschäftlichen Verkehr · Bestechung, unlautere Bevorzugung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 36 | 0 |
| `stgb-299-giving-breach` | Der Lieferant zahlt dem Einkäufer ohne Wissen der Firma Geld für einen pflichtwidrigen Auftrag. | Empfänger ist Angestellter oder Beauftragter im geschäftlichen Verkehr · Bestechung, Pflichtverletzung ohne Einwilligung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 36 | 0 |
| `stgb-299-no-quid` | Der Einkäufer nimmt ein übliches Werbegeschenk ohne Verknüpfung mit einer Bestellung an. | Täter ist Angestellter oder Beauftragter im geschäftlichen Verkehr | 37 | 0 |
| `stgb-299-consented` | Die Firma hat in die Zuwendung eingewilligt; es gibt keine Pflichtverletzung. | Täter ist Angestellter oder Beauftragter im geschäftlichen Verkehr | 37 | 0 |
| `stgb-299a-prescribing` | Die Ärztin fordert eine Provision dafür, bestimmte Arzneimittel zu verordnen. | Heilberufsangehöriger fordert oder nimmt einen Vorteil als Gegenleistung · Bestechlichkeit im Gesundheitswesen bei Verordnung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Bestechlichkeit im Gesundheitswesen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 35 | 0 |
| `stgb-299a-procurement` | Der Zahnarzt lässt sich für den Bezug bestimmter Implantate beim Hersteller einen Bonus versprechen. | Heilberufsangehöriger fordert oder nimmt einen Vorteil als Gegenleistung · Bestechlichkeit im Gesundheitswesen beim Bezug: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Bestechlichkeit im Gesundheitswesen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 35 | 0 |
| `stgb-299a-referral` | Die Radiologin nimmt Geld dafür, Patienten einer bestimmten Klinik zuzuführen. | Heilberufsangehöriger fordert oder nimmt einen Vorteil als Gegenleistung · Bestechlichkeit im Gesundheitswesen bei Zuführung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Bestechlichkeit im Gesundheitswesen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 35 | 0 |
| `stgb-299a-no-profession` | Ein Verwaltungsmitarbeiter ohne Heilberuf fordert einen Vorteil für die Empfehlung eines Mittels. | — | 38 | 0 |
| `stgb-299b-prescribing` | Der Pharmavertreter zahlt einem Arzt Geld für die Verordnung seines Präparats. | Vorteil für einen Heilberufsangehörigen als Gegenleistung · Bestechung im Gesundheitswesen bei Verordnung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Bestechung im Gesundheitswesen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 35 | 0 |
| `stgb-299b-procurement` | Der Hersteller verspricht einem Arzt Rabatte für den Bezug seiner Hilfsmittel. | Vorteil für einen Heilberufsangehörigen als Gegenleistung · Bestechung im Gesundheitswesen beim Bezug: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Bestechung im Gesundheitswesen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 35 | 0 |
| `stgb-299b-referral` | Die Klinik bietet einem niedergelassenen Arzt Geld, wenn er Patienten zuführt. | Vorteil für einen Heilberufsangehörigen als Gegenleistung · Bestechung im Gesundheitswesen bei Zuführung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Bestechung im Gesundheitswesen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 35 | 0 |
| `stgb-299b-no-quid` | Der Vertreter bewirtet den Arzt bei einer reinen Fortbildung ohne Gegenleistung. | — | 38 | 0 |
| `stgb-300-large` | Der Vorteil ist ein Betrag in sechsstelliger Höhe. | Täter ist Angestellter oder Beauftragter im geschäftlichen Verkehr · Bestechlichkeit, unlautere Bevorzugung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall der Bestechlichkeit oder Bestechung: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Regelfall des besonders schweren Falles · Regelbeispiel: Vorteil großen Ausmaßes | 33 | 0 |
| `stgb-300-gang` | Der Täter gehört einer Bande an, die sich zur fortgesetzten Bestechung zusammengeschlossen hat. | Empfänger ist Angestellter oder Beauftragter im geschäftlichen Verkehr · Bestechung, unlautere Bevorzugung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall der Bestechlichkeit oder Bestechung: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Regelfall des besonders schweren Falles · Regelbeispiel: gewerbsmäßig oder als Bandenmitglied | 33 | 0 |
| `stgb-300-commercial` | Der Arzt lässt sich gewerbsmäßig Provisionen zahlen. | Heilberufsangehöriger fordert oder nimmt einen Vorteil als Gegenleistung · Bestechlichkeit im Gesundheitswesen bei Verordnung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Bestechlichkeit im Gesundheitswesen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall der Bestechlichkeit oder Bestechung: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Regelfall des besonders schweren Falles · Regelbeispiel: gewerbsmäßig oder als Bandenmitglied | 32 | 0 |
| `stgb-300-no-offence` | Der Vorteil ist groß, aber es fehlt die Gegenleistung. | Täter ist Angestellter oder Beauftragter im geschäftlichen Verkehr | 37 | 0 |
| `stgb-301-complaint` | Das betroffene Unternehmen stellt Strafantrag. | Täter ist Angestellter oder Beauftragter im geschäftlichen Verkehr · Bestechlichkeit, unlautere Bevorzugung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat nach § 299 ist verfolgbar (Antrag oder besonderes öffentliches Interesse) | 35 | 0 |
| `stgb-301-public-interest` | Die Staatsanwaltschaft bejaht das besondere öffentliche Interesse. | Täter ist Angestellter oder Beauftragter im geschäftlichen Verkehr · Bestechlichkeit, unlautere Bevorzugung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat nach § 299 ist verfolgbar (Antrag oder besonderes öffentliches Interesse) | 35 | 0 |
| `stgb-301-no-complaint` | Weder Antrag noch besonderes öffentliches Interesse. | Täter ist Angestellter oder Beauftragter im geschäftlichen Verkehr · Bestechlichkeit, unlautere Bevorzugung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 36 | 0 |
| `stgb-301-injured` | Das geschädigte Unternehmen ist antragsberechtigt. | Täter ist Angestellter oder Beauftragter im geschäftlichen Verkehr · Bestechlichkeit, unlautere Bevorzugung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Antragsrecht des Verletzten, in Nr.-1-Fällen auch der Verbände und Kammern | 35 | 0 |
| `stgb-301-association` | Ein Wettbewerbsverband will den Antrag bei einer unlauteren Bevorzugung stellen. | Täter ist Angestellter oder Beauftragter im geschäftlichen Verkehr · Bestechlichkeit, unlautere Bevorzugung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Antragsrecht des Verletzten, in Nr.-1-Fällen auch der Verbände und Kammern | 35 | 0 |
| `stgb-301-association-breach` | Der Verband will den Antrag bei einer bloßen Pflichtverletzung stellen. | Täter ist Angestellter oder Beauftragter im geschäftlichen Verkehr · Bestechlichkeit, Pflichtverletzung ohne Einwilligung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 36 | 0 |
| `stgb-304-damage` | Der Täter beschädigt ein öffentliches Denkmal. | Gemeinschädliche Sachbeschädigung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Rechtswidrig handelnder Täter | 36 | 0 |
| `stgb-304-religious` | Der Täter zerstört ein dem Gottesdienst gewidmetes Kreuz. | Gemeinschädliche Sachbeschädigung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Rechtswidrig handelnder Täter | 36 | 0 |
| `stgb-304-alteration` | Der Täter sprüht großflächig und dauerhaft ein Graffiti auf ein Denkmal. | Verändern des Erscheinungsbildes: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Rechtswidrig handelnder Täter | 36 | 0 |
| `stgb-304-attempt` | Der Täter setzt die Spitzhacke am Denkmal an, wird aber gestört. | Der Versuch der gemeinschädlichen Sachbeschädigung ist strafbar · Rechtswidrig handelnder Täter | 36 | 0 |
| `stgb-304-private` | Der Täter beschädigt eine gewöhnliche Gartenfigur im Privatgarten. | Rechtswidrig handelnder Täter | 37 | 0 |
| `stgb-304-temporary` | Die Kreideschrift am Denkmal wäscht der nächste Regen ab. | Rechtswidrig handelnder Täter | 37 | 0 |
| `stgb-305-destroy` | Der Täter sprengt eine fremde Brücke. | Zerstörung von Bauwerken: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Rechtswidrig handelnder Täter | 36 | 0 |
| `stgb-305-attempt` | Der Täter legt die Sprengladung an die Brücke, die nicht zündet. | Der Versuch der Zerstörung von Bauwerken ist strafbar · Rechtswidrig handelnder Täter | 36 | 0 |
| `stgb-305-own` | Der Eigentümer reißt sein eigenes Haus ab. | Rechtswidrig handelnder Täter | 37 | 0 |
| `stgb-305a-plant` | Der Täter zerstört den Spezialkran, der für den Bau eines Kraftwerks wesentlich ist. | Rechtswidrig handelnder Täter · Zerstörung eines Arbeitsmittels für Anlagen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Zerstörung wichtiger Arbeitsmittel: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 35 | 0 |
| `stgb-305a-emergency-equipment` | Der Täter zerstört ein für den Einsatz wesentliches Rettungsgerät der Feuerwehr von bedeutendem Wert. | Rechtswidrig handelnder Täter · Zerstörung eines Einsatzmittels: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Zerstörung wichtiger Arbeitsmittel: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 35 | 0 |
| `stgb-305a-vehicle` | Der Täter brennt einen Streifenwagen aus. | Rechtswidrig handelnder Täter · Zerstörung eines Einsatzfahrzeugs: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Zerstörung wichtiger Arbeitsmittel: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 35 | 0 |
| `stgb-305a-attempt` | Der Täter wird beim Anlegen der Brandsätze am Kran gestellt. | Rechtswidrig handelnder Täter · Der Versuch der Zerstörung wichtiger Arbeitsmittel ist strafbar | 36 | 0 |
| `stgb-305a-low-value` | Das zerstörte Arbeitsmittel hat keinen bedeutenden Wert. | Rechtswidrig handelnder Täter | 37 | 0 |

## Anordnung der Unterbringung nach §§ 62, 63, 64 StGB

[Quellenzuordnung](../sources/stgb-packages/commitment-orders.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/CommitmentOrders.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 62 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 63 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 64 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Schuldunfähigkeit (§ 20) und verminderte Schuldfähigkeit (§ 21), die Erheblichkeit der Anlasstat und der erwarteten Taten, Gefährlichkeit, besondere Umstände, Hang, Ursachenzusammenhang, Verhältnismäßigkeit und Erfolgsaussicht sind festgestellte Wertungen des Gerichts; Schwellen werden nicht erfunden.
- § 64 ist als Sollvorschrift modelliert: die Anordnung gilt im Regelfall als gegeben, wenn Satz 1, Satz 2 und § 62 erfüllt sind; atypische Ausnahmen vom Regelfall sind nicht modelliert.
- Der Hang (Substanzkonsumstörung mit dauernder und schwerwiegender Beeinträchtigung) ist als eine Eingabe zusammengefasst; die Dauer der Unterbringung (§ 67d) ist Gegenstand des Pakets measure-duration.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-63-significant` | Schwere Körperverletzung im Zustand der Schuldunfähigkeit; erhebliche Taten sind zu erwarten. | Die Maßregel steht nicht außer Verhältnis · Das Gericht ordnet die Unterbringung in einem psychiatrischen Krankenhaus an | 0 | 2 |
| `stgb-63-disproportionate` | Wie zuvor, aber die Unterbringung steht außer Verhältnis zur Gefahr. | — | 3 | 1 |
| `stgb-63-not-dangerous` | Wie zuvor, aber die Gefährlichkeit für die Allgemeinheit ist verneint. | Die Maßregel steht nicht außer Verhältnis | 1 | 2 |
| `stgb-63-minor-no-circumstances` | Geringfügige Anlasstat, keine besonderen Umstände. | Die Maßregel steht nicht außer Verhältnis | 1 | 2 |
| `stgb-63-minor-special` | Geringfügige Anlasstat, besondere Umstände begründen die Erwartung erheblicher Taten. | Die Maßregel steht nicht außer Verhältnis · Das Gericht ordnet die Unterbringung in einem psychiatrischen Krankenhaus an | 0 | 2 |
| `stgb-64-order` | Alkoholabhängiger wird wegen einer überwiegend hangbedingten Tat verurteilt; Behandlung verspricht Erfolg. | Die Maßregel steht nicht außer Verhältnis · Die Voraussetzungen der Regelanordnung nach § 64 Satz 1 liegen vor · Das Gericht soll die Unterbringung in einer Entziehungsanstalt anordnen | 0 | 1 |
| `stgb-64-no-habit` | Kein Hang im Sinne einer Substanzkonsumstörung. | Die Maßregel steht nicht außer Verhältnis | 2 | 1 |
| `stgb-64-no-prospect` | Hang und Gefahr bestehen, aber keine hinreichend konkrete Erfolgsaussicht. | Die Maßregel steht nicht außer Verhältnis · Die Voraussetzungen der Regelanordnung nach § 64 Satz 1 liegen vor | 1 | 1 |
| `stgb-64-prospect-disputed` | Die Erfolgsaussicht der Behandlung ist streitig. | Die Maßregel steht nicht außer Verhältnis · Die Voraussetzungen der Regelanordnung nach § 64 Satz 1 liegen vor | 0 | 2 |
| `stgb-64-not-from-habit` | Die Tat geht nicht überwiegend auf den Hang zurück. | Die Maßregel steht nicht außer Verhältnis | 2 | 1 |
| `stgb-64-disproportionate` | Entziehungsanstalt außer Verhältnis zur Bedeutung der zu erwartenden Taten. | Die Voraussetzungen der Regelanordnung nach § 64 Satz 1 liegen vor | 3 | 0 |

## Tateinheit, Tatmehrheit und Gesamtstrafe nach §§ 52–55 StGB

[Quellenzuordnung](../sources/stgb-packages/concurrence.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/Concurrence.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 52 | 3 | 0 | 0 | 0 | Teilinventar |
| § 53 | 2 | 0 | 0 | 0 | Teilinventar |
| § 54 | 5 | 2 | 0 | 0 | Teilinventar |
| § 55 | 1 | 1 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Einzelstrafen und Gesamtstrafe werden in vollen Monaten oder Tagessätzen erfasst; ein Monat zählt bei gemischter Summe als 30 Tage. Die konkrete Höhe der Gesamtstrafe innerhalb des Rahmens (zusammenfassende Würdigung) ist nicht modelliert.
- Die Schwere bei Tateinheit wird nach lebenslanger Strafe, Höchstmaß und Mindestmaß verglichen. Gesonderte Geldstrafe (§ 52 Abs. 3, § 53 Abs. 2 Satz 2), Nebenstrafen und Maßnahmen (§ 52 Abs. 4, § 55 Abs. 2) sind nicht modelliert.
- Ob eine oder mehrere Handlungen vorliegen und ob Gesetzeskonkurrenz besteht, ist Eingabe.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-52-theft-coercion` | Eine Handlung verwirklicht Diebstahl und Nötigung. | Es wird nur auf eine Strafe erkannt: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 0 | 0 |
| `stgb-52-minimum` | Eine Handlung verwirklicht gefährliche Körperverletzung und ein Gesetz mit drei Monaten Mindeststrafe. | Es wird nur auf eine Strafe erkannt: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 0 | 0 |
| `stgb-52-murder` | Eine Handlung verwirklicht Raub und Mord. | Es wird nur auf eine Strafe erkannt: lebenslange Freiheitsstrafe | 0 | 0 |
| `stgb-53-prison` | Zwei Einbrüche: zwei Jahre und ein Jahr. | Auf eine Gesamtstrafe ist zu erkennen: Gesamtfreiheitsstrafe von 2 Jahren und 1 Monat bis 2 Jahren und 11 Monaten | 0 | 0 |
| `stgb-53-fines` | Zwei Geldstrafen: 90 und 60 Tagessätze. | Auf eine Gesamtstrafe ist zu erkennen: Gesamtgeldstrafe von 91 bis 149 Tagessätzen | 0 | 0 |
| `stgb-54-cap` | Zwei hohe Freiheitsstrafen: zehn und acht Jahre. | Auf eine Gesamtstrafe ist zu erkennen: Gesamtfreiheitsstrafe von 10 Jahren und 1 Monat bis 15 Jahren | 0 | 0 |
| `stgb-54-3-mixed` | Sechs Monate Freiheitsstrafe und 90 Tagessätze. | Auf eine Gesamtstrafe ist zu erkennen: Gesamtfreiheitsstrafe von 7 Monaten bis 8 Monaten | 0 | 0 |
| `stgb-54-life` | Neben lebenslanger Freiheitsstrafe ist eine zeitige verwirkt. | Auf eine Gesamtstrafe ist zu erkennen: lebenslange Freiheitsstrafe | 0 | 0 |
| `stgb-55-subsequent` | Nach rechtskräftiger, noch nicht vollstreckter Verurteilung wird eine frühere Tat abgeurteilt. | Auf eine Gesamtstrafe ist zu erkennen: Gesamtfreiheitsstrafe von 2 Jahren und 1 Monat bis 2 Jahren und 11 Monaten | 0 | 0 |
| `stgb-55-served` | Die frühere Strafe ist bereits vollstreckt. | — | 1 | 0 |
| `stgb-54-months-too-coarse` | Zwei Strafen von je einem Monat lassen sich in vollen Monaten nicht zusammenführen. | — | 1 | 0 |

## Einziehung von Taterträgen nach §§ 73, 73a, 73b, 73c StGB

[Quellenzuordnung](../sources/stgb-packages/confiscation.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/Confiscation.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 73 | 3 | 3 | 0 | 0 | Teilinventar |
| § 73a | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 73b | 9 | 9 | 0 | 0 | Teilinventar |
| § 73c | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Die Tat, das Erlangen „durch die Tat oder für sie“, die Herkunft aus anderen rechtswidrigen Taten, Kenntnis oder Kennenmüssen, die Unmöglichkeit der Einziehung und die Ausübung des Ermessens bei der Kann-Vorschrift des § 73 Abs. 3 und des § 73b Abs. 3 sind festgestellte Wertungen des Gerichts.
- Beträge sind volle Euro; berechnet wird nur der Wertersatz nach § 73c (Wert des Erlangten, bei Satz 2 der Fehlbetrag gegenüber dem noch einziehbaren Gegenstand). Bewertung des Erlangten, Saldierung und Härtevorschriften (§ 73d) sind nicht modelliert.
- § 73a Abs. 2 ist als Voraussetzung der Berücksichtigungspflicht modelliert; wie die frühere Anordnung angerechnet wird, ist nicht berechnet.
- Bei § 73 Abs. 3 und § 73b Abs. 3 sind die Nummern 1 und 2 als eine Alternative zusammengefasst und nicht als eigene Aussagen aufgeführt (inventoryComplete false für §§ 73 und 73b).

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-73-object` | Der Täter erlangte 50 000 Euro durch Betrug; der Gegenstand ist vorhanden. | Das Gericht ordnet die Einziehung des Erlangten an · Die Ausnahme zugunsten des gutgläubigen Vorerwerbers steht nicht entgegen | 14 | 0 |
| `stgb-73-not-wrongful` | Keine rechtswidrige Tat festgestellt. | Die Ausnahme zugunsten des gutgläubigen Vorerwerbers steht nicht entgegen | 15 | 0 |
| `stgb-73-benefits` | Der Täter zog Zinsen aus dem Erlangten. | Das Gericht ordnet die Einziehung des Erlangten an · Das Gericht ordnet auch die Einziehung der Nutzungen an · Die Ausnahme zugunsten des gutgläubigen Vorerwerbers steht nicht entgegen | 13 | 0 |
| `stgb-73-surrogate` | Das Erlangte wurde verkauft; das Gericht übt sein Ermessen für den Erlös aus. | Das Gericht ordnet die Einziehung des Erlangten an · Das Gericht kann die Einziehung des Ersatzgegenstandes anordnen · Die Ausnahme zugunsten des gutgläubigen Vorerwerbers steht nicht entgegen | 13 | 0 |
| `stgb-73-surrogate-no-discretion` | Das Erlangte wurde verkauft; das Gericht macht von der Kann-Vorschrift keinen Gebrauch. | Das Gericht ordnet die Einziehung des Erlangten an · Die Ausnahme zugunsten des gutgläubigen Vorerwerbers steht nicht entgegen | 14 | 0 |
| `stgb-73c-gone` | Das Erlangte ist verbraucht; die Einziehung des Gegenstandes ist unmöglich, Wertersatz wird angeordnet. | Die Ausnahme zugunsten des gutgläubigen Vorerwerbers steht nicht entgegen · Das Gericht ordnet die Einziehung eines Geldbetrages in Höhe des Wertes des Erlangten an | 14 | 0 |
| `stgb-73c-partial` | Der Gegenstand ist beschädigt und nur noch 20 000 Euro wert; neben ihm wird der Fehlbetrag eingezogen. | Das Gericht ordnet die Einziehung des Erlangten an · Die Ausnahme zugunsten des gutgläubigen Vorerwerbers steht nicht entgegen · Das Gericht ordnet neben dem Gegenstand die Einziehung des Fehlbetrages an | 13 | 0 |
| `stgb-73c-waived` | Das Erlangte wurde veräußert; das Gericht sieht von der Einziehung des Erlöses ab und zieht Wertersatz ein. | Die Ausnahme zugunsten des gutgläubigen Vorerwerbers steht nicht entgegen · Das Gericht ordnet die Einziehung eines Geldbetrages in Höhe des Wertes des Erlangten an | 14 | 0 |
| `stgb-73a-extended` | Verurteilung wegen einer Tat; die Gegenstände des Täters stammen aus anderen rechtswidrigen Taten. | Das Gericht ordnet die erweiterte Einziehung an · Die Ausnahme zugunsten des gutgläubigen Vorerwerbers steht nicht entgegen | 14 | 0 |
| `stgb-73a-origin-unknown` | Verurteilung wegen einer Tat; die Herkunft der Gegenstände aus anderen Taten ist nicht festgestellt. | Die Ausnahme zugunsten des gutgläubigen Vorerwerbers steht nicht entgegen | 14 | 1 |
| `stgb-73a-prior-order` | Neue Beteiligung vor der Anordnung; über die Einziehung ist erneut zu entscheiden, eine frühere Anordnung liegt vor. | Das Gericht ordnet die erweiterte Einziehung an · Das Gericht berücksichtigt die frühere Anordnung · Die Ausnahme zugunsten des gutgläubigen Vorerwerbers steht nicht entgegen | 13 | 0 |
| `stgb-73b-gratuitous` | Der Täter schenkte das Erlangte seiner Schwester. | Die Einziehung richtet sich gegen den anderen, der nicht Täter oder Teilnehmer ist · Das Erlangte wurde dem anderen unentgeltlich übertragen · Die Ausnahme zugunsten des gutgläubigen Vorerwerbers steht nicht entgegen · Das Gericht ordnet neben dem Gegenstand die Einziehung des Fehlbetrages an | 12 | 0 |
| `stgb-73b-bad-faith` | Der Käufer erkannte, dass das Erlangte aus einer Straftat stammt. | Die Einziehung richtet sich gegen den anderen, der nicht Täter oder Teilnehmer ist · Das Erlangte wurde dem anderen in Kenntnis oder fahrlässiger Unkenntnis der Herkunft übertragen · Die Ausnahme zugunsten des gutgläubigen Vorerwerbers steht nicht entgegen · Das Gericht ordnet neben dem Gegenstand die Einziehung des Fehlbetrages an | 12 | 0 |
| `stgb-73b-acted-for` | Der Täter handelte für eine GmbH, die das Erlangte erhielt. | Die Einziehung richtet sich gegen den anderen, der nicht Täter oder Teilnehmer ist · Der andere hat durch die Tat etwas erlangt, der Täter handelte für ihn · Die Ausnahme zugunsten des gutgläubigen Vorerwerbers steht nicht entgegen · Das Gericht ordnet neben dem Gegenstand die Einziehung des Fehlbetrages an | 12 | 0 |
| `stgb-73b-heir-benefits` | Die Erbin erhielt das Erlangte und zog Nutzungen. | Die Einziehung richtet sich gegen den anderen, der nicht Täter oder Teilnehmer ist · Das Erlangte ging auf den anderen als Erben über · Die Ausnahme zugunsten des gutgläubigen Vorerwerbers steht nicht entgegen · Das Gericht ordnet gegen den anderen auch die Einziehung des Wertgegenstandes oder der Nutzungen an · Das Gericht ordnet neben dem Gegenstand die Einziehung des Fehlbetrages an | 11 | 0 |
| `stgb-73b-legatee-surrogate` | Der Vermächtnisnehmer verkaufte das Erlangte; das Gericht übt sein Ermessen aus. | Die Einziehung richtet sich gegen den anderen, der nicht Täter oder Teilnehmer ist · Das Erlangte wurde dem anderen als Pflichtteilsberechtigten oder Vermächtnisnehmer übertragen · Die Ausnahme zugunsten des gutgläubigen Vorerwerbers steht nicht entgegen · Das Gericht kann gegen den anderen die Einziehung des Erworbenen anordnen · Das Gericht ordnet neben dem Gegenstand die Einziehung des Fehlbetrages an | 11 | 0 |
| `stgb-73b-good-faith-buyer` | Der Käufer zahlte den Preis und wusste nichts von der Herkunft. | Die Ausnahme zugunsten des gutgläubigen Vorerwerbers steht nicht entgegen | 15 | 0 |
| `stgb-73b-after-good-faith-purchase` | Unentgeltlicher Erwerb, aber zuvor erwarb ein gutgläubiger Dritter entgeltlich. | Das Erlangte wurde dem anderen unentgeltlich übertragen | 15 | 0 |

## Strafantrag, Antragsfrist und Rücknahme nach §§ 77, 77b, 77d StGB

[Quellenzuordnung](../sources/stgb-packages/criminal-complaint.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/CriminalComplaint.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 77 | 2 | 2 | 0 | 0 | Teilinventar |
| § 77b | 4 | 3 | 0 | 0 | Teilinventar |
| § 77d | 3 | 3 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Das Fristende wird aus dem Kenntnistag über die BGB-Fristen (§ 187 Abs. 1, § 188 Abs. 2) berechnet und bei Sonnabend, Sonntag oder einem am Ort anerkannten allgemeinen Feiertag auf den nächsten Werktag verschoben. Fehlt die Feiertagslage für einen Kandidatentag, bleibt das Ergebnis offen.
- Übergang des Antragsrechts beim Tod (§ 77 Abs. 2, § 77b Abs. 4, § 77d Abs. 2), Vertretung (§ 77 Abs. 3, § 77b Abs. 2 Satz 2), Dienstvorgesetzte (§ 77a), wechselseitige Taten (§ 77c), Ruhen bei Sühneversuch (§ 77b Abs. 5) und Ermächtigung oder Strafverlangen (§ 77e) sind nicht modelliert.
- Ob die Tat nur auf Antrag verfolgbar ist und ob ein besonderes öffentliches Interesse den Antrag ersetzt, regelt der jeweilige Tatbestand und ist nicht Teil des Pakets.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-77b-timely` | Kenntnis am 10. März 2026, Antrag am 10. Juni 2026. | Die nur auf Antrag verfolgbare Tat kann verfolgt werden | 0 | 0 |
| `stgb-77b-late` | Der Antrag geht einen Tag nach Fristende ein. | — | 1 | 0 |
| `stgb-77b-easter` | Kenntnis am 3. Januar; das Fristende fällt auf Karfreitag, die Frist endet am Dienstag nach Ostern. | Die nur auf Antrag verfolgbare Tat kann verfolgt werden | 0 | 0 |
| `stgb-77b-3-second-victim` | Die erste Verletzte ist zu spät, der zweite Verletzte stellt rechtzeitig Antrag. | Die nur auf Antrag verfolgbare Tat kann verfolgt werden | 0 | 0 |
| `stgb-77d-withdrawn` | Die Verletzte nimmt den Antrag zurück und stellt ihn später erneut. | — | 1 | 0 |
| `stgb-77d-after-judgment` | Die Rücknahme wird erst nach rechtskräftigem Abschluss erklärt. | Die nur auf Antrag verfolgbare Tat kann verfolgt werden | 0 | 0 |
| `stgb-77-not-injured` | Ein Unbeteiligter stellt den Antrag. | — | 1 | 0 |
| `stgb-77b-holiday-open` | Die Feiertagslage am Fristende ist nicht festgestellt. | — | 0 | 1 |

## Ausspähen von Daten, Computerbetrug und Datenveränderung nach §§ 202a, 263a, 303a StGB

[Quellenzuordnung](../sources/stgb-packages/data-offences.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/DataOffences.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 202a | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 263a | 6 | 5 | 0 | 0 | Teilinventar |
| § 303a | 3 | 2 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Zugangssicherung, Überwindung, Befugnis, Datenbegriff, die vier Begehungsweisen des § 263a Abs. 1, Beeinflussung des Ergebnisses, Schaden, Bereicherungsabsicht und Rechtswidrigkeit nach § 303a sind Eingaben; ob eine Sicherung 'besonders' ist und ob eine Verwendung 'unbefugt' ist (subjektive oder betrugsnahe Auslegung), wird nicht geprüft.
- § 263a Abs. 2 verweist auf § 263 Abs. 2 bis 6: modelliert sind Versuch, besonders schwerer Fall (Regelbeispiele, Geringwertigkeit nach § 243 Abs. 2, Widerlegung der Regelwirkung) und gewerbsmäßiger Bandencomputerbetrug mit den Strafrahmen aus dem Paket Fraud; Antragserfordernis bei Geringwertigkeit (§ 263 Abs. 4 mit § 248a) und Führungsaufsicht (§ 263 Abs. 6) sind nicht geführt.
- Die tätige Reue nach § 263a Abs. 4 mit § 149 Abs. 2 und 3 ist als eine Eingabe geführt (Aufgabe der Vorbereitung und Beseitigung der Gefahr); ihre Einzelvoraussetzungen sind nicht aufgeschlüsselt. Bei § 303a Abs. 3 ist nur die Verweisung auf die Vorbereitung nach § 202c als Eingabe geführt; der Tatbestand des § 202c selbst gehört nicht zum Paket. Das Strafantragserfordernis nach §§ 205, 303c ist nicht modelliert.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-202a-hack` | Ida Koch knackt das Passwort eines Firmenservers und liest fremde Kundendaten. | Daten im Sinne des § 202a Abs. 2 · Ausspähen von Daten: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 10 | 0 |
| `stgb-202a-unsecured` | Die Daten liegen frei zugänglich auf einem offenen Server. | Daten im Sinne des § 202a Abs. 2 | 11 | 0 |
| `stgb-202a-authorised` | Ida Koch greift mit Erlaubnis des Inhabers auf den Server zu. | Daten im Sinne des § 202a Abs. 2 | 11 | 0 |
| `stgb-202a-paper` | Ida Koch liest Akten aus Papier, die nicht elektronisch gespeichert sind. | — | 12 | 0 |
| `stgb-263a-stolen-card` | Bert Sahl hebt mit einer gestohlenen Karte und fremder PIN Geld am Automaten ab. | Daten im Sinne des § 202a Abs. 2 · Computerbetrug: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 10 | 0 |
| `stgb-263a-holder` | Der Karteninhaber hebt im Rahmen der Vereinbarung mit seiner Bank Geld ab. | Daten im Sinne des § 202a Abs. 2 | 11 | 0 |
| `stgb-263a-program` | Kim Roth lässt ein Buchungsprogramm gewerbsmäßig falsch rechnen und leitet Gutschriften um. | Daten im Sinne des § 202a Abs. 2 · Computerbetrug: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall des Computerbetrugs: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 9 | 0 |
| `stgb-263a-attempt` | Die Manipulation des Zahlungsprogramms wird entdeckt, bevor etwas gebucht wird. | Daten im Sinne des § 202a Abs. 2 · Der Versuch des Computerbetrugs ist strafbar · Der Versuch der Datenveränderung ist strafbar | 9 | 0 |
| `stgb-263a-gang` | Eine Bande setzt gewerbsmäßig gestohlene Kartendaten für Abbuchungen ein. | Daten im Sinne des § 202a Abs. 2 · Computerbetrug: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall des Computerbetrugs: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Gewerbsmäßiger Bandencomputerbetrug: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 8 | 0 |
| `stgb-263a-3-skimmer` | Ole Brandt stellt Software her, mit der Kartendaten für Betrug ausgelesen werden. | Daten im Sinne des § 202a Abs. 2 · Vorbereitung eines Computerbetrugs mit Programmen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 10 | 0 |
| `stgb-263a-3-codes` | Ole Brandt verkauft gestohlene Zugangscodes für Online-Banking. | Daten im Sinne des § 202a Abs. 2 · Vorbereitung eines Computerbetrugs mit Passwörtern oder Sicherungscodes: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 10 | 0 |
| `stgb-263a-4-repentance` | Ole Brandt gibt die Vorbereitung auf und vernichtet die Software freiwillig. | Daten im Sinne des § 202a Abs. 2 · Tätige Reue: Straflosigkeit der Vorbereitung nach § 149 Abs. 2 und 3 | 10 | 0 |
| `stgb-303a-delete` | Jan Voss löscht rechtswidrig die Datenbank seines früheren Arbeitgebers. | Daten im Sinne des § 202a Abs. 2 · Datenveränderung: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 10 | 0 |
| `stgb-303a-own-data` | Jan Voss löscht seine eigenen Daten auf dem eigenen Rechner. | Daten im Sinne des § 202a Abs. 2 | 11 | 0 |
| `stgb-303a-attempt` | Die Löschung scheitert an einer Sperre. | Daten im Sinne des § 202a Abs. 2 · Der Versuch der Datenveränderung ist strafbar | 10 | 0 |
| `stgb-303a-3-preparation` | Jan Voss beschafft ein Programm zur Datenveränderung. | Daten im Sinne des § 202a Abs. 2 · Vorbereitung nach § 202c (Strafrahmen dort geregelt) | 10 | 0 |

## Sondervorschriften für Jugendliche und Personen- und Sachbegriffe nach §§ 10, 11 StGB

[Quellenzuordnung](../sources/stgb-packages/definitions.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/Definitions.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 10 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 11 | 12 | 12 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Modelliert sind § 10 und § 11 Abs. 1 Nr. 1 bis 9, Abs. 2 und Abs. 3 StGB als Begriffsprüfungen über festgestellte Tatsachen; die Buchstaben der Nummern 1, 2, 2a und 4 sind als Alternativen innerhalb der Nummer abgebildet, nicht als eigene Aussagen.
- Nr. 1: Ehegatte, Lebenspartner und Verlobter setzen die bestehende Beziehung voraus; nur die abgeleiteten Beziehungen (Schwägerschaft, Ehegatten und Geschwister der Geschwister und Ehegatten) bleiben nach Auflösung der Ehe erhalten, und das ist als bereits festgestellte Tatsache eingegeben. Lebensgefährten sind keine Angehörigen.
- Ob jemand Beamter, Richter, Berufsrichter, ehrenamtlicher Richter, förmlich Verpflichteter oder Bediensteter der Union ist, ob eine Stelle Aufgaben der öffentlichen Verwaltung wahrnimmt und ob das Jugendgerichtsgesetz abweicht, wird nicht aus anderem Recht abgeleitet, sondern als Tatsache eingegeben.
- Das Verhältnis des § 11 Abs. 2 zur Prüfung des Vorsatzes im Einzelfall und die Verweisung auf Abs. 3 in anderen Vorschriften sind nicht modelliert; die Vorsatz-Fahrlässigkeits-Kombination verlangt den Tatbestand, Vorsatz für die Handlung und Fahrlässigkeit als ausreichend für die besondere Folge.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-10-youth` | Ein Siebzehnjähriger begeht eine Tat; das JGG weicht nicht ab. | Das StGB gilt für die Tat des Jugendlichen oder Heranwachsenden, weil das JGG nichts anderes bestimmt | 12 | 0 |
| `stgb-10-jgg-deviates` | Das JGG bestimmt für den Punkt etwas anderes; das StGB gilt insoweit nicht. | — | 13 | 0 |
| `stgb-11-1-1-fiance` | Der Täter ist mit dem Opfer verlobt; er ist Angehöriger. | Die Person ist Angehöriger | 12 | 0 |
| `stgb-11-1-1-cohabitant` | Der Täter lebt nur unverheiratet mit dem Opfer zusammen; er ist kein Angehöriger. | — | 13 | 0 |
| `stgb-11-1-1-foster` | Pflegeeltern und Pflegekind sind Angehörige. | Die Person ist Angehöriger | 12 | 0 |
| `stgb-11-1-1-sibling-in-law-dissolved` | Die Ehe, die die Schwägerschaft begründet hat, ist aufgelöst; die frühere Ehegattin des Bruders bleibt Angehörige. | Die Person ist Angehöriger | 12 | 0 |
| `stgb-11-1-1-former-spouse` | Der frühere Ehegatte nach der Scheidung ist kein Angehöriger. | — | 13 | 0 |
| `stgb-11-1-2-civil-servant` | Ein Beamter nach deutschem Recht ist Amtsträger. | Die Person ist Amtsträger | 12 | 0 |
| `stgb-11-1-2-foreign-official` | Ein Beamter eines fremden Staates ist nach deutschem Recht kein Amtsträger. | — | 13 | 0 |
| `stgb-11-1-2a-eu-staff` | Ein Bediensteter der Europäischen Union ist Europäischer Amtsträger. | Die Person ist Europäischer Amtsträger | 12 | 0 |
| `stgb-11-1-3-honorary-judge` | Ein ehrenamtlicher Richter nach deutschem Recht ist Richter und Amtsträger. | Die Person ist Amtsträger · Die Person ist Richter | 11 | 0 |
| `stgb-11-1-4-obligated` | Ein förmlich verpflichteter Mitarbeiter eines beauftragten Betriebs ist besonders Verpflichteter. | Die Person ist für den öffentlichen Dienst besonders Verpflichteter | 12 | 0 |
| `stgb-11-1-4-not-obligated` | Ein Beschäftigter ohne förmliche Verpflichtung ist kein besonders Verpflichteter. | — | 13 | 0 |
| `stgb-11-1-5-6-attempt` | Der Versuch einer strafbaren Tat ist rechtswidrige Tat und Unternehmen. | Die Tat ist eine rechtswidrige Tat · Es liegt ein Unternehmen der Tat vor | 11 | 0 |
| `stgb-11-1-5-6-regulatory` | Ein bloßer Ordnungsverstoß ist keine rechtswidrige Tat und kein Unternehmen. | — | 13 | 0 |
| `stgb-11-1-7-8-court` | Ein Gericht gilt als Behörde; die Einziehung ist eine Maßnahme. | Die Stelle ist eine Behörde im Sinne des StGB · Die Rechtsfolge ist eine Maßnahme | 11 | 0 |
| `stgb-11-1-9-payment` | Eine Zahlung ist als Gegenleistung ein Entgelt. | Die Leistung ist ein Entgelt | 12 | 0 |
| `stgb-11-1-9-immaterial` | Eine Gegenleistung ohne Vermögensvorteil ist kein Entgelt. | — | 13 | 0 |
| `stgb-11-2-qualified` | Vorsatz hinsichtlich der Handlung, Fahrlässigkeit hinsichtlich der schweren Folge: die Tat ist vorsätzlich. | Die Tat ist eine rechtswidrige Tat · Die Tat ist vorsätzlich im Sinne des StGB | 11 | 0 |
| `stgb-11-2-negligent` | Der Tatbestand genügt schon bei fahrlässiger Handlung; die Tat ist nicht vorsätzlich im Sinne des § 11. | Die Tat ist eine rechtswidrige Tat | 12 | 0 |
| `stgb-11-3-transmitted` | Ein Livestream ohne Speicherung ist ein Inhalt. | Der Gegenstand ist ein Inhalt im Sinne des StGB | 12 | 0 |
| `stgb-11-3-none` | Ein bloß mündlicher Vortrag ohne Verkörperung oder Übertragung ist kein Inhalt. | — | 13 | 0 |

## Fahrverbot, Entziehung der Fahrerlaubnis und Sperre nach §§ 44, 69, 69a StGB

[Quellenzuordnung](../sources/stgb-packages/driving-ban.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/DrivingBan.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 44 | 3 | 1 | 0 | 0 | Teilinventar |
| § 69 | 2 | 2 | 0 | 0 | Teilinventar |
| § 69a | 7 | 4 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Dauern werden in vollen Monaten erfasst; Fristende ist der Tag vor dem entsprechenden Kalendertag. Anstaltsverwahrung (§ 44 Abs. 3 Satz 3), mehrere Fahrverbote (§ 44 Abs. 4) und die Anrechnung nach § 69a Abs. 5 Satz 2 sind nicht modelliert.
- Ungeeignetheit, Widerlegung der Regelvermutung und Gefahrprognose für die lebenslange Sperre sind Eingaben; ob ein Katalogvergehen nach § 69 Abs. 2 vorliegt, ebenso.
- Ausnahmen für bestimmte Fahrzeugarten (§ 69a Abs. 2) und ausländische Führerscheine sind nicht Teil des Pakets.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-44-deposit` | Zwei Monate Fahrverbot, Führerschein neun Tage nach Rechtskraft abgegeben. | Das Fahrverbot wird am 2026-03-10 wirksam und endet mit Ablauf des 2026-05-09 | 0 | 0 |
| `stgb-44-late-deposit` | Der Führerschein wird erst zwei Monate nach Rechtskraft abgegeben. | Das Fahrverbot wird am 2026-04-01 wirksam und endet mit Ablauf des 2026-06-30 | 0 | 0 |
| `stgb-44-already-in-custody` | Der Führerschein war schon vor Rechtskraft verwahrt. | Das Fahrverbot wird am 2026-03-01 wirksam und endet mit Ablauf des 2026-04-30 | 0 | 0 |
| `stgb-44-too-long` | Ein Fahrverbot von sieben Monaten. | — | 1 | 0 |
| `stgb-69-drunk` | Trunkenheitsfahrt nach § 316, Sperre neun Monate. | Das Gericht entzieht die Fahrerlaubnis · Sperre bis zum Ablauf des 2026-11-30, vorzeitige Aufhebung frühestens nach 3 Monaten | 0 | 0 |
| `stgb-69-2-rebutted` | Die Regelvermutung ist ausnahmsweise widerlegt. | — | 2 | 0 |
| `stgb-69a-3-repeat` | Bereits eine Sperre in den letzten drei Jahren; neun Monate sind zu kurz. | Das Gericht entzieht die Fahrerlaubnis | 1 | 0 |
| `stgb-69a-4-provisional` | Vier Monate vorläufige Entziehung; Sperre drei Monate. | Das Gericht entzieht die Fahrerlaubnis · Sperre bis zum Ablauf des 2026-05-31, vorzeitige Aufhebung frühestens nach 3 Monaten | 0 | 0 |
| `stgb-69a-1-lifetime` | Sperre für immer, weil fünf Jahre nicht ausreichen. | Das Gericht entzieht die Fahrerlaubnis · Sperre für immer | 0 | 0 |
| `stgb-69a-too-long` | Eine befristete Sperre von 61 Monaten. | Das Gericht entzieht die Fahrerlaubnis | 1 | 0 |

## Nötigung von Verfassungsorganen, Wahlstraftaten und Bestechlichkeit und Bestechung von Mandatsträgern nach §§ 105 bis 108e StGB

[Quellenzuordnung](../sources/stgb-packages/election-offences.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/ElectionOffences.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 105 | 5 | 5 | 0 | 0 | als vollständig ausgewiesen |
| § 106 | 8 | 8 | 0 | 0 | als vollständig ausgewiesen |
| § 107 | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |
| § 107a | 4 | 4 | 0 | 0 | als vollständig ausgewiesen |
| § 107b | 6 | 6 | 0 | 0 | als vollständig ausgewiesen |
| § 107c | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 108 | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |
| § 108a | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 108b | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 108c | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 108d | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 108e | 15 | 15 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Modelliert sind §§ 105, 106, 107, 107a, 107b, 107c, 108, 108a, 108b, 108c, 108d und 108e StGB; in diesen Paragraphen ist kein Absatz, Satz und keine Nummer übersprungen. Nicht modelliert sind § 106b (Störung der Tätigkeit eines Gesetzgebungsorgans) und § 108f (Unzulässige Interessenwahrnehmung); § 106a ist weggefallen.
- Rechtswidrigkeit, Gewalt, Drohung mit Gewalt oder einem empfindlichen Übel, Missbrauch eines Abhängigkeitsverhältnisses, wirtschaftlicher Druck, Nötigungserfolg, die Art des Organs oder der Wahl, Täuschung und Irrtum, Vorteil, Unrechtsvereinbarung (Gegenleistung, Handlung im Auftrag oder auf Weisung), die Mandatsträgereigenschaft sowie die Kenntnisse nach § 107b Abs. 1 Nr. 2 und 3 sind Eingaben und werden nicht hergeleitet. Kausalität und Zurechnung werden nicht geprüft; der Vorsatz ist ein einziges Feld und wird nicht nach Tatbestandsmerkmalen getrennt.
- Der Geltungsbereich des § 108d ist als Eingabe modelliert und in jeden Tatbestand der §§ 107 bis 108b eingebaut: Eine Wahl oder Abstimmung der aufgezählten Arten oder das Unterschreiben eines Wahlvorschlags oder für ein Volksbegehren genügt. Welche Wahl unter welche Art fällt, wird nicht geprüft.
- Strafrahmen stehen nur als Text im Befund (Mitigation.Range). Besonders schwere und minder schwere Fälle (§ 105 Abs. 2, § 106 Abs. 3, § 107 Abs. 1, § 108 Abs. 1, § 108e Abs. 1) sind Eingaben der Gesamtwürdigung und setzen die vollendete Grundtat voraus; Regelbeispiele nennt das Gesetz hier nicht. Der Versuch ist nur dort modelliert, wo das Gesetz ihn ausdrücklich für strafbar erklärt (§ 106 Abs. 2, § 107 Abs. 2, § 107a Abs. 3, § 108 Abs. 2, § 108a Abs. 2); er verlangt Vorsatz, Tatmittel beziehungsweise die jeweilige Handlungsform und unmittelbares Ansetzen. Der Versuch des § 105 (Verbrechen, § 23 Abs. 1) hat keine eigene Aussage.
- § 107b Abs. 1 ist nur subsidiär: Die Tat ist im Modell nur festgestellt, wenn keine andere Vorschrift schwerere Strafe androht (Eingabe). Abs. 2 stellt die Ausstellung der Wahlunterlagen für Urwahlen in der Sozialversicherung der Eintragung in die Wählerliste gleich. § 107a Abs. 1 Satz 2 erweitert das unbefugte Wählen auf die Assistenz entgegen der oder ohne geäußerte Wahlentscheidung.
- § 108c und § 108e Abs. 5 sind Kann-Vorschriften: Festgestellt ist nur, dass die Voraussetzungen (Straftat nach §§ 107, 107a, 108 oder 108b, auch als Versuch, beziehungsweise § 108e, und eine Freiheitsstrafe von mindestens sechs Monaten) vorliegen; die Ermessensausübung und die Dauer nach § 45 Abs. 2 und 5 bleiben dem Gericht. Die Verurteilung selbst wird nicht geprüft; die Strafhöhe ist Eingabe. §§ 107b, 107c und 108a stehen nicht in § 108c.
- § 108e: Der ungerechtfertigte Vorteil ist als Vorteil ohne die Ausnahmen des Absatzes 4 modelliert (Einklang mit den Vorschriften über die Rechtsstellung, politisches Mandat oder Funktion, nach dem Parteiengesetz zulässige Spende); ob diese Ausnahmen vorliegen, ist Eingabe. Absatz 3 setzt die sechs weiteren Mitgliedergruppen den Mitgliedern von Bund und Ländern für Absatz 1 und 2 gleich. Fordern, Sich-versprechen-lassen und Annehmen sowie Anbieten, Versprechen und Gewähren sind je zusammengefasste Alternativen. Die Abgrenzung zur Amtsträgerbestechung und die Tätigkeit außerhalb des Mandats werden nicht geprüft.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-105-legislature` | Eine Gruppe dringt gewaltsam in den Landtag ein und zwingt den Ausschuss, einen Beschluss nicht zu fassen. | Nötigung eines Gesetzgebungsorgans des Bundes oder eines Landes oder eines seiner Ausschüsse · Nötigung von Verfassungsorganen: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 50 | 0 |
| `stgb-105-assembly` | Der Täter zwingt die Bundesversammlung mit Gewalt, einen Kandidaten zu wählen. | Nötigung der Bundesversammlung oder eines ihrer Ausschüsse · Nötigung von Verfassungsorganen: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 50 | 0 |
| `stgb-105-government` | Der Täter droht der Landesregierung mit Gewalt, damit sie ein Gesetz zurückzieht. | Nötigung der Regierung oder des Verfassungsgerichts des Bundes oder eines Landes · Nötigung von Verfassungsorganen: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 50 | 0 |
| `stgb-105-less` | Die Nötigung des Landtags ist ein minder schwerer Fall. | Nötigung eines Gesetzgebungsorgans des Bundes oder eines Landes oder eines seiner Ausschüsse · Nötigung von Verfassungsorganen: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Minder schwerer Fall der Nötigung von Verfassungsorganen: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 49 | 0 |
| `stgb-105-no-organ` | Der Genötigte ist kein Verfassungsorgan, sondern ein Gemeinderat. | — | 52 | 0 |
| `stgb-105-no-compulsion` | Die Gewalt zielt nicht darauf, Befugnisse auszuüben. | — | 52 | 0 |
| `stgb-106-president` | Der Täter droht dem Bundespräsidenten mit einem empfindlichen Übel, damit er ein Gesetz nicht unterzeichnet. | Nötigung des Bundespräsidenten · Nötigung des Bundespräsidenten und von Mitgliedern eines Verfassungsorgans: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 50 | 0 |
| `stgb-106-member` | Der Täter bedroht einen Abgeordneten, damit er gegen ein Gesetz stimmt. | Nötigung eines Mitglieds eines Verfassungsorgans · Nötigung eines Mitglieds eines Gesetzgebungsorgans des Bundes oder eines Landes · Nötigung des Bundespräsidenten und von Mitgliedern eines Verfassungsorgans: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 49 | 0 |
| `stgb-106-assembly-member` | Der Täter nötigt ein Mitglied der Bundesversammlung mit Gewalt, bei der Wahl nicht mitzuwirken. | Nötigung eines Mitglieds eines Verfassungsorgans · Nötigung eines Mitglieds der Bundesversammlung · Nötigung des Bundespräsidenten und von Mitgliedern eines Verfassungsorgans: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 49 | 0 |
| `stgb-106-minister` | Der Täter bedroht eine Landesministerin mit einem empfindlichen Übel, damit sie eine Verordnung nicht erlässt. | Nötigung eines Mitglieds eines Verfassungsorgans · Nötigung eines Mitglieds der Regierung oder des Verfassungsgerichts des Bundes oder eines Landes · Nötigung des Bundespräsidenten und von Mitgliedern eines Verfassungsorgans: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 49 | 0 |
| `stgb-106-attempt` | Der Täter setzt zur Nötigung einer Abgeordneten an, erreicht aber keine Wirkung. | Der Versuch ist strafbar | 51 | 0 |
| `stgb-106-severe` | Der Täter nötigt den Bundespräsidenten in einem besonders schweren Fall. | Nötigung des Bundespräsidenten · Nötigung des Bundespräsidenten und von Mitgliedern eines Verfassungsorgans: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Besonders schwerer Fall der Nötigung von Mitgliedern eines Verfassungsorgans: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 49 | 0 |
| `stgb-106-no-evil` | Es liegt weder Gewalt noch die Drohung mit einem empfindlichen Übel vor. | — | 52 | 0 |
| `stgb-107-obstruct` | Der Täter sperrt mit Gewalt ein Wahllokal und verhindert die Stimmabgabe bei der Landtagswahl. | Wahlbehinderung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 50 | 0 |
| `stgb-107-attempt` | Der Täter droht mit Gewalt, scheitert aber vor der Störung der Wahl. | Der Versuch ist strafbar · Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 50 | 0 |
| `stgb-107-severe` | Die Gewalt gegen die Wahl ist ein besonders schwerer Fall. | Wahlbehinderung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall der Wahlbehinderung: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 49 | 0 |
| `stgb-107-signing` | Der Täter hindert mit Gewalt das Unterschreiben für ein Volksbegehren. | Wahlbehinderung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Das Unterschreiben eines Wahlvorschlags oder für ein Volksbegehren steht einer Wahl gleich | 50 | 0 |
| `stgb-107-no-election` | Die Versammlung ist keine von § 108d erfasste Wahl. | — | 52 | 0 |
| `stgb-107a-vote` | Der Täter wählt in der Landtagswahl mit dem Wahlschein eines anderen. | Wahlfälschung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 50 | 0 |
| `stgb-107a-assist` | Die Wahlhelferin gibt für einen Wähler ohne geäußerte Wahlentscheidung eine Stimme ab. | Wahlfälschung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Unbefugt wählt auch, wer im Rahmen zulässiger Assistenz entgegen der Wahlentscheidung oder ohne geäußerte Wahlentscheidung eine Stimme abgibt · Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 49 | 0 |
| `stgb-107a-announce` | Der Wahlleiter verkündet ein unrichtiges Ergebnis. | Unrichtige Verkündung des Wahlergebnisses: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 50 | 0 |
| `stgb-107a-attempt` | Der Täter setzt zur Fälschung des Ergebnisses an. | Wahlfälschung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Der Versuch ist strafbar · Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 49 | 0 |
| `stgb-107a-lawful` | Der Täter gibt seine eigene Stimme rechtmäßig ab. | Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 51 | 0 |
| `stgb-107b-false` | Der Täter erwirkt seine Eintragung in die Wählerliste durch falsche Angaben. | Eintragung in die Wählerliste durch falsche Angaben erwirkt · Fälschung von Wahlunterlagen: Freiheitsstrafe von 1 Monat bis 6 Monaten oder Geldstrafe von 5 bis 180 Tagessätzen · Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 49 | 0 |
| `stgb-107b-enter-other` | Der Sachbearbeiter trägt wissentlich einen Nichtberechtigten als Wähler ein. | Eintragung eines Nichtberechtigten als Wähler gegen besseres Wissen · Fälschung von Wahlunterlagen: Freiheitsstrafe von 1 Monat bis 6 Monaten oder Geldstrafe von 5 bis 180 Tagessätzen · Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 49 | 0 |
| `stgb-107b-prevent` | Der Täter verhindert die Eintragung eines ihm bekannten Wahlberechtigten. | Eintragung eines Wahlberechtigten in Kenntnis seiner Wahlberechtigung verhindert · Fälschung von Wahlunterlagen: Freiheitsstrafe von 1 Monat bis 6 Monaten oder Geldstrafe von 5 bis 180 Tagessätzen · Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 49 | 0 |
| `stgb-107b-candidate` | Der Täter lässt sich als Bewerber aufstellen, obwohl er nicht wählbar ist. | Als Bewerber aufstellen lassen, obwohl nicht wählbar · Fälschung von Wahlunterlagen: Freiheitsstrafe von 1 Monat bis 6 Monaten oder Geldstrafe von 5 bis 180 Tagessätzen · Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 49 | 0 |
| `stgb-107b-social` | Der Täter erschleicht Wahlunterlagen für die Sozialversicherungswahl durch falsche Angaben. | Eintragung in die Wählerliste durch falsche Angaben erwirkt · Fälschung von Wahlunterlagen: Freiheitsstrafe von 1 Monat bis 6 Monaten oder Geldstrafe von 5 bis 180 Tagessätzen · Der Wählerliste entspricht die Ausstellung der Wahlunterlagen für Urwahlen in der Sozialversicherung · Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 48 | 0 |
| `stgb-107b-heavier` | Die Tat ist in einer anderen Vorschrift mit schwererer Strafe bedroht. | Eintragung in die Wählerliste durch falsche Angaben erwirkt · Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 50 | 0 |
| `stgb-107c-secrecy` | Der Täter fotografiert absichtlich Stimmzettel, um zu erfahren, wie gewählt wurde. | Verletzung des Wahlgeheimnisses: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 50 | 0 |
| `stgb-107c-no-intent` | Der Täter verstößt gegen die Vorschrift, ohne wissen zu wollen, wie gewählt wurde. | Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 51 | 0 |
| `stgb-108-threat` | Der Täter droht einem Wähler mit einem empfindlichen Übel, damit er nicht wählt. | Wählernötigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 50 | 0 |
| `stgb-108-dependence` | Der Arbeitgeber missbraucht die Abhängigkeit seines Angestellten, damit dieser eine Partei wählt. | Wählernötigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 50 | 0 |
| `stgb-108-attempt` | Der Täter setzt zur Wählernötigung an, der Wähler lässt sich nicht beeinflussen. | Der Versuch ist strafbar · Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 50 | 0 |
| `stgb-108-severe` | Die Wählernötigung ist ein besonders schwerer Fall. | Wählernötigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall der Wählernötigung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 49 | 0 |
| `stgb-108-no-pressure` | Der Täter wirbt nur mit Argumenten. | Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 51 | 0 |
| `stgb-108a-deception` | Der Täter täuscht einen Wähler so, dass er sich über den Inhalt seiner Erklärung irrt. | Wählertäuschung: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 50 | 0 |
| `stgb-108a-against-will` | Der Täter erreicht durch Täuschung, dass der Wähler gegen seinen Willen ungültig wählt. | Wählertäuschung: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 50 | 0 |
| `stgb-108a-attempt` | Der Täter setzt zur Täuschung an, der Wähler durchschaut sie. | Der Versuch ist strafbar · Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 50 | 0 |
| `stgb-108a-no-deception` | Der Wähler irrt aus eigenem Versehen. | Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 51 | 0 |
| `stgb-108b-give` | Der Täter bietet einem Wähler Geld, damit er eine bestimmte Partei wählt. | Wählerbestechung (Geben): Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 50 | 0 |
| `stgb-108b-take` | Der Wähler fordert Geld dafür, dass er in einem bestimmten Sinne wählt. | Wählerbestechung (Nehmen): Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 50 | 0 |
| `stgb-108b-no-exchange` | Die Zuwendung steht in keinem Zusammenhang mit der Stimmabgabe. | Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 51 | 0 |
| `stgb-108c-disqualify` | Der Täter der Wahlbehinderung wird zu einer Freiheitsstrafe von sechs Monaten verurteilt. | Wahlbehinderung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Aberkennung der Wählbarkeit und des Wahl- und Stimmrechts möglich (§ 45 Abs. 2 und 5) · Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 49 | 0 |
| `stgb-108c-short` | Die verhängte Freiheitsstrafe beträgt nur fünf Monate. | Wahlbehinderung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 50 | 0 |
| `stgb-108c-unlisted` | Der Täter wird wegen Verletzung des Wahlgeheimnisses zu zwölf Monaten verurteilt. | Verletzung des Wahlgeheimnisses: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen | 50 | 0 |
| `stgb-108e-give` | Ein Unternehmer verspricht einem Landtagsabgeordneten Geld, damit er auf seine Weisung einen Antrag einbringt. | Bestechung eines Mandatsträgers: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 51 | 0 |
| `stgb-108e-take` | Eine Bundestagsabgeordnete lässt sich Geld versprechen und stimmt auf Weisung ab. | Bestechlichkeit eines Mandatsträgers: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 51 | 0 |
| `stgb-108e-less` | Die Bestechlichkeit ist ein minder schwerer Fall. | Bestechlichkeit eines Mandatsträgers: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Minder schwerer Fall der Bestechlichkeit eines Mandatsträgers: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 50 | 0 |
| `stgb-108e-municipal` | Ein Gemeinderat nimmt Geld für ein Abstimmungsverhalten auf Weisung an. | Die genannten Mitglieder stehen den Mitgliedern des Bundes und der Länder gleich · Mitglied einer Volksvertretung einer kommunalen Gebietskörperschaft | 50 | 0 |
| `stgb-108e-european` | Ein Abgeordneter des Europäischen Parlaments erhält Geld für eine Handlung auf Weisung. | Die genannten Mitglieder stehen den Mitgliedern des Bundes und der Länder gleich · Mitglied des Europäischen Parlaments | 50 | 0 |
| `stgb-108e-assembly` | Ein Mitglied der Bundesversammlung nimmt einen Vorteil für sein Votum auf Weisung an. | Die genannten Mitglieder stehen den Mitgliedern des Bundes und der Länder gleich · Mitglied der Bundesversammlung | 50 | 0 |
| `stgb-108e-region` | Ein Mitglied eines unmittelbar gewählten Bezirksgremiums erhält einen Vorteil auf Weisung. | Die genannten Mitglieder stehen den Mitgliedern des Bundes und der Länder gleich · Mitglied eines unmittelbar und allgemein gewählten Gremiums eines Teilgebiets | 50 | 0 |
| `stgb-108e-international` | Ein Mitglied einer parlamentarischen Versammlung einer internationalen Organisation nimmt einen Vorteil auf Weisung an. | Die genannten Mitglieder stehen den Mitgliedern des Bundes und der Länder gleich · Mitglied einer parlamentarischen Versammlung einer internationalen Organisation | 50 | 0 |
| `stgb-108e-foreign` | Ein Abgeordneter eines ausländischen Parlaments erhält einen Vorteil für eine Handlung auf Weisung. | Die genannten Mitglieder stehen den Mitgliedern des Bundes und der Länder gleich · Mitglied eines Gesetzgebungsorgans eines ausländischen Staates | 50 | 0 |
| `stgb-108e-conforming` | Die Annahme steht im Einklang mit den Vorschriften zur Rechtsstellung des Mitglieds. | Kein ungerechtfertigter Vorteil: Annahme im Einklang mit den Vorschriften über die Rechtsstellung des Mitglieds | 51 | 0 |
| `stgb-108e-office` | Der Vorteil ist ein politisches Amt. | Kein ungerechtfertigter Vorteil bei politischem Mandat, politischer Funktion oder zulässiger Parteispende · Kein ungerechtfertigter Vorteil: politisches Mandat oder politische Funktion | 50 | 0 |
| `stgb-108e-donation` | Der Vorteil ist eine nach dem Parteiengesetz zulässige Spende. | Kein ungerechtfertigter Vorteil bei politischem Mandat, politischer Funktion oder zulässiger Parteispende · Kein ungerechtfertigter Vorteil: nach dem Parteiengesetz zulässige Spende | 50 | 0 |
| `stgb-108e-no-instruction` | Der Abgeordnete handelt nicht im Auftrag oder auf Weisung. | — | 52 | 0 |
| `stgb-108e-disqualify` | Ein Abgeordneter wird wegen Bestechlichkeit zu zwölf Monaten verurteilt. | Bestechlichkeit eines Mandatsträgers: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Aberkennung der Wählbarkeit und des Wahl- und Stimmrechts möglich | 50 | 0 |

## Unterschlagung, Haus- und Familiendiebstahl und unbefugter Gebrauch eines Fahrzeugs nach §§ 246, 247, 248b StGB

[Quellenzuordnung](../sources/stgb-packages/embezzlement.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/Embezzlement.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 246 | 3 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 247 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 248b | 4 | 3 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Zueignung, Anvertrautsein, Angehörigeneigenschaft, häusliche Gemeinschaft, Fahrzeugart und der entgegenstehende Wille sind Eingaben.
- Die Subsidiarität ist als Eingabe modelliert ("in anderen Vorschriften mit schwererer Strafe bedroht"); welche Vorschrift schwerer straft, wird nicht geprüft.
- Strafantragsfrist (§ 77b), Antragsberechtigung und die Geringwertigkeit nach § 248a sind nicht Teil des Pakets; § 247 knüpft an eine festgestellte Unterschlagung oder einen festgestellten Diebstahl an.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-246-keeping-found-wallet` | Jan Voss behält eine gefundene fremde Geldbörse samt Inhalt. | Unterschlagung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 4 | 0 |
| `stgb-246-wallet-returned` | Jan Voss steckt die gefundene Geldbörse ein, um sie dem Fundbüro zu bringen. | — | 5 | 0 |
| `stgb-246-entrusted-laptop` | Jan Voss verkauft den ihm geliehenen Laptop. | Unterschlagung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Veruntreuende Unterschlagung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 3 | 0 |
| `stgb-246-attempt` | Jan Voss wird gestellt, bevor er die Sache verkaufen kann. | Versuchte Unterschlagung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 4 | 0 |
| `stgb-246-subsidiary-theft` | Die Zueignung erfolgt durch Wegnahme; der Diebstahl ist schwerer bedroht. | — | 5 | 0 |
| `stgb-247-spouse-theft` | Jan Voss nimmt seiner Ehefrau Schmuck weg. | Die Tat wird nur auf Antrag verfolgt | 4 | 0 |
| `stgb-247-flatmate-embezzlement` | Jan Voss behält das Fahrrad seines Mitbewohners, mit dem er in häuslicher Gemeinschaft lebt. | Unterschlagung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt | 3 | 0 |
| `stgb-247-stranger` | Jan Voss behält das Fahrrad eines Fremden. | Unterschlagung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 4 | 0 |
| `stgb-248b-joyride` | Kim Roth fährt mit dem Auto eines Nachbarn eine Runde und stellt es zurück. | Unbefugter Gebrauch eines Fahrzeugs: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt | 3 | 0 |
| `stgb-248b-theft-intent` | Kim Roth will das Auto behalten; die schwerer bedrohte Tat verdrängt § 248b. | — | 5 | 0 |
| `stgb-248b-bicycle` | Kim Roth nimmt das Fahrrad ihres Bruders ohne Erlaubnis in Gebrauch. | Unbefugter Gebrauch eines Fahrzeugs: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt | 3 | 0 |
| `stgb-248b-tram` | Kim Roth fährt unbefugt eine Straßenbahn, die an Gleise gebunden ist. | — | 5 | 0 |

## Vereiteln der Zwangsvollstreckung, Pfandkehr, Pfandleiher, Wucher, Jagd- und Fischwilderei nach §§ 288 bis 293 StGB

[Quellenzuordnung](../sources/stgb-packages/enforcement-and-poaching.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/EnforcementAndPoaching.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 288 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 289 | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |
| § 290 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 291 | 12 | 11 | 0 | 0 | als vollständig ausgewiesen |
| § 292 | 10 | 10 | 0 | 0 | als vollständig ausgewiesen |
| § 293 | 4 | 4 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Modelliert sind §§ 288 bis 293 StGB vollständig; kein Absatz, Satz und keine Nummer dieser Paragraphen ist übersprungen. Titel der Nachbarnormen: § 294 Strafantrag, § 295 Einziehung, § 296 weggefallen, § 297 Gefährdung von Schiffen, Kraft- und Luftfahrzeugen durch Bannware (nicht modelliert).
- Zwangsvollstreckung, Wegnahme, Berechtigung des Gegners, rechtswidrige Absicht, Zwangslage, Unerfahrenheit, Mangel an Urteilsvermögen, Willensschwäche, Ausbeuten, auffälliges Missverhältnis, Fremdheit des Jagd- und Fischereirechts, Nachtzeit, Schonzeit und weidmännisches Verhalten sind Eingaben und werden nicht hergeleitet; das Missverhältnis wird nicht aus Preisen berechnet. Die Ausbeutungsmerkmale des § 291 sind Alternativen.
- Die Regelbeispiele des § 291 Abs. 2 und § 292 Abs. 2 setzen im Modell die vollendete Grundtat voraus und führen nicht von selbst zum besonders schweren Fall; dieser ist eine eigene Eingabe. Gegenindizien, die die Regelwirkung entkräften, und die Rechtsfolgenwahl im Einzelfall werden nicht entschieden. Der Strafrahmen folgt nur aus der Eingabe des besonders schweren Falles.
- Der Strafantrag nach § 288 Abs. 2 und § 289 Abs. 3 ist als Eingabe modelliert; Antragsberechtigung, Frist und Rücknahme (§§ 77 ff., § 294) werden nicht geprüft. § 292 Abs. 3 ist als Ausnahme für befugte Jagdausübende auf befriedeten Flächen des eigenen Jagdbezirks modelliert; die Befriedung nach § 6a BJagdG wird nicht geprüft. Der Versuch der Pfandkehr (§ 289 Abs. 2) ist als unmittelbares Ansetzen eine Eingabe.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-288-debtor` | Der Schuldner verkauft kurz vor der Pfändung sein Auto an einen Bekannten, um den Gläubiger leerlaufen zu lassen; der Gläubiger stellt Strafantrag. | Vereiteln der Zwangsvollstreckung: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat ist verfolgbar (Strafantrag gestellt) | 30 | 0 |
| `stgb-288-no-threat` | Der Schuldner verkauft sein Auto, ohne dass eine Zwangsvollstreckung droht. | — | 32 | 0 |
| `stgb-288-no-complaint` | Der Gläubiger stellt keinen Strafantrag. | Vereiteln der Zwangsvollstreckung: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 31 | 0 |
| `stgb-289-taking` | Der Schuldner nimmt seine eigene gepfändete Uhr dem Pfandgläubiger heimlich wieder weg; der Pfandgläubiger stellt Antrag. | Pfandkehr: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Pfandkehr ist verfolgbar (Strafantrag gestellt) | 30 | 0 |
| `stgb-289-attempt` | Der Schuldner dringt in das Pfandlager ein, wird aber vor der Wegnahme gestellt. | Der Versuch der Pfandkehr ist strafbar · Die Pfandkehr ist verfolgbar (Strafantrag gestellt) | 30 | 0 |
| `stgb-289-no-holder` | Der Eigentümer nimmt die Sache jemandem weg, der kein Pfand- oder Zurückbehaltungsrecht hat. | — | 32 | 0 |
| `stgb-289-no-complaint` | Der Pfandgläubiger stellt keinen Strafantrag. | Pfandkehr: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 31 | 0 |
| `stgb-290-pawnbroker` | Der öffentliche Pfandleiher fährt mit dem verpfändeten Motorrad selbst durch die Gegend. | Unbefugter Gebrauch von Pfandsachen: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen | 31 | 0 |
| `stgb-290-private` | Der Privatmann leiht sich einen verpfändeten Gegenstand zum eigenen Gebrauch aus. | — | 32 | 0 |
| `stgb-291-housing` | Der Vermieter lässt sich von einem unerfahrenen Zuzügler eine weit überhöhte Miete versprechen. | Ausbeuten einer Zwangslage oder sonstigen Schwäche · Mietwucher: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Wucher: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 29 | 0 |
| `stgb-291-credit` | Der Kreditgeber nutzt die Zwangslage des Kreditnehmers für einen auffällig überhöhten Zins aus. | Ausbeuten einer Zwangslage oder sonstigen Schwäche · Kreditwucher: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Wucher: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 29 | 0 |
| `stgb-291-service` | Der Handwerker verlangt in einer Notlage eine weit überzogene Vergütung für eine Reparatur. | Ausbeuten einer Zwangslage oder sonstigen Schwäche · Leistungswucher: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Wucher: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 29 | 0 |
| `stgb-291-brokerage` | Der Makler lässt sich für die Vermittlung eine auffällig überhöhte Provision versprechen. | Ausbeuten einer Zwangslage oder sonstigen Schwäche · Vermittlungswucher: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Wucher: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 29 | 0 |
| `stgb-291-no-disproportion` | Die Miete ist hoch, steht aber in keinem auffälligen Missverhältnis zur Leistung. | Ausbeuten einer Zwangslage oder sonstigen Schwäche | 31 | 0 |
| `stgb-291-several` | Mehrere wirken zusammen; erst die Summe ihrer Vorteile steht in auffälligem Missverhältnis zu den Gegenleistungen. | Ausbeuten einer Zwangslage oder sonstigen Schwäche · Wucher bei Zusammenwirken mehrerer: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 30 | 0 |
| `stgb-291-severe` | Der Wucherer bringt das Opfer durch die Tat in wirtschaftliche Not. | Ausbeuten einer Zwangslage oder sonstigen Schwäche · Mietwucher: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Wucher: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Wucher, besonders schwerer Fall: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Regelfall des besonders schweren Falles · Regelbeispiel: wirtschaftliche Not | 26 | 0 |
| `stgb-291-commercial` | Der Wucherer handelt gewerbsmäßig. | Ausbeuten einer Zwangslage oder sonstigen Schwäche · Mietwucher: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Wucher: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Wucher, besonders schwerer Fall: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Regelfall des besonders schweren Falles · Regelbeispiel: gewerbsmäßig | 26 | 0 |
| `stgb-291-bill` | Der Wucherer lässt sich die Vorteile durch Wechsel versprechen. | Ausbeuten einer Zwangslage oder sonstigen Schwäche · Mietwucher: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Wucher: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Wucher, besonders schwerer Fall: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Regelfall des besonders schweren Falles · Regelbeispiel: Wechsel | 26 | 0 |
| `stgb-291-severe-no-offence` | Der Täter handelt gewerbsmäßig, doch es fehlt das auffällige Missverhältnis. | Ausbeuten einer Zwangslage oder sonstigen Schwäche | 31 | 0 |
| `stgb-292-game` | Der Wilderer erlegt im fremden Revier einen Rehbock. | Verletzung fremden Jagdrechts ohne Befugnis · Jagdwilderei am Wild: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Jagdwilderei: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 29 | 0 |
| `stgb-292-thing` | Der Wilderer eignet sich im fremden Revier einen Abwurf (Geweih) zu. | Verletzung fremden Jagdrechts ohne Befugnis · Jagdwilderei an jagdrechtlichen Sachen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Jagdwilderei: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 29 | 0 |
| `stgb-292-own-hunter-pacified` | Der Pächter erlegt auf einer befriedeten Fläche seines eigenen Jagdbezirks ein Wildschwein. | Die Absätze 1 und 2 gelten nicht für den befugten Jagdausübenden auf befriedeten Flächen | 31 | 0 |
| `stgb-292-no-right` | Der Jagdberechtigte erlegt Wild im eigenen Revier. | — | 32 | 0 |
| `stgb-292-severe` | Der Täter wildert in der Nacht mit Schlingen. | Verletzung fremden Jagdrechts ohne Befugnis · Jagdwilderei am Wild: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Jagdwilderei: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Jagdwilderei, besonders schwerer Fall: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Regelfall des besonders schweren Falles · Regelbeispiel: Nachtzeit, Schonzeit, Schlingen, nicht weidmännisch | 26 | 0 |
| `stgb-292-commercial` | Der Täter wildert gewerbsmäßig. | Verletzung fremden Jagdrechts ohne Befugnis · Jagdwilderei am Wild: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Jagdwilderei: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Jagdwilderei, besonders schwerer Fall: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Regelfall des besonders schweren Falles · Regelbeispiel: gewerbs- oder gewohnheitsmäßig | 26 | 0 |
| `stgb-292-armed-group` | Drei bewaffnete Täter wildern gemeinschaftlich. | Verletzung fremden Jagdrechts ohne Befugnis · Jagdwilderei am Wild: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Jagdwilderei: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Jagdwilderei, besonders schwerer Fall: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Regelfall des besonders schweren Falles · Regelbeispiel: bewaffnete Gruppe | 26 | 0 |
| `stgb-292-lone-armed` | Ein einzelner bewaffneter Täter wildert; ein Regelbeispiel der Gruppe liegt nicht vor. | Verletzung fremden Jagdrechts ohne Befugnis · Jagdwilderei am Wild: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Jagdwilderei: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 29 | 0 |
| `stgb-293-fishing` | Der Angler fischt ohne Erlaubnis im fremden Fischwasser. | Verletzung fremden Fischereirechts · Fischwilderei durch Fischen: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Fischwilderei: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 29 | 0 |
| `stgb-293-thing` | Der Täter zerstört im fremden Fischwasser eine ausgelegte Reuse. | Verletzung fremden Fischereirechts · Fischwilderei an fischereirechtlichen Sachen: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Fischwilderei: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 29 | 0 |
| `stgb-293-no-right` | Der Fischereiberechtigte fischt im eigenen Gewässer. | — | 32 | 0 |

## Vollstreckungsverjährung nach §§ 79–79b StGB

[Quellenzuordnung](../sources/stgb-packages/enforcement-limitation.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/EnforcementLimitation.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 79 | 9 | 8 | 0 | 0 | Teilinventar |
| § 79a | 1 | 1 | 0 | 0 | Teilinventar |
| § 79b | 1 | 1 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Die Frist läuft ab Rechtskraft in Jahren beziehungsweise Monaten; der letzte Tag ist der Tag vor dem entsprechenden Kalendertag. Ruhenstage nach § 79a werden als Zahl eingegeben und angehängt.
- Maßnahmen (§ 79 Abs. 1 und 4), Sicherungsverwahrung und die Ruhenstatbestände im Einzelnen (§ 79a Nr. 1–3) sind nicht modelliert; § 79 Abs. 5 ist nur für zugleich verhängte Strafen erfasst.
- Ob die Verlängerung nach § 79b vor Fristablauf gerichtlich angeordnet wurde, ist Eingabe.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-79-3-5-fine` | Geldstrafe von 20 Tagessätzen, rechtskräftig am 4. Mai 2020, Stichtag 4. Mai 2023. | Die Strafe darf nicht mehr vollstreckt werden · Die Vollstreckungsverjährung endet mit Ablauf des 2023-05-03 | 1 | 0 |
| `stgb-79-3-3-prison` | Zwei Jahre Freiheitsstrafe, rechtskräftig am 15. Januar 2015, Stichtag 15. Januar 2025. | Die Strafe darf nicht mehr vollstreckt werden · Die Vollstreckungsverjährung endet mit Ablauf des 2025-01-14 | 1 | 0 |
| `stgb-79-last-day` | Am letzten Tag der Frist darf noch vollstreckt werden. | Die Vollstreckungsverjährung endet mit Ablauf des 2025-01-14 | 2 | 0 |
| `stgb-79-2-life` | Lebenslange Freiheitsstrafe. | Die Vollstreckung verjährt nicht | 2 | 0 |
| `stgb-79-5-joint` | Sechs Monate Freiheitsstrafe und 20 Tagessätze zugleich, Stichtag 4. Mai 2024. | Die Vollstreckungsverjährung endet mit Ablauf des 2025-05-03 | 2 | 0 |
| `stgb-79a-suspended` | Die Vollstreckung war 30 Tage aufgeschoben. | Die Vollstreckungsverjährung endet mit Ablauf des 2025-02-13 | 2 | 0 |
| `stgb-79b-extended` | Die Frist wurde verlängert; der Verurteilte ist nicht auslieferbar. | Die Vollstreckungsverjährung endet mit Ablauf des 2030-01-14 | 2 | 0 |
| `stgb-79b-not-abroad` | Die Verlängerung stützt sich auf einen Aufenthalt, der die Auslieferung nicht hindert. | Die Vollstreckungsverjährung endet mit Ablauf des 2025-01-14 | 2 | 0 |
| `stgb-79-3-1-long-prison` | Zwölf Jahre Freiheitsstrafe. | Die Vollstreckungsverjährung endet mit Ablauf des 2040-01-14 | 2 | 0 |
| `stgb-79-3-2-prison` | Acht Jahre Freiheitsstrafe. | Die Vollstreckungsverjährung endet mit Ablauf des 2035-01-14 | 2 | 0 |
| `stgb-79-3-4-fine` | Geldstrafe von 90 Tagessätzen. | Die Vollstreckungsverjährung endet mit Ablauf des 2025-05-03 | 2 | 0 |

## Umweltstraftaten, zweiter Teil: Anlagen, radioaktive und gefährliche Stoffe, Schutzgebiete, besonders schwere Fälle und Freisetzen von Giften nach §§ 327 bis 330a StGB

[Quellenzuordnung](../sources/stgb-packages/environmental-offences-2.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/EnvironmentalOffencesTwo.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 327 | 5 | 5 | 0 | 0 | Teilinventar |
| § 328 | 6 | 6 | 0 | 0 | Teilinventar |
| § 329 | 10 | 10 | 0 | 0 | Teilinventar |
| § 330 | 11 | 11 | 0 | 0 | als vollständig ausgewiesen |
| § 330a | 5 | 5 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Modelliert sind jeweils die Hauptsätze: § 327 Abs. 1 bis 3 (Abs. 1 Nr. 1 und 2 und Abs. 2 Satz 1 Nr. 1 bis 4 als Code der Anlagenart, ohne eigene Nummer-Aussagen), § 328 Abs. 1 bis 6 (die Nr. 1 und 2 des Abs. 1, Nr. 1 bis 4 des Abs. 2 und Nr. 1 und 2 des Abs. 3 als Codes; die einzelnen Handlungsformen sind zu einer Eingabe zusammengefasst), § 329 Abs. 1 bis 6 (Nr. 1 bis 3 des Abs. 2, Nr. 1 bis 8 des Abs. 3 und Nr. 1 und 2 des Abs. 4 als Codes), § 330 Abs. 1 bis 3 und § 330a Abs. 1 bis 5. Übersprungen sind die Einzel-Nummern der §§ 327 bis 329, weshalb diese Paragraphen nicht vollständig sind; unbenannte besonders schwere Fälle nach § 330 Abs. 1 Satz 1 gehen als Eingabe in das Modell ein.
- „Ohne die erforderliche Genehmigung“, „entgegen einer vollziehbaren Untersagung“, die Verletzung verwaltungsrechtlicher Pflichten, Anlagenart, Eignung zur Schädigung, Gefährdung, bedeutende Folge, Gewinnsucht, Gefahr und Tod, minder schwerer Fall und die Verschuldensformen (Vorsatz, Fahrlässigkeit, Leichtfertigkeit) sind Eingaben und werden nicht hergeleitet. Die Begriffe der Fachgesetze (Kernenergie, Immissionsschutz, Abfall, Wasser, Naturschutz) werden nicht definiert; § 330 Abs. 1 Satz 2 bezieht sich auf das Grunddelikt der §§ 324 bis 329 nur als Eingabe, ohne die Tatbestände dieses Pakets oder des Pakets zu §§ 324 bis 326 zu prüfen.
- Die Regelbeispiele des § 330 Abs. 1 Satz 2 werden als Indiz modelliert: ohne Grunddelikt entsteht kein besonders schwerer Fall; eine Widerlegung der Indizwirkung oder ein unbenannter schwerer Fall sind Eingaben. § 330 Abs. 2 tritt zurück, wenn § 330a Abs. 1 bis 3 greift (Eingabe). Der Versuch nach § 328 Abs. 4 schließt Abs. 2 Nr. 4 aus (Abs. 6). Die Strafrahmen stehen als Strafrahmen-Text in den Feststellungen; „nicht unter drei Jahren“ wird als drei bis fünfzehn Jahre abgebildet.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-327-nuclear-no-permit` | Kern betreibt ohne Genehmigung eine kerntechnische Anlage. | Unerlaubtes Betreiben kerntechnischer Anlagen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 4 | 0 |
| `stgb-327-permit` | Kern betreibt die kerntechnische Anlage mit der erforderlichen Genehmigung. | — | 5 | 0 |
| `stgb-327-listed-plant` | Kern betreibt ohne Genehmigung eine Abfallentsorgungsanlage. | Unerlaubtes Betreiben genehmigungsbedürftiger Anlagen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 4 | 0 |
| `stgb-327-ban-enforceable` | Kern betreibt eine genehmigte Anlage weiter, obwohl der Betrieb vollziehbar untersagt ist. | Unerlaubtes Betreiben genehmigungsbedürftiger Anlagen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 4 | 0 |
| `stgb-327-ban-not-enforceable` | Kern betreibt die genehmigte Anlage weiter; die Untersagung ist nicht vollziehbar. | — | 5 | 0 |
| `stgb-327-eu-plant` | Kern betreibt ohne Genehmigung eine Anlage mit gefährlichen Stoffen in Polen, die Leib und Leben außerhalb gefährdet. | Unerlaubtes Betreiben einer Anlage in einem anderen Mitgliedstaat: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 4 | 0 |
| `stgb-327-negligent-nuclear` | Kern ändert aus Unachtsamkeit eine kerntechnische Anlage wesentlich ohne Genehmigung. | Fahrlässige Tat nach Abs. 1: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 4 | 0 |
| `stgb-327-negligent-listed` | Kern betreibt fahrlässig ohne Genehmigung eine Abwasserbehandlungsanlage. | Fahrlässige Tat nach Abs. 2: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 4 | 0 |
| `stgb-328-nuclear-fuel` | Strahl lagert ohne Genehmigung Kernbrennstoffe. | Unerlaubter Umgang mit Kernbrennstoffen oder radioaktiven Stoffen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 5 | 0 |
| `stgb-328-radioactive-suitable` | Strahl führt ohne Genehmigung große Mengen strahlender Stoffe aus, die Tod oder schwere Schäden bewirken können. | Unerlaubter Umgang mit Kernbrennstoffen oder radioaktiven Stoffen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 5 | 0 |
| `stgb-328-radioactive-harmless` | Strahl verwendet ohne Genehmigung eine kleine Menge radioaktiver Stoffe, die nicht zur Schädigung geeignet ist. | — | 6 | 0 |
| `stgb-328-permit` | Strahl verwendet Kernbrennstoffe mit Genehmigung. | — | 6 | 0 |
| `stgb-328-delivery-failure` | Strahl liefert Kernbrennstoffe trotz Ablieferungspflicht nicht unverzüglich ab. | Nichtablieferung, Abgabe an Unberechtigte, nukleare Explosion oder Verleiten: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 5 | 0 |
| `stgb-328-hazardous-plant` | Strahl lagert beim Betrieb einer Anlage unter Pflichtverletzung gefährliche Stoffe und gefährdet das Grundwasser. | Gefährdender Umgang mit Stoffen oder Gütern: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 5 | 0 |
| `stgb-328-no-endangerment` | Strahl verpackt gefährliche Güter pflichtwidrig, es entsteht aber keine Gefährdung. | — | 6 | 0 |
| `stgb-328-attempt` | Strahl setzt zur Beförderung ungenehmigter Kernbrennstoffe an, wird aber vorher gestoppt. | Der Versuch ist strafbar | 5 | 0 |
| `stgb-328-negligent` | Strahl bewahrt aus Nachlässigkeit ohne Genehmigung Kernbrennstoffe auf. | Fahrlässige Tat: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 5 | 0 |
| `stgb-328-incitement` | Strahl verleitet einen anderen zu einer nuklearen Explosion; Versuch und Fahrlässigkeit sind bei Nr. 4 nicht strafbar. | Versuch und Fahrlässigkeit sind bei Abs. 2 Nr. 4 nicht strafbar | 5 | 0 |
| `stgb-329-air-ordinance` | Wald betreibt im Smog-Gebiet eine Anlage entgegen der Rechtsverordnung. | Betreiben von Anlagen im Schutzgebiet entgegen einer Rechtsverordnung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 9 | 0 |
| `stgb-329-air-order` | Wald betreibt im Smog-Gebiet eine Anlage entgegen einer vollziehbaren Anordnung. | Betreiben von Anlagen entgegen einer vollziehbaren Anordnung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 9 | 0 |
| `stgb-329-vehicle` | Wald fährt im Smog-Gebiet mit einem Kraftfahrzeug; Satz 3 nimmt Fahrzeuge aus. | Die Sätze 1 und 2 gelten nicht für Fahrzeuge | 9 | 0 |
| `stgb-329-water-area` | Wald baut im Wasserschutzgebiet gewerblich Kies ab, obwohl es untersagt ist. | Verstoß im Wasser- oder Heilquellenschutzgebiet: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 9 | 0 |
| `stgb-329-public-enterprise` | Wald betreibt in einem öffentlichen Unternehmen im Wasserschutzgebiet verbotswidrig eine Anlage für wassergefährdende Stoffe. | Verstoß im Wasser- oder Heilquellenschutzgebiet: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Auch die Anlage in einem öffentlichen Unternehmen ist betriebliche Anlage | 8 | 0 |
| `stgb-329-private-plant` | Wald betreibt außerhalb von Gewerbe und Unternehmen privat eine Anlage im Wasserschutzgebiet. | — | 10 | 0 |
| `stgb-329-nature-reserve` | Wald rodet im Naturschutzgebiet verbotswidrig Wald und beeinträchtigt den Schutzzweck erheblich. | Verstoß im Naturschutzgebiet oder Nationalpark: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 9 | 0 |
| `stgb-329-nature-trivial` | Wald rodet im Naturschutzgebiet verbotswidrig einen Streifen, der den Schutzzweck nicht erheblich berührt. | — | 10 | 0 |
| `stgb-329-natura-2000` | Wald schädigt unter Pflichtverletzung einen maßgeblichen Lebensraum im Natura 2000-Gebiet erheblich. | Erhebliche Schädigung in einem Natura 2000-Gebiet: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 9 | 0 |
| `stgb-329-negligent-water` | Wald betreibt fahrlässig eine Rohrleitung im Wasserschutzgebiet verbotswidrig. | Fahrlässige Tat nach Abs. 1 oder 2: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 9 | 0 |
| `stgb-329-negligent-nature` | Wald lässt fahrlässig im Naturschutzgebiet Moore entwässern. | Fahrlässige Tat nach Abs. 3: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 9 | 0 |
| `stgb-329-reckless-natura` | Wald schädigt leichtfertig einen Lebensraumtyp im Natura 2000-Gebiet. | Leichtfertige Tat nach Abs. 4: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 9 | 0 |
| `stgb-330-greed` | Gift verunreinigt aus Gewinnsucht vorsätzlich ein Gewässer (§ 324). | Besonders schwerer Fall einer Umweltstraftat: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Ein Regelbeispiel für einen besonders schweren Fall liegt vor · Regelbeispiel: Gewinnsucht | 8 | 0 |
| `stgb-330-irreversible` | Gift verunreinigt vorsätzlich den Boden so, dass der Schaden erst nach Jahrzehnten behebbar ist. | Besonders schwerer Fall einer Umweltstraftat: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Ein Regelbeispiel für einen besonders schweren Fall liegt vor · Regelbeispiel: nicht oder nur schwer behebbare Beeinträchtigung | 8 | 0 |
| `stgb-330-water-supply` | Gift gefährdet durch eine Verunreinigung die öffentliche Wasserversorgung. | Besonders schwerer Fall einer Umweltstraftat: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Ein Regelbeispiel für einen besonders schweren Fall liegt vor · Regelbeispiel: Gefährdung der öffentlichen Wasserversorgung | 8 | 0 |
| `stgb-330-species` | Gift schädigt nachhaltig einen Bestand einer streng geschützten Art. | Besonders schwerer Fall einer Umweltstraftat: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Ein Regelbeispiel für einen besonders schweren Fall liegt vor · Regelbeispiel: nachhaltige Schädigung einer streng geschützten Art | 8 | 0 |
| `stgb-330-no-base-offence` | Gift handelt aus Gewinnsucht, erfüllt aber keinen Tatbestand der §§ 324 bis 329. | — | 11 | 0 |
| `stgb-330-rebutted` | Gift handelt aus Gewinnsucht, die Indizwirkung ist wegen des geringen Gewichts im Einzelfall widerlegt. | Ein Regelbeispiel für einen besonders schweren Fall liegt vor · Regelbeispiel: Gewinnsucht | 9 | 0 |
| `stgb-330-danger` | Gift bringt durch Abfallablagerung einen Menschen in die Gefahr einer schweren Gesundheitsschädigung. | Gefahr oder Tod durch eine Umweltstraftat: Gefahr Freiheitsstrafe von 1 Jahr bis 10 Jahren; Tod Freiheitsstrafe von 3 Jahren bis 15 Jahren · Gefahr des Todes oder einer schweren Gesundheitsschädigung: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 9 | 0 |
| `stgb-330-death` | Gift verursacht durch eine Umweltstraftat den Tod eines Menschen. | Gefahr oder Tod durch eine Umweltstraftat: Gefahr Freiheitsstrafe von 1 Jahr bis 10 Jahren; Tod Freiheitsstrafe von 3 Jahren bis 15 Jahren · Tod eines Menschen verursacht: Freiheitsstrafe von 3 Jahren bis 15 Jahren | 9 | 0 |
| `stgb-330-poison-priority` | Gift bringt Menschen durch Freisetzen von Giften in Lebensgefahr; § 330a geht § 330 Abs. 2 vor. | Abs. 2 tritt hinter § 330a Abs. 1 bis 3 zurück | 10 | 0 |
| `stgb-330-minor-danger` | Gift gefährdet einen Menschen, der Fall ist aber minder schwer. | Gefahr oder Tod durch eine Umweltstraftat: Gefahr Freiheitsstrafe von 1 Jahr bis 10 Jahren; Tod Freiheitsstrafe von 3 Jahren bis 15 Jahren · Gefahr des Todes oder einer schweren Gesundheitsschädigung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Minder schwerer Fall: Gefahr Freiheitsstrafe von 6 Monaten bis 5 Jahren; Tod Freiheitsstrafe von 1 Jahr bis 10 Jahren | 8 | 0 |
| `stgb-330a-poison` | Dampf setzt Giftgas frei und bringt Anwohner in die Gefahr schwerer Gesundheitsschäden. | Schwere Gefährdung durch Freisetzen von Giften: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 4 | 0 |
| `stgb-330a-no-danger` | Dampf setzt giftige Stoffe frei, eine Gefahr für Menschen entsteht nicht. | — | 5 | 0 |
| `stgb-330a-death` | Dampf setzt Gift frei; ein Anwohner stirbt. | Schwere Gefährdung durch Freisetzen von Giften: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Tod eines Menschen verursacht: Freiheitsstrafe von 3 Jahren bis 15 Jahren | 3 | 0 |
| `stgb-330a-minor` | Dampf setzt Gift frei, der Fall ist wegen geringer Dosis minder schwer. | Schwere Gefährdung durch Freisetzen von Giften: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Minder schwerer Fall: Gefahr Freiheitsstrafe von 6 Monaten bis 5 Jahren; Tod Freiheitsstrafe von 1 Jahr bis 10 Jahren | 3 | 0 |
| `stgb-330a-negligent-danger` | Dampf setzt vorsätzlich Stoffe frei, führt die Gefahr aber nur fahrlässig herbei. | Fahrlässig verursachte Gefahr: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 4 | 0 |
| `stgb-330a-reckless` | Dampf handelt leichtfertig und verursacht die Gefahr fahrlässig. | Fahrlässig verursachte Gefahr: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Leichtfertige Handlung und fahrlässige Gefahr: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 3 | 0 |

## Umweltstraftaten: Gewässer-, Boden- und Luftverunreinigung und unerlaubter Umgang mit Abfällen nach §§ 324 bis 326 StGB

[Quellenzuordnung](../sources/stgb-packages/environmental-offences.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/EnvironmentalOffences.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 324 | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |
| § 324a | 5 | 5 | 0 | 0 | als vollständig ausgewiesen |
| § 325 | 10 | 9 | 0 | 0 | als vollständig ausgewiesen |
| § 326 | 12 | 11 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Modelliert sind § 324 Abs. 1 bis 3, § 324a Abs. 1 (Satz 1 mit Nr. 1 und 2) bis 3, § 325 Abs. 1 bis 7 (Abs. 6 mit Nr. 1 und 2 als Code 1/2) und von § 326 Abs. 1 Satz 1 (die Abfallarten Nr. 1 bis 4 als Code 1 bis 4), Abs. 2 bis 6. Übersprungen sind die Buchstaben a und b der Nr. 4 in § 326 Abs. 1 (nachhaltige Verunreinigung von Gewässer, Luft oder Boden gegenüber Gefährdung eines Tier- oder Pflanzenbestands) und die einzelnen Handlungsformen (Sammeln, Befördern, Behandeln usw.), die zu einer Eingabe zusammengefasst sind; § 326 ist deshalb nicht vollständig. Unterlassungstäterschaft (§ 13) und die Einziehung nach § 330 werden nicht geprüft.
- „Unbefugt“ (behördliche Erlaubnis, Genehmigung, Einwilligung), „unter Verletzung verwaltungsrechtlicher Pflichten“, Verunreinigung oder nachteilige Veränderung, Eignung zur Schädigung, bedeutender Umfang, Betriebsgelände, Anlage, Schadstoffeigenschaft, Abfallart, geringe Menge und die Verschuldensformen (Vorsatz, Fahrlässigkeit, Leichtfertigkeit) sind Eingaben und werden nicht hergeleitet. Gewässer, Boden und Abfall werden nicht definiert.
- Der Versuch ist für Täter ohne Befugnis modelliert, deren Tat sonst nicht vollendet ist; § 326 Abs. 6 (offensichtlich ausgeschlossene schädliche Einwirkungen wegen geringer Menge) schließt im Modell die Strafbarkeit nach Abs. 1 und 2 und den Versuch aus, nicht Abs. 3. § 325 Abs. 3 ist subsidiär zu Abs. 2 (Tatbestandsseite). Abs. 7 wird als Ausschluss des Abs. 1 (auch für Abs. 4) modelliert. Rechtsfolgen sind als Strafrahmen im Text der Feststellung abgebildet.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-324-pollution` | Brandt leitet Altöl in den Dorfbach; das Wasser wird verunreinigt. | Gewässerverunreinigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 2 | 0 |
| `stgb-324-permit` | Brandt leitet gereinigtes Abwasser mit wasserrechtlicher Erlaubnis ein; er handelt nicht unbefugt. | — | 3 | 0 |
| `stgb-324-no-change` | Brandt entnimmt dem Teich Wasser; Eigenschaften des Gewässers ändern sich nicht nachteilig. | — | 3 | 0 |
| `stgb-324-negligent` | Brandt lässt aus Unachtsamkeit Diesel aus einem Tank in den Teich laufen. | Fahrlässige Gewässerverunreinigung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 2 | 0 |
| `stgb-324-attempt` | Brandt beginnt, Chemikalien in den Bach zu kippen, wird aber gestoppt, bevor etwas ins Wasser gelangt. | Der Versuch der Gewässerverunreinigung ist strafbar | 2 | 0 |
| `stgb-324a-soil-contamination` | Die Agrar GmbH lässt unter Verstoß gegen Auflagen Pflanzenschutzmittel versickern, die das Grundwasser schädigen können und den Boden großflächig verunreinigen. | Bodenverunreinigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Der Boden wird in einer zur Schädigung geeigneten Weise verunreinigt · Der Boden wird in bedeutendem Umfang verunreinigt | 2 | 0 |
| `stgb-324a-no-breach` | Weiss bringt Material mit behördlicher Genehmigung und ohne Pflichtverletzung in den Boden ein. | — | 5 | 0 |
| `stgb-324a-attempt` | Weiss setzt zum Ausbringen verbotener Stoffe an, das Vorhaben scheitert vor dem Einbringen. | Der Versuch der Bodenverunreinigung ist strafbar | 4 | 0 |
| `stgb-324a-negligent` | Weiss lässt aus Nachlässigkeit Gülle in bedeutendem Umfang in den Boden eindringen. | Fahrlässige Bodenverunreinigung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 4 | 0 |
| `stgb-325-plant-emission` | Lang betreibt eine Anlage und stößt unter Verstoß gegen Auflagen Dämpfe aus, die Anwohner außerhalb des Werksgeländes gefährden. | Luftverunreinigung beim Betrieb einer Anlage: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 9 | 0 |
| `stgb-325-attempt` | Lang setzt zum unzulässigen Betrieb der Anlage an; es kommt noch nicht zu Luftveränderungen. | Der Versuch nach Abs. 1 ist strafbar | 9 | 0 |
| `stgb-325-site-emission` | Lang setzt in bedeutendem Umfang gesundheitsschädliche Schadstoffe außerhalb des Betriebsgeländes frei. | Freisetzen von Schadstoffen außerhalb des Betriebsgeländes: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Der Stoff ist ein Schadstoff · Der Stoff ist geeignet, Gesundheit, Tiere, Pflanzen oder Sachen zu schädigen | 7 | 0 |
| `stgb-325-no-plant` | Lang verbrennt außerhalb einer Anlage unter Verstoß gegen Pflichten in bedeutendem Umfang Schadstoffe; § 325 Abs. 3 greift, Abs. 1 und 2 nicht. | Freisetzen von Schadstoffen in die Luft: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Der Stoff ist ein Schadstoff · Der Stoff ist geeignet, nachhaltig Gewässer, Luft oder Boden zu verunreinigen | 7 | 0 |
| `stgb-325-no-breach` | Lang hält die behördlichen Auflagen ein; trotz Emissionen fehlt die Verletzung verwaltungsrechtlicher Pflichten. | — | 10 | 0 |
| `stgb-325-negligent` | Lang lässt aus Unachtsamkeit Filter ausfallen; die Anlage emittiert geeignete Stoffe. | Fahrlässige Tat nach Abs. 1 oder 2: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 9 | 0 |
| `stgb-325-reckless` | Lang verbrennt leichtfertig außerhalb einer Anlage Abfall, der Schadstoffe in bedeutendem Umfang freisetzt. | Leichtfertige Tat nach Abs. 3: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Der Stoff ist ein Schadstoff · Der Stoff ist geeignet, nachhaltig Gewässer, Luft oder Boden zu verunreinigen | 7 | 0 |
| `stgb-325-vehicle` | Der Lkw eines Spediteurs stößt Abgase aus; Abs. 7 nimmt Kraftfahrzeuge von Abs. 1 aus. | Abs. 1 gilt nicht für Fahrzeuge | 9 | 0 |
| `stgb-326-toxic-waste` | Roth lagert giftige Abfälle auf einem Waldgrundstück ohne zugelassene Anlage. | Unerlaubter Umgang mit gefährlichen Abfällen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Umgang außerhalb einer zugelassenen Anlage oder unter wesentlicher Abweichung vom Verfahren · Giftige oder krankheitserregende Abfälle | 9 | 0 |
| `stgb-326-carcinogenic` | Roth entsorgt krebserzeugende Abfälle abweichend vom zugelassenen Verfahren. | Unerlaubter Umgang mit gefährlichen Abfällen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Umgang außerhalb einer zugelassenen Anlage oder unter wesentlicher Abweichung vom Verfahren · Krebserzeugende, fortpflanzungsgefährdende oder erbgutverändernde Abfälle | 9 | 0 |
| `stgb-326-explosive` | Roth lagert explosionsgefährliche Abfälle in einer Scheune. | Unerlaubter Umgang mit gefährlichen Abfällen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Umgang außerhalb einer zugelassenen Anlage oder unter wesentlicher Abweichung vom Verfahren · Explosionsgefährliche, selbstentzündliche oder radioaktive Abfälle | 9 | 0 |
| `stgb-326-environmental-volume` | Roth kippt große Mengen Bauschutt mit Schadstoffen, die den Boden nachhaltig verunreinigen können, in einen Steinbruch. | Unerlaubter Umgang mit gefährlichen Abfällen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Umgang außerhalb einer zugelassenen Anlage oder unter wesentlicher Abweichung vom Verfahren · Nach Art, Beschaffenheit oder Menge umweltgefährdende Abfälle | 9 | 0 |
| `stgb-326-permit` | Roth lagert die Abfälle mit behördlicher Genehmigung und handelt damit nicht unbefugt. | — | 12 | 0 |
| `stgb-326-small-quantity` | Roth entsorgt eine kleine Menge Abfall, bei der schädliche Einwirkungen offensichtlich ausgeschlossen sind; § 326 Abs. 6. | Die Tat ist wegen der geringen Menge nicht strafbar | 11 | 0 |
| `stgb-326-shipment` | Roth verbringt verbotswidrig giftige Abfälle ins Ausland. | Verbringen von Abfällen entgegen Verbot oder ohne Genehmigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 11 | 0 |
| `stgb-326-radioactive` | Roth liefert radioaktive Abfälle pflichtwidrig nicht ab. | Nichtabliefern radioaktiver Abfälle: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 11 | 0 |
| `stgb-326-attempt` | Roth setzt zum Ablagern giftiger Abfälle an, wird aber vorher aufgehalten. | Der Versuch nach Abs. 1 oder 2 ist strafbar | 11 | 0 |
| `stgb-326-negligent` | Roth lagert fahrlässig giftige Abfälle außerhalb einer Anlage und liefert radioaktive Abfälle fahrlässig nicht ab. | Fahrlässige Tat nach Abs. 1 oder 2: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Fahrlässige Tat nach Abs. 3: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen | 10 | 0 |

## Erpressung, räuberische Erpressung und Hehlerei nach §§ 253, 255, 259 StGB

[Quellenzuordnung](../sources/stgb-packages/extortion.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/Extortion.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 253 | 5 | 4 | 0 | 0 | als vollständig ausgewiesen |
| § 255 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 259 | 3 | 2 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Gewalt, Drohung, empfindliches Übel, Vermögensnachteil, Bereicherungsabsicht, Verwerflichkeit, Gewerbsmäßigkeit und Bandenmitgliedschaft sind Eingaben; die Verwerflichkeit nach § 253 Abs. 2 wird nicht anhand von Fallgruppen geprüft.
- § 255 verweist auf den Strafrahmen des Räubers: modelliert sind § 249 Abs. 1 und bei minder schwerem Fall Abs. 2 (Robbery.basicRange, Robbery.lessSevereRange); Qualifikationen nach §§ 250, 251 und die Strafzumessung im Einzelnen sind nicht Teil des Pakets. Ein besonders schwerer Fall nach § 253 Abs. 4 ist nur für § 253 geführt.
- Bei § 259 sind die Vortat, ihr Vermögensbezug, die Tathandlungen und die Bereicherungsabsicht Eingaben; die Antragserfordernisse der §§ 247 und 248a sind als Antragsdelikt mit der Ausnahme des besonderen öffentlichen Interesses bei Geringwertigkeit geführt, Verwandtschaftsverhältnisse nicht weiter geprüft. Die Strafbarkeit des Versuchs ist über das Entfallen von Tatvollendung und Taterfolg abgebildet.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-253-threat` | Der Täter droht, intime Fotos zu veröffentlichen, wenn das Opfer nicht 5.000 Euro zahlt. | Erpressung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 2 | 0 |
| `stgb-253-not-reprehensible` | Der Mieter droht mit Strafanzeige, um die Rückzahlung einer zu Unrecht einbehaltenen Kaution zu erreichen; die Drohung ist nicht verwerflich. | — | 3 | 0 |
| `stgb-253-no-enrichment` | Der Täter erzwingt eine Zahlung, die ihm zusteht; eine Bereicherung zu Unrecht fehlt. | — | 3 | 0 |
| `stgb-253-attempt` | Das Opfer lässt sich vom Drohbrief nicht beeindrucken und zahlt nicht. | Versuchte Erpressung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 2 | 0 |
| `stgb-253-4-commercial` | Der Täter erpresst fortlaufend mehrere Ladenbesitzer, um sich eine dauerhafte Einnahmequelle zu verschaffen. | Erpressung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall der Erpressung: Freiheitsstrafe von 1 Jahr bis 15 Jahren | 1 | 0 |
| `stgb-253-4-rebutted` | Ein Gewerbetreibender erpresst einmal einen Bekannten; die Umstände entkräften die Regelwirkung. | Erpressung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 2 | 0 |
| `stgb-255-violence` | Der Täter prügelt auf das Opfer ein, bis es die Geheimzahl der Karte herausgibt und er Geld abhebt. | Erpressung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Räuberische Erpressung, gleich einem Räuber zu bestrafen: Freiheitsstrafe von 1 Jahr bis 15 Jahren | 1 | 0 |
| `stgb-255-threat-to-life` | Der Täter droht, das Opfer zu erschießen, wenn es nicht zahlt. | Erpressung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Räuberische Erpressung, gleich einem Räuber zu bestrafen: Freiheitsstrafe von 1 Jahr bis 15 Jahren | 1 | 0 |
| `stgb-255-only-253` | Der Täter droht nur mit der Veröffentlichung von Fotos; Gefahr für Leib oder Leben besteht nicht. | Erpressung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 2 | 0 |
| `stgb-255-less-severe` | Ein Jugendlicher schlägt einen Mitschüler leicht und erpresst so zehn Euro, minder schwerer Fall. | Erpressung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Räuberische Erpressung, gleich einem Räuber zu bestrafen: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 1 | 0 |
| `stgb-259-buys` | Der Händler kauft ein Autoradio, das er als gestohlen erkennt. | Hehlerei: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 1 | 0 |
| `stgb-259-sells` | Der Täter verkauft für den Dieb gestohlene Fahrräder weiter. | Hehlerei: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 1 | 0 |
| `stgb-259-no-enrichment` | Der Täter nimmt gestohlenes Gut an, um es dem Eigentümer zurückzugeben. | — | 2 | 0 |
| `stgb-259-not-property-offence` | Der Täter kauft eine Waffe, die der Verkäufer unerlaubt besaß; eine Tat gegen fremdes Vermögen liegt nicht vor. | — | 2 | 0 |
| `stgb-259-attempt` | Der Käufer wird festgenommen, bevor er die Ware übernimmt. | Versuchte Hehlerei: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 1 | 0 |
| `stgb-259-relative` | Der Sohn kauft von seinem diebischen Bruder Waren, die dem gemeinsamen Vater gehören. | Hehlerei: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt | 0 | 0 |
| `stgb-259-petty` | Der Täter kauft eine gestohlene Schachtel Zigaretten, die Staatsanwaltschaft sieht kein öffentliches Interesse. | Hehlerei: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt | 0 | 0 |

## Nichtanzeige geplanter Straftaten und Straflosigkeit nach §§ 138, 139 StGB

[Quellenzuordnung](../sources/stgb-packages/failure-to-report.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/FailureToReport.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 138 | 5 | 2 | 0 | 0 | Teilinventar |
| § 139 | 8 | 4 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Modelliert sind § 138 Abs. 1 Satz 1 (Nr. 5 und 7 mit eigenen Aussagen, die übrigen Nummern 2, 3, 4, 6 und 8 nur als Eingabe über die Zugehörigkeit zum Katalog), § 138 Abs. 2 Satz 1 und Abs. 3 sowie § 139 Abs. 1 bis 4; Nr. 1 ist weggefallen, § 138 Abs. 2 Satz 2 (§ 129b) und die Nummern 2 und 3 des § 139 Abs. 3 sind nur als Eingabe abgebildet.
- Ob die geplante Tat die Merkmale der Katalogtat erfüllt, ist Eingabe; Vorhaben, glaubhaftes Erfahren, der noch mögliche Abwendungszeitpunkt und die Rechtzeitigkeit beziehungsweise Unverzüglichkeit der Anzeige sind Tatsachen, die der Anwender feststellt.
- Abs. 1 und 2 verlangen Vorsatz, Abs. 3 Leichtfertigkeit ohne Vorsatz; Vorsatz und Leichtfertigkeit werden nicht aus Umständen hergeleitet. Die Strafrahmen werden angegeben, aber nicht verrechnet; die Ermessensentscheidung über das Absehen von Strafe (§ 139 Abs. 1) ist nicht modelliert, nur ihre Voraussetzung (keine versuchte Tat).
- Angehörigeneigenschaft (§ 11 Abs. 1 Nr. 1) und Berufsgeheimnisträger sind Eingaben. § 139 Abs. 3 Satz 2 und 3 werden so modelliert, dass die Ausnahmen der Nummern 1 bis 3 gelten, ein ernsthaftes Bemühen aber nicht verlangt wird; die Ausnahmen gelten auch für die Gehilfen des Satzes 3.
- Das Hinaufsetzen des Bemühens bei Abs. 4 Satz 2 und Abs. 3 Satz 1 verwendet dieselbe Eingabe des ernsthaften Bemühens; Teilnahme am Vorhaben, Konkurrenzen und die Beschränkung des Katalogs auf die in Bezug genommenen Absätze der Einzeltatbestände werden nicht geprüft.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-138-1-homicide` | Anton erfährt von einem geplanten Mord, solange er noch zu verhindern ist, und zeigt nichts an. | Nichtanzeige einer geplanten Katalogtat: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Nichtanzeige eines geplanten Mordes oder Totschlags · Absehen von Strafe nach § 139 Abs. 1 ist möglich | 10 | 0 |
| `stgb-138-1-robbery` | Anton erfährt von einem geplanten Raubüberfall und schweigt. | Nichtanzeige einer geplanten Katalogtat: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Nichtanzeige eines geplanten Raubes oder einer räuberischen Erpressung · Absehen von Strafe nach § 139 Abs. 1 ist möglich | 10 | 0 |
| `stgb-138-1-arson` | Anton erfährt von einer geplanten Brandstiftung an einem bewohnten Haus und schweigt. | Nichtanzeige einer geplanten Katalogtat: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Absehen von Strafe nach § 139 Abs. 1 ist möglich | 11 | 0 |
| `stgb-138-1-too-late` | Anton erfährt vom Mord erst, als die Tat vollendet und nicht mehr abzuwenden ist. | — | 13 | 0 |
| `stgb-138-1-reported` | Anton erstattet rechtzeitig Anzeige bei der Polizei. | — | 13 | 0 |
| `stgb-138-1-unlisted` | Anton erfährt von einem geplanten Ladendiebstahl, der nicht im Katalog steht. | — | 13 | 0 |
| `stgb-138-2-terror` | Anton erfährt vom Vorhaben einer terroristischen Vereinigung und zeigt es nicht unverzüglich an. | Nichtanzeige einer geplanten Tat nach § 89a oder § 129a: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Absehen von Strafe nach § 139 Abs. 1 ist möglich | 11 | 0 |
| `stgb-138-3-reckless` | Anton ignoriert grob unachtsam alle Hinweise auf einen geplanten Raub und zeigt nichts an. | Leichtfertige Nichtanzeige: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Absehen von Strafe nach § 139 Abs. 1 ist möglich | 11 | 0 |
| `stgb-139-1-not-attempted` | Der geplante Mord wird nicht einmal versucht; von Strafe kann abgesehen werden. | Nichtanzeige einer geplanten Katalogtat: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Nichtanzeige eines geplanten Mordes oder Totschlags · Absehen von Strafe nach § 139 Abs. 1 ist möglich | 10 | 0 |
| `stgb-139-1-attempted` | Der Mord wird versucht; Absehen von Strafe nach Abs. 1 scheidet aus. | Nichtanzeige einer geplanten Katalogtat: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Nichtanzeige eines geplanten Mordes oder Totschlags | 11 | 0 |
| `stgb-139-2-clergy` | Dem Pfarrer wurde der Mordplan in der Seelsorge anvertraut. | Keine Anzeigepflicht des Geistlichen für Anvertrautes | 12 | 0 |
| `stgb-139-3-relative-robbery` | Antons Bruder plant einen Raub; Anton redet ihm ernsthaft ins Gewissen und schweigt. | Straffrei: Angehöriger angezeigt hätte werden müssen, Bemühen ernsthaft, keine Ausnahme | 12 | 0 |
| `stgb-139-3-relative-murder` | Antons Bruder plant einen Mord; die Ausnahme nach Abs. 3 Nr. 1 greift trotz Bemühens. | Nichtanzeige einer geplanten Katalogtat: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Nichtanzeige eines geplanten Mordes oder Totschlags · Absehen von Strafe nach § 139 Abs. 1 ist möglich · Straffreiheit entfällt: Ausnahmetat nach § 139 Abs. 3 Nr. 1 bis 3 | 9 | 0 |
| `stgb-139-3-relative-no-effort` | Antons Bruder plant einen Raub; Anton unternimmt nichts. | Nichtanzeige einer geplanten Katalogtat: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Nichtanzeige eines geplanten Raubes oder einer räuberischen Erpressung · Absehen von Strafe nach § 139 Abs. 1 ist möglich | 10 | 0 |
| `stgb-139-3-lawyer` | Der Rechtsanwalt erfährt vom Raubplan seines Mandanten im Mandat. | Keine Anzeigepflicht des Berufsgeheimnisträgers für Anvertrautes | 12 | 0 |
| `stgb-139-3-assistant` | Die Praxishelferin erfährt beruflich vom Raubplan eines Patienten. | Keine Mitteilungspflicht des berufsmäßigen Gehilfen | 12 | 0 |
| `stgb-139-4-prevented` | Anton verhindert den Raub, indem er das Opfer warnt und das Tatwerkzeug versteckt. | Straffrei: Tat auf andere Weise als durch Anzeige abgewendet | 12 | 0 |
| `stgb-139-4-no-help-effort` | Der Mord unterbleibt von selbst; Anton hatte sich ernsthaft um Abwendung bemüht. | Straffrei: Tat unterbleibt ohne Zutun, ernsthaftes Bemühen genügt | 12 | 0 |
| `stgb-139-4-no-help-no-effort` | Der Mord unterbleibt von selbst; Anton hatte sich nicht bemüht. | Nichtanzeige einer geplanten Katalogtat: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Nichtanzeige eines geplanten Mordes oder Totschlags · Absehen von Strafe nach § 139 Abs. 1 ist möglich | 10 | 0 |

## Unterlassene Hilfeleistung und Behinderung von hilfeleistenden Personen nach § 323c StGB

[Quellenzuordnung](../sources/stgb-packages/failure-to-rescue.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/FailureToRescue.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 323c | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Modelliert sind § 323c Abs. 1 und 2 mit dem Strafrahmen bis zu einem Jahr oder Geldstrafe.
- Unglücksfall, gemeine Gefahr oder Not, Erforderlichkeit, eigene Gefahr, andere wichtige Pflichten und Zumutbarkeit sind Eingaben und werden nicht ausgelegt.
- Das Verhältnis zu Unterlassungsdelikten mit Garantenstellung (§ 13) ist nicht modelliert.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-323c-passerby` | Uwe Hahn fährt an einem Verletzten am Straßenrand vorbei, ohne anzuhalten oder einen Notruf abzusetzen. | Unterlassene Hilfeleistung: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen | 1 | 0 |
| `stgb-323c-calls-ambulance` | Uwe Hahn hält an und ruft den Rettungsdienst. | — | 2 | 0 |
| `stgb-323c-own-danger` | Ein Nichtschwimmer springt nicht in den reißenden Fluss, um einen Ertrinkenden zu retten. | — | 2 | 0 |
| `stgb-323c-other-duty` | Die Notärztin fährt an einem Leichtverletzten vorbei, weil sie zu einem Herzstillstand gerufen ist. | — | 2 | 0 |
| `stgb-323c-help-already-given` | Mehrere Rettungskräfte versorgen den Verletzten bereits; weitere Hilfe ist nicht erforderlich. | — | 2 | 0 |
| `stgb-323c-2-gawker` | Lea Kurz filmt den Unfall und versperrt den Sanitätern den Weg. | Behinderung von hilfeleistenden Personen: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen | 1 | 0 |
| `stgb-323c-2-no-obstruction` | Lea Kurz steht abseits und lässt die Sanitäter durch. | — | 2 | 0 |

## Vortäuschen einer Straftat nach § 145d StGB

[Quellenzuordnung](../sources/stgb-packages/false-report.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/FalseReport.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 145d | 4 | 4 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Modelliert sind § 145d Abs. 1 bis 4 mit Subsidiarität zu §§ 164, 258, 258a.
- Die Kataloge des § 126 Abs. 1 und des § 46b Abs. 1 Satz 1 Nr. 2 sowie der Nebengesetze werden nicht aufgeschlüsselt; die Zugehörigkeit ist eine Eingabe.
- Wissen, Täuschungsinhalt und Milderungsabsicht werden festgestellt, nicht ausgelegt.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-145d-fake-theft` | Mia Brandt zeigt einen Diebstahl ihres Fahrrads an, das sie selbst verkauft hat. | Vortäuschen einer Straftat: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 2 | 0 |
| `stgb-145d-honest-mistake` | Mia Brandt hält das Fahrrad irrtümlich für gestohlen. | — | 3 | 0 |
| `stgb-145d-bomb-threat` | Ein Anrufer meldet der Polizei wahrheitswidrig einen bevorstehenden Anschlag. | Vortäuschen einer Straftat: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 2 | 0 |
| `stgb-145d-false-accusation` | Mia Brandt bezichtigt einen bestimmten Nachbarn des Diebstahls; § 164 geht vor. | — | 3 | 0 |
| `stgb-145d-2-participant` | Ole Wirth beschreibt der Polizei einen erfundenen Täter für einen Einbruch, den ein Unbekannter beging. | Täuschung über Beteiligte: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 2 | 0 |
| `stgb-145d-3-leniency` | Ein Angeklagter erfindet einen Mittäter, um als Kronzeuge eine Strafmilderung zu erhalten. | Täuschung über Beteiligte: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Vortäuschen, um eine Strafmilderung zu erlangen: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 1 | 0 |
| `stgb-145d-3-catalogue` | Ein Beschuldigter meldet wahrheitswidrig ein bevorstehendes Drogengeschäft, um nach § 31 BtMG milder bestraft zu werden. | Vortäuschen, um eine Strafmilderung zu erlangen: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 2 | 0 |
| `stgb-145d-4-less-severe` | Wie zuvor, aber die Falschangabe wird sofort richtiggestellt; minder schwerer Fall. | Vortäuschen, um eine Strafmilderung zu erlangen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 2 | 0 |

## Eidesgleiche Bekräftigungen, Aussagenotstand, Berichtigung, Versuch der Anstiftung, Verleitung zur Falschaussage, internationale Gerichte und Untersuchungsausschüsse, falsche Verdächtigung und Bekanntgabe der Verurteilung nach §§ 155 bis 165 StGB

[Quellenzuordnung](../sources/stgb-packages/false-statements.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/FalseStatements.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 155 | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |
| § 157 | 5 | 5 | 0 | 0 | als vollständig ausgewiesen |
| § 158 | 8 | 8 | 0 | 0 | als vollständig ausgewiesen |
| § 159 | 4 | 4 | 0 | 0 | als vollständig ausgewiesen |
| § 160 | 5 | 5 | 0 | 0 | als vollständig ausgewiesen |
| § 162 | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |
| § 164 | 11 | 11 | 0 | 0 | als vollständig ausgewiesen |
| § 165 | 3 | 3 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Modelliert sind §§ 155, 157, 158, 159, 160, 162, 164 und 165 StGB (die §§ 153, 154, 156 und 161 liegen im Paket perjury-offences); § 163 ist weggefallen und trägt keinen Normtext. In den §§ 155 bis 164 ist kein Absatz, Satz und keine Nummer übersprungen. § 165 ist nicht vollständig: Absatz 1 Satz 3 (Verweisung auf § 77 Abs. 2 bis 4) und Absatz 2 (Verweisung auf § 200 Abs. 2) tragen keinen eigenen Befund, weil sie nur auf Vorschriften verweisen, die hier nicht modelliert sind.
- Zuständige Stelle und Zeugen- oder Sachverständigenstellung, Vorsatz, die objektive Falschheit der Angabe, die Schuld an der Grundtat (Meineid, falsche uneidliche Aussage, falsche Versicherung an Eides Statt), der Zweck des Aussagenotstands, die Eidesmündigkeit, Berichtigung, ihr Ort, ihre Verwertbarkeit, ein Nachteil für andere, Anzeige und Untersuchung, die Art des Gerichts, die Stelle und die Behauptung der falschen Verdächtigung (Wissentlichkeit, Absicht, Eignung), Verbreiten, Verurteilung und Antrag sind Eingaben mit Voreinstellung unbekannt und werden nicht hergeleitet; eine unbekannte Eingabe stellt nie einen Befund fest. Schuld wird nirgends geprüft.
- Kann-Vorschriften (§ 157 Abs. 1 und 2, § 158 Abs. 1) prüfen nur die Voraussetzungen; der Befund nennt die Milderung nach § 49 Abs. 2 (Mitigation.discretionary) und das Absehen von Strafe, nicht die Ermessensausübung. Der Strafrahmen der Grundtat ist eine Eingabe des Falls (`range`, Voreinstellung § 153: 3 Monate bis 5 Jahre; § 154: 1 bis 15 Jahre; § 156: bis 3 Jahre oder Geldstrafe). Das Absehen von Strafe nach § 157 Abs. 1 gilt nur bei uneidlicher Aussage; bei Meineid ist der Befund `s157W` nicht festgestellt. § 159 verweist auf § 30 Abs. 1: Strafe als Versuch, Milderung nach § 49 Abs. 1 (Mitigation.mandatory); die Rücktrittsregeln des § 31 Abs. 1 Nr. 1 und Abs. 2 sind als Eingaben (freiwilliges Aufgeben, Unterbleiben ohne Zutun, ernsthaftes Bemühen) geführt.
- § 158 Abs. 2 gilt als abschließende Aufzählung der Verspätungsgründe; Rechtzeitigkeit ist nur dann festgestellt, wenn keiner der drei Gründe festgestellt unzutreffend ist, also nicht bei unbekanntem Grund. § 158 Abs. 3 ist als Voraussetzung für die Wirksamkeit der Berichtigung gelesen (Berichtigung bei der empfangenden oder prüfenden Stelle oder bei Gericht, Staatsanwalt oder Polizei). § 160 setzt als Modellannahme (herrschende Meinung) voraus, dass der andere die falsche Angabe tatsächlich ableistet, aber selbst ohne Vorsatz handelt; sonst liegt Anstiftung vor. § 159 setzt voraus, dass die Anstiftung scheitert; gelingt sie, ist es keine Versuchsanstiftung.
- § 162 ist als Erstreckung der Anwendbarkeit gelesen: Der Befund stellt fest, dass der Verfahrensrahmen (internationales Gericht beziehungsweise Untersuchungsausschuss) die Anwendung der genannten Vorschriften eröffnet, nicht dass die Tat nach ihnen strafbar ist. Für Untersuchungsausschüsse verlangt der Befund zusätzlich eine uneidliche Aussage. § 164 Abs. 1 und 2 sind als Vorsatztaten mit Wissentlichkeit und Absicht gelesen; Abs. 3 verlangt eine Tat nach Abs. 1 oder 2 und den Zweck der Strafmilderung oder des Absehens von Strafe, der minder schwere Fall ist Eingabe. Strafrahmen stehen nur als Text im Befund (Mitigation.Range). § 165 setzt eine Tat nach § 164, öffentliche Begehung oder Verbreiten und eine Verurteilung voraus; die Anordnung ist eine Muss-Vorschrift, der Befund stellt sie fest, wenn der Antrag des Verletzten oder seiner Angehörigen vorliegt.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-155-affirmation` | Der Zeuge bekräftigt, statt zu schwören. | Dem Eid gleichgestellt · Die den Eid ersetzende Bekräftigung steht dem Eid gleich | 0 | 40 |
| `stgb-155-earlier-oath` | Der Zeuge beruft sich auf seinen früheren Eid. | Dem Eid gleichgestellt · Die Berufung auf einen früheren Eid oder eine frühere Bekräftigung steht dem Eid gleich | 0 | 40 |
| `stgb-155-neither` | Der Zeuge schwört weder, bekräftigt noch beruft er sich auf einen früheren Eid. | — | 3 | 39 |
| `stgb-157-relative` | Der Zeuge sagt uneidlich falsch aus, um einen Angehörigen vor Strafe zu bewahren. | Zeuge oder Sachverständiger hat sich eines Meineids oder einer falschen uneidlichen Aussage schuldig gemacht · Milderung nach Ermessen möglich: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Milderung oder Absehen von Strafe möglich: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen oder Absehen von Strafe · Zweck, von einem Angehörigen oder von sich selbst Strafe oder Maßregel abzuwenden | 0 | 38 |
| `stgb-157-perjury` | Der Zeuge begeht einen Meineid, um sich selbst zu schützen. | Zeuge oder Sachverständiger hat sich eines Meineids oder einer falschen uneidlichen Aussage schuldig gemacht · Milderung nach Ermessen möglich: Freiheitsstrafe von 1 Monat bis 15 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Zweck, von einem Angehörigen oder von sich selbst Strafe oder Maßregel abzuwenden | 1 | 38 |
| `stgb-157-no-purpose` | Der Zeuge lügt aus anderem Grund. | Zeuge oder Sachverständiger hat sich eines Meineids oder einer falschen uneidlichen Aussage schuldig gemacht | 3 | 38 |
| `stgb-157-not-witness` | Der Täter ist weder Zeuge noch Sachverständiger. | Zweck, von einem Angehörigen oder von sich selbst Strafe oder Maßregel abzuwenden | 3 | 38 |
| `stgb-157-child` | Ein noch nicht Eidesmündiger sagt uneidlich falsch aus. | Milderung oder Absehen von Strafe möglich (noch nicht Eidesmündiger): Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen oder Absehen von Strafe | 0 | 41 |
| `stgb-157-adult` | Der Täter ist bereits eidesmündig. | — | 1 | 41 |
| `stgb-158-timely` | Der Täter berichtigt die falsche Angabe bei der Stelle, der er sie gemacht hat. | Milderung oder Absehen von Strafe möglich: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen oder Absehen von Strafe · Falsche Angabe rechtzeitig berichtigt · Berichtigung bei der empfangenden oder prüfenden Stelle | 4 | 35 |
| `stgb-158-unusable` | Die Berichtigung kann in der Entscheidung nicht mehr verwertet werden. | Die Berichtigung ist verspätet · Berichtigung bei der Entscheidung nicht mehr verwertbar · Berichtigung bei der empfangenden oder prüfenden Stelle | 4 | 35 |
| `stgb-158-harm` | Aus der Tat ist einem anderen ein Nachteil entstanden. | Die Berichtigung ist verspätet · Aus der Tat ist einem anderen ein Nachteil entstanden · Berichtigung bei der empfangenden oder prüfenden Stelle | 4 | 35 |
| `stgb-158-reported` | Gegen den Täter ist schon Anzeige erstattet worden. | Die Berichtigung ist verspätet · Gegen den Täter ist schon Anzeige erstattet oder eine Untersuchung eingeleitet worden · Berichtigung bei der empfangenden oder prüfenden Stelle | 4 | 35 |
| `stgb-158-police` | Der Täter berichtigt bei der Polizei. | Milderung oder Absehen von Strafe möglich: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen oder Absehen von Strafe · Falsche Angabe rechtzeitig berichtigt · Berichtigung bei Gericht, Staatsanwalt oder Polizeibehörde | 5 | 34 |
| `stgb-158-wrong-place` | Der Täter berichtigt gegenüber einem Privaten. | Falsche Angabe rechtzeitig berichtigt | 7 | 34 |
| `stgb-158-no-correction` | Der Täter berichtigt nicht. | Berichtigung bei der empfangenden oder prüfenden Stelle | 6 | 35 |
| `stgb-158-no-offence` | Es liegt kein Meineid, keine falsche Versicherung und keine falsche uneidliche Aussage vor. | Falsche Angabe rechtzeitig berichtigt · Berichtigung bei der empfangenden oder prüfenden Stelle | 5 | 35 |
| `stgb-158-open` | Ob schon eine Anzeige erstattet wurde, ist ungeklärt. | Berichtigung bei der empfangenden oder prüfenden Stelle | 2 | 39 |
| `stgb-159-153` | Der Täter versucht erfolglos, einen Zeugen zur falschen uneidlichen Aussage zu bestimmen. | Versuch der Anstiftung zu einer falschen uneidlichen Aussage · Strafbar nach § 30 Abs. 1, Strafe nach § 49 Abs. 1 gemildert: Freiheitsstrafe von 1 Monat bis 3 Jahren und 9 Monaten | 0 | 40 |
| `stgb-159-156` | Der Täter versucht erfolglos, zur falschen Versicherung an Eides Statt zu bestimmen. | Versuch der Anstiftung zu einer falschen Versicherung an Eides Statt · Strafbar nach § 30 Abs. 1, Strafe nach § 49 Abs. 1 gemildert: Freiheitsstrafe von 1 Monat bis 2 Jahren und 3 Monaten oder Geldstrafe von 5 bis 270 Tagessätzen | 1 | 39 |
| `stgb-159-no-intent` | Der Täter handelt nicht vorsätzlich. | — | 9 | 33 |
| `stgb-159-no-start` | Der Täter setzt nicht unmittelbar an. | — | 4 | 38 |
| `stgb-159-succeeded` | Die Anstiftung gelingt. | — | 4 | 38 |
| `stgb-159-other-offence` | Das Ziel ist weder § 153 noch § 156. | — | 1 | 41 |
| `stgb-159-withdrawn` | Der Täter gibt den Versuch freiwillig auf. | Versuch der Anstiftung zu einer falschen uneidlichen Aussage · Strafbar nach § 30 Abs. 1, Strafe nach § 49 Abs. 1 gemildert: Freiheitsstrafe von 1 Monat bis 3 Jahren und 9 Monaten · Straflos nach § 31 Abs. 1 Nr. 1 und Abs. 2 (Rücktritt) | 0 | 39 |
| `stgb-159-prevented` | Die Tat unterbleibt ohne sein Zutun; er bemüht sich ernsthaft. | Versuch der Anstiftung zu einer falschen uneidlichen Aussage · Strafbar nach § 30 Abs. 1, Strafe nach § 49 Abs. 1 gemildert: Freiheitsstrafe von 1 Monat bis 3 Jahren und 9 Monaten · Straflos nach § 31 Abs. 1 Nr. 1 und Abs. 2 (Rücktritt) | 0 | 39 |
| `stgb-159-no-effort` | Die Tat unterbleibt ohne sein Zutun; er bemüht sich nicht. | Versuch der Anstiftung zu einer falschen uneidlichen Aussage · Strafbar nach § 30 Abs. 1, Strafe nach § 49 Abs. 1 gemildert: Freiheitsstrafe von 1 Monat bis 3 Jahren und 9 Monaten | 0 | 40 |
| `stgb-160-oath` | Der Täter verleitet einen gutgläubigen Zeugen zu einem falschen Eid. | Verleiten zur Ableistung eines falschen Eides · Verleiten zum falschen Eid: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 0 | 40 |
| `stgb-160-affirmation` | Der Täter verleitet zur falschen Versicherung an Eides Statt. | Verleiten zu einer falschen Versicherung an Eides Statt oder falschen uneidlichen Aussage · Verleiten zur falschen Versicherung an Eides Statt oder Aussage: Freiheitsstrafe von 1 Monat bis 6 Monaten oder Geldstrafe von 5 bis 180 Tagessätzen | 2 | 38 |
| `stgb-160-instigation` | Der andere handelt vorsätzlich; das ist Anstiftung. | — | 4 | 38 |
| `stgb-160-no-intent` | Der Täter handelt nicht vorsätzlich. | — | 9 | 33 |
| `stgb-160-not-done` | Der andere leistet den Eid nicht. | — | 4 | 38 |
| `stgb-160-attempt` | Der Täter setzt zum Verleiten an; der Eid wird nicht geleistet. | Versuch des Verleitens ist strafbar | 4 | 37 |
| `stgb-160-no-attempt` | Der Täter setzt nicht unmittelbar an. | — | 5 | 37 |
| `stgb-162-court` | Falsche Angabe vor einem internationalen Gericht. | §§ 153 bis 161 anwendbar auf falsche Angaben vor einem internationalen Gericht | 0 | 41 |
| `stgb-162-committee` | Falsche uneidliche Aussage vor einem Untersuchungsausschuss. | §§ 153 und 157 bis 160 anwendbar auf falsche uneidliche Aussagen vor einem Untersuchungsausschuss · Die Erstreckung auf Untersuchungsausschüsse gilt nur für uneidliche Aussagen | 0 | 40 |
| `stgb-162-committee-sworn` | Vor dem Untersuchungsausschuss wird beeidet. | — | 2 | 40 |
| `stgb-162-national` | Das Gericht ist kein internationales Gericht. | — | 1 | 41 |
| `stgb-162-no-lie` | Die Angabe ist nicht falsch. | — | 2 | 40 |
| `stgb-164-report` | Der Täter zeigt einen anderen bei der Polizei wider besseres Wissen einer Straftat an. | Verdächtigung bei Behörde, zuständigem Amtsträger, militärischem Vorgesetzten oder öffentlich · Wider besseres Wissen · Verdächtigung einer rechtswidrigen Tat oder Dienstpflichtverletzung · Absicht, ein behördliches Verfahren herbeizuführen oder fortdauern zu lassen · Falsche Verdächtigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 0 | 37 |
| `stgb-164-public` | Der Täter erhebt die falsche Beschuldigung öffentlich. | Verdächtigung bei Behörde, zuständigem Amtsträger, militärischem Vorgesetzten oder öffentlich · Wider besseres Wissen · Verdächtigung einer rechtswidrigen Tat oder Dienstpflichtverletzung · Absicht, ein behördliches Verfahren herbeizuführen oder fortdauern zu lassen · Falsche Verdächtigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 0 | 37 |
| `stgb-164-duty` | Der Täter beschuldigt einen Beamten einer Dienstpflichtverletzung. | Verdächtigung bei Behörde, zuständigem Amtsträger, militärischem Vorgesetzten oder öffentlich · Wider besseres Wissen · Verdächtigung einer rechtswidrigen Tat oder Dienstpflichtverletzung · Absicht, ein behördliches Verfahren herbeizuführen oder fortdauern zu lassen · Falsche Verdächtigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 0 | 37 |
| `stgb-164-honest` | Der Täter hält die Beschuldigung für wahr. | Verdächtigung bei Behörde, zuständigem Amtsträger, militärischem Vorgesetzten oder öffentlich · Verdächtigung einer rechtswidrigen Tat oder Dienstpflichtverletzung · Absicht, ein behördliches Verfahren herbeizuführen oder fortdauern zu lassen | 8 | 31 |
| `stgb-164-no-venue` | Der Täter äußert sich nur privat. | Wider besseres Wissen · Verdächtigung einer rechtswidrigen Tat oder Dienstpflichtverletzung · Absicht, ein behördliches Verfahren herbeizuführen oder fortdauern zu lassen | 8 | 31 |
| `stgb-164-no-aim` | Der Täter will kein Verfahren herbeiführen. | Verdächtigung bei Behörde, zuständigem Amtsträger, militärischem Vorgesetzten oder öffentlich · Wider besseres Wissen · Verdächtigung einer rechtswidrigen Tat oder Dienstpflichtverletzung | 8 | 31 |
| `stgb-164-no-accusation` | Der Täter beschuldigt weder einer Tat noch einer Dienstpflichtverletzung. | Verdächtigung bei Behörde, zuständigem Amtsträger, militärischem Vorgesetzten oder öffentlich · Wider besseres Wissen · Absicht, ein behördliches Verfahren herbeizuführen oder fortdauern zu lassen | 2 | 37 |
| `stgb-164-no-suspect` | Es wird kein anderer verdächtigt. | Verdächtigung bei Behörde, zuständigem Amtsträger, militärischem Vorgesetzten oder öffentlich · Wider besseres Wissen · Absicht, ein behördliches Verfahren herbeizuführen oder fortdauern zu lassen | 2 | 37 |
| `stgb-164-2-assertion` | Der Täter stellt wider besseres Wissen eine geeignete Behauptung auf. | Verdächtigung bei Behörde, zuständigem Amtsträger, militärischem Vorgesetzten oder öffentlich · Wider besseres Wissen · Absicht, ein behördliches Verfahren herbeizuführen oder fortdauern zu lassen · Sonstige Behauptung tatsächlicher Art in gleicher Absicht · Behauptung zur Einleitung eines Verfahrens geeignet · Falsche Verdächtigung durch Behauptung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 0 | 36 |
| `stgb-164-2-unsuitable` | Die Behauptung ist nicht geeignet, ein Verfahren herbeizuführen. | Verdächtigung bei Behörde, zuständigem Amtsträger, militärischem Vorgesetzten oder öffentlich · Wider besseres Wissen · Absicht, ein behördliches Verfahren herbeizuführen oder fortdauern zu lassen · Sonstige Behauptung tatsächlicher Art in gleicher Absicht | 2 | 36 |
| `stgb-164-2-open` | Die Eignung der Behauptung ist offen. | Verdächtigung bei Behörde, zuständigem Amtsträger, militärischem Vorgesetzten oder öffentlich · Wider besseres Wissen · Absicht, ein behördliches Verfahren herbeizuführen oder fortdauern zu lassen · Sonstige Behauptung tatsächlicher Art in gleicher Absicht | 0 | 38 |
| `stgb-164-3-leniency` | Der Täter beschuldigt einen anderen, um eine Strafmilderung nach § 46b zu erlangen. | Verdächtigung bei Behörde, zuständigem Amtsträger, militärischem Vorgesetzten oder öffentlich · Wider besseres Wissen · Verdächtigung einer rechtswidrigen Tat oder Dienstpflichtverletzung · Absicht, ein behördliches Verfahren herbeizuführen oder fortdauern zu lassen · Falsche Verdächtigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Falsche Verdächtigung, um Strafmilderung zu erlangen: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Zweck der Strafmilderung oder des Absehens von Strafe | 0 | 35 |
| `stgb-164-3-less-severe` | Minder schwerer Fall der falschen Verdächtigung zur Strafmilderung. | Verdächtigung bei Behörde, zuständigem Amtsträger, militärischem Vorgesetzten oder öffentlich · Wider besseres Wissen · Verdächtigung einer rechtswidrigen Tat oder Dienstpflichtverletzung · Absicht, ein behördliches Verfahren herbeizuführen oder fortdauern zu lassen · Falsche Verdächtigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Falsche Verdächtigung, um Strafmilderung zu erlangen: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Zweck der Strafmilderung oder des Absehens von Strafe · Minder schwerer Fall: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 0 | 34 |
| `stgb-164-3-no-purpose` | Der Täter will keine Strafmilderung erlangen. | Verdächtigung bei Behörde, zuständigem Amtsträger, militärischem Vorgesetzten oder öffentlich · Wider besseres Wissen · Verdächtigung einer rechtswidrigen Tat oder Dienstpflichtverletzung · Absicht, ein behördliches Verfahren herbeizuführen oder fortdauern zu lassen · Falsche Verdächtigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 3 | 34 |
| `stgb-165-public` | Der Täter wird wegen öffentlicher falscher Verdächtigung verurteilt; der Verletzte beantragt die Bekanntmachung. | Verdächtigung bei Behörde, zuständigem Amtsträger, militärischem Vorgesetzten oder öffentlich · Wider besseres Wissen · Verdächtigung einer rechtswidrigen Tat oder Dienstpflichtverletzung · Absicht, ein behördliches Verfahren herbeizuführen oder fortdauern zu lassen · Falsche Verdächtigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Tat nach § 164 öffentlich oder durch Verbreiten begangen und auf Strafe erkannt · Öffentliche Bekanntmachung der Verurteilung auf Verlangen ist anzuordnen | 0 | 35 |
| `stgb-165-spread` | Die Tat wird durch Verbreiten eines Inhalts begangen. | Verdächtigung bei Behörde, zuständigem Amtsträger, militärischem Vorgesetzten oder öffentlich · Wider besseres Wissen · Verdächtigung einer rechtswidrigen Tat oder Dienstpflichtverletzung · Absicht, ein behördliches Verfahren herbeizuführen oder fortdauern zu lassen · Falsche Verdächtigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Tat nach § 164 öffentlich oder durch Verbreiten begangen und auf Strafe erkannt · Öffentliche Bekanntmachung der Verurteilung auf Verlangen ist anzuordnen | 0 | 35 |
| `stgb-165-no-application` | Der Verletzte stellt keinen Antrag. | Verdächtigung bei Behörde, zuständigem Amtsträger, militärischem Vorgesetzten oder öffentlich · Wider besseres Wissen · Verdächtigung einer rechtswidrigen Tat oder Dienstpflichtverletzung · Absicht, ein behördliches Verfahren herbeizuführen oder fortdauern zu lassen · Falsche Verdächtigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Tat nach § 164 öffentlich oder durch Verbreiten begangen und auf Strafe erkannt | 0 | 36 |
| `stgb-165-heirs` | Der Verletzte ist gestorben; sein Angehöriger beantragt die Bekanntmachung. | Verdächtigung bei Behörde, zuständigem Amtsträger, militärischem Vorgesetzten oder öffentlich · Wider besseres Wissen · Verdächtigung einer rechtswidrigen Tat oder Dienstpflichtverletzung · Absicht, ein behördliches Verfahren herbeizuführen oder fortdauern zu lassen · Falsche Verdächtigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Tat nach § 164 öffentlich oder durch Verbreiten begangen und auf Strafe erkannt · Öffentliche Bekanntmachung der Verurteilung auf Verlangen ist anzuordnen · Das Antragsrecht geht auf die Angehörigen über | 0 | 34 |
| `stgb-165-not-relative` | Der Verletzte ist gestorben; der Antragsteller ist kein Angehöriger nach § 77 Abs. 2. | Verdächtigung bei Behörde, zuständigem Amtsträger, militärischem Vorgesetzten oder öffentlich · Wider besseres Wissen · Verdächtigung einer rechtswidrigen Tat oder Dienstpflichtverletzung · Absicht, ein behördliches Verfahren herbeizuführen oder fortdauern zu lassen · Falsche Verdächtigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Tat nach § 164 öffentlich oder durch Verbreiten begangen und auf Strafe erkannt | 2 | 34 |
| `stgb-165-not-public` | Die Tat wird weder öffentlich noch durch Verbreiten begangen. | Verdächtigung bei Behörde, zuständigem Amtsträger, militärischem Vorgesetzten oder öffentlich · Wider besseres Wissen · Verdächtigung einer rechtswidrigen Tat oder Dienstpflichtverletzung · Absicht, ein behördliches Verfahren herbeizuführen oder fortdauern zu lassen · Falsche Verdächtigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 2 | 35 |
| `stgb-165-acquitted` | Es wird nicht auf Strafe erkannt. | Verdächtigung bei Behörde, zuständigem Amtsträger, militärischem Vorgesetzten oder öffentlich · Wider besseres Wissen · Verdächtigung einer rechtswidrigen Tat oder Dienstpflichtverletzung · Absicht, ein behördliches Verfahren herbeizuführen oder fortdauern zu lassen · Falsche Verdächtigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 2 | 35 |

## Personenstandsfälschung, Verletzung der Unterhaltspflicht, Verletzung der Fürsorge- oder Erziehungspflicht, Doppelehe und Beischlaf zwischen Verwandten nach §§ 169 bis 173 StGB

[Quellenzuordnung](../sources/stgb-packages/family-offences.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/FamilyOffences.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 169 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 170 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 171 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 172 | 4 | 4 | 0 | 0 | als vollständig ausgewiesen |
| § 173 | 4 | 4 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Modelliert sind §§ 169, 170, 171, 172 und 173 StGB; in diesen Paragraphen ist kein Absatz, Satz und keine Nummer übersprungen.
- Vorsatz, die Tathandlung (Unterschieben, falsche Angabe, Unterdrücken), die Zuständigkeit der Behörde, die gesetzliche Unterhaltspflicht, das Sich-Entziehen, die Gefährdung des Lebensbedarfs (auch hypothetisch ohne fremde Hilfe), die Verwerflichkeit und die Ursächlichkeit für den Schwangerschaftsabbruch nach § 170 Abs. 2, die Fürsorge- oder Erziehungspflicht, gröbliche Verletzung und Gefahrenlage nach § 171, Bestand von Ehe oder Lebenspartnerschaft, Abschluss der neuen Verbindung, leibliche Abstammung und Beischlaf sind Eingaben und werden nicht hergeleitet; die Unterhaltspflicht nach BGB wird nicht geprüft.
- Das Alter ist als Zahl modelliert: § 171 verlangt ein Alter des Schutzbefohlenen unter 16, § 173 Abs. 3 ein Alter des Täters bei der Tat unter 18. Das Alter des Täters nach § 173 ist nur für Abkömmlinge (Abs. 2 Satz 1) und Geschwister relevant; der Täter nach Abs. 1 ist der Verwandte aufsteigender Linie und wird durch Abs. 3 nicht ausgenommen. Die Straflosigkeit nach Abs. 3 ist als eigener Befund neben dem Tatbestand modelliert; der Tatbestand der Abs. 2 bleibt davon unberührt.
- Der Versuch nach § 169 Abs. 2 ist als unmittelbares Ansetzen eine Eingabe. Die Antragserfordernisse, die Verjährung und die Rechtsfolgenwahl werden nicht geprüft; der Strafrahmen ist nur als Text im Befund und als Mitigation.Range angegeben. Bei § 172 wird nicht geprüft, ob die frühere Ehe oder Lebenspartnerschaft wirksam besteht oder die neue Ehe wirksam geschlossen wird.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-169-substitution` | Die Mutter schiebt der Familie ein fremdes Kind als eigenes unter. | Personenstandsfälschung: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 12 | 0 |
| `stgb-169-false-declaration` | Der Vater gibt dem Standesamt einen falschen Personenstand des Kindes an. | Personenstandsfälschung: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 12 | 0 |
| `stgb-169-no-authority` | Die falsche Angabe über den Personenstand wird nur gegenüber Nachbarn gemacht. | — | 13 | 0 |
| `stgb-169-attempt` | Der Täter setzt zur Falschangabe beim Standesamt an, wird aber gestoppt. | Personenstandsfälschung: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Der Versuch der Personenstandsfälschung ist strafbar | 11 | 0 |
| `stgb-170-evasion` | Der Vater zahlt seit Monaten keinen Kindesunterhalt; das Kind ist ohne Hilfe nicht versorgt. | Verletzung der Unterhaltspflicht: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 12 | 0 |
| `stgb-170-without-help` | Die Großeltern springen ein; ohne sie wäre der Lebensbedarf gefährdet. | Verletzung der Unterhaltspflicht: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 12 | 0 |
| `stgb-170-no-endangerment` | Der Vater zahlt zu wenig, der Bedarf ist aber auch ohne Hilfe gedeckt. | — | 13 | 0 |
| `stgb-170-no-duty` | Es besteht keine gesetzliche Unterhaltspflicht. | — | 13 | 0 |
| `stgb-170-pregnant-abortion` | Der Unterhaltspflichtige verweigert der Schwangeren verwerflich den Unterhalt; sie bricht die Schwangerschaft ab. | Unterhaltsvorenthaltung gegenüber Schwangerer mit Abbruch: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 12 | 0 |
| `stgb-170-pregnant-no-causation` | Die Schwangere bricht aus anderen Gründen ab. | — | 13 | 0 |
| `stgb-171-neglect` | Die Mutter vernachlässigt ihr zwölfjähriges Kind gröblich; seine Entwicklung ist erheblich gefährdet. | Verletzung der Fürsorge- oder Erziehungspflicht: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 12 | 0 |
| `stgb-171-prostitution` | Die Erziehungsberechtigte duldet, dass die Fünfzehnjährige der Prostitution nachgeht. | Verletzung der Fürsorge- oder Erziehungspflicht: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 12 | 0 |
| `stgb-171-sixteen` | Das Kind ist bereits sechzehn Jahre alt. | — | 13 | 0 |
| `stgb-171-no-gross-breach` | Die Pflichtverletzung ist nicht gröblich. | — | 13 | 0 |
| `stgb-171-no-danger` | Das Kind ist nicht gefährdet. | — | 13 | 0 |
| `stgb-172-bigamy` | Der Verheiratete schließt mit einer weiteren Person die Ehe. | Täter ist verheiratet oder führt eine Lebenspartnerschaft · Doppelehe: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 11 | 0 |
| `stgb-172-partnership-declaration` | Der in Lebenspartnerschaft Lebende erklärt gegenüber der zuständigen Stelle, mit einer dritten Person eine Lebenspartnerschaft führen zu wollen. | Täter ist verheiratet oder führt eine Lebenspartnerschaft · Doppelte Lebenspartnerschaft: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 11 | 0 |
| `stgb-172-third-bound` | Der Ledige heiratet eine Person, die bereits verheiratet ist. | Verbindung mit einer gebundenen dritten Person: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 12 | 0 |
| `stgb-172-not-bound` | Der Ledige heiratet eine ebenfalls ungebundene Person. | — | 13 | 0 |
| `stgb-172-no-new-bond` | Der Verheiratete schließt keine neue Ehe. | Täter ist verheiratet oder führt eine Lebenspartnerschaft | 12 | 0 |
| `stgb-173-descendant` | Der Vater vollzieht den Beischlaf mit seiner leiblichen Tochter. | Beischlaf mit leiblichem Abkömmling: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 12 | 0 |
| `stgb-173-ascendant` | Der erwachsene Sohn vollzieht den Beischlaf mit seiner leiblichen Mutter. | Beischlaf mit leiblichem Verwandten aufsteigender Linie: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 12 | 0 |
| `stgb-173-ascendant-ended` | Das rechtliche Verwandtschaftsverhältnis ist durch Adoption erloschen, die leibliche Verwandtschaft besteht. | Beischlaf mit leiblichem Verwandten aufsteigender Linie: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 12 | 0 |
| `stgb-173-siblings` | Leibliche erwachsene Geschwister vollziehen den Beischlaf. | Beischlaf zwischen leiblichen Geschwistern: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 12 | 0 |
| `stgb-173-minor-descendant` | Die sechzehnjährige Tochter vollzieht den Beischlaf mit ihrem leiblichen Vater. | Beischlaf mit leiblichem Verwandten aufsteigender Linie: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Straflos: Abkömmling oder Geschwister unter achtzehn Jahren | 11 | 0 |
| `stgb-173-no-intercourse` | Vater und Tochter vollziehen keinen Beischlaf. | — | 13 | 0 |
| `stgb-173-not-relative` | Der Beischlaf wird mit einer nicht verwandten Person vollzogen. | — | 13 | 0 |

## Geldstrafe, Zahlungserleichterungen, Ersatzfreiheitsstrafe und Anrechnung nach §§ 40, 42, 43, 51 StGB

[Quellenzuordnung](../sources/stgb-packages/fine.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/Fine.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 40 | 2 | 2 | 0 | 0 | Teilinventar |
| § 42 | 1 | 0 | 0 | 0 | Teilinventar |
| § 43 | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |
| § 51 | 3 | 2 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Zahl und Höhe der Tagessätze sind Eingaben; die Bemessung nach Einkommen (§ 40 Abs. 2 Satz 1–3, Abs. 3) ist nicht modelliert. Zahlungen tilgen nur volle Tagessätze.
- Bei ungerader Zahl offener Tagessätze wird der halbe Tag Ersatzfreiheitsstrafe abgerundet; das ist eine Modellannahme.
- Anrechnung ausländischer Strafen (§ 51 Abs. 3, Abs. 4 Satz 2), Ersetzung früherer Strafen (§ 51 Abs. 2) und die Fahrerlaubnis (§ 51 Abs. 5) sind nicht modelliert; die Gründe für den Ausschluss der Anrechnung sind Eingabe.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-40-fine` | 60 Tagessätze zu 40 Euro. | Geldstrafe von 60 Tagessätzen zu je 40 Euro, insgesamt 2400 Euro | 1 | 2 |
| `stgb-40-rate-too-high` | Ein Tagessatz von 30.001 Euro überschreitet § 40 Abs. 2 Satz 4. | — | 4 | 0 |
| `stgb-51-credit` | Zehn Tage Untersuchungshaft werden angerechnet. | Geldstrafe von 60 Tagessätzen zu je 40 Euro, insgesamt 2400 Euro · Auf die Geldstrafe werden 10 Tagessätze angerechnet | 0 | 2 |
| `stgb-51-withheld` | Das Gericht schließt die Anrechnung aus. | Geldstrafe von 60 Tagessätzen zu je 40 Euro, insgesamt 2400 Euro | 1 | 2 |
| `stgb-43-substitute` | Nach Anrechnung von zehn Tagen und Zahlung von 1.000 Euro ist der Rest uneinbringlich. | Geldstrafe von 60 Tagessätzen zu je 40 Euro, insgesamt 2400 Euro · Auf die Geldstrafe werden 10 Tagessätze angerechnet · Ersatzfreiheitsstrafe von 12 Tagen für 25 offene Tagessätze | 0 | 1 |
| `stgb-43-paid` | Die Geldstrafe ist vollständig bezahlt. | Geldstrafe von 60 Tagessätzen zu je 40 Euro, insgesamt 2400 Euro | 2 | 1 |
| `stgb-43-one-day` | Ein einziger Tagessatz ist offen und uneinbringlich. | Geldstrafe von 60 Tagessätzen zu je 40 Euro, insgesamt 2400 Euro · Ersatzfreiheitsstrafe von 1 Tag für 1 offenen Tagessatz | 1 | 1 |
| `stgb-42-relief` | Sofortige Zahlung ist nicht zuzumuten. | Geldstrafe von 60 Tagessätzen zu je 40 Euro, insgesamt 2400 Euro · Das Gericht bewilligt eine Zahlungsfrist oder Teilzahlungen | 1 | 1 |

## Geltung für Auslandstaten in anderen Fällen nach § 7 StGB

[Quellenzuordnung](../sources/stgb-packages/foreign-acts.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/ForeignActs.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 7 | 4 | 3 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Ob die Tat im Ausland begangen ist, richtet sich nach § 9 (Paket „Zeit und Ort der Tat“) und ist hier Eingabe.
- Strafbarkeit am Tatort, fehlende Strafgewalt, Staatsangehörigkeit und Auslieferungslage sind Eingaben; das Auslieferungsrecht selbst ist nicht modelliert.
- Die Kataloge der §§ 5 und 6 sowie Verfolgungsverzichte nach §§ 153c ff. StPO sind nicht Teil des Pakets.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-7-1-tourist` | Diebstahl zum Nachteil eines deutschen Touristen in Spanien. | Das deutsche Strafrecht gilt für die Auslandstat gegen einen Deutschen | 1 | 0 |
| `stgb-7-1-not-punishable` | Die Tat ist am Tatort nicht strafbar. | — | 2 | 0 |
| `stgb-7-1-high-seas` | Die Tat geschieht auf hoher See ohne Strafgewalt. | Das deutsche Strafrecht gilt für die Auslandstat gegen einen Deutschen | 1 | 0 |
| `stgb-7-2-1-german` | Ein Deutscher begeht in Frankreich einen Betrug. | Das deutsche Strafrecht gilt für die Auslandstat wegen der Person des Täters | 1 | 0 |
| `stgb-7-2-1-naturalised` | Der Täter wird nach der Tat eingebürgert. | Das deutsche Strafrecht gilt für die Auslandstat wegen der Person des Täters | 1 | 0 |
| `stgb-7-2-2-foreigner` | Ein Ausländer wird in Deutschland betroffen; ein Auslieferungsersuchen bleibt aus. | Das deutsche Strafrecht gilt für die Auslandstat wegen der Person des Täters | 1 | 0 |
| `stgb-7-2-2-extradited` | Der Ausländer wird ausgeliefert. | — | 2 | 0 |
| `stgb-7-domestic` | Die Tat wurde im Inland begangen; § 3 ist einschlägig. | — | 2 | 0 |

## Urkundenfälschung und Fälschung technischer Aufzeichnungen nach §§ 267, 268 StGB

[Quellenzuordnung](../sources/stgb-packages/forgery.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/Forgery.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 267 | 5 | 4 | 0 | 0 | als vollständig ausgewiesen |
| § 268 | 5 | 3 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Urkundenqualität, Täuschung im Rechtsverkehr, Tathandlungen, Regelbeispiele und Bandenmerkmale sind Eingaben; Echtheit, Aussteller und Beweisfunktion werden nicht gesondert geprüft.
- Die Regelbeispiele des § 267 Abs. 3 Satz 2 Nr. 1 bis 4 werden als Nummernliste eingegeben; eine Geringwertigkeitsklausel besteht nicht.
- Bei § 268 Abs. 5 gelten § 267 Abs. 3 und 4 entsprechend (Modellannahme: dieselbe Prüfung auf die technische Aufzeichnung angewandt). Die Bande muss nach § 267 Abs. 4 auf Straftaten der §§ 263 bis 264 oder 267 bis 269 gerichtet sein; dies ist Eingabe.
- Der Versuch wird als nicht vollendete Tat mit unmittelbarem Ansetzen modelliert; Rücktritt (§ 24) und §§ 269, 270 sind nicht Teil des Pakets.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-267-fake-contract` | Der Täter stellt einen Vertrag mit fremder Unterschrift her, um ihn im Rechtsverkehr vorzulegen. | Urkundenfälschung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 2 | 0 |
| `stgb-267-alter-certificate` | Eine echte Bescheinigung wird nachträglich in den Noten verändert und bei der Bewerbung vorgelegt. | Urkundenfälschung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 2 | 0 |
| `stgb-267-use-fake-licence` | Der Täter legt bei einer Kontrolle einen gefälschten Führerschein vor. | Urkundenfälschung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 2 | 0 |
| `stgb-267-2-attempt` | Der Täter setzt zur Herstellung der Urkunde an, wird aber vorher gestört. | Versuchte Urkundenfälschung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 2 | 0 |
| `stgb-267-3-commercial` | Der Täter fälscht gewerbsmäßig Verträge. | Urkundenfälschung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall der Urkundenfälschung: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 1 | 0 |
| `stgb-267-4-gang` | Eine Bande fälscht gewerbsmäßig Ausweispapiere. | Urkundenfälschung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall der Urkundenfälschung: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Gewerbsmäßige Bandenurkundenfälschung: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 0 | 0 |
| `stgb-267-no-intent-to-deceive` | Die Fälschung entsteht als Requisite für einen Film, ohne Täuschung im Rechtsverkehr. | — | 3 | 0 |
| `stgb-267-copy-no-document` | Eine einfache Fotokopie hat keine Urkundenqualität. | — | 3 | 0 |
| `stgb-268-tachograph` | Die Aufzeichnung eines Fahrtenschreibers wird verfälscht und der Behörde vorgelegt. | Fälschung technischer Aufzeichnungen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 2 | 0 |
| `stgb-268-3-interference` | Der Täter stört einen Zähler, sodass er falsche Werte aufzeichnet. | Fälschung technischer Aufzeichnungen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 2 | 0 |
| `stgb-268-4-attempt` | Der Täter setzt zur Manipulation der Aufzeichnung an, wird aber gestoppt. | Versuchte Fälschung technischer Aufzeichnungen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 2 | 0 |
| `stgb-268-5-gang` | Eine Bande manipuliert gewerbsmäßig Fahrtenschreiber. | Fälschung technischer Aufzeichnungen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall (§ 268 Abs. 5 i. V. m. § 267 Abs. 3): Freiheitsstrafe von 6 Monaten bis 10 Jahren · Gewerbsmäßige Bandenfälschung (§ 268 Abs. 5 i. V. m. § 267 Abs. 4): Freiheitsstrafe von 1 Jahr bis 10 Jahren | 0 | 0 |
| `stgb-268-no-technical-record` | Ein handschriftlicher Vermerk ist keine selbsttätig erzeugte technische Aufzeichnung. | — | 3 | 0 |

## Betrug, besonders schwerer Fall, gewerbsmäßiger Bandenbetrug und Antragserfordernis nach § 263 StGB

[Quellenzuordnung](../sources/stgb-packages/fraud.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/Fraud.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 263 | 7 | 6 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Täuschung, Irrtum, Vermögensschaden, Bereicherungsabsicht, Geringwertigkeit und Regelbeispiele sind Eingaben; Vermögensverfügung und Stoffgleichheit sind nicht gesondert erfasst.
- § 243 Abs. 2 wird entsprechend auf alle Regelbeispiele des § 263 Abs. 3 angewendet (Modellannahme); § 247 ist nicht modelliert.
- Computerbetrug und die weiteren Betrugstatbestände (§§ 263a–265b) sind nicht Teil des Pakets.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-263-fake-shop` | Ein Online-Händler verkauft gewerbsmäßig Ware, die er nie liefern will. | Betrug: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall des Betrugs: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 2 | 0 |
| `stgb-263-4-petty` | Ein geringwertiger Betrug, keine besonderen Umstände. | Betrug: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt | 2 | 0 |
| `stgb-263-4-public-interest` | Geringwertiger Betrug, die Staatsanwaltschaft bejaht das öffentliche Interesse. | Betrug: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 3 | 0 |
| `stgb-263-3-petty-excluded` | Gewerbsmäßig, aber nur ein geringwertiger Schaden. | Betrug: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt | 2 | 0 |
| `stgb-263-5-call-centre` | Bande betreibt gewerbsmäßig ein betrügerisches Callcenter. | Betrug: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall des Betrugs: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Gewerbsmäßiger Bandenbetrug: Freiheitsstrafe von 1 Jahr bis 10 Jahren; Führungsaufsicht kann angeordnet werden | 1 | 0 |
| `stgb-263-2-attempt` | Die Täuschung fällt auf, bevor gezahlt wird. | Versuchter Betrug: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 3 | 0 |
| `stgb-263-no-deception` | Keine Täuschung über Tatsachen. | — | 4 | 0 |

## Unerlaubtes Glücksspiel und Lotterie nach §§ 284 bis 287 StGB

[Quellenzuordnung](../sources/stgb-packages/gambling.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/Gambling.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 284 | 5 | 5 | 0 | 0 | als vollständig ausgewiesen |
| § 285 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 286 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 287 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Modelliert sind § 284 Abs. 1 bis 4, § 285, § 286 Satz 1 und 2 sowie § 287 Abs. 1 und 2; kein Satz ist übersprungen. Abs. 3 ist als zwei Nummern (gewerbsmäßig, Bande) geführt.
- Zufallscharakter (Abgrenzung zum Geschicklichkeitsspiel), fehlende behördliche Erlaubnis, Öffentlichkeit, Veranstalten, Halten, Bereitstellen, Werben, Gewerbs- und Bandenmäßigkeit, Lotterie oder Ausspielung und die Eigentumslage bei der Einziehung sind Eingaben; sie werden nicht hergeleitet. Der Glücksspielstaatsvertrag und die Erlaubnisverfahren der Länder werden nicht geprüft.
- Die fehlende Erlaubnis ist bei Werben (§ 284 Abs. 4, § 287 Abs. 2) und Beteiligung (§ 285) als ungeschriebene Voraussetzung angenommen: nur Werbung für und Teilnahme an Spielen, die nach Abs. 1 oder 2 unerlaubt sind. Die Abgrenzung von Glücksspiel und Wette, Einsatz und Gewinn sowie Irrtums-, Versuchs- und Konkurrenzfragen werden nicht modelliert.
- § 286 ist als Feststellung geführt, ob die Einziehung zwingend (Satz 1) oder im Ermessen (Satz 2) steht; Einziehungsgegenstand und § 74a werden nicht näher geprüft. Die Geldstrafe bei Abs. 1, 4 und § 287 wird mit dem gesetzlichen Höchstmaß von 360 Tagessätzen angegeben.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-284-roulette` | Der Täter betreibt in seiner Gaststätte ohne Erlaubnis ein Roulette für jedermann. | Unerlaubtes Glücksspiel: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 9 | 0 |
| `stgb-284-skill-game` | Der Täter veranstaltet ein Schachturnier um Geldpreise; das Ergebnis hängt von Geschick ab. | — | 10 | 0 |
| `stgb-284-licensed` | Der Betreiber einer Spielbank veranstaltet Roulette mit behördlicher Erlaubnis. | — | 10 | 0 |
| `stgb-284-closed-habitual` | In einem Verein mit geschlossenem Mitgliederkreis wird jeden Freitag um Geld gepokert; der Vorsitzende stellt den Tisch. | Unerlaubtes Glücksspiel: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Glücksspiel in Verein oder geschlossener Gesellschaft gilt als öffentlich: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 8 | 0 |
| `stgb-284-private-evening` | Fünf Freunde spielen einmalig zu Hause um Geld; der Gastgeber hält das Spiel. | — | 10 | 0 |
| `stgb-284-commercial` | Der Täter betreibt ohne Erlaubnis dauerhaft Spielautomaten, um sich eine Einnahmequelle zu verschaffen. | Unerlaubtes Glücksspiel: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Gewerbsmäßiges unerlaubtes Glücksspiel: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 8 | 0 |
| `stgb-284-gang` | Drei Täter betreiben als verabredete Gruppe fortgesetzt illegale Spielrunden. | Unerlaubtes Glücksspiel: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Unerlaubtes Glücksspiel als Bandenmitglied: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 8 | 0 |
| `stgb-284-ad` | Der Täter wirbt mit Plakaten für ein nicht erlaubtes öffentliches Pokerturnier um Geld. | Werben für öffentliches Glücksspiel: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen | 9 | 0 |
| `stgb-285-player` | Die Spielerin setzt in einem nicht erlaubten öffentlichen Glücksspiel Geld ein. | Beteiligung am unerlaubten Glücksspiel: Freiheitsstrafe von 1 Monat bis 6 Monaten oder Geldstrafe von 5 bis 180 Tagessätzen | 9 | 0 |
| `stgb-285-player-licensed` | Die Spielerin spielt in einer erlaubten Spielbank. | — | 10 | 0 |
| `stgb-286-own-items` | Das Gericht entscheidet über den dem Täter gehörenden Spieltisch samt Bankgeld. | Unerlaubtes Glücksspiel: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Spieleinrichtungen und Spielgeld werden eingezogen | 8 | 0 |
| `stgb-286-third-party-items` | Der Spieltisch gehört einem gutgläubigen Verleiher. | Unerlaubtes Glücksspiel: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Einziehung nur nach Ermessen, § 74a ist anzuwenden | 8 | 0 |
| `stgb-287-lottery` | Der Täter verkauft ohne Erlaubnis öffentlich Lose einer Tombola mit Geldpreisen. | Unerlaubte Lotterie oder Ausspielung: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 9 | 0 |
| `stgb-287-lottery-licensed` | Der Verein veranstaltet eine Tombola mit behördlicher Erlaubnis. | — | 10 | 0 |
| `stgb-287-lottery-ad` | Der Täter wirbt öffentlich für die nicht erlaubte Lotterie eines anderen. | Werben für öffentliche Lotterie: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen | 9 | 0 |

## Mord, Totschlag, minder schwerer Fall, Tötung auf Verlangen und fahrlässige Tötung nach §§ 211–213, 216, 222 StGB

[Quellenzuordnung](../sources/stgb-packages/homicide.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/Homicide.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 211 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 212 | 2 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 213 | 1 | 0 | 0 | 0 | als vollständig ausgewiesen |
| § 216 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 222 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Tötung, Vorsatz, Fahrlässigkeit, Mordmerkmale und das Verlangen des Getöteten sind Eingaben; die Mordmerkmale werden nur benannt, nicht ausgelegt.
- Ein besonders schwerer Fall nach § 212 Abs. 2 geht dem minder schweren Fall nach § 213 vor; das ist eine Modellentscheidung für widersprüchliche Eingaben.
- Beteiligung an Mordmerkmalen (§ 28), Schwangerschaftsabbruch und die geschäftsmäßige Förderung der Selbsttötung sind nicht Teil des Pakets.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-211-poison` | Heimtückische Vergiftung aus Habgier. | Mord: lebenslange Freiheitsstrafe | 3 | 0 |
| `stgb-212-brawl` | Tödlicher Messerstich im Streit. | Totschlag: Freiheitsstrafe von 5 Jahren bis 15 Jahren | 3 | 0 |
| `stgb-213-provocation` | Der Täter wurde durch eine schwere Beleidigung auf der Stelle zur Tat hingerissen. | Totschlag: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 3 | 0 |
| `stgb-212-2-especially-serious` | Besonders schwerer Fall des Totschlags. | Totschlag: lebenslange Freiheitsstrafe | 3 | 0 |
| `stgb-216-mercy` | Tötung auf ausdrückliches und ernstliches Verlangen eines Schwerkranken. | Tötung auf Verlangen: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 3 | 0 |
| `stgb-222-driver` | Eine Autofahrerin übersieht ein Kind; es stirbt. | Fahrlässige Tötung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 3 | 0 |
| `stgb-212-no-intent` | Der Vorsatz ist nicht nachweisbar und Fahrlässigkeit ist nicht festgestellt. | — | 4 | 0 |

## Erpresserischer Menschenraub und Geiselnahme nach §§ 239a, 239b StGB

[Quellenzuordnung](../sources/stgb-packages/hostage-taking.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/HostageTaking.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 239a | 5 | 5 | 0 | 0 | als vollständig ausgewiesen |
| § 239b | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Modelliert sind § 239a Abs. 1 bis 4 und § 239b Abs. 1 und 2 vollständig; kein Satz ist übersprungen.
- Entführen, Bemächtigen, die Stabilisierung der Bemächtigungslage (Abgrenzung zum bloßen Nötigungsmittel im Zwei-Personen-Verhältnis), Erpressungs- und Nötigungsabsicht, Ausnutzen der geschaffenen Lage, minder schwerer Fall, Tod, leichtfertige Verursachung, Zurückgelangenlassen, Verzicht auf die Leistung und ernsthaftes Bemühen sind Eingaben; sie werden nicht hergeleitet. Erpressung (§ 253) und schwere Körperverletzung (§ 226) werden nicht geprüft.
- Die Dauer der angedrohten Freiheitsentziehung wird in Tagen eingegeben; über eine Woche heißt mehr als sieben Tage. Versuch, Rücktritt, Konkurrenzen und das Verhältnis der Erpressungs- zur sonstigen Nötigungsabsicht (Spezialität) werden nicht modelliert; § 239a und § 239b können im Modell nebeneinander festgestellt sein.
- Die Milderung nach Abs. 4 ist eine Kannvorschrift; das Modell zeigt nur den möglichen gemilderten Rahmen nach § 49 Abs. 1. Für den Todesfall wird die lebenslange Alternative (3 bis 15 Jahre) gemildert, die zeitige Alternative (nicht unter zehn Jahren) bleibt in der Rahmenangabe unberücksichtigt. Abs. 2 (minder schwerer Fall) und Abs. 3 werden als getrennte Folgen geprüft, ohne ihr Verhältnis zueinander zu entscheiden.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-239a-kidnapping` | Der Täter entführt die Tochter eines Unternehmers, um vom Vater Lösegeld zu erpressen. | Erpresserischer Menschenraub: Freiheitsstrafe von 5 Jahren bis 15 Jahren | 9 | 0 |
| `stgb-239a-two-person-stable` | Der Täter sperrt sein Opfer im Auto ein und fordert von dessen Familie Geld; die Lage ist stabilisiert. | Erpresserischer Menschenraub: Freiheitsstrafe von 5 Jahren bis 15 Jahren | 9 | 0 |
| `stgb-239a-two-person-mere-means` | Der Täter hält der Kassiererin kurz ein Messer an den Hals, um die Kasse zu leeren; die Bemächtigung ist bloßes Nötigungsmittel. | — | 10 | 0 |
| `stgb-239a-exploit-situation` | Der Täter entführt eine Frau aus Rache und fordert erst danach von ihrer Familie Lösegeld. | Erpresserischer Menschenraub: Freiheitsstrafe von 5 Jahren bis 15 Jahren | 9 | 0 |
| `stgb-239a-less-severe` | Der Täter hält das Opfer kurz in einer Wohnung fest und gibt es nach einer halben Stunde frei, minder schwerer Fall. | Erpresserischer Menschenraub: Freiheitsstrafe von 5 Jahren bis 15 Jahren · Erpresserischer Menschenraub, minder schwerer Fall: Freiheitsstrafe von 1 Jahr bis 15 Jahren | 8 | 0 |
| `stgb-239a-death-reckless` | Das gefesselte Opfer erstickt, weil der Täter die Knebelung trotz erkennbarer Gefahr belässt. | Erpresserischer Menschenraub: Freiheitsstrafe von 5 Jahren bis 15 Jahren · Erpresserischer Menschenraub mit Todesfolge: lebenslange Freiheitsstrafe oder Freiheitsstrafe nicht unter zehn Jahren | 8 | 0 |
| `stgb-239a-death-not-reckless` | Das Opfer stirbt durch einen völlig unvorhersehbaren Blitzschlag auf dem Weg zum Versteck. | Erpresserischer Menschenraub: Freiheitsstrafe von 5 Jahren bis 15 Jahren | 9 | 0 |
| `stgb-239a-release-waiver` | Der Täter lässt das Opfer frei und verzichtet auf das Lösegeld. | Erpresserischer Menschenraub: Freiheitsstrafe von 5 Jahren bis 15 Jahren · Milderung nach § 49 Abs. 1 möglich: Freiheitsstrafe von 2 Jahren bis 11 Jahren und 3 Monaten | 8 | 0 |
| `stgb-239a-release-no-waiver` | Der Täter lässt das Opfer erst nach Zahlung des Lösegelds frei. | Erpresserischer Menschenraub: Freiheitsstrafe von 5 Jahren bis 15 Jahren | 9 | 0 |
| `stgb-239a-effort-without-actor` | Das Opfer befreit sich selbst; der Täter hatte zuvor ernsthaft versucht, es freizulassen, und auf das Geld verzichtet. | Erpresserischer Menschenraub: Freiheitsstrafe von 5 Jahren bis 15 Jahren · Milderung nach § 49 Abs. 1 möglich: Freiheitsstrafe von 2 Jahren bis 11 Jahren und 3 Monaten | 8 | 0 |
| `stgb-239b-coercion` | Der Täter entführt einen Zeugen und droht, ihn zu töten, wenn er nicht seine Aussage ändert. | Geiselnahme: Freiheitsstrafe von 5 Jahren bis 15 Jahren | 9 | 0 |
| `stgb-239b-deprivation-over-week` | Der Täter bemächtigt sich der Frau und droht, sie zwei Wochen einzusperren, damit der Mann das Haus verlässt. | Geiselnahme: Freiheitsstrafe von 5 Jahren bis 15 Jahren | 9 | 0 |
| `stgb-239b-deprivation-under-week` | Der Täter droht, den Entführten nur drei Tage einzusperren. | — | 10 | 0 |
| `stgb-239b-death` | Der entführte Zeuge erstickt, weil der Täter die Knebelung trotz erkennbarer Gefahr belässt. | Geiselnahme: Freiheitsstrafe von 5 Jahren bis 15 Jahren · Geiselnahme mit Todesfolge: lebenslange Freiheitsstrafe oder Freiheitsstrafe nicht unter zehn Jahren | 8 | 0 |
| `stgb-239b-release` | Der Täter lässt den entführten Zeugen frei und verzichtet auf die Forderung. | Geiselnahme: Freiheitsstrafe von 5 Jahren bis 15 Jahren · Milderung nach § 49 Abs. 1 möglich: Freiheitsstrafe von 2 Jahren bis 11 Jahren und 3 Monaten | 8 | 0 |
| `stgb-239b-less-severe` | Der Täter bedroht einen entführten Mitarbeiter schwer, die Umstände sind außergewöhnlich entlastend. | Geiselnahme: Freiheitsstrafe von 5 Jahren bis 15 Jahren · Geiselnahme, minder schwerer Fall: Freiheitsstrafe von 1 Jahr bis 15 Jahren | 8 | 0 |
| `stgb-239b-effort` | Der Geisel entkommt von selbst; der Täter hatte sich ernsthaft um die Freilassung bemüht und auf die Forderung verzichtet. | Geiselnahme: Freiheitsstrafe von 5 Jahren bis 15 Jahren · Milderung nach § 49 Abs. 1 möglich: Freiheitsstrafe von 2 Jahren bis 11 Jahren und 3 Monaten | 8 | 0 |

## Menschenhandel, Zwangsprostitution, Zwangsarbeit, Ausbeutung der Arbeitskraft und Ausbeutung unter Ausnutzung einer Freiheitsberaubung nach §§ 232 bis 233a StGB

[Quellenzuordnung](../sources/stgb-packages/human-trafficking.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/HumanTrafficking.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 232 | 6 | 6 | 0 | 0 | Teilinventar |
| § 232a | 5 | 5 | 0 | 0 | Teilinventar |
| § 232b | 4 | 4 | 0 | 0 | Teilinventar |
| § 233 | 6 | 6 | 0 | 0 | Teilinventar |
| § 233a | 4 | 4 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Modelliert sind § 232 Abs. 1 bis 4, § 232a Abs. 1 bis 5, § 232b Abs. 1 bis 4, § 233 Abs. 1 bis 5 und § 233a Abs. 1 bis 4 jeweils auf Absatz- und Satzebene; die Nummern und Buchstaben (Ausbeutungszwecke, Qualifikationsmerkmale) sind in den Regeln der Absatzaussagen enthalten, aber nicht als eigene Aussagen verzeichnet. Deshalb ist keiner der fünf Paragraphen als vollständiges Inventar ausgewiesen.
- § 232a Abs. 6 (Freierstrafbarkeit) fehlt vollständig, ebenso die Rechtsfolgen- und Strafaufhebungsregeln dieses Absatzes.
- Zwangslage, Hilflosigkeit im fremden Land, Anwerben und die übrigen Tathandlungen, Veranlassen, Ausbeutung, Gewinnstreben, auffälliges Missverhältnis, Tatmittel, Gewerbsmäßigkeit, Bandenmitgliedschaft, Gefahrenlage und minder schwerer Fall sind Eingaben und werden nicht hergeleitet. Das Alter geht in Jahren ein (unter einundzwanzig als Alternative zur Zwangslage, unter achtzehn als Qualifikation).
- Der Versuch wird für die Grundtatbestände modelliert (§ 232 Abs. 4 für Abs. 1 und 2, § 232a Abs. 2, § 232b Abs. 2, § 233 Abs. 3, § 233a Abs. 2); Versuch der Qualifikationen, Konkurrenzen, Teilnahme und § 232b Abs. 4 in Verbindung mit § 232a Abs. 4 und 5 sind nur als Rahmen modelliert. Rechtsfolgenrahmen sind als Mitigation.Range abgebildet; die Wahl unter mehreren Rahmen bei zusammentreffenden Qualifikationen und minder schweren Fällen folgt der einfachsten Lesart.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-232-sexual` | Der Täter holt eine Frau in einer Notlage im Ausland zu sich, damit sie der Prostitution nachgeht. | Menschenhandel: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 24 | 0 |
| `stgb-232-labour` | Der Täter bringt die Arbeiter in einer Notlage in Unterkünfte, damit sie zu Hungerlöhnen arbeiten. | Menschenhandel: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Ausbeuterische Beschäftigung im Sinne des Abs. 1 Satz 1 Nr. 1 Buchstabe b | 23 | 0 |
| `stgb-232-not-ruthless` | Der Täter vermittelt Arbeiter zu ortsüblichen, wenn auch niedrigen Löhnen ohne Gewinnstreben. | — | 25 | 0 |
| `stgb-232-adult-no-plight` | Die erwachsene Frau handelt freiwillig und ohne Zwangslage. | — | 25 | 0 |
| `stgb-232-no-purpose` | Der Täter beherbergt die Frau in einer Notlage ohne Ausbeutungsabsicht. | — | 25 | 0 |
| `stgb-232-young-victim` | Das Opfer ist zwanzig Jahre alt und befindet sich in keiner Zwangslage. | Menschenhandel: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 24 | 0 |
| `stgb-232-force` | Der Täter zwingt die Frau mit Gewalt in seine Obhut, damit sie der Prostitution nachgeht. | Menschenhandel: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Menschenhandel mit Gewalt, Drohung, List oder Entführung: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 23 | 0 |
| `stgb-232-abduction` | Der Täter entführt die Frau, damit sie der Prostitution nachgeht. | Menschenhandel mit Gewalt, Drohung, List oder Entführung: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 24 | 0 |
| `stgb-232-minor` | Das Opfer ist sechzehn Jahre alt. | Menschenhandel: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Menschenhandel, Qualifikation: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 23 | 0 |
| `stgb-232-gang-force` | Die Bande wirbt das Opfer mit List an. | Menschenhandel: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Menschenhandel mit Gewalt, Drohung, List oder Entführung: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Menschenhandel, Qualifikation: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Menschenhandel nach Abs. 2, Qualifikation: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 21 | 0 |
| `stgb-232-attempt` | Der Täter versucht, die Frau in seine Wohnung zu bringen, scheitert aber. | Der Versuch ist strafbar | 24 | 0 |
| `stgb-232a-prostitution` | Der Täter veranlasst die Frau in einer Notlage, der Prostitution nachzugehen. | Zwangsprostitution: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 24 | 0 |
| `stgb-232a-attempt` | Der Täter versucht erfolglos, die Frau zur Prostitution zu veranlassen. | Der Versuch ist strafbar | 24 | 0 |
| `stgb-232a-no-inducement` | Die Frau geht aus eigenem Entschluss der Prostitution nach. | — | 25 | 0 |
| `stgb-232a-guile` | Der Täter täuscht die erwachsene Frau über ihre Arbeit und veranlasst sie zur Prostitution. | Zwangsprostitution mit Gewalt, Drohung oder List: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 24 | 0 |
| `stgb-232a-gang` | Eine Bande veranlasst die Frau zur Prostitution. | Zwangsprostitution: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Zwangsprostitution, Qualifikation: Freiheitsstrafe von 1 Jahr bis 10 Jahren (Abs. 1) beziehungsweise Freiheitsstrafe von 1 Jahr bis 15 Jahren (Abs. 3) | 23 | 0 |
| `stgb-232a-less` | Der Täter veranlasst die Frau zur Prostitution, die Umstände sind außergewöhnlich entlastend. | Zwangsprostitution: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Zwangsprostitution, minder schwerer Fall: Freiheitsstrafe von 3 Monaten bis 5 Jahren (Abs. 1) beziehungsweise Freiheitsstrafe von 6 Monaten bis 10 Jahren | 23 | 0 |
| `stgb-232b-labour` | Der Täter veranlasst den Arbeiter in einer Notlage zu einer ausbeuterischen Beschäftigung. | Ausbeuterische Beschäftigung im Sinne des Abs. 1 Satz 1 Nr. 1 Buchstabe b · Zwangsarbeit: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 23 | 0 |
| `stgb-232b-attempt` | Der Täter versucht erfolglos, den Arbeiter zur Arbeit zu veranlassen. | Ausbeuterische Beschäftigung im Sinne des Abs. 1 Satz 1 Nr. 1 Buchstabe b · Der Versuch ist strafbar | 21 | 0 |
| `stgb-232b-not-ruthless` | Die Arbeitsbedingungen sind nicht auffällig schlechter als üblich. | — | 25 | 0 |
| `stgb-232b-force-begging` | Der Täter zwingt den erwachsenen Mann mit Gewalt zur Bettelei, bei der er ausgebeutet wird. | Zwangsarbeit mit Gewalt, Drohung oder List: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 24 | 0 |
| `stgb-232b-minor-less` | Der Täter veranlasst die Sechzehnjährige zu ausbeuterischer Arbeit; der Fall ist minder schwer. | Ausbeuterische Beschäftigung im Sinne des Abs. 1 Satz 1 Nr. 1 Buchstabe b · Zwangsarbeit: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Qualifikation oder minder schwerer Fall nach § 232a Abs. 4 und 5 | 22 | 0 |
| `stgb-233-exploitation` | Der Täter lässt den Arbeiter in einer Notlage zu Hungerlöhnen arbeiten. | Ausbeuterische Beschäftigung im Sinne des Abs. 1 Satz 1 Nr. 1 Buchstabe b · Ausbeutung der Arbeitskraft: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 23 | 0 |
| `stgb-233-no-disproportion` | Der Täter lässt den Arbeiter zu ortsüblichen Bedingungen arbeiten. | — | 25 | 0 |
| `stgb-233-withheld` | Der Täter hält dem Arbeiter den Lohn vor und stürzt ihn in wirtschaftliche Not. | Ausbeuterische Beschäftigung im Sinne des Abs. 1 Satz 1 Nr. 1 Buchstabe b · Ausbeutung der Arbeitskraft: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Ausbeutung der Arbeitskraft, Qualifikation: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 22 | 0 |
| `stgb-233-withheld-no-need` | Der Täter hält dem Arbeiter den Lohn kurz zurück, ohne ihn in Not zu bringen. | Ausbeuterische Beschäftigung im Sinne des Abs. 1 Satz 1 Nr. 1 Buchstabe b · Ausbeutung der Arbeitskraft: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 23 | 0 |
| `stgb-233-minor` | Der Arbeiter ist siebzehn Jahre alt. | Ausbeuterische Beschäftigung im Sinne des Abs. 1 Satz 1 Nr. 1 Buchstabe b · Ausbeutung der Arbeitskraft: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Ausbeutung der Arbeitskraft, Qualifikation: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 22 | 0 |
| `stgb-233-attempt` | Der Täter versucht erfolglos, den Arbeiter auszubeuten. | Ausbeuterische Beschäftigung im Sinne des Abs. 1 Satz 1 Nr. 1 Buchstabe b · Der Versuch ist strafbar | 21 | 0 |
| `stgb-233-less` | Der Täter beutet den Arbeiter in einem minder schweren Fall aus. | Ausbeuterische Beschäftigung im Sinne des Abs. 1 Satz 1 Nr. 1 Buchstabe b · Ausbeutung der Arbeitskraft: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Minder schwerer Fall: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen (Abs. 1) beziehungsweise Freiheitsstrafe von 3 Monaten bis 5 Jahren (Abs. 2) | 22 | 0 |
| `stgb-233-promoting` | Die Vermittlerin vermittelt eine ausbeuterische Beschäftigung. | Vorschubleisten: Freiheitsstrafe bis zu zwei Jahren oder Geldstrafe | 24 | 0 |
| `stgb-233-promoting-harsher` | Die Vermittlerin vermittelt eine ausbeuterische Beschäftigung; die Tat ist bereits anderweitig schwerer bedroht. | Satz 1 gilt nicht: die Tat ist anderweitig mit schwererer Strafe bedroht | 24 | 0 |
| `stgb-233a-confinement` | Der Täter sperrt die Frau ein und lässt sie der Prostitution nachgehen. | Ausbeutung unter Ausnutzung einer Freiheitsberaubung: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 24 | 0 |
| `stgb-233a-no-confinement` | Die Frau ist nicht eingesperrt und geht der Prostitution nach. | — | 25 | 0 |
| `stgb-233a-attempt` | Der Täter versucht erfolglos, die Eingesperrte auszubeuten. | Der Versuch ist strafbar | 24 | 0 |
| `stgb-233a-minor` | Die eingesperrte Ausgebeutete ist fünfzehn Jahre alt. | Ausbeutung unter Ausnutzung einer Freiheitsberaubung: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Qualifikation: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 23 | 0 |
| `stgb-233a-less` | Der Täter beutet die eingesperrte Fünfzehnjährige in einem minder schweren Fall aus. | Ausbeutung unter Ausnutzung einer Freiheitsberaubung: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Qualifikation: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Minder schwerer Fall: Freiheitsstrafe von 3 Monaten bis 5 Jahren (Abs. 1) beziehungsweise Freiheitsstrafe von 6 Monaten bis 10 Jahren (Abs. 3) | 22 | 0 |

## Insolvenzstraftaten nach §§ 283, 283a, 283b, 283c, 283d StGB

[Quellenzuordnung](../sources/stgb-packages/insolvency.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/Insolvency.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 283 | 17 | 17 | 0 | 0 | als vollständig ausgewiesen |
| § 283a | 4 | 4 | 0 | 0 | als vollständig ausgewiesen |
| § 283b | 7 | 7 | 0 | 0 | als vollständig ausgewiesen |
| § 283c | 3 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 283d | 9 | 9 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Modelliert sind § 283 Abs. 1 (Einleitung und Nr. 1 bis 8, Nr. 7 mit Buchstaben a und b) bis Abs. 6, § 283a, § 283b, § 283c und § 283d vollständig; die Einleitungssätze der Abs. 4 und 5 des § 283 gehen in den Nummern auf. Die Konkurrenzen der Insolvenzstraftaten untereinander und mit § 266 oder § 263 werden nicht entschieden; im Modell können § 283 Abs. 1 Nr. 5 und § 283b nebeneinander festgestellt sein.
- Überschuldung, drohende und eingetretene Zahlungsunfähigkeit (§§ 17 bis 19 InsO), die einzelnen Bankrotthandlungen, ordnungsgemäße Wirtschaft, Vorsatz, Fahrlässigkeit, Leichtfertigkeit, Absicht und Wissentlichkeit, Anspruch des Gläubigers auf Sicherheit oder Befriedigung (kongruent oder inkongruent), Einwilligung, Gewinnsucht und die Gefahr für viele Personen sind Eingaben und werden nicht hergeleitet. Die Handlungen werden als Codes eingegeben (1 bis 8, Nr. 7 Buchstabe a als 7, Buchstabe b als 71); eine Handlung gilt nur als verwirklicht, wenn die Tat vollendet ist.
- Die objektive Strafbarkeitsbedingung (Zahlungseinstellung, Eröffnung oder Abweisung mangels Masse) ist für jede Tat eigens abzufragen; ihr zeitlicher oder ursächlicher Zusammenhang mit der Tat wird nicht geprüft. Die Fahrlässigkeit nach § 283 Abs. 5 und § 283b Abs. 2 ist auf die Codes der genannten Nummern beschränkt; Abs. 5 gilt mit dem Eingabewert der Kenntnis oder fahrlässigen Unkenntnis der Krise. Der Versuch wird als unmittelbares Ansetzen ohne Vollendung geprüft; Rücktritt und Versuchsmilderung nach § 49 Abs. 1 werden nicht berechnet.
- Die Regelbeispiele der §§ 283a und 283d Abs. 3 sind Eingaben mit Gegenbeweis der Regelwirkung; § 283a gilt nur für § 283 Abs. 1 bis 3, nicht für Abs. 4 und 5. Der Strafrahmen wird als Text ausgegeben (bis zu fünf Jahren, bis zu zwei Jahren, bis zu einem Jahr jeweils oder Geldstrafe; sechs Monate bis zehn Jahre bei besonders schweren Fällen); Strafzumessung im Einzelfall wird nicht modelliert.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-283-nr1-conceal` | Die überschuldete Schuldnerin schafft vor der Eröffnung des Insolvenzverfahrens Warenbestände beiseite. | Bankrott (§ 283 Abs. 1 Nr. 1): Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die objektive Strafbarkeitsbedingung ist erfüllt · Die Strafbarkeitsbedingung des § 283 Abs. 6 ist erfüllt | 22 | 0 |
| `stgb-283-no-crisis` | Die Inhaberin verschenkt Vermögen, ist aber weder überschuldet noch zahlungsunfähig; später wird dennoch das Verfahren eröffnet. | Die objektive Strafbarkeitsbedingung ist erfüllt · Die Strafbarkeitsbedingung des § 283 Abs. 6 ist erfüllt | 23 | 0 |
| `stgb-283-no-condition` | Die überschuldete Schuldnerin schafft Waren beiseite, stellt aber nicht ein und es kommt nicht zum Insolvenzverfahren; Abs. 6 fehlt. | — | 25 | 0 |
| `stgb-283-nr5-books` | Der zahlungsunfähige Kaufmann führt keine Handelsbücher, nachdem er seine Zahlungen eingestellt hat. | Bankrott (§ 283 Abs. 1 Nr. 5): Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die objektive Strafbarkeitsbedingung ist erfüllt · Verletzung der Buchführungspflicht (§ 283b Abs. 1 Nr. 1): Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Strafbarkeitsbedingung des § 283 Abs. 6 ist erfüllt | 21 | 0 |
| `stgb-283-nr2-nr3-speculation-credit` | Der Inhaber spekuliert mit Wertpapieren und verkauft auf Kredit beschaffte Waren weit unter Wert, während er überschuldet ist. | Bankrott (§ 283 Abs. 1 Nr. 2): Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Bankrott (§ 283 Abs. 1 Nr. 3): Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die objektive Strafbarkeitsbedingung ist erfüllt · Die Strafbarkeitsbedingung des § 283 Abs. 6 ist erfüllt | 21 | 0 |
| `stgb-283-nr6-records` | Der überschuldete Kaufmann vernichtet Geschäftsunterlagen vor Ablauf der Aufbewahrungsfrist. | Bankrott (§ 283 Abs. 1 Nr. 6): Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die objektive Strafbarkeitsbedingung ist erfüllt · Verletzung der Buchführungspflicht (§ 283b Abs. 1 Nr. 2): Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Strafbarkeitsbedingung des § 283 Abs. 6 ist erfüllt | 21 | 0 |
| `stgb-283-nr7-balance-sheet` | Der Kaufmann stellt in drohender Zahlungsunfähigkeit die Bilanz irreführend und das Inventar nicht rechtzeitig auf; das Verfahren wird eröffnet. | Bankrott (§ 283 Abs. 1 Nr. 7a): Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Bankrott (§ 283 Abs. 1 Nr. 7b): Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die objektive Strafbarkeitsbedingung ist erfüllt · Verletzung der Buchführungspflicht (§ 283b Abs. 1 Nr. 3a): Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Verletzung der Buchführungspflicht (§ 283b Abs. 1 Nr. 3b): Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Strafbarkeitsbedingung des § 283 Abs. 6 ist erfüllt | 19 | 0 |
| `stgb-283-nr8-other-reduction` | Die Schuldnerin verschleiert ihre geschäftlichen Verhältnisse in grob wirtschaftswidriger Weise, während sie überschuldet ist. | Bankrott (§ 283 Abs. 1 Nr. 4): Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Bankrott (§ 283 Abs. 1 Nr. 8): Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die objektive Strafbarkeitsbedingung ist erfüllt · Die Strafbarkeitsbedingung des § 283 Abs. 6 ist erfüllt | 21 | 0 |
| `stgb-283-abs2-causing` | Der Inhaber verspielt Betriebsvermögen und führt dadurch erst die Zahlungsunfähigkeit herbei; später wird die Eröffnung mangels Masse abgewiesen. | Bankrott durch Herbeiführen der Krise: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die objektive Strafbarkeitsbedingung ist erfüllt · Die Strafbarkeitsbedingung des § 283 Abs. 6 ist erfüllt | 22 | 0 |
| `stgb-283-abs3-attempt` | Die überschuldete Schuldnerin lässt Maschinen zum Abtransport bereitstellen, die Tat wird vor der Ausführung entdeckt. | Versuchter Bankrott: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen (Versuchsmilderung möglich) · Die objektive Strafbarkeitsbedingung ist erfüllt · Die Strafbarkeitsbedingung des § 283 Abs. 6 ist erfüllt | 22 | 0 |
| `stgb-283-abs4-unaware` | Der Kaufmann vernichtet Unterlagen vorsätzlich und erkennt aus Nachlässigkeit nicht, dass er zahlungsunfähig ist. | Fahrlässige Unkenntnis der Krise: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die objektive Strafbarkeitsbedingung ist erfüllt · Die Strafbarkeitsbedingung des § 283 Abs. 6 ist erfüllt | 22 | 0 |
| `stgb-283-abs4-reckless` | Die Geschäftsführerin spekuliert und führt die Überschuldung leichtfertig herbei. | Bankrott durch Herbeiführen der Krise: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Leichtfertiges Herbeiführen der Krise: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die objektive Strafbarkeitsbedingung ist erfüllt · Die Strafbarkeitsbedingung des § 283 Abs. 6 ist erfüllt | 21 | 0 |
| `stgb-283-abs5-negligent-books` | Aus Unachtsamkeit führt der Kaufmann die Bücher falsch und bemerkt die Überschuldung fahrlässig nicht. | Fahrlässige Handlung bei fahrlässiger Unkenntnis: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die objektive Strafbarkeitsbedingung ist erfüllt · Fahrlässige Verletzung der Buchführungspflicht: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Die Strafbarkeitsbedingung des § 283 Abs. 6 ist erfüllt | 21 | 0 |
| `stgb-283-abs5-negligent-causing` | Aus Unachtsamkeit führt der Kaufmann die Bücher so, dass er leichtfertig die eigene Zahlungsunfähigkeit herbeiführt. | Fahrlässige Handlung bei leichtfertigem Herbeiführen: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die objektive Strafbarkeitsbedingung ist erfüllt · Fahrlässige Verletzung der Buchführungspflicht: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Die Strafbarkeitsbedingung des § 283 Abs. 6 ist erfüllt | 21 | 0 |
| `stgb-283-abs5-not-listed` | Der Kaufmann schafft aus Unachtsamkeit Vermögen beiseite (Nr. 1); fahrlässiges Beiseiteschaffen ist nicht strafbar. | Die objektive Strafbarkeitsbedingung ist erfüllt · Die Strafbarkeitsbedingung des § 283 Abs. 6 ist erfüllt | 23 | 0 |
| `stgb-283a-gain` | Die überschuldete Schuldnerin schafft aus Gewinnsucht Vermögen beiseite. | Bankrott (§ 283 Abs. 1 Nr. 1): Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die objektive Strafbarkeitsbedingung ist erfüllt · Besonders schwerer Fall des Bankrotts: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Regelbeispiel Gewinnsucht: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Die Strafbarkeitsbedingung des § 283 Abs. 6 ist erfüllt | 20 | 0 |
| `stgb-283a-many-people` | Der Verwalter fremder Anlegergelder verbraucht sie in der Krise wissentlich und bringt viele Anleger in wirtschaftliche Not. | Bankrott (§ 283 Abs. 1 Nr. 1): Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die objektive Strafbarkeitsbedingung ist erfüllt · Besonders schwerer Fall des Bankrotts: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Regelbeispiel Gefährdung vieler Personen: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Die Strafbarkeitsbedingung des § 283 Abs. 6 ist erfüllt | 20 | 0 |
| `stgb-283a-rebutted` | Die Gewinnsucht liegt vor, die Regelwirkung ist durch besondere Umstände widerlegt. | Bankrott (§ 283 Abs. 1 Nr. 1): Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die objektive Strafbarkeitsbedingung ist erfüllt · Die Strafbarkeitsbedingung des § 283 Abs. 6 ist erfüllt | 22 | 0 |
| `stgb-283a-negligent-no-severe` | Bei fahrlässiger Unkenntnis nach Abs. 4 gibt es keinen besonders schweren Fall nach § 283a. | Fahrlässige Unkenntnis der Krise: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die objektive Strafbarkeitsbedingung ist erfüllt · Die Strafbarkeitsbedingung des § 283 Abs. 6 ist erfüllt | 22 | 0 |
| `stgb-283b-outside-crisis` | Der Kaufmann führt keine Bücher und hat Zahlungen eingestellt, war aber im Tatzeitpunkt weder überschuldet noch zahlungsunfähig. | Die objektive Strafbarkeitsbedingung ist erfüllt · Verletzung der Buchführungspflicht (§ 283b Abs. 1 Nr. 1): Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Strafbarkeitsbedingung des § 283 Abs. 6 ist erfüllt | 22 | 0 |
| `stgb-283b-no-condition` | Der Kaufmann führt keine Bücher, doch es fehlt jede Strafbarkeitsbedingung. | — | 25 | 0 |
| `stgb-283b-records-and-balance` | Der Kaufmann vernichtet Unterlagen vor Ablauf der Aufbewahrungsfrist und stellt die Bilanz falsch auf; das Verfahren wird eröffnet. | Die objektive Strafbarkeitsbedingung ist erfüllt · Verletzung der Buchführungspflicht (§ 283b Abs. 1 Nr. 2): Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Verletzung der Buchführungspflicht (§ 283b Abs. 1 Nr. 3a): Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Verletzung der Buchführungspflicht (§ 283b Abs. 1 Nr. 3b): Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Strafbarkeitsbedingung des § 283 Abs. 6 ist erfüllt | 20 | 0 |
| `stgb-283b-negligent` | Der Kaufmann lässt die Buchführung aus Unachtsamkeit liegen; nach Zahlungseinstellung entfällt Abs. 1, es bleibt die Fahrlässigkeitsvariante. | Die objektive Strafbarkeitsbedingung ist erfüllt · Fahrlässige Verletzung der Buchführungspflicht: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Die Strafbarkeitsbedingung des § 283 Abs. 6 ist erfüllt | 22 | 0 |
| `stgb-283c-incongruent-security` | Der zahlungsunfähige Schuldner bestellt einem Lieferanten, der nur eine ungesicherte Forderung hat, ein Pfandrecht, um ihn vor den anderen zu bevorzugen. | Gläubigerbegünstigung: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Strafbarkeitsbedingung des § 283 Abs. 6 ist erfüllt | 1 | 0 |
| `stgb-283c-congruent` | Der zahlungsunfähige Schuldner zahlt die fällige Rechnung des Lieferanten in der geschuldeten Art; die Befriedigung ist kongruent. | Die Strafbarkeitsbedingung des § 283 Abs. 6 ist erfüllt | 2 | 0 |
| `stgb-283c-premature` | Der Schuldner zahlt vorzeitig eine noch nicht fällige Forderung eines Gläubigers. | Gläubigerbegünstigung: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Strafbarkeitsbedingung des § 283 Abs. 6 ist erfüllt | 1 | 0 |
| `stgb-283c-attempt` | Der Schuldner will einem Gläubiger eine inkongruente Sicherheit einräumen, wird aber vor der Einräumung gestört. | Versuchte Gläubigerbegünstigung: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen (Versuchsmilderung möglich) · Die Strafbarkeitsbedingung des § 283 Abs. 6 ist erfüllt | 1 | 0 |
| `stgb-283c-no-knowledge` | Der Schuldner hält sich für solvent und zahlt vorzeitig. | Die Strafbarkeitsbedingung des § 283 Abs. 6 ist erfüllt | 2 | 0 |
| `stgb-283d-nr1-threatened` | Ein Freund schafft in Kenntnis der drohenden Zahlungsunfähigkeit des Schuldners dessen Maschinen mit dessen Einwilligung beiseite. | Schuldnerbegünstigung (Nr. 1): Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Strafbarkeitsbedingung in der Person des anderen ist erfüllt | 5 | 0 |
| `stgb-283d-nr2-in-proceedings` | Ein Verwandter versteckt nach Eröffnung des Verfahrens Wertgegenstände des Schuldners zu dessen Gunsten. | Schuldnerbegünstigung (Nr. 2): Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Strafbarkeitsbedingung in der Person des anderen ist erfüllt | 5 | 0 |
| `stgb-283d-no-consent` | Ein Dritter nimmt ohne Einwilligung und nicht zugunsten des Schuldners dessen Sachen weg. | Die Strafbarkeitsbedingung in der Person des anderen ist erfüllt | 6 | 0 |
| `stgb-283d-attempt` | Ein Dritter will Vermögen des Schuldners beiseiteschaffen, wird aber vorher gestellt. | Versuchte Schuldnerbegünstigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen (Versuchsmilderung möglich) · Die Strafbarkeitsbedingung in der Person des anderen ist erfüllt | 5 | 0 |
| `stgb-283d-severe-gain` | Der Dritte handelt aus Gewinnsucht, indem er sich einen Anteil des beiseitegeschafften Vermögens versprechen lässt. | Schuldnerbegünstigung (Nr. 1): Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall der Schuldnerbegünstigung: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Regelbeispiel Gewinnsucht: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Die Strafbarkeitsbedingung in der Person des anderen ist erfüllt | 3 | 0 |
| `stgb-283d-many-people` | Der Dritte bringt wissentlich viele Gläubiger in wirtschaftliche Not. | Schuldnerbegünstigung (Nr. 1): Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall der Schuldnerbegünstigung: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Regelbeispiel Gefährdung vieler Personen: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Die Strafbarkeitsbedingung in der Person des anderen ist erfüllt | 3 | 0 |
| `stgb-283d-no-condition` | Der andere hat weder eingestellt noch ist ein Verfahren eröffnet; die Strafbarkeitsbedingung fehlt. | — | 7 | 0 |

## Bannware, Beschädigung wichtiger Anlagen, Baugefährdung, tätige Reue, Führungsaufsicht und Einziehung nach §§ 297 und 318 bis 322 StGB

[Quellenzuordnung](../sources/stgb-packages/installations-and-construction.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/InstallationsAndConstruction.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 297 | 8 | 8 | 0 | 0 | als vollständig ausgewiesen |
| § 318 | 9 | 9 | 0 | 0 | als vollständig ausgewiesen |
| § 319 | 4 | 4 | 0 | 0 | als vollständig ausgewiesen |
| § 320 | 5 | 5 | 0 | 0 | Teilinventar |
| § 321 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 322 | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Modelliert sind § 297 und §§ 318 bis 322 StGB. §§ 297, 318, 319, 321 und 322 sind in jedem Absatz, Satz und jeder Nummer durch Aussagen abgedeckt. § 320 ist nur für die Verweise auf §§ 318 und 319 (Absatz 2 Nummern 3 und 4, Absatz 3 Nummer 1 Buchstaben c und d, Absatz 4) abgebildet; Absatz 1, Absatz 2 Nummern 1 und 2 (§§ 315, 315b), Absatz 3 Nummer 1 Buchstaben a und b sowie Nummer 2 (§ 316c) fehlen, deshalb ist § 320 nicht als vollständig ausgewiesen.
- Vorsatz, Fahrlässigkeit, das Wissen von Reeder, Schiffsführer, Halter und Führer, die Gefahr einer Beschlagnahme, Einziehung oder Bestrafung, die Eigenschaft als deutsches oder ausländisches Schiff und als Kraft- oder Luftfahrzeug, die Eigenschaft einer wichtigen Anlage, die Beschädigung, die konkrete Gefahr für Leib oder Leben, der Verstoß gegen die allgemein anerkannten Regeln der Technik, Freiwilligkeit, Gefahrabwendung und erheblicher Schaden sind Eingaben und werden nicht hergeleitet. Kausalität und Zurechnung der Gefahr werden nicht geprüft.
- Strafrahmen stehen nur als Text im Befund (Mitigation.Range). § 297 Abs. 4 ist als entsprechende Anwendung der Absätze 1 und 2 auf Kraft- und Luftfahrzeuge modelliert, wobei Halter und Führer die Felder von Reeder und Schiffsführer belegen; Absatz 3 (ausländische Fahrzeuge) wird für Fahrzeuge nicht gesondert abgebildet. § 297 Abs. 1 verlangt entweder Handeln ohne Wissen des Reeders oder Schiffsführers oder als Schiffsführer ohne Wissen des Reeders als Eingabe.
- § 320 Abs. 2 Nr. 3 und 4 mildern nach § 49 Abs. 2 (Mitigation.discretionary) oder lassen das Absehen von Strafe zu; die Ausübung des Ermessens bleibt dem Gericht. Die Abwendung ohne Zutun des Täters nach Absatz 4 genügt bei ernsthaftem Bemühen und ist als Eingabe abgebildet.
- § 321 und § 322 verweisen auf Kataloge von Straftaten (§§ 306 bis 306c, 307 bis 314, 316c); ob die Tat im Katalog steht, ist Eingabe und nicht aus anderen Paketen hergeleitet. §§ 318 und 319 stehen nicht in den Katalogen; deshalb ist die Einziehung nach § 322 für diese Taten nicht festgestellt. § 322 sagt nur, dass eingezogen werden kann; Ermessen, § 74 ff. und Dritteinziehung sind nicht berechnet.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-297-seizure` | Ein Matrose bringt ohne Wissen von Reeder und Schiffsführer Waffen an Bord eines deutschen Schiffes; dem Schiff droht die Beschlagnahme. | Sache ohne Wissen des Reeders oder Schiffsführers an Bord eines deutschen Schiffes gebracht oder genommen · Beförderung verursacht die Gefahr einer Beschlagnahme oder Einziehung für Schiff oder Ladung · Gefährdung eines Schiffes durch Bannware: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 28 | 0 |
| `stgb-297-punishment` | Ein Passagier schmuggelt Betäubungsmittel an Bord; dem Schiffsführer droht Bestrafung. | Sache ohne Wissen des Reeders oder Schiffsführers an Bord eines deutschen Schiffes gebracht oder genommen · Beförderung verursacht die Gefahr einer Bestrafung des Reeders oder Schiffsführers · Gefährdung eines Schiffes durch Bannware: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 28 | 0 |
| `stgb-297-captain` | Der Schiffsführer lädt ohne Wissen des Reeders Bannware, der Reeder riskiert die Beschlagnahme. | Sache ohne Wissen des Reeders oder Schiffsführers an Bord eines deutschen Schiffes gebracht oder genommen · Beförderung verursacht die Gefahr einer Beschlagnahme oder Einziehung für Schiff oder Ladung · Gefährdung eines Schiffes durch Bannware: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 28 | 0 |
| `stgb-297-owner` | Der Reeder lässt ohne Wissen des Schiffsführers Bannware laden; dem Schiffsführer droht Bestrafung. | Reeder bringt ohne Wissen des Schiffsführers Bannware an Bord: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 30 | 0 |
| `stgb-297-foreign` | Ein ausländisches Schiff, das im Inland Ladung genommen hat, wird mit Bannware beladen. | Bannware auf ausländischem Schiff mit inländischer Ladung (Absatz 1 Nr. 1): Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 30 | 0 |
| `stgb-297-vehicle` | Der Fahrer lädt ohne Wissen des Halters Bannware in einen Lastwagen; dem Halter droht Bestrafung. | Bannware in Kraft- oder Luftfahrzeugen: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Halter und Führer treten an die Stelle von Reeder und Schiffsführer | 29 | 0 |
| `stgb-297-knowledge` | Reeder und Schiffsführer wissen von der Ladung. | — | 31 | 0 |
| `stgb-297-foreign-ship-no-cargo` | Ein ausländisches Schiff hat keine Ladung im Inland genommen. | — | 31 | 0 |
| `stgb-297-no-risk` | Die Sache bringt weder Beschlagnahme noch Bestrafung. | Sache ohne Wissen des Reeders oder Schiffsführers an Bord eines deutschen Schiffes gebracht oder genommen | 30 | 0 |
| `stgb-318-dike` | Der Täter reißt einen Deich ein und gefährdet dadurch das Leben von Anwohnern. | Beschädigung wichtiger Anlagen mit Gefährdung: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Fahrlässige Gefahrverursachung in den Fällen des Absatzes 1 | 29 | 0 |
| `stgb-318-attempt` | Der Täter setzt zur Zerstörung einer Schleuse an, beschädigt sie aber noch nicht. | Der Versuch ist strafbar | 30 | 0 |
| `stgb-318-harm` | Der Dammbruch verursacht eine schwere Gesundheitsschädigung. | Beschädigung wichtiger Anlagen mit Gefährdung: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Schwere oder massenhafte Gesundheitsschädigung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Fahrlässige Gefahrverursachung in den Fällen des Absatzes 1 | 28 | 0 |
| `stgb-318-death` | Der Dammbruch verursacht den Tod eines Menschen. | Beschädigung wichtiger Anlagen mit Gefährdung: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Tod eines Menschen verursacht: Freiheitsstrafe von 3 Jahren bis 15 Jahren · Fahrlässige Gefahrverursachung in den Fällen des Absatzes 1 | 28 | 0 |
| `stgb-318-less-harm` | Die Gesundheitsschädigung ist ein minder schwerer Fall. | Beschädigung wichtiger Anlagen mit Gefährdung: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Schwere oder massenhafte Gesundheitsschädigung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Minder schwerer Fall des Absatzes 3: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Fahrlässige Gefahrverursachung in den Fällen des Absatzes 1 | 27 | 0 |
| `stgb-318-less-death` | Der Todesfall ist ein minder schwerer Fall. | Beschädigung wichtiger Anlagen mit Gefährdung: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Tod eines Menschen verursacht: Freiheitsstrafe von 3 Jahren bis 15 Jahren · Minder schwerer Fall des Absatzes 4: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Fahrlässige Gefahrverursachung in den Fällen des Absatzes 1 | 27 | 0 |
| `stgb-318-negligent-danger` | Der Täter beschädigt eine Brücke vorsätzlich, verursacht die Gefahr aber nur fahrlässig. | Fahrlässige Gefahrverursachung in den Fällen des Absatzes 1 · Gefahr fahrlässig verursacht · Fahrlässige Gefährdung durch Beschädigung wichtiger Anlagen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 28 | 0 |
| `stgb-318-fully-negligent` | Der Täter beschädigt fahrlässig eine Brücke und verursacht die Gefahr fahrlässig. | Fahrlässig gehandelt und Gefahr fahrlässig verursacht · Fahrlässige Gefährdung durch Beschädigung wichtiger Anlagen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 29 | 0 |
| `stgb-318-no-danger` | Niemand wird durch die Beschädigung gefährdet. | — | 31 | 0 |
| `stgb-318-no-facility` | Der beschädigte Gegenstand ist keine wichtige Anlage. | — | 31 | 0 |
| `stgb-319-construction` | Ein Bauleiter missachtet beim Bau die anerkannten Regeln der Technik und gefährdet Arbeiter. | Baugefährdung bei Planung, Leitung oder Ausführung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 30 | 0 |
| `stgb-319-installation` | Ein Gewerbetreibender baut Gasleitungen entgegen den anerkannten Regeln der Technik ein und gefährdet Bewohner. | Gefährdung beim Einbau technischer Einrichtungen in Ausübung eines Berufs oder Gewerbes: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 30 | 0 |
| `stgb-319-negligent-danger` | Der Bauleiter verstößt vorsätzlich gegen die Regeln, verursacht die Gefahr aber fahrlässig. | Baugefährdung, Gefahr fahrlässig verursacht: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 30 | 0 |
| `stgb-319-fully-negligent` | Der Handwerker verstößt fahrlässig gegen die Regeln und verursacht die Gefahr fahrlässig. | Fahrlässige Baugefährdung, Gefahr fahrlässig verursacht: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 30 | 0 |
| `stgb-319-no-breach` | Der Bau folgt den anerkannten Regeln der Technik. | — | 31 | 0 |
| `stgb-319-not-trade` | Der Einbau erfolgt nicht in Ausübung eines Berufs oder Gewerbes. | — | 31 | 0 |
| `stgb-320-facility-averted` | Der Täter wendet die Gefahr eines Dammbruchs freiwillig ab, bevor ein erheblicher Schaden entsteht. | Beschädigung wichtiger Anlagen mit Gefährdung: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Fahrlässige Gefahrverursachung in den Fällen des Absatzes 1 · Milderung nach § 49 Abs. 2 möglich: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen; Absehen von Strafe möglich | 28 | 0 |
| `stgb-320-construction-averted` | Der Bauleiter lässt den Bau freiwillig sichern, bevor ein erheblicher Schaden entsteht. | Baugefährdung bei Planung, Leitung oder Ausführung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Milderung nach § 49 Abs. 2 möglich: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen; Absehen von Strafe möglich | 29 | 0 |
| `stgb-320-after-damage` | Die Gefahr wird erst nach einem erheblichen Schaden abgewendet. | Beschädigung wichtiger Anlagen mit Gefährdung: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Fahrlässige Gefahrverursachung in den Fällen des Absatzes 1 | 29 | 0 |
| `stgb-320-negligent-facility` | Der Täter wendet die Gefahr nach fahrlässiger Beschädigung freiwillig und rechtzeitig ab. | Fahrlässig gehandelt und Gefahr fahrlässig verursacht · Fahrlässige Gefährdung durch Beschädigung wichtiger Anlagen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Keine Strafe: Gefahr freiwillig abgewendet, bevor ein erheblicher Schaden entsteht | 28 | 0 |
| `stgb-320-negligent-construction` | Der Handwerker bemüht sich ernsthaft; Dritte wenden die Gefahr rechtzeitig ab. | Fahrlässige Baugefährdung, Gefahr fahrlässig verursacht: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Keine Strafe: Gefahr freiwillig abgewendet, bevor ein erheblicher Schaden entsteht · Wird die Gefahr ohne Zutun des Täters abgewendet, genügt sein freiwilliges und ernsthaftes Bemühen | 28 | 0 |
| `stgb-320-no-effort` | Dritte wenden die Gefahr ab; der Täter hat sich nicht bemüht. | Beschädigung wichtiger Anlagen mit Gefährdung: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Fahrlässige Gefahrverursachung in den Fällen des Absatzes 1 | 29 | 0 |
| `stgb-321-listed` | Der Täter hat eine in § 321 genannte Tat begangen. | Beschädigung wichtiger Anlagen mit Gefährdung: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Fahrlässige Gefahrverursachung in den Fällen des Absatzes 1 · Das Gericht kann Führungsaufsicht anordnen (§ 68 Abs. 1) | 28 | 0 |
| `stgb-321-unlisted` | Die Tat nach § 318 gehört nicht zu den Taten des § 321. | Beschädigung wichtiger Anlagen mit Gefährdung: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Fahrlässige Gefahrverursachung in den Fällen des Absatzes 1 | 29 | 0 |
| `stgb-322-instrument` | Der Täter hat ein Gerät zur Begehung einer Sprengstofftat gebraucht. | Beschädigung wichtiger Anlagen mit Gefährdung: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Fahrlässige Gefahrverursachung in den Fällen des Absatzes 1 · Gegenstände können eingezogen werden · Einziehung von Tatprodukten und Tatmitteln möglich | 27 | 0 |
| `stgb-322-object` | Der Gegenstand der Vergiftung (§ 314) wird eingezogen. | Beschädigung wichtiger Anlagen mit Gefährdung: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Fahrlässige Gefahrverursachung in den Fällen des Absatzes 1 · Gegenstände können eingezogen werden · Einziehung von Beziehungsgegenständen möglich | 27 | 0 |
| `stgb-322-not-listed` | Die Tat nach § 318 oder § 319 steht nicht im Katalog des § 322. | Beschädigung wichtiger Anlagen mit Gefährdung: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Fahrlässige Gefahrverursachung in den Fällen des Absatzes 1 | 29 | 0 |

## Beleidigung, üble Nachrede, Verleumdung und Strafantrag nach §§ 185, 186, 187, 194 StGB

[Quellenzuordnung](../sources/stgb-packages/insult.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/Insult.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 185 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 186 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 187 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 194 | 3 | 3 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Missachtung, Tatsachenbehauptung, Eignung zur Herabwürdigung, Wahrheit, Wissen und Form der Begehung sind Eingaben; die Abgrenzung von Werturteil und Tatsache, Formalbeleidigung und Wahrnehmung berechtigter Interessen (§ 193) ist nicht modelliert.
- Wer nach § 186 die Wahrheit beweisen muss, ist als Eingabe 'erweislich wahr' abgebildet; Beweisfragen und Beweislast im Verfahren sind nicht Teil des Pakets.
- Von § 194 sind Absatz 1 Satz 1 und 2 und Absatz 3 Satz 1 modelliert; Antragsfrist, Antragsberechtigte, Widerspruchsrecht, Verunglimpfung Verstorbener (Absatz 2), Behördenanträge (Absatz 3 Satz 2, 3) und die Ermächtigung nach Absatz 4 sind nicht modelliert. §§ 188 und 192a, Konkurrenzen und Straffreierklärung (§ 199) sind nicht Teil des Pakets.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-185-insult` | Ida Roth beschimpft ihre Nachbarin im Treppenhaus. | Beleidigung: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt | 4 | 0 |
| `stgb-185-public` | Ida Roth beschimpft die Nachbarin auf dem Marktplatz vor vielen Leuten. | Beleidigung: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt | 4 | 0 |
| `stgb-185-physical` | Ida Roth ohrfeigt die Nachbarin, um sie zu demütigen. | Beleidigung: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt | 4 | 0 |
| `stgb-185-none` | Ida Roth äußert nur eine Meinung ohne Missachtung. | — | 6 | 0 |
| `stgb-186-rumour` | Bert Fink erzählt, der Bäcker betrüge seine Kunden; beweisen kann er es nicht. | Üble Nachrede: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt | 4 | 0 |
| `stgb-186-proven-true` | Bert Fink erzählt, der Bäcker sei verurteilt worden; das Urteil liegt vor. | — | 6 | 0 |
| `stgb-186-believed-true` | Bert Fink glaubt das Gerücht, es stellt sich als falsch heraus. | Üble Nachrede: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt | 4 | 0 |
| `stgb-187-lie` | Bert Fink erfindet die Betrugsgeschichte, obwohl er weiß, dass sie falsch ist. | Üble Nachrede: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Verleumdung: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt | 3 | 0 |
| `stgb-187-credit` | Bert Fink behauptet wider besseres Wissen, der Betrieb sei zahlungsunfähig. | Verleumdung: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt | 4 | 0 |
| `stgb-187-online` | Bert Fink verbreitet die Lüge in einem öffentlichen Netzwerk. | Üble Nachrede: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Verleumdung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt | 3 | 0 |
| `stgb-194-persecution` | Ein Beitrag im Netz beleidigt einen Verfolgten wegen seiner Verfolgung; kein Antrag nötig. | Beleidigung: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Ein Antrag ist nicht erforderlich | 4 | 0 |
| `stgb-194-official` | Ida Roth beschimpft einen Polizisten im Dienst. | Beleidigung: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt · Auch der Dienstvorgesetzte kann den Antrag stellen | 3 | 0 |

## Versicherungsmissbrauch und Kreditbetrug nach §§ 265, 265b StGB

[Quellenzuordnung](../sources/stgb-packages/insurance-and-credit-fraud.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/InsuranceAndCreditFraud.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 265 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 265b | 9 | 9 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Modelliert sind § 265 Abs. 1 und 2 sowie § 265b Abs. 1 (Einleitung, Nr. 1 Buchstabe a und b mit dem Vorteils- und Erheblichkeitsmerkmal, Nr. 2), Abs. 2 Satz 1 und 2 und Abs. 3 Nr. 1 und 2; kein Satz ist übersprungen. Die Rechtsfolge (Freiheitsstrafe bis zu drei Jahren oder Geldstrafe) wird als Strafrahmen im Befund ausgegeben.
- Versicherung der Sache, Handlung, Absicht der Leistungserlangung, Strafbarkeit nach § 263 (Subsidiarität: ist sie festgestellt, entfällt § 265), Betriebs- und Unternehmensbegriff, Kreditart, Unrichtigkeit oder Unvollständigkeit der Unterlagen oder Angaben, schriftliche Form, Vorteil, Erheblichkeit, Mitteilungspflicht und Freiwilligkeit der tätigen Reue sind Eingaben; sie werden nicht hergeleitet. § 265 Abs. 2 ist als unmittelbares Ansetzen ohne vollendete Handlung geprüft; § 263 selbst wird nicht subsumiert.
- Bei § 265b Abs. 1 Nr. 2 ist der Vorteil für den Kreditnehmer nicht Voraussetzung (nur Erheblichkeit); die Verschlechterung muss bei der Vorlage nicht mitgeteilt worden sein. Der Antrag auf Kredit eines Betriebs gegenüber einem Kreditgeber, der selbst Betrieb oder Unternehmen ist, wird als eine Eingabe je Merkmal geführt. Die Straflosigkeit nach Abs. 2 wird nur als Folge einer festgestellten Tat nach Abs. 1 ausgegeben; Konkurrenzen mit § 263 und die Strafzumessung werden nicht modelliert.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-265-arson-insured-car` | Der Täter zündet sein vollkaskoversichertes Auto an, um die Versicherungssumme zu erhalten. | Versicherungsmissbrauch: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 1 | 0 |
| `stgb-265-not-insured` | Der Täter zerstört seine Vase, die nicht versichert ist, und meldet nichts. | — | 2 | 0 |
| `stgb-265-no-purpose` | Der Täter beschädigt versehentlich seine versicherte Kamera und meldet den Schaden erst danach. | — | 2 | 0 |
| `stgb-265-fraud-also-punishable` | Der Täter lässt sein versichertes Auto beiseiteschaffen und täuscht die Versicherung über den Diebstahl; die Versicherung zahlt irrtumsbedingt. | — | 2 | 0 |
| `stgb-265-attempt` | Der Täter schüttet Benzin über sein versichertes Haus und wird beim Anzünden gestört. | Der Versuch des Versicherungsmissbrauchs ist strafbar | 1 | 0 |
| `stgb-265b-false-balance-sheet` | Der Geschäftsführer legt der Bank eine geschönte Bilanz für einen Betriebsmittelkredit vor. | Kreditbetrug durch unrichtige Unterlagen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 4 | 0 |
| `stgb-265b-false-written-statement` | Der Inhaber macht in einem Kreditantrag für seine GmbH schriftlich falsche Angaben zu den Umsätzen. | Kreditbetrug durch unrichtige schriftliche Angaben: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 4 | 0 |
| `stgb-265b-oral-only` | Der Inhaber beschönigt nur mündlich die Auftragslage; Unterlagen und schriftliche Angaben sind richtig. | — | 5 | 0 |
| `stgb-265b-concealed-worsening` | Der Geschäftsführer verschweigt bei Vorlage der Bilanz einen inzwischen eingetretenen Großverlust. | Kreditbetrug durch Verschweigen von Verschlechterungen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 4 | 0 |
| `stgb-265b-private-loan` | Der Täter beantragt ein Privatdarlehen für ein Auto und beschönigt sein Einkommen. | — | 5 | 0 |
| `stgb-265b-no-advantage` | Die unrichtige Bilanz verschlechtert die Aussichten des Antragstellers und ist nicht vorteilhaft. | — | 5 | 0 |
| `stgb-265b-repentance-prevented` | Der Täter widerruft den Antrag und verhindert so die Auszahlung des Kredits freiwillig. | Kreditbetrug durch unrichtige Unterlagen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Straflosigkeit wegen tätiger Reue: Der Täter verhindert die Leistung | 3 | 0 |
| `stgb-265b-repentance-effort` | Die Bank zahlt aus eigenem Grund nicht aus; der Täter hatte sich zuvor freiwillig und ernsthaft um die Rücknahme bemüht. | Kreditbetrug durch unrichtige Unterlagen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Straflosigkeit wegen tätiger Reue: ernsthaftes Bemühen bei unterbliebener Leistung | 3 | 0 |
| `stgb-265b-no-repentance` | Der Täter bereut innerlich, tut aber nichts und die Bank zahlt aus. | Kreditbetrug durch unrichtige Unterlagen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 4 | 0 |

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

## Vollrausch nach § 323a StGB

[Quellenzuordnung](../sources/stgb-packages/intoxication.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/Intoxication.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 323a | 3 | 2 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Modelliert sind § 323a Abs. 1 bis 3 vollständig.
- Rausch, Vorsatz oder Fahrlässigkeit beim Sichversetzen, Rechtswidrigkeit der Rauschtat, Schuldunfähigkeit (§ 20) beziehungsweise deren Nichtausschließbarkeit sowie das Antragserfordernis der Rauschtat sind Eingaben; sie werden nicht hergeleitet. Die Rauschtat selbst wird nicht auf ihre Tatbestandsmerkmale geprüft.
- Die Deckelung nach Abs. 2 wird nur über die Höchstdauer der Freiheitsstrafe der Rauschtat gebildet (Minimum über maxMonths); Geldstrafe und Mindeststrafen der Rauschtat bleiben unberücksichtigt. Die Frage, ob die Rauschtat objektive Bedingung der Strafbarkeit ist, und Konkurrenzen werden nicht geprüft.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-323a-1-drunk` | Bruno trinkt sich vorsätzlich in einen Rausch, verletzt im Rausch Paul und ist dabei schuldunfähig. | Vollrausch: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Vollrausch, Strafrahmen durch die Rauschtat gedeckelt: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Vollrausch ist verfolgbar: Antrag nicht erforderlich oder gestellt | 0 | 0 |
| `stgb-323a-1-not-excludable` | Bruno trinkt sich fahrlässig in einen Rausch und schlägt jemanden; seine Schuldunfähigkeit ist nicht auszuschließen. | Vollrausch: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Vollrausch, Strafrahmen durch die Rauschtat gedeckelt: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Vollrausch ist verfolgbar: Antrag nicht erforderlich oder gestellt | 0 | 0 |
| `stgb-323a-1-culpable` | Bruno ist trotz Alkohol schuldfähig; er wird wegen der Tat selbst bestraft, nicht nach § 323a. | — | 3 | 0 |
| `stgb-323a-1-no-intoxicant` | Bruno ist übermüdet und handelt im Dämmerzustand; ein Rauschmittel hat er nicht genommen. | — | 3 | 0 |
| `stgb-323a-1-lawful-deed` | Bruno wehrt im Rausch einen Angriff in Notwehr ab; die Tat ist nicht rechtswidrig. | — | 3 | 0 |
| `stgb-323a-2-capped` | Die Rauschtat ist ein Hausfriedensbruch mit Höchststrafe von einem Jahr; der Vollrausch ist darauf gedeckelt. | Vollrausch: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Vollrausch, Strafrahmen durch die Rauschtat gedeckelt: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Vollrausch ist verfolgbar: Antrag nicht erforderlich oder gestellt | 0 | 0 |
| `stgb-323a-3-no-complaint` | Die Rauschtat ist ein Antragsdelikt; es fehlt der Strafantrag. | Vollrausch: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Vollrausch, Strafrahmen durch die Rauschtat gedeckelt: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 1 | 0 |
| `stgb-323a-3-complaint` | Die Rauschtat ist ein Antragsdelikt; der Verletzte hat Strafantrag gestellt. | Vollrausch: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Vollrausch, Strafrahmen durch die Rauschtat gedeckelt: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Vollrausch ist verfolgbar: Antrag nicht erforderlich oder gestellt | 0 | 0 |

## Freiheitsberaubung, Nötigung und Bedrohung nach §§ 239–241 StGB

[Quellenzuordnung](../sources/stgb-packages/liberty-offences.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/LibertyOffences.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 239 | 7 | 6 | 0 | 0 | als vollständig ausgewiesen |
| § 240 | 7 | 6 | 0 | 0 | als vollständig ausgewiesen |
| § 241 | 4 | 3 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Vorsatz, Gewalt oder Drohung, Verwerflichkeit, Regelwirkung, Qualifikationsmerkmale und der minder schwere Fall sind Eingaben; die Verwerflichkeitsprüfung des § 240 Abs. 2 und die Frage, ob ein minder schwerer oder besonders schwerer Fall vorliegt, werden nicht berechnet.
- Ein Verbrechen als angedrohte Tat fällt nur unter § 241 Abs. 2, die übrigen Katalogtaten des Abs. 1 nur unter Abs. 1 (Spezialität); Abs. 4 hebt den jeweiligen Rahmen an.
- Die für die angedrohte Tat geltenden Vorschriften über den Strafantrag (§ 241 Abs. 5) sind nicht modelliert.
- Gerichtete Strafzumessung, Geldstrafe im Einzelnen (§ 40) und Konkurrenzen (z. B. zu §§ 249, 253, 255) sind nicht Teil des Pakets.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-239-lock-up` | Der Täter sperrt seinen Mitbewohner einen Nachmittag lang im Keller ein. | Freiheitsberaubung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 8 | 0 |
| `stgb-239-attempt` | Der Täter will den Mitbewohner einsperren, dieser entkommt, bevor der Schlüssel gedreht ist. | Freiheitsberaubung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 8 | 0 |
| `stgb-239-no-intent` | Der Hausmeister schließt versehentlich eine Person ein, ohne dies zu bemerken. | — | 9 | 0 |
| `stgb-239-week` | Das Opfer wird zehn Tage im Keller festgehalten. | Freiheitsberaubung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Freiheitsberaubung nach Absatz 3: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 7 | 0 |
| `stgb-239-week-less-severe` | Das Opfer wird acht Tage festgehalten, aber versorgt und gut behandelt, minder schwerer Fall. | Freiheitsberaubung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Freiheitsberaubung nach Absatz 3: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 7 | 0 |
| `stgb-239-health` | Das Opfer erleidet durch die Gefangenschaft eine schwere Traumafolgestörung. | Freiheitsberaubung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Freiheitsberaubung nach Absatz 3: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 7 | 0 |
| `stgb-239-death` | Das Opfer erstickt im verschlossenen Raum. | Freiheitsberaubung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Freiheitsberaubung mit Todesfolge: Freiheitsstrafe von 3 Jahren bis 15 Jahren | 7 | 0 |
| `stgb-239-death-less-severe` | Das eingeschlossene Opfer stirbt, weil es entgegen der Absprache keine Hilfe rief, minder schwerer Fall. | Freiheitsberaubung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Freiheitsberaubung mit Todesfolge: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 7 | 0 |
| `stgb-240-reprehensible` | Der Täter droht, intime Fotos zu veröffentlichen, wenn das Opfer nicht zahlt. | Nötigung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 8 | 0 |
| `stgb-240-not-reprehensible` | Die Gläubigerin droht mit Strafanzeige, um eine berechtigte Forderung durchzusetzen; die Drohung ist nicht verwerflich. | — | 9 | 0 |
| `stgb-240-attempt` | Der Täter hält das Opfer fest, dieses lässt sich aber nicht beirren. | Freiheitsberaubung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Nötigung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 0 |
| `stgb-240-severe-official` | Ein Polizist droht mit einer Festnahme und lässt sich Geld geben. | Nötigung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall der Nötigung: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 7 | 0 |
| `stgb-240-severe-rebutted` | Ein Amtsträger nötigt unter Missbrauch der Stellung, die Umstände entkräften die Regelwirkung. | Nötigung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 8 | 0 |
| `stgb-240-severe-pregnant` | Der Partner droht der Schwangeren mit Trennung, wenn sie das Kind nicht abtreibt. | Nötigung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall der Nötigung: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 7 | 0 |
| `stgb-241-1-misdemeanor` | Der Täter kündigt an, den Nachbarn zusammenzuschlagen. | Bedrohung mit einer Tat unterhalb eines Verbrechens: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen | 8 | 0 |
| `stgb-241-1-no-listed-offence` | Der Täter droht, den Nachbarn bei einem Verein zu verleumden. | — | 9 | 0 |
| `stgb-241-2-felony` | Der Täter kündigt an, den Nachbarn umzubringen. | Bedrohung mit einem Verbrechen: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 8 | 0 |
| `stgb-241-3-feigned` | Der Anrufer behauptet wider besseres Wissen, in der Wohnung des Opfers sei eine Bombe versteckt. | Vortäuschen eines bevorstehenden Verbrechens: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 8 | 0 |
| `stgb-241-4-public-misdemeanor` | Der Täter kündigt in einer Versammlung an, einen Kritiker zu schlagen. | Bedrohung mit einer Tat unterhalb eines Verbrechens: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Öffentlich begangene Bedrohung: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 0 |
| `stgb-241-4-public-felony` | Der Täter kündigt in einem Netzwerk öffentlich einen Mord an. | Bedrohung mit einem Verbrechen: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Öffentlich begangene Bedrohung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 0 |

## Beschimpfung von Bekenntnissen, Störung der Religionsausübung und von Bestattungsfeiern, Störung der Totenruhe, Schwangerschaftsabbruch und Beratung nach §§ 166, 167, 167a, 168, 218 bis 219b StGB

[Quellenzuordnung](../sources/stgb-packages/life-and-religion.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/LifeAndReligion.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 166 | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |
| § 167 | 4 | 4 | 0 | 0 | als vollständig ausgewiesen |
| § 167a | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 168 | 6 | 5 | 0 | 0 | als vollständig ausgewiesen |
| § 218 | 10 | 10 | 0 | 0 | als vollständig ausgewiesen |
| § 218a | 8 | 8 | 0 | 0 | als vollständig ausgewiesen |
| § 218b | 7 | 3 | 0 | 0 | als vollständig ausgewiesen |
| § 218c | 7 | 7 | 0 | 0 | als vollständig ausgewiesen |
| § 219 | 3 | 3 | 0 | 0 | Teilinventar |
| § 219b | 4 | 4 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Modelliert sind §§ 166, 167, 167a, 168, 218, 218a, 218b, 218c, 219 und 219b StGB. Nicht modelliert ist § 217 (geschäftsmäßige Förderung der Selbsttötung): Das Bundesverfassungsgericht hat die Vorschrift mit Urteil vom 26.02.2020 (2 BvR 2347/15 u. a.) für nichtig erklärt; sie bleibt daher einer eigenen Entscheidung vorbehalten. §§ 214, 215, 219a, 219c, 219d, 220 und 220a sind weggefallen. Vollständig erfasst (inventoryComplete) sind alle Paragraphen außer § 219; dort ist nur Absatz 2 (Beratungsstelle, Bescheinigung, Ausschluss des abbrechenden Arztes) modelliert, die Zweckbestimmung des Absatzes 1 steht als Auslegungsprogramm ohne Tatbestandsfolge und trägt keinen Befund.
- Vorsatz, Absicht, Wissentlichkeit, Öffentlichkeit, Eignung zur Störung des öffentlichen Friedens, Beschimpfung, Störung, grobe Weise, beschimpfender Unfug, Befugnis, Gewahrsam, Beratung, Bescheinigung, Einwilligung, Indikation, Schwangerschaftsdauer, ärztliche Feststellung und Täterstellung sind Eingaben (`Evidence`) mit Voreinstellung unbekannt und werden nicht hergeleitet; eine unbekannte oder bestrittene Tatsache stellt keinen Befund fest. Die Schwangerschaftsdauer ist als Wochenzahl seit der Empfängnis eingegeben (`weeks`); fehlt sie, bleiben die Wochenfristen offen. Unbefugtheit (§ 168 Abs. 1) ist als Fehlen der Befugnis modelliert: Der Befund verlangt festgestellt `nein` bei der Befugnis.
- §§ 166 und 167: Die Eignung zur Störung des öffentlichen Friedens ist Tatbestandsmerkmal und Eingabe; ohne festgestelltes `ja` entsteht kein Befund. Öffentlich oder Verbreiten eines Inhalts genügt jeweils alternativ. § 167 Abs. 2 ist als Gleichstellung der Feiern einer Weltanschauungsvereinigung mit dem Gottesdienst gelesen und auf beide Nummern erstreckt; der Befund nach Abs. 2 stellt die Gleichstellungsfälle fest, der Strafrahmen (bis zu drei Jahre oder Geldstrafe) ist als `Mitigation.Range` ausgegeben. § 167a verlangt absichtliches oder wissentliches Stören.
- § 168: Die Wegnahme verlangt die Unbefugtheit (festgestellt keine Befugnis); beschimpfender Unfug an Leichen, Leibesfrüchten oder Asche und die Beschädigung oder der Unfug an Totenstätten brauchen sie nicht. Der Versuch (Abs. 3) ist als unmittelbares Ansetzen zu einer Tat nach Abs. 1 oder 2 ohne festgestellte Vollendung modelliert; ist die Vollendung offen, entsteht kein Versuchsbefund.
- § 218: Der Befund des Abs. 1 verlangt, dass weder der Tatbestandsausschluss nach § 218a Abs. 1, noch die Rechtfertigung nach § 218a Abs. 2 oder 3, noch die Straflosigkeit der Schwangeren nach § 218a Abs. 4 Satz 1 festgestellt ist (festgestellt `nein` bei mindestens einer Voraussetzung jeder dieser Vorschriften). Abs. 3 (Strafrahmen bis zu einem Jahr) ist für die Schwangere modelliert, Abs. 1 für alle anderen Täter. Der besonders schwere Fall (Abs. 2) ist für die Schwangere nicht vorgesehen, weil Abs. 3 die Tat der Schwangeren abschließend regelt (Auslegung). Die Regelbeispiele (gegen den Willen der Schwangeren; leichtfertige Gefahr des Todes oder einer schweren Gesundheitsschädigung) begründen die Regelwirkung, die entfällt, wenn ausnahmsweise kein besonders schwerer Fall vorliegt (Eingabe `atypical`); sonstige besonders schwere Fälle sind über die Eingabe `heavyOther` abgedeckt. Der Versuch (Abs. 4) ist für Dritte strafbar, für die Schwangere straflos; er verlangt ein festgestelltes Fehlen der Vollendung und der Ausschluss- oder Rechtfertigungsgründe nach § 218a Abs. 1 bis 3. Abs. 1 Satz 2 ist als eigener Befund über die Eingabe `beforeNidation` modelliert.
- § 218a: Abs. 1 verlangt Verlangen, Bescheinigung nach § 219 Abs. 2 Satz 2 über eine mindestens drei Tage zurückliegende Beratung, Arzt und höchstens zwölf Wochen. Die Bescheinigung ist über § 219 Abs. 2 (anerkannte Stelle, Datum und Name, nicht der abbrechende Arzt) modelliert; Beratung und Bescheinigung sind Eingaben. Abs. 3 ist als eigener Rechtfertigungsfall neben Abs. 2 gelesen, nicht als Fiktion innerhalb von Abs. 2. Abs. 4 Satz 2 ist eine Kann-Vorschrift; der Befund prüft nur die Voraussetzungen (Tat der Schwangeren, die nicht nach Satz 1 straflos ist, und besondere Bedrängnis), nicht das Ermessen. Die Vorschriften des Schwangerschaftskonfliktgesetzes werden nicht geprüft.
- § 218b Abs. 1 Satz 1 stellt einen Abbruch in den Fällen des § 218a Abs. 2 oder 3 ohne schriftliche Feststellung eines anderen Arztes fest, wenn die Tat nicht nach § 218 strafbar ist (abgeleitet aus dem Befund nach § 218). Satz 2 (unrichtige Feststellung) verlangt als Eingabe, dass die Tat nicht in § 218 mit Strafe bedroht ist (etwa als Teilnahme); die Teilnahme ist nicht gesondert modelliert. Satz 3 und § 218c Abs. 2 stellen die Straflosigkeit der Schwangeren fest. § 218b Abs. 2 Satz 1 ist als Verbot für einen Arzt mit Untersagung und rechtskräftiger Verurteilung, Satz 2 als Kann-Vorschrift (nur Voraussetzungen) gelesen. § 218c Abs. 1 Nr. 3 und 4 bestimmen die Fälle des § 218a Abs. 1 über Verlangen, Arzt und zwölf Wochen (ohne Bescheinigung), damit die Pflichtverletzung nicht an der fehlenden Beratungsbescheinigung scheitert; § 218c verlangt ebenfalls, dass die Tat nicht nach § 218 strafbar ist.
- § 219b: Die Absicht, rechtswidrige Taten nach § 218 zu fördern, die Eignung der Mittel und das Inverkehrbringen sind Eingaben. Die Straflosigkeit der Teilnahme der Frau (Abs. 2) ist als Ausnahme vom Strafbarkeitsbefund modelliert; die Einziehung (Abs. 3) ist eine Kann-Vorschrift, der Befund prüft nur Tat und Tatbezug. Das Ermessen der Gerichte und die Wirkungen des § 218a für die Rechtswidrigkeit der geförderten Taten sind nicht modelliert.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-166-creed` | Der Täter beschimpft öffentlich das Bekenntnis anderer in einer Weise, die den öffentlichen Frieden stören kann. | Beschimpfung des Bekenntnisses anderer in einer den öffentlichen Frieden störenden Weise · Beschimpfung von Bekenntnissen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 1 | 51 |
| `stgb-166-not-peace` | Die Beschimpfung ist nicht geeignet, den öffentlichen Frieden zu stören. | — | 3 | 51 |
| `stgb-166-private` | Die Äußerung fällt nicht öffentlich und ohne Verbreiten eines Inhalts. | — | 1 | 53 |
| `stgb-166-no-intent` | Der Täter handelt ohne Vorsatz. | — | 34 | 20 |
| `stgb-166-spread` | Der Täter verbreitet einen beschimpfenden Inhalt, ohne öffentlich zu sprechen. | Beschimpfung des Bekenntnisses anderer in einer den öffentlichen Frieden störenden Weise · Beschimpfung von Bekenntnissen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 1 | 51 |
| `stgb-166-church` | Der Täter beschimpft öffentlich die Gebräuche einer im Inland bestehenden Kirche. | Beschimpfung einer Kirche, Religionsgesellschaft oder Weltanschauungsvereinigung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 2 | 51 |
| `stgb-166-church-open` | Ob die Beschimpfung eine Einrichtung oder Gebräuche betrifft, ist offen. | — | 2 | 52 |
| `stgb-167-service` | Der Täter stört absichtlich und grob einen Gottesdienst. | Absichtliche und grobe Störung eines Gottesdienstes · Störung der Religionsausübung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 4 | 48 |
| `stgb-167-not-gross` | Die Störung ist nicht grob. | — | 6 | 48 |
| `stgb-167-no-purpose` | Der Täter stört nicht absichtlich. | — | 6 | 48 |
| `stgb-167-worldview` | Der Täter stört die Feier einer inländischen Weltanschauungsvereinigung. | Entsprechende Feiern einer Weltanschauungsvereinigung stehen dem Gottesdienst gleich | 5 | 48 |
| `stgb-167-mischief` | Der Täter verübt beschimpfenden Unfug in einer Kirche. | Beschimpfender Unfug an einem dem Gottesdienst gewidmeten Ort · Störung der Religionsausübung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 4 | 48 |
| `stgb-167-mischief-elsewhere` | Der Ort ist dem Gottesdienst nicht gewidmet. | — | 6 | 48 |
| `stgb-167-mischief-worldview` | Der Unfug geschieht an einem Ort einer Weltanschauungsvereinigung. | Entsprechende Feiern einer Weltanschauungsvereinigung stehen dem Gottesdienst gleich | 5 | 48 |
| `stgb-167a-funeral` | Der Täter stört wissentlich eine Bestattungsfeier. | Absichtliche oder wissentliche Störung einer Bestattungsfeier · Störung einer Bestattungsfeier: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 1 | 51 |
| `stgb-167a-purpose` | Der Täter stört die Feier absichtlich. | Absichtliche oder wissentliche Störung einer Bestattungsfeier · Störung einer Bestattungsfeier: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 0 | 52 |
| `stgb-167a-neither` | Der Täter stört weder absichtlich noch wissentlich. | — | 3 | 51 |
| `stgb-167a-no-funeral` | Es handelt sich nicht um eine Bestattungsfeier. | — | 3 | 51 |
| `stgb-168-removal` | Der Täter nimmt unbefugt die Urne aus dem Gewahrsam der Angehörigen. | Wegnahme aus dem Gewahrsam des Berechtigten · Störung der Totenruhe: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 4 | 48 |
| `stgb-168-authorised` | Der Täter ist zur Wegnahme befugt. | — | 6 | 48 |
| `stgb-168-no-taking` | Der Täter nimmt nichts weg. | — | 6 | 48 |
| `stgb-168-mischief` | Der Täter treibt beschimpfenden Unfug mit einem Leichnam, ohne ihn wegzunehmen. | Beschimpfender Unfug an Leichen, Leibesfrüchten oder Asche · Störung der Totenruhe: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 3 | 49 |
| `stgb-168-grave` | Der Täter zerstört ein Grabmal. | Zerstörung oder Beschädigung einer Totenstätte: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 5 | 48 |
| `stgb-168-grave-mischief` | Der Täter verübt beschimpfenden Unfug auf einem Friedhof. | Beschimpfender Unfug an einer Totenstätte: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 4 | 49 |
| `stgb-168-no-site` | Die Stätte ist keine Aufbahrungs-, Beisetzungs- oder Totengedenkstätte. | — | 6 | 48 |
| `stgb-168-attempt` | Der Täter setzt zur Wegnahme einer Urne an, wird aber gestört. | Der Versuch ist strafbar | 0 | 53 |
| `stgb-168-attempt-completed` | Die Tat ist vollendet. | — | 3 | 51 |
| `stgb-168-attempt-open` | Ob die Tat vollendet ist, ist offen. | — | 0 | 54 |
| `stgb-218-third-party` | Ein Nichtarzt bricht ohne Beratung eine Schwangerschaft ab. | Abbruch einer Schwangerschaft · Schwangerschaftsabbruch: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Seit der Empfängnis nicht mehr als zwölf Wochen | 24 | 27 |
| `stgb-218-nidation` | Die Wirkung tritt vor Abschluß der Einnistung ein. | Kein Schwangerschaftsabbruch: Wirkung vor Abschluß der Einnistung · Seit der Empfängnis nicht mehr als zwölf Wochen | 23 | 29 |
| `stgb-218-no-intent` | Der Täter handelt ohne Vorsatz. | Seit der Empfängnis nicht mehr als zwölf Wochen | 41 | 12 |
| `stgb-218-against-will` | Der Täter handelt gegen den Willen der Schwangeren. | Abbruch einer Schwangerschaft · Schwangerschaftsabbruch: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall des Schwangerschaftsabbruchs: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Regelbeispiele eines besonders schweren Falls · Handeln gegen den Willen der Schwangeren · Seit der Empfängnis nicht mehr als zwölf Wochen | 21 | 27 |
| `stgb-218-atypical` | Trotz Handelns gegen den Willen liegt ein ausnahmsweise nicht besonders schwerer Fall vor. | Abbruch einer Schwangerschaft · Schwangerschaftsabbruch: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Regelbeispiele eines besonders schweren Falls · Handeln gegen den Willen der Schwangeren · Seit der Empfängnis nicht mehr als zwölf Wochen | 22 | 27 |
| `stgb-218-reckless` | Der Täter gefährdet die Schwangere leichtfertig an Leben und Gesundheit. | Abbruch einer Schwangerschaft · Schwangerschaftsabbruch: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall des Schwangerschaftsabbruchs: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Regelbeispiele eines besonders schweren Falls · Leichtfertige Gefahr des Todes oder einer schweren Gesundheitsschädigung der Schwangeren · Seit der Empfängnis nicht mehr als zwölf Wochen | 21 | 27 |
| `stgb-218-other-heavy` | Ein besonders schwerer Fall liegt aus anderen Gründen vor. | Abbruch einer Schwangerschaft · Schwangerschaftsabbruch: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall des Schwangerschaftsabbruchs: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Seit der Empfängnis nicht mehr als zwölf Wochen | 23 | 27 |
| `stgb-218-pregnant` | Die Schwangere bricht selbst ab, ohne Beratung und ohne Arzt. | Abbruch einer Schwangerschaft · Schwangerschaftsabbruch durch die Schwangere: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Seit der Empfängnis nicht mehr als zwölf Wochen | 23 | 28 |
| `stgb-218-attempt` | Der Täter setzt zum Abbruch an, der Abbruch gelingt nicht. | Der Versuch ist strafbar · Abbruch einer Schwangerschaft · Schwangerschaftsabbruch: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Seit der Empfängnis nicht mehr als zwölf Wochen | 22 | 27 |
| `stgb-218-pregnant-attempt` | Die Schwangere versucht den Abbruch. | Der Versuch ist strafbar · Abbruch einer Schwangerschaft · Schwangerschaftsabbruch durch die Schwangere: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Die Schwangere wird nicht wegen Versuchs bestraft · Seit der Empfängnis nicht mehr als zwölf Wochen | 21 | 28 |
| `stgb-218a-counselled` | Beratung, Bescheinigung, Arzt und acht Wochen seit der Empfängnis. | Abbruch einer Schwangerschaft · Der Tatbestand des § 218 ist nicht verwirklicht · Verlangen und Bescheinigung über eine Beratung mindestens drei Tage vor dem Eingriff · Der Abbruch wird von einem Arzt vorgenommen · Seit der Empfängnis nicht mehr als zwölf Wochen · Beratung durch eine anerkannte Schwangerschaftskonfliktberatungsstelle · Bescheinigung mit Datum des letzten Beratungsgesprächs und Namen der Schwangeren · Der abbrechende Arzt ist als Berater ausgeschlossen | 18 | 28 |
| `stgb-218a-late` | Der Eingriff erfolgt nach der zwölften Woche. | Abbruch einer Schwangerschaft · Schwangerschaftsabbruch: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Verlangen und Bescheinigung über eine Beratung mindestens drei Tage vor dem Eingriff · Der Abbruch wird von einem Arzt vorgenommen · Beratung durch eine anerkannte Schwangerschaftskonfliktberatungsstelle · Bescheinigung mit Datum des letzten Beratungsgesprächs und Namen der Schwangeren · Der abbrechende Arzt ist als Berater ausgeschlossen | 23 | 24 |
| `stgb-218a-no-wait` | Die Beratung lag weniger als drei Tage zurück. | Abbruch einer Schwangerschaft · Schwangerschaftsabbruch: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Der Abbruch wird von einem Arzt vorgenommen · Seit der Empfängnis nicht mehr als zwölf Wochen · Beratung durch eine anerkannte Schwangerschaftskonfliktberatungsstelle · Bescheinigung mit Datum des letzten Beratungsgesprächs und Namen der Schwangeren · Der abbrechende Arzt ist als Berater ausgeschlossen | 21 | 26 |
| `stgb-218a-wait` | Die Schwangere hat sich mindestens drei Tage zuvor beraten lassen. | Abbruch einer Schwangerschaft · Der Tatbestand des § 218 ist nicht verwirklicht · Verlangen und Bescheinigung über eine Beratung mindestens drei Tage vor dem Eingriff · Der Abbruch wird von einem Arzt vorgenommen · Seit der Empfängnis nicht mehr als zwölf Wochen · Beratung durch eine anerkannte Schwangerschaftskonfliktberatungsstelle · Bescheinigung mit Datum des letzten Beratungsgesprächs und Namen der Schwangeren · Der abbrechende Arzt ist als Berater ausgeschlossen | 18 | 28 |
| `stgb-218a-doctor-counsellor` | Der abbrechende Arzt hat auch beraten. | Abbruch einer Schwangerschaft · Schwangerschaftsabbruch: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Der Abbruch wird von einem Arzt vorgenommen · Seit der Empfängnis nicht mehr als zwölf Wochen · Beratung durch eine anerkannte Schwangerschaftskonfliktberatungsstelle · Bescheinigung mit Datum des letzten Beratungsgesprächs und Namen der Schwangeren | 22 | 26 |
| `stgb-218a-medical` | Ein Arzt bricht mit Einwilligung zur Abwendung einer Lebensgefahr ab. | Abbruch einer Schwangerschaft · Der Abbruch wird von einem Arzt vorgenommen · Seit der Empfängnis nicht mehr als zwölf Wochen · Nicht rechtswidrig: medizinische Indikation | 17 | 33 |
| `stgb-218a-medical-avoidable` | Die Gefahr ist auf andere zumutbare Weise abwendbar. | Abbruch einer Schwangerschaft · Der Abbruch wird von einem Arzt vorgenommen · Seit der Empfängnis nicht mehr als zwölf Wochen | 17 | 34 |
| `stgb-218a-crime` | Die Schwangerschaft beruht auf einer Vergewaltigung, Abbruch in der achten Woche. | Abbruch einer Schwangerschaft · Der Abbruch wird von einem Arzt vorgenommen · Seit der Empfängnis nicht mehr als zwölf Wochen · Die Voraussetzungen des Absatzes 2 gelten nach einer Sexualstraftat als erfüllt | 17 | 33 |
| `stgb-218a-crime-late` | Seit der Empfängnis sind vierzehn Wochen vergangen. | Abbruch einer Schwangerschaft · Der Abbruch wird von einem Arzt vorgenommen | 19 | 33 |
| `stgb-218a-pregnant` | Die Schwangere lässt nach Beratung in der zwanzigsten Woche abbrechen. | Abbruch einer Schwangerschaft · Der Abbruch wird von einem Arzt vorgenommen · Die Schwangere ist nicht nach § 218 strafbar · Beratung durch eine anerkannte Schwangerschaftskonfliktberatungsstelle · Bescheinigung mit Datum des letzten Beratungsgesprächs und Namen der Schwangeren · Der abbrechende Arzt ist als Berater ausgeschlossen | 22 | 26 |
| `stgb-218a-pregnant-late` | Die Schwangere lässt in der vierundzwanzigsten Woche abbrechen. | Abbruch einer Schwangerschaft · Schwangerschaftsabbruch durch die Schwangere: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Der Abbruch wird von einem Arzt vorgenommen · Beratung durch eine anerkannte Schwangerschaftskonfliktberatungsstelle · Bescheinigung mit Datum des letzten Beratungsgesprächs und Namen der Schwangeren · Der abbrechende Arzt ist als Berater ausgeschlossen | 23 | 25 |
| `stgb-218a-distress` | Die Schwangere befand sich in besonderer Bedrängnis. | Abbruch einer Schwangerschaft · Schwangerschaftsabbruch durch die Schwangere: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Seit der Empfängnis nicht mehr als zwölf Wochen · Das Gericht kann von Strafe absehen (Voraussetzungen erfüllt) | 23 | 27 |
| `stgb-218b-no-finding` | Ein Arzt bricht nach medizinischer Indikation ab, ohne dass die Feststellung eines anderen Arztes vorlag. | Abbruch einer Schwangerschaft · Der Abbruch wird von einem Arzt vorgenommen · Seit der Empfängnis nicht mehr als zwölf Wochen · Nicht rechtswidrig: medizinische Indikation · Abbruch ohne schriftliche Feststellung eines anderen Arztes in den Fällen des § 218a Abs. 2 oder 3 · Abbruch ohne ärztliche Feststellung: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen | 17 | 31 |
| `stgb-218b-with-finding` | Die schriftliche Feststellung eines anderen Arztes lag vor. | Abbruch einer Schwangerschaft · Der Abbruch wird von einem Arzt vorgenommen · Seit der Empfängnis nicht mehr als zwölf Wochen · Nicht rechtswidrig: medizinische Indikation | 19 | 31 |
| `stgb-218b-pregnant` | Die Schwangere selbst bricht ohne Feststellung ab. | Abbruch einer Schwangerschaft · Der Abbruch wird von einem Arzt vorgenommen · Seit der Empfängnis nicht mehr als zwölf Wochen · Nicht rechtswidrig: medizinische Indikation · Abbruch ohne schriftliche Feststellung eines anderen Arztes in den Fällen des § 218a Abs. 2 oder 3 · Die Schwangere ist nicht nach Satz 1 oder 2 strafbar | 16 | 32 |
| `stgb-218b-false-finding` | Ein Arzt stellt wider besseres Wissen eine unrichtige Indikation fest. | Wider besseres Wissen unrichtige ärztliche Feststellung · Unrichtige ärztliche Feststellung: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 0 | 52 |
| `stgb-218b-honest` | Der Arzt irrt sich nur. | — | 2 | 52 |
| `stgb-218b-barred` | Dem Arzt ist die Feststellung untersagt, er ist rechtskräftig verurteilt. | Wider besseres Wissen unrichtige ärztliche Feststellung · Unrichtige ärztliche Feststellung: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Der Arzt darf keine Feststellungen nach § 218a Abs. 2 oder 3 treffen | 0 | 51 |
| `stgb-218b-trial` | Gegen den Arzt ist das Hauptverfahren eröffnet. | Wider besseres Wissen unrichtige ärztliche Feststellung · Unrichtige ärztliche Feststellung: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Vorläufige Untersagung im Ermessen möglich | 0 | 51 |
| `stgb-218c-duty` | Ein Arzt bricht nach der Beratung ab, ohne der Frau Gelegenheit zur Darlegung ihrer Gründe zu geben. | Abbruch einer Schwangerschaft · Der Tatbestand des § 218 ist nicht verwirklicht · Verlangen und Bescheinigung über eine Beratung mindestens drei Tage vor dem Eingriff · Der Abbruch wird von einem Arzt vorgenommen · Seit der Empfängnis nicht mehr als zwölf Wochen · Schwangerschaftsabbruch unter Verletzung ärztlicher Pflichten · Keine Gelegenheit, die Gründe darzulegen · Ärztliche Pflichtverletzung bei einem Schwangerschaftsabbruch: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Beratung durch eine anerkannte Schwangerschaftskonfliktberatungsstelle · Bescheinigung mit Datum des letzten Beratungsgesprächs und Namen der Schwangeren · Der abbrechende Arzt ist als Berater ausgeschlossen | 21 | 22 |
| `stgb-218c-chance` | Der Frau ist Gelegenheit gegeben worden. | Abbruch einer Schwangerschaft · Der Tatbestand des § 218 ist nicht verwirklicht · Verlangen und Bescheinigung über eine Beratung mindestens drei Tage vor dem Eingriff · Der Abbruch wird von einem Arzt vorgenommen · Seit der Empfängnis nicht mehr als zwölf Wochen · Beratung durch eine anerkannte Schwangerschaftskonfliktberatungsstelle · Bescheinigung mit Datum des letzten Beratungsgesprächs und Namen der Schwangeren · Der abbrechende Arzt ist als Berater ausgeschlossen | 24 | 22 |
| `stgb-218c-no-counselling` | Der Arzt hat nicht über den Eingriff beraten. | Abbruch einer Schwangerschaft · Der Tatbestand des § 218 ist nicht verwirklicht · Verlangen und Bescheinigung über eine Beratung mindestens drei Tage vor dem Eingriff · Der Abbruch wird von einem Arzt vorgenommen · Seit der Empfängnis nicht mehr als zwölf Wochen · Schwangerschaftsabbruch unter Verletzung ärztlicher Pflichten · Keine ärztliche Beratung über die Bedeutung des Eingriffs · Ärztliche Pflichtverletzung bei einem Schwangerschaftsabbruch: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Beratung durch eine anerkannte Schwangerschaftskonfliktberatungsstelle · Bescheinigung mit Datum des letzten Beratungsgesprächs und Namen der Schwangeren · Der abbrechende Arzt ist als Berater ausgeschlossen | 21 | 22 |
| `stgb-218c-no-duration` | Der Arzt hat die Dauer der Schwangerschaft nicht geprüft. | Abbruch einer Schwangerschaft · Der Tatbestand des § 218 ist nicht verwirklicht · Verlangen und Bescheinigung über eine Beratung mindestens drei Tage vor dem Eingriff · Der Abbruch wird von einem Arzt vorgenommen · Seit der Empfängnis nicht mehr als zwölf Wochen · Schwangerschaftsabbruch unter Verletzung ärztlicher Pflichten · Keine Prüfung der Dauer der Schwangerschaft · Ärztliche Pflichtverletzung bei einem Schwangerschaftsabbruch: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Beratung durch eine anerkannte Schwangerschaftskonfliktberatungsstelle · Bescheinigung mit Datum des letzten Beratungsgesprächs und Namen der Schwangeren · Der abbrechende Arzt ist als Berater ausgeschlossen | 21 | 22 |
| `stgb-218c-doctor-counsel` | Der Arzt hat die Frau selbst nach § 219 beraten. | Abbruch einer Schwangerschaft · Der Tatbestand des § 218 ist nicht verwirklicht · Verlangen und Bescheinigung über eine Beratung mindestens drei Tage vor dem Eingriff · Der Abbruch wird von einem Arzt vorgenommen · Seit der Empfängnis nicht mehr als zwölf Wochen · Schwangerschaftsabbruch unter Verletzung ärztlicher Pflichten · Beratung nach § 219 durch den abbrechenden Arzt · Ärztliche Pflichtverletzung bei einem Schwangerschaftsabbruch: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Beratung durch eine anerkannte Schwangerschaftskonfliktberatungsstelle · Bescheinigung mit Datum des letzten Beratungsgesprächs und Namen der Schwangeren · Der abbrechende Arzt ist als Berater ausgeschlossen | 21 | 22 |
| `stgb-218c-pregnant` | Die Schwangere ist beteiligt. | Abbruch einer Schwangerschaft · Der Tatbestand des § 218 ist nicht verwirklicht · Verlangen und Bescheinigung über eine Beratung mindestens drei Tage vor dem Eingriff · Der Abbruch wird von einem Arzt vorgenommen · Seit der Empfängnis nicht mehr als zwölf Wochen · Die Schwangere ist nicht nach § 218 strafbar · Schwangerschaftsabbruch unter Verletzung ärztlicher Pflichten · Keine Gelegenheit, die Gründe darzulegen · Beratung nach § 219 durch den abbrechenden Arzt · Die Schwangere ist nicht nach Absatz 1 strafbar · Beratung durch eine anerkannte Schwangerschaftskonfliktberatungsstelle · Bescheinigung mit Datum des letzten Beratungsgesprächs und Namen der Schwangeren · Der abbrechende Arzt ist als Berater ausgeschlossen | 19 | 22 |
| `stgb-218c-punished-218` | Die Tat ist bereits nach § 218 strafbar. | Abbruch einer Schwangerschaft · Schwangerschaftsabbruch: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Seit der Empfängnis nicht mehr als zwölf Wochen · Keine Gelegenheit, die Gründe darzulegen | 24 | 26 |
| `stgb-219-certificate` | Eine anerkannte Beratungsstelle stellt die Bescheinigung aus; Berater ist nicht der abbrechende Arzt. | Abbruch einer Schwangerschaft · Der Tatbestand des § 218 ist nicht verwirklicht · Verlangen und Bescheinigung über eine Beratung mindestens drei Tage vor dem Eingriff · Der Abbruch wird von einem Arzt vorgenommen · Seit der Empfängnis nicht mehr als zwölf Wochen · Beratung durch eine anerkannte Schwangerschaftskonfliktberatungsstelle · Bescheinigung mit Datum des letzten Beratungsgesprächs und Namen der Schwangeren · Der abbrechende Arzt ist als Berater ausgeschlossen | 18 | 28 |
| `stgb-219-unrecognised` | Die Beratungsstelle ist nicht anerkannt. | Abbruch einer Schwangerschaft · Schwangerschaftsabbruch: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Der Abbruch wird von einem Arzt vorgenommen · Seit der Empfängnis nicht mehr als zwölf Wochen · Bescheinigung mit Datum des letzten Beratungsgesprächs und Namen der Schwangeren · Der abbrechende Arzt ist als Berater ausgeschlossen | 22 | 26 |
| `stgb-219-no-certificate` | Es wird keine Bescheinigung ausgestellt. | Abbruch einer Schwangerschaft · Schwangerschaftsabbruch: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Der Abbruch wird von einem Arzt vorgenommen · Seit der Empfängnis nicht mehr als zwölf Wochen · Beratung durch eine anerkannte Schwangerschaftskonfliktberatungsstelle · Der abbrechende Arzt ist als Berater ausgeschlossen | 22 | 26 |
| `stgb-219-doctor-counsels` | Der abbrechende Arzt hat selbst beraten. | Abbruch einer Schwangerschaft · Schwangerschaftsabbruch: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Der Abbruch wird von einem Arzt vorgenommen · Seit der Empfängnis nicht mehr als zwölf Wochen · Beratung durch eine anerkannte Schwangerschaftskonfliktberatungsstelle · Bescheinigung mit Datum des letzten Beratungsgesprächs und Namen der Schwangeren | 22 | 26 |
| `stgb-219b-circulation` | Der Täter verkauft Abtreibungsmittel, um rechtswidrige Abbrüche zu fördern. | Inverkehrbringen von Mitteln zum Schwangerschaftsabbruch in Förderungsabsicht · Inverkehrbringen von Mitteln zum Abbruch der Schwangerschaft: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Einziehung der Mittel oder Gegenstände im Ermessen möglich | 1 | 50 |
| `stgb-219b-no-aim` | Der Täter handelt nicht in Förderungsabsicht. | — | 4 | 50 |
| `stgb-219b-woman` | Die Frau, die ihren Abbruch vorbereitet, beteiligt sich. | Inverkehrbringen von Mitteln zum Schwangerschaftsabbruch in Förderungsabsicht · Die Teilnahme der Frau, die den Abbruch vorbereitet, ist straflos · Einziehung der Mittel oder Gegenstände im Ermessen möglich | 1 | 50 |
| `stgb-219b-unrelated` | Die Mittel beziehen sich nicht auf die Tat. | Inverkehrbringen von Mitteln zum Schwangerschaftsabbruch in Förderungsabsicht · Inverkehrbringen von Mitteln zum Abbruch der Schwangerschaft: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 2 | 50 |

## Verfolgungsverjährung nach §§ 78–78c StGB

[Quellenzuordnung](../sources/stgb-packages/limitation.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/Limitation.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 78 | 8 | 2 | 0 | 0 | Teilinventar |
| § 78a | 2 | 0 | 0 | 0 | als vollständig ausgewiesen |
| § 78b | 1 | 1 | 0 | 0 | Teilinventar |
| § 78c | 3 | 0 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Die Frist beginnt am Tag der Beendigung oder des späteren Erfolgs und endet mit Ablauf des Vortags des entsprechenden Jahrestags; nach einer Unterbrechung beginnt sie am Tag der Unterbrechungshandlung neu. Die Unterbrechungshandlungen nach § 78c Abs. 1 und ihr Zeitpunkt nach Abs. 2 sind festgestellt.
- Das Ruhen nach § 78b Abs. 1, 2 und 4–6, § 78 Abs. 1 Satz 2, § 78c Abs. 5 und die Vollstreckungsverjährung (§§ 79 ff.) sind nicht modelliert; die Paragraphen sind deshalb nur teilweise inventarisiert.
- Die Frist richtet sich nach dem Höchstmaß des Regelstrafrahmens; Sonderstrafrahmen bleiben nach § 78 Abs. 4 außer Betracht (Lean-Satz).

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-78-theft-barred` | Ein Diebstahl vom 10. März 2020 wird am 10. März 2025 erstmals verfolgt. | Die Verjährungsfrist beträgt 5 Jahre · Die Verfolgungsverjährung beginnt am 2020-03-10 und endet mit Ablauf des 2025-03-09 · Die Verjährung schließt die Ahndung der Tat und die Anordnung von Maßnahmen aus | 0 | 0 |
| `stgb-78-theft-last-day` | Die Verfolgung beginnt am 9. März 2025. | Die Verjährungsfrist beträgt 5 Jahre · Die Verfolgungsverjährung beginnt am 2020-03-10 und endet mit Ablauf des 2025-03-09 | 1 | 0 |
| `stgb-78c-interrupted` | Die erste Vernehmung im Januar 2024 unterbricht die Verjährung; geprüft wird im März 2029. | Die Verjährungsfrist beträgt 5 Jahre · Die Verfolgungsverjährung beginnt am 2020-03-10 und endet mit Ablauf des 2029-01-14 · Die Verjährung schließt die Ahndung der Tat und die Anordnung von Maßnahmen aus | 0 | 0 |
| `stgb-78c-absolute` | Eine Anklage 2028 würde die Frist bis 2033 verlängern, die absolute Grenze endet aber im März 2030. | Die Verjährungsfrist beträgt 5 Jahre · Die Verfolgungsverjährung beginnt am 2020-03-10 und endet mit Ablauf des 2030-03-09 · Die Verjährung schließt die Ahndung der Tat und die Anordnung von Maßnahmen aus | 0 | 0 |
| `stgb-78c-4-other-accused` | Nur die Mitbeschuldigte wurde vernommen. | Die Verjährungsfrist beträgt 5 Jahre · Die Verfolgungsverjährung beginnt am 2020-03-10 und endet mit Ablauf des 2025-03-09 · Die Verjährung schließt die Ahndung der Tat und die Anordnung von Maßnahmen aus | 0 | 0 |
| `stgb-78a-later-result` | Der zum Tatbestand gehörende Erfolg tritt erst über ein Jahr nach der Handlung ein. | Die Verjährungsfrist beträgt 5 Jahre · Die Verfolgungsverjährung beginnt am 2021-08-01 und endet mit Ablauf des 2026-07-31 | 1 | 0 |
| `stgb-78-3-1-robbery-death` | Raub mit Todesfolge ist mit lebenslanger Freiheitsstrafe bedroht. | Die Verjährungsfrist beträgt 30 Jahre · Die Verfolgungsverjährung beginnt am 2020-03-10 und endet mit Ablauf des 2050-03-09 | 1 | 0 |
| `stgb-78-3-2-manslaughter` | Totschlag ist im Höchstmaß mit fünfzehn Jahren bedroht. | Die Verjährungsfrist beträgt 20 Jahre · Die Verfolgungsverjährung beginnt am 2020-03-10 und endet mit Ablauf des 2040-03-09 | 1 | 0 |
| `stgb-78-3-3-dangerous-assault` | Gefährliche Körperverletzung ist im Höchstmaß mit zehn Jahren bedroht. | Die Verjährungsfrist beträgt 10 Jahre · Die Verfolgungsverjährung beginnt am 2020-03-10 und endet mit Ablauf des 2030-03-09 | 1 | 0 |
| `stgb-78-3-5-trespass` | Hausfriedensbruch ist im Höchstmaß mit einem Jahr bedroht. | Die Verjährungsfrist beträgt 3 Jahre · Die Verfolgungsverjährung beginnt am 2020-03-10 und endet mit Ablauf des 2023-03-09 · Die Verjährung schließt die Ahndung der Tat und die Anordnung von Maßnahmen aus | 0 | 0 |
| `stgb-78-2-murder` | Ein Mord wird nach fünfzig Jahren verfolgt. | — | 3 | 0 |
| `stgb-78b-3-judgment` | Vor Fristablauf ist ein erstinstanzliches Urteil ergangen. | Die Verjährungsfrist beträgt 5 Jahre · Die Verfolgungsverjährung beginnt am 2020-03-10 und endet mit Ablauf des 2025-03-09 | 1 | 0 |

## Dauer freiheitsentziehender Maßregeln und der Führungsaufsicht nach §§ 67d, 68c StGB

[Quellenzuordnung](../sources/stgb-packages/measure-duration.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/MeasureDuration.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 67d | 7 | 3 | 0 | 0 | Teilinventar |
| § 68c | 3 | 1 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Vollzogene Dauer, Anrechnung, Fluchtzeiten und Gefahrprognose sind Eingaben; Dauern in vollen Monaten, Fristende am Tag vor dem entsprechenden Kalendertag, Fluchttage werden angehängt.
- Aussetzung zur Bewährung (§ 67d Abs. 2), Erledigung bei Wegfall der Voraussetzungen (§ 67d Abs. 5, Abs. 6 Satz 1) und der Nichteintritt der Führungsaufsicht sind nicht modelliert.
- Die Gründe für unbefristete Führungsaufsicht (§ 68c Abs. 2, 3) sind als eine Eingabe zusammengefasst; der Beginn nach § 68c Abs. 4 Satz 1 ist Eingabe.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-67d-1-addiction` | Entziehungsanstalt seit 1. Februar 2025, zehn Monate vollzogen. | Die Höchstfrist der Unterbringung endet mit Ablauf des 2027-01-31 | 2 | 0 |
| `stgb-67d-4-release` | Zwei Jahre Entziehungsanstalt sind vollzogen. | Die Höchstfrist der Unterbringung endet mit Ablauf des 2027-01-31 · Der Untergebrachte wird entlassen; Führungsaufsicht tritt ein | 1 | 0 |
| `stgb-67d-1-extension` | Vorwegvollzug neben 30 Monaten Freiheitsstrafe, 20 Monate werden angerechnet. | Die Höchstfrist der Unterbringung endet mit Ablauf des 2028-09-30 | 2 | 0 |
| `stgb-67d-3-ten-years` | Zehn Jahre Sicherungsverwahrung, keine Gefahr schwerer Taten. | Die Maßregel ist für erledigt zu erklären | 2 | 0 |
| `stgb-67d-3-danger` | Zehn Jahre Sicherungsverwahrung, Gefahr schwerer Taten besteht. | — | 3 | 0 |
| `stgb-67d-6-six-years` | Sechs Jahre psychiatrisches Krankenhaus, keine Gefahr schwerer Taten. | Die Maßregel ist für erledigt zu erklären | 2 | 0 |
| `stgb-67d-6-ten-years` | Zehn Jahre psychiatrisches Krankenhaus, keine Gefahr schwerer Taten. | Die Maßregel ist für erledigt zu erklären | 2 | 0 |
| `stgb-68c-three-years` | Drei Jahre Führungsaufsicht ab 1. Februar 2027. | Die Führungsaufsicht endet mit Ablauf des 2030-01-31 | 0 | 0 |
| `stgb-68c-4-fugitive` | Die verurteilte Person war 30 Tage flüchtig. | Die Führungsaufsicht endet mit Ablauf des 2030-03-02 | 0 | 0 |
| `stgb-68c-too-long` | Sechs Jahre befristete Führungsaufsicht. | — | 1 | 0 |
| `stgb-68c-2-unlimited` | Unbefristete Führungsaufsicht nach verweigerter Einwilligung. | Unbefristete Führungsaufsicht | 0 | 0 |

## Strafrahmen und besondere gesetzliche Milderungsgründe nach §§ 38, 40, 49 StGB

[Quellenzuordnung](../sources/stgb-packages/mitigation.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/Mitigation.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 38 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 40 | 1 | 1 | 0 | 0 | Teilinventar |
| § 49 | 4 | 4 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Strafrahmen werden in vollen Monaten Freiheitsstrafe und Tagessätzen erfasst; bei drei Vierteln des Höchstmaßes werden Bruchteile eines Monats abgerundet. Wochen und Tage nach § 39 sind nicht erfasst.
- Erfasst ist allein angedrohte lebenslange oder zeitige Freiheitsstrafe, jeweils mit oder ohne Geldstrafe. Wahlweise lebenslange oder zeitige Freiheitsstrafe und Strafrahmenverschiebungen durch mehrere Milderungsgründe sind nicht modelliert.
- Ob eine Milderung vorgeschrieben oder zugelassen ist, ergibt sich aus der verweisenden Vorschrift (etwa §§ 13, 17, 21, 23, 27, 28, 30, 35). Die Höhe des Tagessatzes nach § 40 Abs. 2–4 ist nicht Teil des Pakets.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-49-murder` | Mord: lebenslange Freiheitsstrafe, etwa Beihilfe (§ 27 Abs. 2). | Gemilderter Strafrahmen nach § 49 Abs. 1: Freiheitsstrafe von 3 Jahren bis 15 Jahren · Ermessensmilderung nach § 49 Abs. 2: Freiheitsstrafe von 1 Monat bis 15 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 0 | 0 |
| `stgb-49-manslaughter` | Totschlag: fünf bis fünfzehn Jahre. | Gemilderter Strafrahmen nach § 49 Abs. 1: Freiheitsstrafe von 2 Jahren bis 11 Jahren und 3 Monaten · Ermessensmilderung nach § 49 Abs. 2: Freiheitsstrafe von 1 Monat bis 15 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 0 | 0 |
| `stgb-49-robbery` | Raub: ein bis fünfzehn Jahre. | Gemilderter Strafrahmen nach § 49 Abs. 1: Freiheitsstrafe von 3 Monaten bis 11 Jahren und 3 Monaten · Ermessensmilderung nach § 49 Abs. 2: Freiheitsstrafe von 1 Monat bis 15 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 0 | 0 |
| `stgb-49-aggravated-robbery` | Schwerer Raub: drei bis fünfzehn Jahre. | Gemilderter Strafrahmen nach § 49 Abs. 1: Freiheitsstrafe von 6 Monaten bis 11 Jahren und 3 Monaten · Ermessensmilderung nach § 49 Abs. 2: Freiheitsstrafe von 1 Monat bis 15 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 0 | 0 |
| `stgb-49-theft` | Diebstahl: bis fünf Jahre oder Geldstrafe. | Gemilderter Strafrahmen nach § 49 Abs. 1: Freiheitsstrafe von 1 Monat bis 3 Jahren und 9 Monaten oder Geldstrafe von 5 bis 270 Tagessätzen · Ermessensmilderung nach § 49 Abs. 2: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 0 | 0 |
| `stgb-49-assault` | Gefährliche Körperverletzung: sechs Monate bis zehn Jahre. | Gemilderter Strafrahmen nach § 49 Abs. 1: Freiheitsstrafe von 1 Monat bis 7 Jahren und 6 Monaten · Ermessensmilderung nach § 49 Abs. 2: Freiheitsstrafe von 1 Monat bis 10 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 0 | 0 |
| `stgb-38-invalid-range` | Ein Strafrahmen von zwanzig Jahren überschreitet § 38 Abs. 2. | — | 2 | 0 |

## Geldwäsche nach § 261 StGB

[Quellenzuordnung](../sources/stgb-packages/money-laundering.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/MoneyLaundering.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 261 | 22 | 18 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Modelliert sind § 261 Abs. 1 bis 9 StGB; Abs. 10 (Einziehung, §§ 73 ff., 74a) ist nicht abgebildet, ebenso wenig die einzelnen Vorschriften und Übereinkommen in Abs. 9 Nr. 2 Buchstabe a bis h.
- Herrühren und die Vortat sind Eingaben: ob ein Gegenstand aus einer rechtswidrigen Tat herrührt (auch bei Vermischung oder Surrogaten), wird nicht aus dem Recht der Vortat hergeleitet; Abs. 9 verlangt dazu nur die Merkmale Auslandstat, Rechtswidrigkeit nach deutschem Recht und Strafbarkeit am Tatort oder EU-Vorgabe.
- Abs. 6 ersetzt Vorsatz durch leichtfertiges Nichterkennen; für Nr. 4 wird die Kenntnis bei Erlangung (Abs. 1 Satz 1 Nr. 4) im leichtfertigen Fall nicht gesondert auf den Erlangungszeitpunkt bezogen. Der Versuch (Abs. 3) ist nur als unmittelbares Ansetzen mit Vorsatz ohne Vollendung abgebildet, nicht der Rücktritt nach § 24.
- Besonders schwere Fälle (Abs. 5) sind nur über die Regelbeispiele Gewerbsmäßigkeit und Bande mit widerlegbarer Regelwirkung abgebildet; Abs. 4 und Abs. 5 werden nicht zu einem Strafrahmen verrechnet. Die tätige Reue (Abs. 8) verlangt für Abs. 1 und 2 Anzeige und Sicherstellung, für Versuch und Leichtfertigkeit nur die Anzeige; Entdeckung und Rechnenmüssen sind Eingaben.
- Abs. 7 gilt für alle Fassungen der Tat: Wer an der Vortat beteiligt ist, wird nur bestraft, wenn er den Gegenstand verschleiert in den Verkehr bringt; Konkurrenzen zur Vortat und zu § 257 sind nicht Teil des Pakets.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-261-1-hiding` | Dirk Maier versteckt 80.000 Euro aus einem Drogenverkauf in einem Schließfach. | Geldwäsche: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 0 |
| `stgb-261-1-lawful-object` | Dirk Maier versteckt Geld, das aus einer Erbschaft stammt; der Gegenstand rührt aus keiner rechtswidrigen Tat her. | — | 8 | 0 |
| `stgb-261-1-exchange-intent` | Dirk Maier tauscht das Geld in Kryptowerte, um die Herkunft zu verschleiern. | Geldwäsche: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 0 |
| `stgb-261-1-exchange-no-intent` | Dirk Maier wechselt das Geld ohne die Absicht, Auffinden oder Herkunft zu vereiteln. | — | 8 | 0 |
| `stgb-261-1-procuring` | Dirk Maier lässt sich von einem Dieb eine gestohlene Uhr schenken und weiß, woher sie stammt. | Geldwäsche: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 0 |
| `stgb-261-1-innocent-prior` | Dirk Maier erwirbt die Uhr von einem gutgläubigen Käufer, der sie zuvor ohne Straftat erlangt hat. | — | 8 | 0 |
| `stgb-261-1-keeping` | Dirk Maier verwahrt das Geld seines Bruders und kannte die Herkunft schon bei Erhalt. | Geldwäsche: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 0 |
| `stgb-261-1-keeping-later` | Dirk Maier erfährt von der Herkunft erst, nachdem er das Geld verwahrt hat. | — | 8 | 0 |
| `stgb-261-1-counsel-fee` | Ein Strafverteidiger nimmt ein Honorar an und vermutet nur, dass es aus Straftaten stammt. | — | 8 | 0 |
| `stgb-261-1-counsel-certain` | Ein Strafverteidiger nimmt ein Honorar an und weiß sicher, dass es aus Straftaten stammt. | Geldwäsche: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 0 |
| `stgb-261-2-facts` | Dirk Maier verschleiert in Büchern, woher das Geld stammt. | Geldwäsche: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 0 |
| `stgb-261-3-attempt` | Dirk Maier setzt zum Einzahlen des Geldes an; die Bank bricht den Vorgang ab. | Versuchte Geldwäsche: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 0 |
| `stgb-261-3-attempt-unsuitable` | Dirk Maier hält legales Geld für Verbrecherlohn und setzt zur Verschleierung an. | Versuchte Geldwäsche: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 0 |
| `stgb-261-4-obliged` | Ein Bankmitarbeiter als Verpflichteter nach dem Geldwäschegesetz verbirgt die Herkunft eines Betrags. | Geldwäsche: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Geldwäsche durch Verpflichteten: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 6 | 0 |
| `stgb-261-5-commercial` | Dirk Maier wäscht auf Dauer gegen Provision das Geld mehrerer Auftraggeber. | Geldwäsche: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall der Geldwäsche: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 6 | 0 |
| `stgb-261-5-rebutted` | Dirk Maier handelt gewerbsmäßig, doch der Betrag ist gering und die Regelwirkung entfällt. | Geldwäsche: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 0 |
| `stgb-261-6-reckless` | Dirk Maier nimmt einen Barbetrag ohne jede Rückfrage an, obwohl sich die Herkunft aufdrängt. | Leichtfertige Geldwäsche: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 0 |
| `stgb-261-6-reckless-counsel` | Ein Strafverteidiger nimmt leichtfertig ein Honorar aus Straftaten an. | — | 8 | 0 |
| `stgb-261-7-self-hiding` | Dirk Maier hat die Vortat mitbegangen und versteckt die Beute nur bei sich. | Selbstgeldwäsche: keine Bestrafung nach Abs. 1 bis 6, solange der Gegenstand nicht verschleiert in den Verkehr gebracht wird | 7 | 0 |
| `stgb-261-7-self-marketing` | Dirk Maier ist Mittäter der Vortat und bringt die Beute über eine Scheinfirma verschleiert in den Verkehr. | Geldwäsche: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 0 |
| `stgb-261-8-repentance` | Dirk Maier zeigt die Tat freiwillig an und bewirkt die Sicherstellung des Geldes. | Tätige Reue: keine Bestrafung nach Abs. 1 bis 6 | 7 | 0 |
| `stgb-261-8-too-late` | Dirk Maier zeigt die Tat an, nachdem die Polizei ermittelt und er davon wusste. | Geldwäsche: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 0 |
| `stgb-261-8-not-secured` | Dirk Maier zeigt die Tat an, das Geld bleibt aber verschwunden. | Geldwäsche: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 0 |
| `stgb-261-9-foreign` | Das Geld stammt aus Steuerbetrug im Ausland, der auch dort strafbar und im Inland rechtswidrig wäre. | Geldwäsche: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Auslandstat steht der inländischen rechtswidrigen Tat als Vortat gleich | 6 | 0 |
| `stgb-261-9-foreign-eu` | Das Geld stammt aus Menschenhandel im Ausland; die Tat ist dort straflos, aber nach EU-Vorgaben mit Strafe zu bedrohen. | Geldwäsche: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Auslandstat steht der inländischen rechtswidrigen Tat als Vortat gleich | 6 | 0 |
| `stgb-261-9-foreign-unpunished` | Das Geld stammt aus einer Auslandstat, die am Tatort straflos ist und keine EU-Vorgabe erfasst. | — | 8 | 0 |

## Straftaten gegen die Landesverteidigung nach §§ 106b, 108f und 109 bis 109k StGB

[Quellenzuordnung](../sources/stgb-packages/national-defence.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/NationalDefence.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 106b | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 108f | 9 | 9 | 0 | 0 | als vollständig ausgewiesen |
| § 109 | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |
| § 109a | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 109d | 4 | 4 | 0 | 0 | als vollständig ausgewiesen |
| § 109e | 5 | 5 | 0 | 0 | als vollständig ausgewiesen |
| § 109f | 7 | 7 | 0 | 0 | als vollständig ausgewiesen |
| § 109g | 5 | 5 | 0 | 0 | als vollständig ausgewiesen |
| § 109h | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 109i | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 109k | 5 | 5 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Modelliert sind §§ 106b, 108f, 109, 109a, 109d, 109e, 109f, 109g, 109h, 109i und 109k StGB; die §§ 109b und 109c sind weggefallen. In diesen Paragraphen ist kein Absatz, Satz und keine Nummer übersprungen; § 109k Satz 2 (§ 74a) ist nur als Eingabe der Voraussetzungen des § 74a geführt.
- Vorsatz, Wissentlichkeit, Leichtfertigkeit und Fahrlässigkeit, Rechtswidrigkeit, Befugnis, Gefährdung der Sicherheit, der Schlagkraft der Truppe oder von Menschenleben, die Eigenschaft als Wehrmittel oder militärischer Gegenstand, ungerechtfertigter Vorteil und Gegenleistung, Mandatsträgereigenschaft, die Verletzung der Rechtsstellungsvorschriften, die Täuschung, die Eignung einer Behauptung zur Störung der Bundeswehr sowie die Eigenschaft einer Stelle als fremde Dienststelle sind Eingaben und werden nicht hergeleitet. Schuld wird nirgends geprüft, auch nicht bei § 109k Satz 3.
- Strafrahmen stehen nur als Text im Befund (Mitigation.Range). Der Versuch ist nur dort modelliert, wo das Gesetz ihn ausdrücklich für strafbar erklärt; er verlangt Vorsatz, die jeweilige Handlungsform und unmittelbares Ansetzen. Der besonders schwere Fall des § 109e Abs. 4 setzt die vollendete Tat nach Abs. 1 oder 2 voraus und ist eine Eingabe der Gesamtwürdigung. Subsidiaritätsklauseln (§ 109e Abs. 5, § 109f Abs. 1) sind als Eingabe 'schwerere Strafe in anderen Vorschriften' geführt; § 109g Abs. 2 ist gegenüber Abs. 1 im Modell subsidiär.
- § 109 Abs. 1 und 2 schließen sich im Modell aus (volle gegenüber zeitweiliger oder teilweiser Untauglichkeit); § 109 verlangt Selbstherbeiführung oder Herbeiführung bei einem anderen mit dessen Einwilligung, § 109a nicht. § 109g Abs. 4 Satz 1 ist im Modell nur festgestellt, wenn keine Erlaubnis nach Satz 2 vorliegt; Satz 2 ist festgestellt, wenn die Tat nach Satz 1 mit Erlaubnis begangen wurde. § 109f Abs. 1 Satz 2 (Presseausnahme) ist als Eingabe geführt.
- § 108f Abs. 3 verweist auf § 108e Abs. 4 und 5: Abs. 4 ist als Ausschluss des ungerechtfertigten Vorteils (Einklang mit der Rechtsstellung, politisches Mandat oder Funktion, zulässige Parteispende) in die Tatbestände eingebaut und gesondert ausgewiesen; Abs. 5 ist eine Kann-Vorschrift: festgestellt ist nur, dass die Voraussetzungen (Tat nach Abs. 1 oder 2 und mindestens sechs Monate Freiheitsstrafe, Eingabe) vorliegen, nicht die Ermessensausübung. Gleiches gilt für § 109i (mindestens ein Jahr, Taten nach §§ 109e und 109f einschließlich Versuch und Absatz 5) und § 109k: Eingezogen werden kann nach Satz 1, wenn eine Tat nach den §§ 109d bis 109g vorliegt; welche Gegenstände und Abbildungen betroffen sind, ist Eingabe; § 74a und die Dritteinziehung sind als Eingabe der Voraussetzungen des § 74a geführt.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-106b-disturbance` | Ein Besucher missachtet die Anordnung der Landtagspräsidentin und stört die Plenarsitzung. | Störung der Tätigkeit eines Gesetzgebungsorgans: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen | 44 | 0 |
| `stgb-106b-member` | Ein Abgeordneter des Landtags verstößt gegen die Hausordnung, für ihn gilt die Strafvorschrift nicht. | Die Strafvorschrift gilt nicht für Mitglieder und Beauftragte | 44 | 0 |
| `stgb-106b-no-disruption` | Der Besucher verstößt gegen die Anordnung, die Sitzung wird aber nicht gestört. | — | 45 | 0 |
| `stgb-108f-take` | Ein Landtagsabgeordneter lässt sich Geld für Interessenvertretung versprechen, was gegen das Abgeordnetengesetz verstößt. | Unzulässige Interessenwahrnehmung (Fordern, Annehmen): Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Nur für die genannten Mandatsträger und bei Verletzung der Rechtsstellungsvorschriften · Mitglied einer Volksvertretung des Bundes oder der Länder · Nur bei Verletzung der Rechtsstellungsvorschriften | 41 | 0 |
| `stgb-108f-give` | Ein Unternehmer bietet einem Landtagsabgeordneten Geld für Interessenvertretung an. | Nur für die genannten Mandatsträger und bei Verletzung der Rechtsstellungsvorschriften · Mitglied einer Volksvertretung des Bundes oder der Länder · Unzulässige Interessenwahrnehmung (Anbieten, Gewähren): Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Nur bei Verletzung der Rechtsstellungsvorschriften | 41 | 0 |
| `stgb-108f-european` | Ein Mitglied des Europäischen Parlaments nimmt Geld für Interessenvertretung an. | Unzulässige Interessenwahrnehmung (Fordern, Annehmen): Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Nur für die genannten Mandatsträger und bei Verletzung der Rechtsstellungsvorschriften · Mitglied des Europäischen Parlaments · Nur bei Verletzung der Rechtsstellungsvorschriften | 41 | 0 |
| `stgb-108f-international` | Ein Mitglied einer parlamentarischen Versammlung einer internationalen Organisation nimmt Geld für Interessenvertretung an. | Unzulässige Interessenwahrnehmung (Fordern, Annehmen): Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Nur für die genannten Mandatsträger und bei Verletzung der Rechtsstellungsvorschriften · Mitglied der parlamentarischen Versammlung einer internationalen Organisation · Nur bei Verletzung der Rechtsstellungsvorschriften | 41 | 0 |
| `stgb-108f-donation` | Die Zuwendung ist eine nach dem Parteiengesetz zulässige Spende. | Nur für die genannten Mandatsträger und bei Verletzung der Rechtsstellungsvorschriften · Mitglied einer Volksvertretung des Bundes oder der Länder · Nur bei Verletzung der Rechtsstellungsvorschriften · Kein ungerechtfertigter Vorteil: Einklang mit der Rechtsstellung, politisches Mandat, zulässige Spende | 41 | 0 |
| `stgb-108f-conforming` | Die Annahme steht im Einklang mit den Vorschriften über die Rechtsstellung des Mitglieds. | Nur für die genannten Mandatsträger und bei Verletzung der Rechtsstellungsvorschriften · Mitglied einer Volksvertretung des Bundes oder der Länder · Nur bei Verletzung der Rechtsstellungsvorschriften · Kein ungerechtfertigter Vorteil: Einklang mit der Rechtsstellung, politisches Mandat, zulässige Spende | 41 | 0 |
| `stgb-108f-no-breach` | Die entgeltliche Interessenwahrnehmung verletzt keine Vorschrift über die Rechtsstellung. | Mitglied einer Volksvertretung des Bundes oder der Länder | 44 | 0 |
| `stgb-108f-no-member` | Der Empfänger ist kein Mitglied der genannten Gremien. | Nur bei Verletzung der Rechtsstellungsvorschriften | 44 | 0 |
| `stgb-108f-disqualify` | Der Abgeordnete wird zu sechs Monaten Freiheitsstrafe verurteilt. | Unzulässige Interessenwahrnehmung (Fordern, Annehmen): Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Nur für die genannten Mandatsträger und bei Verletzung der Rechtsstellungsvorschriften · Mitglied einer Volksvertretung des Bundes oder der Länder · Nur bei Verletzung der Rechtsstellungsvorschriften · Aberkennung der Wählbarkeit und des Wahl- und Stimmrechts möglich | 40 | 0 |
| `stgb-109-total` | Ein Wehrpflichtiger verstümmelt sich, damit er nicht dienen muss. | Wehrpflichtentziehung durch Verstümmelung: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 44 | 0 |
| `stgb-109-partial` | Ein Wehrpflichtiger macht sich nur für eine einzelne Verwendung untauglich. | Nur zeitweilige oder teilweise Untauglichkeit: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 44 | 0 |
| `stgb-109-consent` | Ein Arzt verstümmelt mit Einwilligung einen anderen, damit er untauglich wird. | Wehrpflichtentziehung durch Verstümmelung: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 44 | 0 |
| `stgb-109-attempt` | Der Wehrpflichtige beginnt die Verstümmelung, bricht aber ab. | Der Versuch ist strafbar | 44 | 0 |
| `stgb-109-no-consent` | Der andere hat nicht eingewilligt. | — | 45 | 0 |
| `stgb-109a-cunning` | Ein Wehrpflichtiger täuscht eine Krankheit vor und entzieht sich dem Dienst. | Wehrpflichtentziehung durch Täuschung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 44 | 0 |
| `stgb-109a-attempt` | Der Wehrpflichtige setzt zur Täuschung an, der Arzt durchschaut sie. | Der Versuch ist strafbar | 43 | 0 |
| `stgb-109a-no-cunning` | Der Wehrpflichtige legt ein echtes Attest vor. | — | 45 | 0 |
| `stgb-109d-make` | Der Täter erfindet wider besseres Wissen einen Skandal bei der Bundeswehr, um ihn zu verbreiten. | Unwahre Behauptungen wider besseres Wissen zum Zwecke der Verbreitung aufgestellt · Störpropaganda gegen die Bundeswehr: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Einziehung nach den §§ 109d bis 109g möglich | 42 | 0 |
| `stgb-109d-spread` | Der Täter verbreitet in Kenntnis der Unwahrheit erfundene Meldungen, um die Bundeswehr zu behindern. | Unwahre Behauptungen in Kenntnis der Unwahrheit verbreitet, um die Bundeswehr zu behindern · Störpropaganda gegen die Bundeswehr: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Einziehung nach den §§ 109d bis 109g möglich | 42 | 0 |
| `stgb-109d-attempt` | Der Täter setzt zur Verbreitung der Meldungen an. | Unwahre Behauptungen in Kenntnis der Unwahrheit verbreitet, um die Bundeswehr zu behindern · Störpropaganda gegen die Bundeswehr: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Der Versuch ist strafbar · Einziehung nach den §§ 109d bis 109g möglich | 41 | 0 |
| `stgb-109d-good-faith` | Der Täter hält die Behauptung für wahr. | — | 45 | 0 |
| `stgb-109e-sabotage` | Der Täter zerstört unbefugt Radaranlagen und gefährdet die Schlagkraft der Truppe. | Sabotagehandlung an Verteidigungsmitteln: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Einziehung nach den §§ 109d bis 109g möglich | 43 | 0 |
| `stgb-109e-defect` | Ein Zulieferer liefert wissentlich fehlerhafte Munition und gefährdet wissentlich Menschenleben. | Fehlerhafte Herstellung oder Lieferung von Verteidigungsmitteln: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Einziehung nach den §§ 109d bis 109g möglich | 43 | 0 |
| `stgb-109e-attempt` | Der Täter setzt zur Zerstörung der Anlage an, es kommt nicht zur Gefahr. | Der Versuch ist strafbar · Einziehung nach den §§ 109d bis 109g möglich | 43 | 0 |
| `stgb-109e-severe` | Die Sabotage ist ein besonders schwerer Fall. | Sabotagehandlung an Verteidigungsmitteln: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Besonders schwerer Fall der Sabotagehandlung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Einziehung nach den §§ 109d bis 109g möglich | 42 | 0 |
| `stgb-109e-negligent` | Der Täter beschädigt unbefugt eine Anlage und gefährdet fahrlässig die Truppe. | Sabotagehandlung an Verteidigungsmitteln: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Herbeiführen der Gefahr ohne Wissentlichkeit: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Einziehung nach den §§ 109d bis 109g möglich | 42 | 0 |
| `stgb-109e-authorised` | Der Täter handelt befugt. | — | 45 | 0 |
| `stgb-109e-no-danger` | Die Beschädigung bleibt folgenlos. | — | 45 | 0 |
| `stgb-109f-collect` | Ein Agent sammelt für einen fremden Dienst Nachrichten über die Landesverteidigung. | Handeln für eine Stelle außerhalb des Geltungsbereichs, eine verbotene Vereinigung oder einen Mittelsmann · Nachrichten über Angelegenheiten der Landesverteidigung sammeln · Sicherheitsgefährdender Nachrichtendienst: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Einziehung nach den §§ 109d bis 109g möglich | 41 | 0 |
| `stgb-109f-service` | Ein Agent betreibt für einen fremden Dienst einen Nachrichtendienst. | Handeln für eine Stelle außerhalb des Geltungsbereichs, eine verbotene Vereinigung oder einen Mittelsmann · Nachrichtendienst betreiben · Sicherheitsgefährdender Nachrichtendienst: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Einziehung nach den §§ 109d bis 109g möglich | 41 | 0 |
| `stgb-109f-recruit` | Ein Agent unterstützt die Tätigkeit des fremden Dienstes. | Handeln für eine Stelle außerhalb des Geltungsbereichs, eine verbotene Vereinigung oder einen Mittelsmann · Für eine dieser Tätigkeiten anwerben oder sie unterstützen · Sicherheitsgefährdender Nachrichtendienst: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Einziehung nach den §§ 109d bis 109g möglich | 41 | 0 |
| `stgb-109f-press` | Eine Journalistin berichtet im Rahmen der üblichen Berichterstattung. | Handeln für eine Stelle außerhalb des Geltungsbereichs, eine verbotene Vereinigung oder einen Mittelsmann · Nachrichten über Angelegenheiten der Landesverteidigung sammeln · Übliche Presse- oder Funkberichterstattung ist ausgenommen | 42 | 0 |
| `stgb-109f-attempt` | Der Agent setzt zum Sammeln von Nachrichten an. | Handeln für eine Stelle außerhalb des Geltungsbereichs, eine verbotene Vereinigung oder einen Mittelsmann · Nachrichtendienst betreiben · Sicherheitsgefährdender Nachrichtendienst: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Der Versuch ist strafbar · Einziehung nach den §§ 109d bis 109g möglich | 40 | 0 |
| `stgb-109f-no-principal` | Der Täter handelt für kein fremdes Organ. | Nachrichten über Angelegenheiten der Landesverteidigung sammeln | 44 | 0 |
| `stgb-109f-sentence` | Der Agent wird zu einem Jahr Freiheitsstrafe verurteilt. | Handeln für eine Stelle außerhalb des Geltungsbereichs, eine verbotene Vereinigung oder einen Mittelsmann · Nachrichten über Angelegenheiten der Landesverteidigung sammeln · Sicherheitsgefährdender Nachrichtendienst: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Aberkennung von Amtsfähigkeit, Wählbarkeit und Wahl- und Stimmrecht möglich · Einziehung nach den §§ 109d bis 109g möglich | 40 | 0 |
| `stgb-109g-photo` | Ein Fotograf fotografiert wissentlich eine Kaserne und gefährdet die Schlagkraft der Truppe. | Sicherheitsgefährdendes Abbilden: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Einziehung nach den §§ 109d bis 109g möglich | 43 | 0 |
| `stgb-109g-aerial` | Aus einem Flugzeug werden militärische Anlagen wissentlich fotografiert. | Lichtbildaufnahmen vom Luftfahrzeug aus: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Einziehung nach den §§ 109d bis 109g möglich | 43 | 0 |
| `stgb-109g-attempt` | Der Fotograf setzt zum Fotografieren an. | Der Versuch ist strafbar · Einziehung nach den §§ 109d bis 109g möglich | 43 | 0 |
| `stgb-109g-reckless` | Ein Täter gibt Fotos weiter und gefährdet leichtfertig die Sicherheit. | Gefahr nicht wissentlich herbeigeführt: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Einziehung nach den §§ 109d bis 109g möglich | 43 | 0 |
| `stgb-109g-permitted` | Die zuständige Dienststelle hat das Weitergeben erlaubt. | Nicht strafbar mit Erlaubnis der zuständigen Dienststelle | 44 | 0 |
| `stgb-109g-no-knowledge` | Der Fotograf weiß nicht, dass er die Sicherheit gefährdet. | — | 45 | 0 |
| `stgb-109h-recruit` | Ein Werber wirbt zugunsten einer fremden Macht einen Deutschen für deren Streitkräfte an. | Anwerben für fremden Wehrdienst: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 44 | 0 |
| `stgb-109h-deliver` | Ein Täter führt einen Deutschen den Werbern einer fremden Macht zu. | Anwerben für fremden Wehrdienst: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 44 | 0 |
| `stgb-109h-attempt` | Der Werber setzt zur Anwerbung an. | Anwerben für fremden Wehrdienst: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Der Versuch ist strafbar | 43 | 0 |
| `stgb-109h-no-power` | Es steht keine ausländische Macht dahinter. | — | 45 | 0 |
| `stgb-109h-foreigner` | Der Angeworbene ist kein Deutscher. | — | 45 | 0 |
| `stgb-109i-sabotage` | Der Saboteur wird zu einem Jahr Freiheitsstrafe verurteilt. | Sabotagehandlung an Verteidigungsmitteln: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Aberkennung von Amtsfähigkeit, Wählbarkeit und Wahl- und Stimmrecht möglich · Einziehung nach den §§ 109d bis 109g möglich | 42 | 0 |
| `stgb-109i-short` | Der Saboteur wird zu elf Monaten verurteilt. | Sabotagehandlung an Verteidigungsmitteln: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Einziehung nach den §§ 109d bis 109g möglich | 43 | 0 |
| `stgb-109i-other-offence` | Der Fotograf wird zu zwei Jahren verurteilt. | Sicherheitsgefährdendes Abbilden: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Einziehung nach den §§ 109d bis 109g möglich | 43 | 0 |
| `stgb-109k-objects` | Der Verbreiter von Propaganda hat einen Laptop benutzt, der eingezogen werden kann. | Unwahre Behauptungen wider besseres Wissen zum Zwecke der Verbreitung aufgestellt · Störpropaganda gegen die Bundeswehr: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Einziehung nach den §§ 109d bis 109g möglich · Einziehbar: Gegenstände, die durch die Tat hervorgebracht oder zu ihrer Begehung gebraucht wurden | 41 | 0 |
| `stgb-109k-images` | Die Fotos der Kaserne können eingezogen werden. | Sicherheitsgefährdendes Abbilden: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Einziehung nach den §§ 109d bis 109g möglich · Einziehbar: Abbildungen, Beschreibungen und Aufnahmen nach § 109g | 42 | 0 |
| `stgb-109k-third` | Das Gerät gehört einem Dritten, dessen Einziehung § 74a zulässt. | Handeln für eine Stelle außerhalb des Geltungsbereichs, eine verbotene Vereinigung oder einen Mittelsmann · Nachrichten über Angelegenheiten der Landesverteidigung sammeln · Sicherheitsgefährdender Nachrichtendienst: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Einziehung nach den §§ 109d bis 109g möglich · Einziehbar: Gegenstände, die durch die Tat hervorgebracht oder zu ihrer Begehung gebraucht wurden · Einziehung auch gegenüber Dritten nach § 74a | 39 | 0 |
| `stgb-109k-interest` | Die Fotos werden im Interesse der Landesverteidigung eingezogen. | Sicherheitsgefährdendes Abbilden: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Einziehung nach den §§ 109d bis 109g möglich · Einziehbar: Abbildungen, Beschreibungen und Aufnahmen nach § 109g · Einziehung der Abbildungen im Interesse der Landesverteidigung, auch bei schuldlosem Täter | 41 | 0 |
| `stgb-109k-no-offence` | Es liegt keine Straftat nach §§ 109d bis 109g vor. | Wehrpflichtentziehung durch Verstümmelung: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 44 | 0 |

## Begünstigung und Strafvereitelung nach §§ 257, 258, 258a StGB

[Quellenzuordnung](../sources/stgb-packages/obstruction.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/Obstruction.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 257 | 4 | 2 | 0 | 0 | Teilinventar |
| § 258 | 6 | 4 | 0 | 0 | als vollständig ausgewiesen |
| § 258a | 3 | 1 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Modelliert sind § 257 Abs. 1 bis 3, § 258 Abs. 1 bis 6 und § 258a Abs. 1 bis 3. § 257 Abs. 4 (Antrag, Ermächtigung, Strafverlangen, § 248a sinngemäß) ist nicht modelliert; deshalb ist das Inventar zu § 257 nicht vollständig.
- Vortat, Absicht, Vorsatz beziehungsweise Wissentlichkeit, Angehörigeneigenschaft (§ 11 Abs. 1 Nr. 1), Amtsträgerstellung und Berufung zur Mitwirkung sind Eingaben. Ob die Hilfe die Vorteile tatsächlich sichert, ob eine bloße Hilfe zur Flucht (dann § 258) vorliegt und ob der Erfolg der Vereitelung eingetreten ist, stellt der Anwender fest.
- Die Deckelung nach § 257 Abs. 2 und § 258 Abs. 3 wird nur über die Höchstdauer der Freiheitsstrafe der Vortat gebildet (Minimum über maxMonths); die Geldstrafe und die Mindeststrafen der Vortat bleiben unberücksichtigt, ebenso Qualifikationen und Milderungen der Vortat.
- § 258 Abs. 5 wird auch für § 258a angewendet; die Vorsatz-Selbstbegünstigung ist als Eingabe abgebildet. Die Teilnahme am Vortäter, Konkurrenzen sowie die Frage, wann der Versuch beginnt oder die Vereitelung vollendet ist, werden nicht geprüft.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-257-1-secure` | Berta versteckt die Beute ihres Bekannten Paul, damit er die Vorteile seines Diebstahls behält. | Begünstigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Begünstigung, Strafrahmen durch die Vortat gedeckelt: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 12 | 0 |
| `stgb-257-1-flight-help` | Berta fährt den Dieb Paul zum Bahnhof, damit er der Polizei entkommt; Vorteile sichern will sie nicht. | Strafvereitelung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Strafvereitelung, Strafrahmen durch die Vortat gedeckelt: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 12 | 0 |
| `stgb-257-1-no-prior-offence` | Berta hilft, aber Paul hat keine rechtswidrige Tat begangen. | — | 14 | 0 |
| `stgb-257-2-capped` | Die Vortat ist ein geringfügiger Diebstahl mit Höchststrafe von sechs Monaten; die Begünstigung ist darauf gedeckelt. | Begünstigung: Freiheitsstrafe von 1 Monat bis 6 Monaten oder Geldstrafe von 5 bis 360 Tagessätzen · Begünstigung, Strafrahmen durch die Vortat gedeckelt: Freiheitsstrafe von 1 Monat bis 6 Monaten oder Geldstrafe von 5 bis 360 Tagessätzen | 12 | 0 |
| `stgb-257-3-participant` | Berta hat beim Diebstahl selbst als Mittäterin mitgewirkt und verwahrt später die Beute. | Straflos: wegen Beteiligung an der Vortat strafbar | 13 | 0 |
| `stgb-257-3-instigator` | Berta, Mittäterin der Vortat, stiftet den unbeteiligten Max an, die Beute zu verstecken. | Begünstigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Begünstigung, Strafrahmen durch die Vortat gedeckelt: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Strafbar trotz Beteiligung: Anstiftung eines Unbeteiligten zur Begünstigung | 11 | 0 |
| `stgb-258-1-frustrate` | Berta gibt gegenüber der Polizei wissentlich ein falsches Alibi für Paul und vereitelt dessen Bestrafung. | Strafvereitelung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Strafvereitelung, Strafrahmen durch die Vortat gedeckelt: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 12 | 0 |
| `stgb-258-1-not-deliberate` | Berta vereitelt unabsichtlich und ohne es zu wissen die Bestrafung, weil sie sich irrt. | — | 14 | 0 |
| `stgb-258-2-enforcement` | Berta versteckt den verurteilten Paul vor dem Strafvollzug. | Vollstreckungsvereitelung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Strafvereitelung, Strafrahmen durch die Vortat gedeckelt: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 12 | 0 |
| `stgb-258-3-capped` | Die Vortat ist mit höchstens einem Jahr bedroht; die Strafvereitelung ist darauf gedeckelt. | Strafvereitelung: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Strafvereitelung, Strafrahmen durch die Vortat gedeckelt: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen | 12 | 0 |
| `stgb-258-4-attempt` | Berta will Paul decken, die Polizei durchschaut das falsche Alibi sofort; der Erfolg bleibt aus. | Versuchte Strafvereitelung ist strafbar | 13 | 0 |
| `stgb-258-5-self` | Berta und Paul haben die Tat gemeinsam begangen; Berta deckt ihn und zugleich sich selbst. | Straflos: Selbstbegünstigung | 13 | 0 |
| `stgb-258-6-relative` | Bertas Bruder Paul hat getötet; Berta gibt ihm ein falsches Alibi. | Straffrei: Tat zugunsten eines Angehörigen | 13 | 0 |
| `stgb-258a-1-official` | Kommissar Kurt unterschlägt Beweismittel und vereitelt in dem von ihm mitgeführten Verfahren die Bestrafung. | Strafvereitelung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Strafvereitelung, Strafrahmen durch die Vortat gedeckelt: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Strafvereitelung im Amt: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 11 | 0 |
| `stgb-258a-1-not-official` | Berta, eine Privatperson, unterschlägt Beweismittel; § 258a gilt für sie nicht. | Strafvereitelung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Strafvereitelung, Strafrahmen durch die Vortat gedeckelt: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 12 | 0 |
| `stgb-258a-1-less-severe` | Kommissar Kurt vereitelt die Bestrafung in einem minder schweren Fall. | Strafvereitelung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Strafvereitelung, Strafrahmen durch die Vortat gedeckelt: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Strafvereitelung im Amt: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Strafvereitelung im Amt, minder schwerer Fall: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 10 | 0 |
| `stgb-258a-2-attempt` | Staatsanwältin Sara will ein Verfahren hintertreiben; die Absicht scheitert. | Versuchte Strafvereitelung ist strafbar · Versuchte Strafvereitelung im Amt ist strafbar | 12 | 0 |
| `stgb-258a-3-relative` | Kommissar Kurt unterschlägt Beweise zugunsten seines Bruders; das Angehörigenprivileg gilt für ihn nicht. | Straffrei: Tat zugunsten eines Angehörigen · Strafvereitelung im Amt: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Strafbar im Amt trotz Angehörigen und ohne Deckelung durch die Vortat | 11 | 0 |

## Erschleichen von Leistungen nach § 265a StGB

[Quellenzuordnung](../sources/stgb-packages/obtaining-services.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/ObtainingServices.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 265a | 3 | 2 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Modelliert sind § 265a Abs. 1 bis 3 mit Subsidiarität, Versuch und entsprechender Geltung der §§ 247 und 248a.
- Ob eine Leistung erschlichen ist und ob sie geringwertig ist, wird nicht ausgelegt, sondern eingegeben.
- Welche andere Vorschrift schwerer bedroht ist, wird nicht ermittelt.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-265a-fare-dodging` | Tim Lang fährt mit der U-Bahn, ohne einen Fahrschein zu lösen, und will nicht zahlen. | Erschleichen von Leistungen: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen | 2 | 0 |
| `stgb-265a-forgot-ticket` | Tim Lang hat seine Monatskarte vergessen; er will das Entgelt nicht vorenthalten. | — | 3 | 0 |
| `stgb-265a-attempt` | Tim Lang wird schon an der Sperre angehalten, bevor er den Bahnsteig betritt. | Versuchtes Erschleichen von Leistungen: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen | 2 | 0 |
| `stgb-265a-subsidiary` | Die Leistung wird durch einen gefälschten Fahrschein erlangt; die schwerer bedrohte Tat geht vor. | — | 3 | 0 |
| `stgb-265a-petty` | Eine einzelne Kurzstreckenfahrt; die Staatsanwaltschaft verneint das öffentliche Interesse. | Erschleichen von Leistungen: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt | 1 | 0 |
| `stgb-265a-petty-public-interest` | Wiederholtes Schwarzfahren auf der Kurzstrecke; die Staatsanwaltschaft bejaht das öffentliche Interesse. | Erschleichen von Leistungen: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen | 2 | 0 |
| `stgb-265a-relative` | Tim Lang schleicht sich in das Kino seines Vaters. | Erschleichen von Leistungen: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt | 1 | 0 |
| `stgb-265a-not-covered` | Tim Lang lässt sich von einem Privatfahrer mitnehmen, ohne dass eine erfasste Leistung vorliegt. | — | 3 | 0 |

## Unterlassen, Handeln für einen anderen und parlamentarische Äußerungen nach §§ 13, 14, 36, 37 StGB

[Quellenzuordnung](../sources/stgb-packages/omission-agency-and-parliament.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/OmissionAgencyAndParliament.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 13 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 14 | 9 | 6 | 0 | 0 | als vollständig ausgewiesen |
| § 36 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 37 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Garantenstellung, Entsprechungsklausel, Vertretungs- oder Auftragsstellung, Handeln in dieser Eigenschaft und die Einordnung eines Merkmals als besonderes persönliches Merkmal sind festgestellte Wertungen. Die Möglichkeit und Zumutbarkeit der Erfolgsabwendung sowie die Kausalität des Unterlassens sind nicht eigens modelliert.
- Ein Lean-Satz zeigt, dass unwirksame Bestellung (§ 14 Abs. 3), Unternehmen statt Betrieb (Abs. 2 Satz 2) und Stellen der öffentlichen Verwaltung (Abs. 2 Satz 3) das Ergebnis nicht ändern.
- § 36 betrifft nur die Verantwortung außerhalb der Körperschaft; Ordnungsmaßnahmen des Parlaments und die Immunität nach Art. 46 Abs. 2 GG sind nicht Teil des Pakets.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-13-lifeguard` | Die diensthabende Rettungsschwimmerin lässt einen Badegast ertrinken. | Der Unterlassende ist nach dem Strafgesetz strafbar · Die Strafe kann nach § 49 Abs. 1 gemildert werden | 0 | 0 |
| `stgb-13-passer-by` | Ein Spaziergänger ohne Einstandspflicht hilft nicht. | — | 2 | 0 |
| `stgb-14-director` | Die Geschäftsführerin einer GmbH führt Sozialversicherungsbeiträge nicht ab. | Das Gesetz mit dem besonderen persönlichen Merkmal ist auch auf den Handelnden anzuwenden | 0 | 0 |
| `stgb-14-plant-manager` | Der beauftragte Werksleiter eines Unternehmens handelt auf Grund des Auftrags. | Das Gesetz mit dem besonderen persönlichen Merkmal ist auch auf den Handelnden anzuwenden | 0 | 0 |
| `stgb-14-partner` | Ein vertretungsberechtigter Gesellschafter einer OHG handelt für die Gesellschaft. | Das Gesetz mit dem besonderen persönlichen Merkmal ist auch auf den Handelnden anzuwenden | 0 | 0 |
| `stgb-14-legal-representative` | Die Mutter handelt als gesetzliche Vertreterin ihres Kindes. | Das Gesetz mit dem besonderen persönlichen Merkmal ist auch auf den Handelnden anzuwenden | 0 | 0 |
| `stgb-14-delegate` | Die Sicherheitsbeauftragte ist ausdrücklich mit Aufgaben des Inhabers in eigener Verantwortung betraut. | Das Gesetz mit dem besonderen persönlichen Merkmal ist auch auf den Handelnden anzuwenden | 0 | 0 |
| `stgb-14-invalid-appointment` | Die Bestellung der Geschäftsführerin ist unwirksam. | Das Gesetz mit dem besonderen persönlichen Merkmal ist auch auf den Handelnden anzuwenden | 0 | 0 |
| `stgb-14-private-capacity` | Die Geschäftsführerin handelt rein privat. | — | 1 | 0 |
| `stgb-36-speech` | Eine Abgeordnete äußert sich im Plenum scharf über einen Minister. | Das Mitglied darf deswegen zu keiner Zeit außerhalb der Körperschaft zur Verantwortung gezogen werden | 0 | 0 |
| `stgb-36-defamation` | Die Äußerung im Plenum ist eine verleumderische Beleidigung. | — | 1 | 0 |
| `stgb-37-report` | Eine Zeitung berichtet wahrheitsgetreu über die öffentliche Sitzung. | Der Bericht bleibt von jeder Verantwortlichkeit frei | 0 | 0 |
| `stgb-37-distorted` | Der Bericht über die Sitzung ist entstellt. | — | 1 | 0 |

## Täterschaft, Teilnahme und Versuch der Beteiligung nach §§ 25–31 StGB

[Quellenzuordnung](../sources/stgb-packages/participation.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/Participation.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 25 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 26 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 27 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 28 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 29 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 30 | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |
| § 31 | 4 | 4 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Abgrenzung von Täterschaft und Teilnahme (gemeinsamer Tatplan, wesentlicher Tatbeitrag, Werkzeugstellung des Vordermanns), Bestimmen, Hilfeleisten, Vorsatz und Freiwilligkeit sind festgestellte Wertungen. Das Paket entscheidet nicht zwischen Tatherrschaftslehre und subjektiver Theorie.
- Ob ein Merkmal besonderes persönliches Merkmal ist und ob es strafbegründend oder strafändernd wirkt, wird je Tatbestand festgestellt.
- § 30 setzt ein Verbrechen nach § 12 voraus; die Einteilung stammt aus dem Paket zu §§ 12, 22–24. Kettenanstiftung, Exzess des Haupttäters und notwendige Teilnahme sind nicht modelliert.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-25-gunman` | Der Täter bedroht die Kassiererin selbst mit einer Waffe. | Der Beteiligte wird als Täter bestraft · Der Beteiligte wird ohne Rücksicht auf die Schuld des anderen nach seiner Schuld bestraft | 4 | 0 |
| `stgb-25-2-lookout` | Die Mittäterin steht nach gemeinsamem Plan Schmiere und ist für das Gelingen wesentlich. | Der Beteiligte wird als Täter bestraft · Der Beteiligte wird ohne Rücksicht auf die Schuld des anderen nach seiner Schuld bestraft | 4 | 0 |
| `stgb-25-2-minor-role` | Die Beteiligte steht Schmiere, ihr Beitrag ist aber nicht wesentlich. | — | 6 | 0 |
| `stgb-26-instigator` | Der Anstifter überredet einen anderen zum Raub. | Der Beteiligte wird als Anstifter gleich einem Täter bestraft · Der Beteiligte wird ohne Rücksicht auf die Schuld des anderen nach seiner Schuld bestraft | 4 | 0 |
| `stgb-26-no-intentional-principal` | Der Angestiftete handelt ohne Vorsatz. | — | 6 | 0 |
| `stgb-29-guiltless-principal` | Der Angestiftete handelt vorsätzlich und rechtswidrig, aber ohne Schuld. | Der Beteiligte wird als Anstifter gleich einem Täter bestraft · Der Beteiligte wird ohne Rücksicht auf die Schuld des anderen nach seiner Schuld bestraft | 4 | 0 |
| `stgb-27-driver` | Der Fahrer bringt die Täter zum Tatort. | Der Beteiligte wird als Gehilfe bestraft, die Strafe ist nach § 49 Abs. 1 zu mildern · Der Beteiligte wird ohne Rücksicht auf die Schuld des anderen nach seiner Schuld bestraft | 4 | 0 |
| `stgb-28-1-embezzlement-aider` | Ein Außenstehender hilft einem Vermögensbetreuer bei der Untreue. | Der Beteiligte wird als Gehilfe bestraft, die Strafe ist nach § 49 Abs. 1 zu mildern · Die Strafe des Teilnehmers ist wegen des fehlenden strafbegründenden Merkmals nach § 49 Abs. 1 zu mildern · Der Beteiligte wird ohne Rücksicht auf die Schuld des anderen nach seiner Schuld bestraft | 3 | 0 |
| `stgb-28-2-own-mark` | Nur beim Gehilfen liegt ein strafschärfendes persönliches Merkmal vor. | Der Beteiligte wird als Gehilfe bestraft, die Strafe ist nach § 49 Abs. 1 zu mildern · Das strafändernde persönliche Merkmal gilt für diesen Beteiligten · Der Beteiligte wird ohne Rücksicht auf die Schuld des anderen nach seiner Schuld bestraft | 3 | 0 |
| `stgb-30-hired-killer` | Die Täterin versucht, einen Auftragsmörder anzuwerben, und zieht den Auftrag rechtzeitig zurück. | Der Beteiligte wird nach den Vorschriften über den Versuch des Verbrechens bestraft, die Strafe ist nach § 49 Abs. 1 zu mildern · Der Beteiligte wird nach § 30 nicht bestraft | 1 | 0 |
| `stgb-30-gang-leaves` | Ein Mitglied verabredet einen Raub und erscheint dann einfach nicht. | Der Beteiligte wird nach den Vorschriften über den Versuch des Verbrechens bestraft, die Strafe ist nach § 49 Abs. 1 zu mildern | 2 | 0 |
| `stgb-31-gang-prevents` | Das Mitglied verhindert den verabredeten Raub durch eine Warnung. | Der Beteiligte wird nach den Vorschriften über den Versuch des Verbrechens bestraft, die Strafe ist nach § 49 Abs. 1 zu mildern · Der Beteiligte wird nach § 30 nicht bestraft | 1 | 0 |
| `stgb-31-readiness-abandoned` | Ein Beteiligter erklärt sich zu einem Raub bereit und gibt das Vorhaben freiwillig auf. | Der Beteiligte wird nach den Vorschriften über den Versuch des Verbrechens bestraft, die Strafe ist nach § 49 Abs. 1 zu mildern · Der Beteiligte wird nach § 30 nicht bestraft | 1 | 0 |
| `stgb-30-theft-agreement` | Die Beteiligten verabreden einen Diebstahl. | — | 3 | 0 |

## Aussagedelikte nach §§ 153, 154, 156, 161 StGB

[Quellenzuordnung](../sources/stgb-packages/perjury-offences.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/PerjuryOffences.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 153 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 154 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 156 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 161 | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Modelliert sind §§ 153, 154 Abs. 1 und 2, 156 und 161 StGB; § 158 nur, soweit § 161 Abs. 2 Satz 2 auf Abs. 2 und 3 verweist (Verspätung und zuständige Stelle). Die Milderung oder das Absehen nach § 158 Abs. 1 für vorsätzliche Taten wird nicht berechnet.
- Die Zuständigkeit der Stelle (eidliche Vernehmung, Abnahme von Eiden, Versicherung an Eides Statt), die Zeugen- oder Sachverständigenstellung und die objektive Falschheit (Aussage gegen die Wirklichkeit) sind Eingaben; Vorsatz und Fahrlässigkeit werden festgestellt, nicht ausgelegt.
- Der minder schwere Fall des § 154 Abs. 2 ist eine Eingabe. Anstiftung, Mittäterschaft, Aussagenotstand (§ 157) und § 155 (Gleichstellung) sind nicht modelliert.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-153-lie` | Jan Moll sagt als Zeuge vor Gericht vorsätzlich falsch aus, ohne vereidigt zu sein. | Falsche uneidliche Aussage: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 6 | 0 |
| `stgb-153-police` | Jan Moll lügt bei der Polizei; sie ist keine zur eidlichen Vernehmung zuständige Stelle. | — | 7 | 0 |
| `stgb-153-believed-true` | Jan Moll sagt objektiv Falsches aus, hält es aber für wahr; kein Vorsatz. | — | 7 | 0 |
| `stgb-154-perjury` | Jan Moll schwört vor Gericht vorsätzlich falsch: Meineid statt uneidlicher Aussage. | Meineid: Freiheitsstrafe von 1 Jahr bis 15 Jahren | 6 | 0 |
| `stgb-154-2-less-severe` | Jan Moll schwört falsch, aber nur zu einer Nebensache; minder schwerer Fall. | Meineid: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Meineid, minder schwerer Fall: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 5 | 0 |
| `stgb-154-corrected` | Jan Moll berichtigt seinen Meineid rechtzeitig; die Strafbarkeit bleibt (nur § 158 Milderung). | Meineid: Freiheitsstrafe von 1 Jahr bis 15 Jahren | 6 | 0 |
| `stgb-156-affirmation` | Eva Roth gibt gegenüber der zuständigen Behörde eine falsche Versicherung an Eides Statt ab. | Falsche Versicherung an Eides Statt: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 6 | 0 |
| `stgb-156-wrong-authority` | Eva Roth versichert falsch an Eides Statt gegenüber einer unzuständigen Stelle. | — | 7 | 0 |
| `stgb-161-negligent-oath` | Jan Moll schwört fahrlässig falsch, weil er sich ungeprüft auf sein Gedächtnis verlässt. | Fahrlässiger Falscheid oder fahrlässige falsche Versicherung: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen | 6 | 0 |
| `stgb-161-negligent-affirmation` | Eva Roth versichert fahrlässig falsch an Eides Statt. | Fahrlässiger Falscheid oder fahrlässige falsche Versicherung: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen | 6 | 0 |
| `stgb-161-2-corrected` | Jan Moll berichtigt seinen fahrlässig falschen Eid rechtzeitig bei Gericht; straflos. | Straflosigkeit wegen rechtzeitiger Berichtigung | 6 | 0 |
| `stgb-161-2-too-late` | Jan Moll berichtigt erst, nachdem Anzeige gegen ihn erstattet wurde; verspätet. | Fahrlässiger Falscheid oder fahrlässige falsche Versicherung: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Die Berichtigung ist verspätet | 5 | 0 |

## Verletzung der Vertraulichkeit des Wortes, des Briefgeheimnisses und von Privatgeheimnissen nach §§ 201 bis 203 StGB

[Quellenzuordnung](../sources/stgb-packages/privacy-offences.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/PrivacyOffences.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 201 | 8 | 8 | 0 | 0 | Teilinventar |
| § 202 | 4 | 4 | 0 | 0 | als vollständig ausgewiesen |
| § 203 | 10 | 10 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Modelliert sind § 201 Abs. 1 bis 4, § 202 Abs. 1 bis 3 und von § 203 Abs. 1 Satz 1 (mit Nr. 1 und Nr. 3 als Beispiele; Nr. 2, 3a, 4 bis 7 laufen nur über den Code 1 bis 8), Abs. 2 Satz 1 (Nr. 1 gesondert, Nr. 1 bis 6 als Code), Abs. 3, Abs. 4 Satz 1, Abs. 5 und Abs. 6. Übersprungen sind § 201 Abs. 5 (Einziehung), § 203 Abs. 2 Satz 2 (Einzelangaben der Verwaltung), Abs. 4 Satz 2 (Verpflichtung mitwirkender Personen, Fortwirken nach dem Tod der Verpflichteten); § 201 und § 203 sind deshalb nicht vollständig.
- Nichtöffentlichkeit des Wortes, Befugnis (Einwilligung, Schweigepflichtentbindung), Fremdheit des Geheimnisses, Verschluss, Kenntnisbestimmung, Erforderlichkeit der Weitergabe an Mitwirkende, Eignung zur Interessenbeeinträchtigung und überragendes öffentliches Interesse sind Eingaben und werden nicht hergeleitet; Rechtfertigungsgründe außer Einwilligung und § 201 Abs. 2 Satz 3 (etwa § 34, Offenbarungsbefugnisse) werden nicht geprüft.
- Die Subsidiaritätsklausel des § 202 Abs. 1 (§ 206) gilt im Modell nur für Abs. 1, nicht für Abs. 2. Abs. 6 gilt im Modell für die Taten nach Abs. 1, 2 und Abs. 4 Satz 1; § 203 Abs. 5 verlangt, dass die Tat nach Abs. 1, 2 oder 4 Satz 1 auch erfüllt ist. Rechtsfolgen sind als Strafrahmen im Text der Feststellung, nicht als Strafzumessung abgebildet.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-201-secret-recording` | Tom nimmt ein vertrauliches Gespräch ohne Wissen der Sprecherin heimlich auf Band auf. | Aufnahme des nichtöffentlich gesprochenen Wortes: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 0 |
| `stgb-201-public-speech` | Tom nimmt eine öffentliche Rede im Stadtpark auf; das Wort ist nicht nichtöffentlich gesprochen. | — | 8 | 0 |
| `stgb-201-consent` | Tom nimmt das Gespräch mit Einwilligung aller Beteiligten auf. | — | 8 | 0 |
| `stgb-201-use` | Tom spielt eine heimlich hergestellte Aufnahme Dritten vor. | Gebrauch oder Zugänglichmachen der Aufnahme: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 0 |
| `stgb-201-eavesdrop` | Tom hört mit einem Abhörgerät ein Gespräch im Nebenzimmer ab. | Abhören mit einem Abhörgerät: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 0 |
| `stgb-201-publish` | Tom veröffentlicht die Aufnahme auf einer Webseite; das schadet der Sprecherin. | Öffentliche Mitteilung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die öffentliche Mitteilung beeinträchtigt berechtigte Interessen | 6 | 0 |
| `stgb-201-publish-harmless` | Tom teilt öffentlich einen Inhalt mit, der berechtigte Interessen nicht beeinträchtigt. | — | 8 | 0 |
| `stgb-201-publish-public-interest` | Eine Journalistin veröffentlicht die Aufnahme zur Aufdeckung schwerer Missstände; überragendes öffentliches Interesse. | Die öffentliche Mitteilung beeinträchtigt berechtigte Interessen · Die öffentliche Mitteilung ist wegen überragender öffentlicher Interessen nicht rechtswidrig | 6 | 0 |
| `stgb-201-official` | Ein Polizist nimmt unbefugt ein Gespräch auf; höhere Strafandrohung. | Aufnahme des nichtöffentlich gesprochenen Wortes: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Verletzung der Vertraulichkeit des Wortes durch Amtsträger: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 6 | 0 |
| `stgb-201-attempt` | Tom schaltet das Aufnahmegerät ein, die Aufnahme misslingt; es bleibt beim Versuch. | Der Versuch ist strafbar | 7 | 0 |
| `stgb-202-letter-opened` | Mia öffnet den verschlossenen Brief ihrer Nachbarin. | Öffnen eines verschlossenen Briefes: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen | 3 | 0 |
| `stgb-202-open-envelope` | Mia liest eine offene Postkarte; der Brief ist nicht verschlossen. | — | 4 | 0 |
| `stgb-202-letter-xray` | Mia liest den Brief mit einem Durchleuchtungsgerät, ohne ihn zu öffnen. | Kenntnisnahme mit technischen Mitteln: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen | 3 | 0 |
| `stgb-202-section-206` | Eine Postmitarbeiterin öffnet einen Brief; die Tat ist nach § 206 strafbar. | — | 4 | 0 |
| `stgb-202-safe` | Mia öffnet einen verschlossenen Tresor und liest ein Dokument darin. | Kenntnisnahme aus gesichertem Behältnis: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen | 3 | 0 |
| `stgb-202-photo` | Mia öffnet einen verschlossenen Umschlag mit einem Foto; die Abbildung steht dem Schriftstück gleich. | Öffnen eines verschlossenen Briefes: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Eine Abbildung steht dem Schriftstück gleich | 2 | 0 |
| `stgb-203-doctor-discloses` | Eine Ärztin erzählt einem Journalisten von der Diagnose einer Patientin. | Offenbaren eines Geheimnisses durch Berufsgeheimnisträger: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Täter ist Arzt oder Angehöriger eines Heilberufs | 8 | 0 |
| `stgb-203-doctor-released` | Die Ärztin gibt die Diagnose preis, nachdem die Patientin sie von der Schweigepflicht entbunden hat. | — | 10 | 0 |
| `stgb-203-lawyer-discloses` | Ein Rechtsanwalt verrät das Geschäftsgeheimnis seines Mandanten. | Offenbaren eines Geheimnisses durch Berufsgeheimnisträger: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Täter ist Rechtsanwalt, Notar oder Steuerberater | 8 | 0 |
| `stgb-203-official-discloses` | Eine Amtsträgerin gibt ein dienstlich bekanntes Geheimnis weiter. | Offenbaren eines Geheimnisses durch Amtsträger oder Gleichgestellte: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Täter ist Amtsträger | 8 | 0 |
| `stgb-203-doctor-assistant` | Die Ärztin gibt Patientendaten an ihre angestellte Sprechstundenhilfe. | Kein Offenbaren gegenüber berufsmäßig tätigen Gehilfen | 9 | 0 |
| `stgb-203-doctor-it-service` | Die Ärztin gibt Patientendaten an den IT-Dienstleister, soweit für die Wartung erforderlich. | Erforderliche Offenbarung an mitwirkende Personen ist zulässig | 9 | 0 |
| `stgb-203-doctor-it-unnecessary` | Die Ärztin gibt dem IT-Dienstleister mehr Patientendaten, als die Wartung erfordert. | Offenbaren eines Geheimnisses durch Berufsgeheimnisträger: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Täter ist Arzt oder Angehöriger eines Heilberufs | 8 | 0 |
| `stgb-203-contributor-leaks` | Ein IT-Dienstleister der Praxis verrät Patientendaten. | Offenbaren durch mitwirkende Person: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen | 9 | 0 |
| `stgb-203-after-death` | Die Ärztin offenbart das Geheimnis nach dem Tod der Patientin. | Offenbaren eines Geheimnisses durch Berufsgeheimnisträger: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Täter ist Arzt oder Angehöriger eines Heilberufs · Die Absätze 1 bis 4 gelten auch nach dem Tod des Betroffenen | 7 | 0 |
| `stgb-203-doctor-for-pay` | Die Ärztin verkauft Patientendaten gegen Entgelt. | Offenbaren eines Geheimnisses durch Berufsgeheimnisträger: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Täter ist Arzt oder Angehöriger eines Heilberufs · Handeln gegen Entgelt oder mit Bereicherungs- oder Schädigungsabsicht: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 0 |

## Bildaufnahmen im höchstpersönlichen Lebensbereich, Abfangen und Vorbereiten des Ausspähens von Daten, Datenhehlerei, Verwertung fremder Geheimnisse, Strafantrag und Verletzung des Post- und Fernmeldegeheimnisses nach §§ 201a, 202b bis 206 StGB

[Quellenzuordnung](../sources/stgb-packages/private-sphere.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/PrivateSphere.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 201a | 13 | 2 | 0 | 0 | Teilinventar |
| § 202b | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |
| § 202c | 5 | 5 | 0 | 0 | Teilinventar |
| § 202d | 9 | 8 | 0 | 0 | als vollständig ausgewiesen |
| § 204 | 5 | 5 | 0 | 0 | als vollständig ausgewiesen |
| § 205 | 6 | 5 | 0 | 0 | als vollständig ausgewiesen |
| § 206 | 15 | 2 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Modelliert sind §§ 201a, 202b, 202c, 202d, 204, 205 und 206 StGB. Die §§ 201, 202, 202a und 203 liegen im Paket privacy-offences beziehungsweise data-offences und werden hier nicht wiederholt; § 205 verweist für sie nur über das Eingabefeld `offence`. Vollständig erfasst (inventoryComplete) sind §§ 202b, 202d, 204, 205 und 206. Nicht vollständig sind § 201a (Absatz 5 Satz 2: Verweisung auf § 74a) und § 202c (Absatz 2: entsprechende Geltung von § 149 Abs. 2 und 3, tätige Reue); beide Verweisungen tragen keinen eigenen Befund. Keine der Vorschriften ordnet die Strafbarkeit des Versuchs an; es gibt deshalb keinen Versuchsbefund.
- Vorsatz, Befugnis (Einwilligung, Rechtfertigung), Schutzbereich (Wohnung, höchstpersönlicher Lebensbereich, Hilflosigkeit, Nacktheit Minderjähriger, Verstorbene), Tatmittel (Passwörter, Programme, technische Mittel), Herkunft der Daten, Absichten, Geheimhaltungspflicht, Täterstellung nach § 206, Strafantrag, Tod des Verletzten und besonderes öffentliches Interesse sind Eingaben (`Evidence`) mit Voreinstellung unbekannt und werden nicht hergeleitet; eine unbekannte oder bestrittene Tatsache stellt keinen Befund fest. Unbefugtheit ist als Fehlen der Befugnis modelliert: Der Befund verlangt festgestellt `nein` bei der Befugnis.
- Wahrnehmung überwiegender berechtigter Interessen (§ 201a Abs. 4) schließt nur die Taten nach Abs. 1 Nr. 2 und 3, Abs. 2 und 3 sowie Nr. 4 und 5, soweit sie Aufnahmen der Art Nr. 2 oder 3 betreffen, aus (Eingabe `imageNr23`); die Tat nach Abs. 1 Nr. 1 bleibt unberührt. Die Befunde dieser Taten verlangen festgestellt, dass die Voraussetzung des Abs. 4 nicht vorliegt; ist sie offen, entsteht kein Befund. § 201a Abs. 2 Satz 1 verlangt im Modell, dass die abgebildete Person nicht verstorben ist (Satz 2: verstorben). Der Strafrahmen (bis zu zwei, drei oder fünf Jahre oder Geldstrafe) ist als `Mitigation.Range` ausgegeben. Die Einziehung nach § 201a Abs. 5 Satz 1 ist eine Kann-Vorschrift; der Befund prüft nur die Voraussetzungen (Tat und Verwendung des Mittels durch Täter oder Teilnehmer), nicht das Ermessen.
- § 202b: Die Subsidiaritätsklausel ist als eigener Befund modelliert; der Strafrahmen-Befund verlangt festgestellt, dass keine Vorschrift mit schwererer Strafe eingreift. § 202c: Die Vorbereitung verlangt eine Straftat nach § 202a oder § 202b, ein Tatmittel nach Nr. 1 oder Nr. 2 und eine der genannten Handlungen. § 202d: Absatz 2 (Strafe nicht schwerer als die der Vortat) ist als Deckelung des Strafrahmens auf das Höchstmaß der Vortat (Eingabe `priorMax`) modelliert; Absatz 3 Satz 1 und die Beispiele in Satz 2 Nr. 1 und 2 schließen die Strafbarkeit aus, wenn die Handlung ausschließlich dienstlichen oder beruflichen Pflichten dient (auch bei den Beispielen ist dafür die Ausschließlichkeit nötig); ist sie offen, entsteht kein Strafbarkeitsbefund.
- § 204 Abs. 2 verweist auf § 203 Abs. 5 und ist als Erstreckung auf die Verwertung nach dem Tod des Betroffenen gelesen. § 205 ist über die Eingabe `offence` (Art der Tat) gesteuert, nicht über Ableitung aus den Tatbeständen; die Tat nach § 201 Abs. 3 oder § 203 Abs. 4 ist nicht gesondert modelliert. Der Befund nach § 205 Abs. 1 stellt fest, dass die Verfolgung zulässig ist (Antrag liegt vor oder besonderes öffentliches Interesse bejaht), nicht dass die Tat begangen ist. § 206: Die Täterstellung nach Absatz 3 ist als Ersatz der Inhaberstellung nach Absatz 1 und 2 gelesen; die Absätze 1 und 2 stellen für Dritte keinen Befund her. Absatz 5 definiert den Schutzgegenstand; der Befund nach Absatz 1 verlangt eine der fünf dort genannten Arten von Umständen (Eingaben).

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-201a-photo` | Der Täter fotografiert gegen den Willen der Frau in ihrer Wohnung und verletzt ihren höchstpersönlichen Lebensbereich. | Verletzung des höchstpersönlichen Lebensbereichs durch Bildaufnahmen: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Bildaufnahme einer Person in Wohnung oder geschütztem Raum | 7 | 47 |
| `stgb-201a-public-place` | Die Person befindet sich auf offener Straße. | — | 8 | 48 |
| `stgb-201a-consent` | Die Person willigt in die Aufnahme ein. | — | 25 | 31 |
| `stgb-201a-core-intact` | Der höchstpersönliche Lebensbereich wird nicht verletzt. | — | 9 | 47 |
| `stgb-201a-no-intent` | Der Täter handelt ohne Vorsatz. | — | 35 | 21 |
| `stgb-201a-helpless` | Der Täter filmt eine hilflose Person und verletzt damit deren höchstpersönlichen Lebensbereich. | Verletzung des höchstpersönlichen Lebensbereichs durch Bildaufnahmen: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Bildaufnahme, die die Hilflosigkeit einer Person zur Schau stellt | 8 | 46 |
| `stgb-201a-helpless-press` | Die Aufnahme der Hilflosen dient der Berichterstattung über ein Zeitgeschehen. | Nicht strafbar: Wahrnehmung überwiegender berechtigter Interessen | 18 | 37 |
| `stgb-201a-helpless-open` | Ob überwiegende berechtigte Interessen vorliegen, ist offen. | — | 7 | 49 |
| `stgb-201a-deceased` | Der Täter stellt eine Verstorbene in grob anstößiger Weise zur Schau. | Verletzung des höchstpersönlichen Lebensbereichs durch Bildaufnahmen: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Bildaufnahme, die eine verstorbene Person in grob anstößiger Weise zur Schau stellt | 9 | 45 |
| `stgb-201a-deceased-art` | Die Aufnahme der Verstorbenen dient einem Kunstwerk. | Nicht strafbar: Wahrnehmung überwiegender berechtigter Interessen | 18 | 37 |
| `stgb-201a-pass-on` | Der Täter macht eine durch eine Tat hergestellte Aufnahme einem Dritten zugänglich. | Verletzung des höchstpersönlichen Lebensbereichs durch Bildaufnahmen: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Gebrauch oder Zugänglichmachen einer durch eine Tat hergestellten Bildaufnahme | 7 | 47 |
| `stgb-201a-pass-on-lawful-origin` | Die Aufnahme ist nicht durch eine Tat hergestellt. | — | 8 | 48 |
| `stgb-201a-pass-on-research` | Die Weitergabe einer Aufnahme der Art Nr. 1 dient der Forschung. | Verletzung des höchstpersönlichen Lebensbereichs durch Bildaufnahmen: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Gebrauch oder Zugänglichmachen einer durch eine Tat hergestellten Bildaufnahme | 13 | 41 |
| `stgb-201a-pass-on-research-nr23` | Die Weitergabe einer Aufnahme der Art Nr. 2 oder 3 dient der Forschung. | Nicht strafbar: Wahrnehmung überwiegender berechtigter Interessen | 15 | 40 |
| `stgb-201a-lawful-pass` | Der Täter gibt eine befugt hergestellte Aufnahme wissentlich unbefugt weiter und verletzt den höchstpersönlichen Lebensbereich. | Verletzung des höchstpersönlichen Lebensbereichs durch Bildaufnahmen: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Unbefugtes wissentliches Zugänglichmachen einer befugt hergestellten Bildaufnahme | 7 | 47 |
| `stgb-201a-lawful-pass-unknowing` | Der Täter weiß nicht, dass die Weitergabe unbefugt ist. | — | 8 | 48 |
| `stgb-201a-reputation` | Der Täter macht eine rufschädigende Aufnahme einem Dritten zugänglich. | Zugänglichmachen einer rufschädigenden Bildaufnahme: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 8 | 47 |
| `stgb-201a-reputation-harmless` | Die Aufnahme schadet dem Ansehen nicht erheblich. | — | 9 | 47 |
| `stgb-201a-reputation-deceased` | Die abgebildete Person ist verstorben. | Zugänglichmachen einer rufschädigenden Bildaufnahme einer verstorbenen Person: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 8 | 47 |
| `stgb-201a-nude` | Der Täter stellt Nacktaufnahmen einer Siebzehnjährigen her, um sie gegen Entgelt zu verschaffen. | Bildaufnahme der Nacktheit einer Person unter achtzehn Jahren gegen Entgelt: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Herstellen oder Anbieten, um die Aufnahme gegen Entgelt zu verschaffen | 8 | 46 |
| `stgb-201a-nude-obtain` | Der Täter verschafft sich Nacktaufnahmen einer Minderjährigen gegen Entgelt. | Bildaufnahme der Nacktheit einer Person unter achtzehn Jahren gegen Entgelt: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Sich oder einer dritten Person die Aufnahme gegen Entgelt verschaffen | 8 | 46 |
| `stgb-201a-nude-adult` | Die abgebildete Person ist volljährig. | — | 10 | 46 |
| `stgb-201a-confiscate` | Der Täter hat sein Mobiltelefon für die Aufnahme verwendet. | Verletzung des höchstpersönlichen Lebensbereichs durch Bildaufnahmen: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Bildaufnahme einer Person in Wohnung oder geschütztem Raum · Einziehung von Bildträgern und Geräten im Ermessen möglich | 7 | 46 |
| `stgb-202b-intercept` | Der Täter fängt mit einem Analysegerät Daten aus einer nichtöffentlichen Übermittlung ab. | Abfangen von Daten · Abfangen von Daten: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 47 |
| `stgb-202b-emission` | Der Täter fängt die elektromagnetische Abstrahlung eines Rechners ab. | Abfangen von Daten · Abfangen von Daten: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 47 |
| `stgb-202b-no-source` | Die Daten stammen weder aus einer nichtöffentlichen Übermittlung noch aus einer Abstrahlung. | — | 9 | 47 |
| `stgb-202b-own-data` | Die Daten sind für den Täter bestimmt. | — | 9 | 47 |
| `stgb-202b-no-tech` | Der Täter hört ohne technische Mittel mit. | — | 9 | 47 |
| `stgb-202b-heavier` | Die Tat ist zugleich in einer anderen Vorschrift mit schwererer Strafe bedroht. | Abfangen von Daten · § 202b tritt hinter die Vorschrift mit schwererer Strafdrohung zurück | 7 | 47 |
| `stgb-202b-heavier-open` | Ob eine schwerere Vorschrift eingreift, ist offen. | Abfangen von Daten | 6 | 49 |
| `stgb-202b-authorised` | Der Täter ist zum Abfangen befugt. | — | 24 | 32 |
| `stgb-202c-passwords` | Der Täter verkauft gestohlene Passwörter, um Ausspähen zu ermöglichen. | Vorbereiten einer Straftat nach § 202a oder § 202b durch Passwörter oder Programme · Passwörter oder Sicherungscodes als Tatmittel · Tathandlung: herstellen, verschaffen, verkaufen, überlassen, verbreiten oder zugänglich machen · Vorbereiten des Ausspähens und Abfangens von Daten: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 45 |
| `stgb-202c-programs` | Der Täter verbreitet ein Programm, dessen Zweck das Ausspähen von Daten ist. | Vorbereiten einer Straftat nach § 202a oder § 202b durch Passwörter oder Programme · Computerprogramme zur Begehung einer solchen Tat als Tatmittel · Tathandlung: herstellen, verschaffen, verkaufen, überlassen, verbreiten oder zugänglich machen · Vorbereiten des Ausspähens und Abfangens von Daten: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 45 |
| `stgb-202c-no-means` | Der Täter handelt weder mit Passwörtern noch mit Programmen dieser Art. | Tathandlung: herstellen, verschaffen, verkaufen, überlassen, verbreiten oder zugänglich machen | 10 | 45 |
| `stgb-202c-no-preparation` | Es wird keine Straftat nach § 202a oder § 202b vorbereitet. | Passwörter oder Sicherungscodes als Tatmittel · Tathandlung: herstellen, verschaffen, verkaufen, überlassen, verbreiten oder zugänglich machen | 9 | 45 |
| `stgb-202c-no-handling` | Der Täter hat die Mittel nur im Besitz und gibt sie nicht weiter. | Passwörter oder Sicherungscodes als Tatmittel | 10 | 45 |
| `stgb-202d-handling` | Der Täter kauft gestohlene Kundendaten, um sie gewinnbringend weiterzugeben. | Nicht allgemein zugängliche Daten, die ein anderer durch eine rechtswidrige Tat erlangt hat · Verschaffen, Überlassen, Verbreiten oder Zugänglichmachen der Daten · Bereicherungs- oder Schädigungsabsicht · Datenhehlerei: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Strafe darf nicht schwerer sein als die der Vortat: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 10 | 41 |
| `stgb-202d-lawful-origin` | Die Daten sind nicht durch eine rechtswidrige Tat erlangt. | Verschaffen, Überlassen, Verbreiten oder Zugänglichmachen der Daten · Bereicherungs- oder Schädigungsabsicht | 13 | 41 |
| `stgb-202d-public` | Die Daten sind allgemein zugänglich. | Verschaffen, Überlassen, Verbreiten oder Zugänglichmachen der Daten · Bereicherungs- oder Schädigungsabsicht | 13 | 41 |
| `stgb-202d-no-aim` | Der Täter handelt ohne Bereicherungs- oder Schädigungsabsicht. | Nicht allgemein zugängliche Daten, die ein anderer durch eine rechtswidrige Tat erlangt hat · Verschaffen, Überlassen, Verbreiten oder Zugänglichmachen der Daten | 13 | 41 |
| `stgb-202d-duty` | Der Täter handelt ausschließlich in Erfüllung dienstlicher Pflichten. | Nicht allgemein zugängliche Daten, die ein anderer durch eine rechtswidrige Tat erlangt hat · Verschaffen, Überlassen, Verbreiten oder Zugänglichmachen der Daten · Bereicherungs- oder Schädigungsabsicht · Nicht strafbar: ausschließlich Erfüllung rechtmäßiger dienstlicher oder beruflicher Pflichten | 11 | 41 |
| `stgb-202d-tax` | Ein Amtsträger führt die Daten ausschließlich einem Steuerverfahren zu. | Nicht allgemein zugängliche Daten, die ein anderer durch eine rechtswidrige Tat erlangt hat · Verschaffen, Überlassen, Verbreiten oder Zugänglichmachen der Daten · Bereicherungs- oder Schädigungsabsicht · Nicht strafbar: ausschließlich Erfüllung rechtmäßiger dienstlicher oder beruflicher Pflichten · Dazu gehören insbesondere die Handlungen nach Nr. 1 und 2 · Handlungen von Amtsträgern zur Verwertung in einem Besteuerungs-, Straf- oder Ordnungswidrigkeitenverfahren | 9 | 41 |
| `stgb-202d-press` | Eine Journalistin wertet die Daten beruflich aus. | Nicht allgemein zugängliche Daten, die ein anderer durch eine rechtswidrige Tat erlangt hat · Verschaffen, Überlassen, Verbreiten oder Zugänglichmachen der Daten · Bereicherungs- oder Schädigungsabsicht · Nicht strafbar: ausschließlich Erfüllung rechtmäßiger dienstlicher oder beruflicher Pflichten · Dazu gehören insbesondere die Handlungen nach Nr. 1 und 2 · Berufliche Handlungen der in § 53 Abs. 1 Satz 1 Nr. 5 StPO genannten Personen | 9 | 41 |
| `stgb-202d-duty-open` | Ob die Handlung ausschließlich dienstlichen Pflichten dient, ist offen. | Nicht allgemein zugängliche Daten, die ein anderer durch eine rechtswidrige Tat erlangt hat · Verschaffen, Überlassen, Verbreiten oder Zugänglichmachen der Daten · Bereicherungs- oder Schädigungsabsicht | 9 | 44 |
| `stgb-202d-prior-lighter` | Die Vortat ist nur mit Freiheitsstrafe bis zu einem Jahr bedroht. | Nicht allgemein zugängliche Daten, die ein anderer durch eine rechtswidrige Tat erlangt hat · Verschaffen, Überlassen, Verbreiten oder Zugänglichmachen der Daten · Bereicherungs- oder Schädigungsabsicht · Datenhehlerei: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Strafe darf nicht schwerer sein als die der Vortat: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen | 10 | 41 |
| `stgb-204-exploit` | Der Rechtsanwalt verwertet das Geschäftsgeheimnis eines Mandanten für eigene Zwecke. | Verwertung fremder Geheimnisse: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Betriebs- oder Geschäftsgeheimnis als Beispiel eines fremden Geheimnisses · Zur Geheimhaltung nach § 203 verpflichtet | 7 | 45 |
| `stgb-204-not-bound` | Der Täter ist nicht zur Geheimhaltung nach § 203 verpflichtet. | Betriebs- oder Geschäftsgeheimnis als Beispiel eines fremden Geheimnisses | 10 | 45 |
| `stgb-204-own-secret` | Das Geheimnis ist kein fremdes. | Zur Geheimhaltung nach § 203 verpflichtet | 10 | 45 |
| `stgb-204-consent` | Der Betroffene willigt in die Verwertung ein. | Betriebs- oder Geschäftsgeheimnis als Beispiel eines fremden Geheimnisses · Zur Geheimhaltung nach § 203 verpflichtet | 24 | 30 |
| `stgb-204-after-death` | Der Täter verwertet das Geheimnis nach dem Tod des Mandanten. | Verwertung fremder Geheimnisse: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Betriebs- oder Geschäftsgeheimnis als Beispiel eines fremden Geheimnisses · Zur Geheimhaltung nach § 203 verpflichtet · Auch strafbar, wenn das Geheimnis nach dem Tod des Betroffenen verwertet wird (§ 203 Abs. 5) | 6 | 45 |
| `stgb-205-letter` | Die Verletzte stellt Strafantrag wegen Verletzung des Briefgeheimnisses. | Die Tat wird nur auf Antrag verfolgt | 4 | 51 |
| `stgb-205-no-complaint` | Es liegt kein Strafantrag vor. | — | 5 | 51 |
| `stgb-205-data` | Wegen Ausspähens von Daten wird kein Antrag gestellt, die Staatsanwaltschaft bejaht das besondere öffentliche Interesse. | Verfolgung auf Antrag oder bei besonderem öffentlichem Interesse von Amts wegen | 5 | 50 |
| `stgb-205-data-no-interest` | Kein Antrag, und die Staatsanwaltschaft bejaht das öffentliche Interesse nicht. | — | 6 | 50 |
| `stgb-205-death` | Die Verletzte stirbt; die Angehörigen erben das Antragsrecht. | Die Tat wird nur auf Antrag verfolgt · Das Antragsrecht geht auf die Angehörigen nach § 77 Abs. 2 über | 4 | 50 |
| `stgb-205-death-data` | Der Verletzte des Ausspähens von Daten stirbt. | Verfolgung auf Antrag oder bei besonderem öffentlichem Interesse von Amts wegen | 5 | 50 |
| `stgb-205-heirs` | Das ausgespähte Geheimnis liegt außerhalb des persönlichen Lebensbereichs; die Erben beantragen. | Die Tat wird nur auf Antrag verfolgt · Das Antragsrecht geht auf die Angehörigen nach § 77 Abs. 2 über · Das Antragsrecht geht auf die Erben über | 2 | 51 |
| `stgb-205-heirs-private` | Das Geheimnis gehört zum persönlichen Lebensbereich. | Die Tat wird nur auf Antrag verfolgt · Das Antragsrecht geht auf die Angehörigen nach § 77 Abs. 2 über | 3 | 51 |
| `stgb-205-after-death` | Der Täter verwertet das Geheimnis erst nach dem Tod des Betroffenen. | Die Tat wird nur auf Antrag verfolgt · Die Sätze 1 und 2 gelten sinngemäß für Taten nach dem Tod des Betroffenen | 2 | 52 |
| `stgb-205-images-deceased` | Der Verstorbene wird grob anstößig abgebildet; die Angehörigen sind antragsberechtigt. | Verfolgung auf Antrag oder bei besonderem öffentlichem Interesse von Amts wegen · Das Antragsrecht steht den Angehörigen nach § 77 Abs. 2 zu | 3 | 51 |
| `stgb-205-images-living` | Die abgebildete Person lebt. | Verfolgung auf Antrag oder bei besonderem öffentlichem Interesse von Amts wegen | 4 | 51 |
| `stgb-206-disclosure` | Der Telekommunikationsmitarbeiter teilt einem Dritten mit, wer wen angerufen hat. | Verletzung des Post- oder Fernmeldegeheimnisses durch Mitteilung geschützter Tatsachen · Verletzung des Post- oder Fernmeldegeheimnisses: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Dem Fernmeldegeheimnis unterliegen | 6 | 47 |
| `stgb-206-post` | Der Postbeschäftigte teilt den Inhalt einer Postsendung mit. | Verletzung des Post- oder Fernmeldegeheimnisses durch Mitteilung geschützter Tatsachen · Verletzung des Post- oder Fernmeldegeheimnisses: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Dem Postgeheimnis unterliegen | 6 | 47 |
| `stgb-206-no-secret` | Die mitgeteilten Tatsachen unterliegen nicht dem Fernmeldegeheimnis. | — | 6 | 50 |
| `stgb-206-outsider` | Der Täter ist weder Inhaber noch Beschäftigter noch eine Person nach Absatz 3. | Dem Fernmeldegeheimnis unterliegen | 12 | 43 |
| `stgb-206-supervisor` | Der Täter ist Mitarbeiter der Aufsichtsbehörde. | Die Absätze 1 und 2 gelten auch für Aufsichtspersonen, Betraute und Anlagenhersteller · Person, die Aufgaben der Aufsicht über das Unternehmen wahrnimmt · Dem Fernmeldegeheimnis unterliegen | 12 | 41 |
| `stgb-206-consent` | Der Betroffene willigt in die Mitteilung ein. | Dem Fernmeldegeheimnis unterliegen | 24 | 31 |
| `stgb-206-sealed` | Der Postbeschäftigte öffnet einen verschlossenen Brief. | Handlungen mit anvertrauten Sendungen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Öffnen einer verschlossenen Sendung oder Kenntnisverschaffung unter Anwendung technischer Mittel | 6 | 48 |
| `stgb-206-suppress` | Der Postbeschäftigte unterdrückt eine Sendung. | Handlungen mit anvertrauten Sendungen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Unterdrücken einer anvertrauten Sendung | 7 | 47 |
| `stgb-206-no-act` | Der Beschäftigte öffnet, unterdrückt und fördert nichts. | — | 7 | 49 |
| `stgb-206-permit` | Der Beschäftigte gestattet einem anderen das Öffnen einer Sendung. | Handlungen mit anvertrauten Sendungen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Gestatten oder Fördern solcher Handlungen | 7 | 47 |
| `stgb-206-entrusted` | Der Täter ist vom Unternehmen mit dem Erbringen der Dienste betraut. | Die Absätze 1 und 2 gelten auch für Aufsichtspersonen, Betraute und Anlagenhersteller · Person, die mit dem Erbringen der Dienste betraut ist · Dem Fernmeldegeheimnis unterliegen | 12 | 41 |
| `stgb-206-plant` | Der Täter arbeitet an einer Anlage des Unternehmens. | Die Absätze 1 und 2 gelten auch für Aufsichtspersonen, Betraute und Anlagenhersteller · Person, die mit Herstellung oder Arbeiten an einer Anlage betraut ist · Dem Fernmeldegeheimnis unterliegen | 12 | 41 |
| `stgb-206-official` | Ein Amtsträger der Polizei gibt Tatsachen aus einer unbefugten Telekommunikationsüberwachung weiter. | Mitteilung von Tatsachen aus einem Eingriff in das Post- oder Fernmeldegeheimnis durch einen Amtsträger · Mitteilung durch einen außerhalb des Post- oder Telekommunikationsbereichs tätigen Amtsträger: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 6 | 48 |
| `stgb-206-official-no-intrusion` | Die Tatsachen stammen nicht aus einem Eingriff in das Fernmeldegeheimnis. | — | 8 | 48 |
| `stgb-206-postal-circumstances` | Die Anschrift und der Zeitpunkt der Sendung bestimmter Personen sind betroffen. | Dem Postgeheimnis unterliegen | 6 | 49 |
| `stgb-206-failed-call` | Betroffen ist nur ein erfolgloser Verbindungsversuch. | Das Fernmeldegeheimnis erstreckt sich auf erfolglose Verbindungsversuche | 6 | 49 |
| `stgb-206-telecom-circumstances` | Betroffen ist die Tatsache, dass jemand an einem Telekommunikationsvorgang beteiligt war. | Dem Fernmeldegeheimnis unterliegen | 6 | 49 |

## Strafaussetzung und Aussetzung des Strafrestes nach §§ 56, 56a, 57, 57a StGB

[Quellenzuordnung](../sources/stgb-packages/probation.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/Probation.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 56 | 3 | 3 | 0 | 0 | Teilinventar |
| § 56a | 1 | 1 | 0 | 0 | Teilinventar |
| § 57 | 3 | 3 | 0 | 0 | Teilinventar |
| § 57a | 2 | 2 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Strafen, Verbüßung und Bewährungszeit werden in vollen Monaten erfasst; zwei Drittel und die Hälfte werden exakt ohne Rundung verglichen.
- Prognose, Sicherheitsinteresse, Einwilligung, besondere Umstände, Verteidigung der Rechtsordnung und besondere Schwere der Schuld sind Eingaben.
- Auflagen und Weisungen (§§ 56b–56d), Widerruf (§§ 56f, 56g), Anrechnung (§ 57 Abs. 4, § 57a Abs. 2), Sperrfristen (§ 57 Abs. 7, § 57a Abs. 4) und Bewährungshilfe sind nicht modelliert.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-56-1-eight-months` | Acht Monate, günstige Prognose. | Das Gericht setzt die Vollstreckung zur Bewährung aus | 1 | 0 |
| `stgb-56-3-defence` | Acht Monate, aber die Verteidigung der Rechtsordnung gebietet die Vollstreckung. | — | 2 | 0 |
| `stgb-56-2-twenty-months` | Zwanzig Monate, günstige Prognose und besondere Umstände. | Das Gericht kann die Vollstreckung zur Bewährung aussetzen | 1 | 0 |
| `stgb-56-2-no-special` | Zwanzig Monate ohne besondere Umstände. | — | 2 | 0 |
| `stgb-56a-too-short` | Bewährungszeit von einem Jahr. | — | 2 | 0 |
| `stgb-57-1-two-thirds` | Drei Jahre, 24 Monate verbüßt. | Das Gericht setzt den Strafrest zur Bewährung aus | 1 | 1 |
| `stgb-57-1-too-early` | Drei Jahre, 23 Monate verbüßt. | — | 2 | 1 |
| `stgb-57-2-first-sentence` | Erstverbüßung von zwei Jahren, ein Jahr verbüßt. | Das Gericht kann den Strafrest schon zur Halbstrafe aussetzen | 2 | 0 |
| `stgb-57-2-under-six-months` | Erstverbüßung von zehn Monaten, fünf verbüßt. | — | 3 | 0 |
| `stgb-57-3-remainder` | Zehn Jahre, 80 Monate verbüßt, Bewährungszeit drei Jahre unter dem Strafrest. | — | 3 | 0 |
| `stgb-57a-fifteen-years` | Lebenslang, fünfzehn Jahre verbüßt. | Das Gericht setzt den Rest der lebenslangen Freiheitsstrafe zur Bewährung aus | 2 | 0 |
| `stgb-57a-gravity` | Lebenslang, besondere Schwere der Schuld festgestellt. | — | 3 | 0 |

## Auslandstaten gegen inländische und international geschützte Rechtsgüter nach §§ 5, 6 StGB

[Quellenzuordnung](../sources/stgb-packages/protected-interests-abroad.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/ProtectedInterestsAbroad.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 5 | 5 | 5 | 0 | 0 | Teilinventar |
| § 6 | 3 | 3 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Modelliert sind der Einleitungssatz von § 5 und § 6 StGB (Auslandstat, unabhängig vom Recht des Tatorts) sowie § 5 Nr. 2, 8, 10 und 17 und § 6 Nr. 4 und 8 mit ihren Zusatzvoraussetzungen.
- Die übrigen Nummern der §§ 5 und 6 (auch die Buchstabenfälle der Nummern 3, 5, 5a, 6, 9, 9a, 15 und 16) sind nur als Eingabe abgebildet: Die Zugehörigkeit zur Nummer und die Erfüllung ihrer besonderen Voraussetzung gelten als festgestellt.
- Ob die Tat im Ausland begangen ist, richtet sich nach § 9 und ist Eingabe; Taten im Inland (§ 3) und nicht aufgeführte Auslandstaten (§ 7) sind nicht Gegenstand dieses Pakets.
- Die Voraussetzungen der Straftatbestände selbst (Hochverrat, Sexualstraftaten, Aussagedelikte, Organhandel, Menschenhandel, Subventionsbetrug) werden nicht geprüft; Verfolgungsverzichte nach §§ 153c ff. StPO und das Verbot der Doppelbestrafung sind nicht modelliert.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-5-2-foreigner` | Ein Ausländer begeht im Ausland Hochverrat; die Staatsangehörigkeit spielt keine Rolle. | Das deutsche Strafrecht gilt für den Hochverrat im Ausland | 7 | 0 |
| `stgb-5-8-german` | Ein Deutscher begeht im Ausland eine Sexualstraftat nach Nummer 8. | Das deutsche Strafrecht gilt für die Sexualstraftat im Ausland durch Deutsche oder Täter mit inländischer Lebensgrundlage | 7 | 0 |
| `stgb-5-8-livelihood` | Ein Ausländer mit Lebensgrundlage im Inland begeht die Tat. | Das deutsche Strafrecht gilt für die Sexualstraftat im Ausland durch Deutsche oder Täter mit inländischer Lebensgrundlage | 7 | 0 |
| `stgb-5-8-foreigner-abroad` | Ein Ausländer ohne inländische Lebensgrundlage begeht die Tat; § 7 bleibt zu prüfen. | — | 8 | 0 |
| `stgb-5-10-pending` | Falschaussage im Ausland in einem in Deutschland anhängigen Verfahren. | Das deutsche Strafrecht gilt für das Aussagedelikt im Ausland in einem deutschen Verfahren | 7 | 0 |
| `stgb-5-10-foreign-proceeding` | Falschaussage in einem ausländischen Verfahren; § 5 Nr. 10 greift nicht. | — | 8 | 0 |
| `stgb-5-17-german` | Ein Deutscher betreibt im Ausland Organhandel. | Das deutsche Strafrecht gilt für den Organhandel im Ausland durch einen Deutschen | 7 | 0 |
| `stgb-5-17-livelihood-only` | Ein Ausländer mit inländischer Lebensgrundlage betreibt Organhandel; Nummer 17 verlangt einen Deutschen. | — | 8 | 0 |
| `stgb-5-other` | Eine andere Nummer des § 5 mit erfüllter Zusatzvoraussetzung. | Das deutsche Strafrecht gilt für die Auslandstat nach einer anderen Nummer des § 5 | 7 | 0 |
| `stgb-5-other-condition-missing` | Eine andere Nummer des § 5, aber die Zusatzvoraussetzung fehlt. | — | 8 | 0 |
| `stgb-5-domestic` | Hochverrat im Inland; § 3 ist einschlägig. | — | 8 | 0 |
| `stgb-6-4-trafficking` | Menschenhandel im Ausland durch einen Ausländer. | Das deutsche Strafrecht gilt für den Menschenhandel im Ausland | 7 | 0 |
| `stgb-6-8-subsidy` | Subventionsbetrug im Ausland. | Das deutsche Strafrecht gilt für den Subventionsbetrug im Ausland | 7 | 0 |
| `stgb-6-other` | Eine andere Nummer des § 6, etwa Geldfälschung. | Das deutsche Strafrecht gilt für die Auslandstat nach einer anderen Nummer des § 6 | 7 | 0 |
| `stgb-6-unlisted` | Eine nicht aufgeführte Tat im Ausland; es bleibt bei § 7. | — | 8 | 0 |

## Explosion, ionisierende Strahlen, kerntechnische Anlagen, Überschwemmung, Vergiftung und tätige Reue nach §§ 307 bis 314a StGB

[Quellenzuordnung](../sources/stgb-packages/public-danger.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/PublicDanger.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 307 | 6 | 6 | 0 | 0 | als vollständig ausgewiesen |
| § 308 | 7 | 7 | 0 | 0 | als vollständig ausgewiesen |
| § 309 | 11 | 11 | 0 | 0 | als vollständig ausgewiesen |
| § 310 | 8 | 7 | 0 | 0 | als vollständig ausgewiesen |
| § 311 | 9 | 9 | 0 | 0 | als vollständig ausgewiesen |
| § 312 | 9 | 9 | 0 | 0 | als vollständig ausgewiesen |
| § 313 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 314 | 5 | 5 | 0 | 0 | als vollständig ausgewiesen |
| § 314a | 6 | 6 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Modelliert sind §§ 307, 308, 309, 310, 311, 312, 313, 314 und 314a StGB; §§ 307 bis 314 sind in jedem Absatz, Satz und jeder Nummer durch Aussagen abgedeckt. In § 314a sind Absatz 2 Einleitung und Schluss, Absatz 3 Einleitung und die Buchstaben der Nummer 2 sowie Absatz 3 Nummer 1 nicht einzeln abgebildet; deshalb ist § 314a nicht als vollständig ausgewiesen. Nicht modelliert sind §§ 318 bis 322 StGB.
- Vorsatz, Fahrlässigkeit und Leichtfertigkeit, die Tathandlungen (Explosion, Freisetzen von Kernenergie, Aussetzen, Herstellen oder Liefern, Überschwemmung, Vergiften), die Gefährdung von Leib oder Leben eines anderen Menschen oder fremder Sachen von bedeutendem Wert, die Eignung der Strahlung, Verwaltungspflichten nach § 330d, Absichten nach § 309, Gesundheitsschäden und Tod sind Eingaben und werden nicht hergeleitet. Die Gefahr wird als konkrete Gefahr nur als festgestellt behandelt; ihre Kausalität und Zurechnung werden nicht geprüft.
- Der Strafrahmen steht nur als Text im Befund und als Mitigation.Range; lebenslange Freiheitsstrafe neben zeitiger Freiheitsstrafe (§ 307 Abs. 3, § 308 Abs. 4, § 309 Abs. 4) wird im Text genannt, im Range aber nur als Mindestmaß von zehn Jahren erfasst. Abs. 2 von § 309 wird wie die Qualifikation zu Abs. 1 behandelt und verlangt Schädigungsabsicht. Das Unternehmen im Sinne des § 11 Abs. 1 Nr. 6 (Versuch und Vollendung) ist in § 307 Abs. 1, § 309 Abs. 1 und 2 als eine Eingabe modelliert; der Versuch nach § 309 Abs. 6, § 310 Abs. 3, § 311 Abs. 2 und § 312 Abs. 2 verlangt unmittelbares Ansetzen als Eingabe.
- § 313 Abs. 2 und § 314 Abs. 2 verweisen entsprechend auf § 308: für die Überschwemmung und die Vergiftung sind die Folgen nach § 308 Abs. 2, 4, 5, 6 und 7 (bei § 314 nur Abs. 2, 4, 5) als eigene Befunde mit der Grundtat als Grundlage abgebildet. Bei § 308 Abs. 3 stehen die Fälle des Absatzes 1 und 2 als zwei Befunde nebeneinander, ebenso bei den minder schweren Fällen (§§ 308, 309, 312 Abs. 5, 310 Abs. 2).
- Bei § 314a ist die Ermessensmilderung nach § 49 Abs. 2 durch Mitigation.discretionary berechnet; das Absehen von Strafe und die Ermessensausübung bleiben dem Gericht. Freiwilligkeit, Aufgeben der Ausführung, Abwenden der Gefahr, erheblicher Schaden und das ernsthafte Bemühen bei Abwendung ohne Zutun des Täters nach Abs. 4 sind Eingaben. Die Verweisliste in Abs. 2 Nr. 2 (§ 307 Abs. 2, § 308 Abs. 1 und 6, § 309 Abs. 6, § 311 Abs. 1, § 312 Abs. 1 und 6 Nr. 1, § 313) und in Abs. 3 Nr. 1 ist als Disjunktion der zugehörigen Tatbestände abgebildet; Antrags-, Verjährungs- und Konkurrenzfragen werden nicht geprüft.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-307-undertaking` | Der Täter unternimmt es, durch Freisetzen von Kernenergie eine Explosion herbeizuführen, und gefährdet dadurch Menschen. | Unternehmen einer Kernenergie-Explosion mit Gefährdung: Freiheitsstrafe von 5 Jahren bis 15 Jahren | 73 | 0 |
| `stgb-307-no-danger` | Der Versuch der Kernexplosion gefährdet weder Menschen noch fremde Sachen von bedeutendem Wert. | — | 74 | 0 |
| `stgb-307-negligent-danger` | Die Kernexplosion wird vorsätzlich herbeigeführt, die Gefahr für Menschen aber nur fahrlässig verursacht. | Kernenergie-Explosion mit fahrlässiger Gefährdung: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 73 | 0 |
| `stgb-307-death-undertaking` | Beim Unternehmen der Kernexplosion stirbt leichtfertig verursacht ein Mensch. | Unternehmen einer Kernenergie-Explosion mit Gefährdung: Freiheitsstrafe von 5 Jahren bis 15 Jahren · Tod wenigstens leichtfertig verursacht: Strafe verschärft nach Nr. 1 oder 2 · Tod nach Absatz 1: lebenslange Freiheitsstrafe oder Freiheitsstrafe nicht unter zehn Jahren | 71 | 0 |
| `stgb-307-death-negligent-danger` | Bei der Kernexplosion mit fahrlässiger Gefahr stirbt leichtfertig verursacht ein Mensch. | Kernenergie-Explosion mit fahrlässiger Gefährdung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Tod wenigstens leichtfertig verursacht: Strafe verschärft nach Nr. 1 oder 2 · Tod nach Absatz 2: Freiheitsstrafe von 5 Jahren bis 15 Jahren | 71 | 0 |
| `stgb-307-death-not-reckless` | Ein Mensch stirbt, der Täter handelte aber nicht einmal leichtfertig. | Unternehmen einer Kernenergie-Explosion mit Gefährdung: Freiheitsstrafe von 5 Jahren bis 15 Jahren | 73 | 0 |
| `stgb-307-fully-negligent` | Der Täter führt die Kernexplosion fahrlässig herbei und verursacht die Gefahr fahrlässig. | Fahrlässige Kernenergie-Explosion mit fahrlässiger Gefahr: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 73 | 0 |
| `stgb-308-explosion` | Der Täter sprengt ein Gebäude und gefährdet dadurch fremde Sachen von bedeutendem Wert. | Sprengstoffexplosion mit Gefährdung: Freiheitsstrafe von 1 Jahr bis 15 Jahren | 73 | 0 |
| `stgb-308-harm` | Die Sprengung verursacht eine schwere Gesundheitsschädigung. | Sprengstoffexplosion mit Gefährdung: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Schwere oder massenhafte Gesundheitsschädigung: Freiheitsstrafe von 2 Jahren bis 15 Jahren | 72 | 0 |
| `stgb-308-theft` | Ein Geldautomat wird gesprengt, um den Inhalt zu stehlen. | Sprengstoffexplosion mit Gefährdung: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Explosion zur Begehung eines Diebstahls in den Fällen des Absatzes 1: Freiheitsstrafe von 2 Jahren bis 15 Jahren | 72 | 0 |
| `stgb-308-theft-harm` | Der Geldautomat wird gesprengt; viele Passanten werden gesundheitlich geschädigt. | Sprengstoffexplosion mit Gefährdung: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Schwere oder massenhafte Gesundheitsschädigung: Freiheitsstrafe von 2 Jahren bis 15 Jahren · Explosion zur Begehung eines Diebstahls in den Fällen des Absatzes 1: Freiheitsstrafe von 2 Jahren bis 15 Jahren · Explosion zur Begehung eines Diebstahls in den Fällen des Absatzes 2: Freiheitsstrafe von 5 Jahren bis 15 Jahren | 70 | 0 |
| `stgb-308-death` | Bei der Sprengung stirbt ein Mensch, der Täter handelte leichtfertig. | Sprengstoffexplosion mit Gefährdung: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Tod wenigstens leichtfertig verursacht: lebenslange Freiheitsstrafe oder Freiheitsstrafe nicht unter zehn Jahren | 72 | 0 |
| `stgb-308-less-basic` | Die Sprengung ist ein minder schwerer Fall. | Sprengstoffexplosion mit Gefährdung: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Minder schwerer Fall des Absatzes 1: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 72 | 0 |
| `stgb-308-less-harm` | Die Sprengung verursacht eine schwere Gesundheitsschädigung und ist ein minder schwerer Fall. | Sprengstoffexplosion mit Gefährdung: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Schwere oder massenhafte Gesundheitsschädigung: Freiheitsstrafe von 2 Jahren bis 15 Jahren · Minder schwerer Fall des Absatzes 1: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Minder schwerer Fall der Absätze 2 und 3: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 70 | 0 |
| `stgb-308-negligent-danger` | Der Täter sprengt vorsätzlich, verursacht die Gefahr aber fahrlässig. | Explosion, Gefahr fahrlässig verursacht: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 73 | 0 |
| `stgb-308-fully-negligent` | Eine Explosion wird fahrlässig herbeigeführt und die Gefahr fahrlässig verursacht. | Fahrlässige Explosion, Gefahr fahrlässig verursacht: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 73 | 0 |
| `stgb-308-no-danger` | Die Sprengung gefährdet weder Menschen noch fremde Sachen von bedeutendem Wert. | — | 74 | 0 |
| `stgb-308-no-explosion` | Es kommt zu keiner Explosion. | — | 74 | 0 |
| `stgb-309-person` | Der Täter setzt in Schädigungsabsicht einen Menschen gesundheitsschädlicher Strahlung aus. | Missbrauch ionisierender Strahlen gegen einen Menschen: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 73 | 0 |
| `stgb-309-mass` | Der Täter will eine unübersehbare Zahl von Menschen der Strahlung aussetzen. | Missbrauch ionisierender Strahlen gegen einen Menschen: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Strahlung gegen eine unübersehbare Zahl von Menschen: Freiheitsstrafe von 5 Jahren bis 15 Jahren | 72 | 0 |
| `stgb-309-harm` | Die Bestrahlung verursacht eine schwere Gesundheitsschädigung. | Missbrauch ionisierender Strahlen gegen einen Menschen: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Schwere oder massenhafte Gesundheitsschädigung: Freiheitsstrafe von 2 Jahren bis 15 Jahren | 72 | 0 |
| `stgb-309-death` | Die Bestrahlung führt leichtfertig verursacht zum Tod. | Missbrauch ionisierender Strahlen gegen einen Menschen: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Tod wenigstens leichtfertig verursacht: lebenslange Freiheitsstrafe oder Freiheitsstrafe nicht unter zehn Jahren | 72 | 0 |
| `stgb-309-less-basic` | Die Bestrahlung ist ein minder schwerer Fall. | Missbrauch ionisierender Strahlen gegen einen Menschen: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Minder schwerer Fall des Absatzes 1: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 72 | 0 |
| `stgb-309-less-harm` | Die Bestrahlung verursacht eine schwere Gesundheitsschädigung, ist aber minder schwer. | Missbrauch ionisierender Strahlen gegen einen Menschen: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Schwere oder massenhafte Gesundheitsschädigung: Freiheitsstrafe von 2 Jahren bis 15 Jahren · Minder schwerer Fall des Absatzes 1: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Minder schwerer Fall des Absatzes 3: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 70 | 0 |
| `stgb-309-no-harm-intent` | Dem Täter fehlt die Absicht, die Gesundheit zu schädigen. | — | 74 | 0 |
| `stgb-309-not-suitable` | Die Strahlung ist nicht geeignet, die Gesundheit zu schädigen. | — | 74 | 0 |
| `stgb-309-thing` | Der Täter bestrahlt in der Absicht, eine fremde Sache von bedeutendem Wert unbrauchbar zu machen, diese Sache. | Strahlung gegen Sachen, Umwelt oder Tiere in der Absicht nach Nummern 1 bis 3 · Absicht, die Brauchbarkeit einer fremden Sache von bedeutendem Wert zu beeinträchtigen · Aussetzen von Sachen, Umwelt oder Tieren ionisierender Strahlung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 71 | 0 |
| `stgb-309-environment` | Der Täter bestrahlt in der Absicht, den Boden nachhaltig zu verändern, ein Grundstück. | Strahlung gegen Sachen, Umwelt oder Tiere in der Absicht nach Nummern 1 bis 3 · Absicht, Gewässer, Luft oder Boden nachhaltig nachteilig zu verändern · Aussetzen von Sachen, Umwelt oder Tieren ionisierender Strahlung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 71 | 0 |
| `stgb-309-animal` | Der Täter bestrahlt in der Absicht, fremde Tiere zu schädigen, einen Viehbestand. | Strahlung gegen Sachen, Umwelt oder Tiere in der Absicht nach Nummern 1 bis 3 · Absicht, fremde Tiere oder Pflanzen von bedeutendem Wert zu schädigen · Aussetzen von Sachen, Umwelt oder Tieren ionisierender Strahlung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 71 | 0 |
| `stgb-309-object-attempt` | Der Täter setzt zur Bestrahlung einer Sache an, die Strahlung wirkt aber noch nicht ein. | Strahlung gegen Sachen, Umwelt oder Tiere in der Absicht nach Nummern 1 bis 3 · Der Versuch ist strafbar | 72 | 0 |
| `stgb-309-object-no-intent` | Dem Täter fehlt jede Absicht nach Nummern 1 bis 3. | — | 74 | 0 |
| `stgb-310-nuclear` | Der Täter beschafft Kernbrennstoff zur Vorbereitung eines bestimmten Unternehmens nach § 307 Abs. 1. | Vorbereitung eines Explosions- oder Strahlungsverbrechens · Vorbereitung eines bestimmten Unternehmens nach § 307 Abs. 1 oder § 309 Abs. 2: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Herstellen, Verschaffen, Befördern, Verwahren oder Überlassen der Stoffe ist strafbar | 71 | 0 |
| `stgb-310-explosive` | Der Täter beschafft Sprengstoff für eine bestimmte Sprengstofftat. | Vorbereitung eines Explosions- oder Strahlungsverbrechens · Vorbereitung einer Sprengstofftat nach § 308 Abs. 1: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Herstellen, Verschaffen, Befördern, Verwahren oder Überlassen der Stoffe ist strafbar | 71 | 0 |
| `stgb-310-persons` | Der Täter verwahrt radioaktives Material, um einen Menschen zu bestrahlen. | Vorbereitung eines Explosions- oder Strahlungsverbrechens · Vorbereitung einer Tat nach § 309 Abs. 1: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Herstellen, Verschaffen, Befördern, Verwahren oder Überlassen der Stoffe ist strafbar | 71 | 0 |
| `stgb-310-things` | Der Täter verwahrt radioaktives Material, um fremde Sachen zu bestrahlen. | Vorbereitung eines Explosions- oder Strahlungsverbrechens · Vorbereitung einer Tat nach § 309 Abs. 6: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Herstellen, Verschaffen, Befördern, Verwahren oder Überlassen der Stoffe ist strafbar | 71 | 0 |
| `stgb-310-less` | Die Vorbereitung ist ein minder schwerer Fall. | Vorbereitung eines Explosions- oder Strahlungsverbrechens · Vorbereitung eines bestimmten Unternehmens nach § 307 Abs. 1 oder § 309 Abs. 2: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Herstellen, Verschaffen, Befördern, Verwahren oder Überlassen der Stoffe ist strafbar · Minder schwerer Fall der Nummer 1: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 70 | 0 |
| `stgb-310-attempt` | Der Täter setzt zur Beschaffung radioaktiven Materials an, besitzt es aber noch nicht. | Vorbereitung eines Explosions- oder Strahlungsverbrechens · Der Versuch ist in den Fällen der Nummern 3 und 4 strafbar | 72 | 0 |
| `stgb-310-not-specific` | Das Unternehmen ist noch nicht bestimmt. | Vorbereitung eines Explosions- oder Strahlungsverbrechens | 73 | 0 |
| `stgb-310-no-materials` | Es sind keine Kernbrennstoffe, Sprengstoffe oder Vorrichtungen betroffen. | Vorbereitung eines Explosions- oder Strahlungsverbrechens | 73 | 0 |
| `stgb-311-release` | Der Betreiber setzt unter Verletzung seiner Genehmigung ionisierende Strahlen frei, die Menschen schädigen können. | Handeln unter Verletzung verwaltungsrechtlicher Pflichten · Ionisierende Strahlen freigesetzt · Freisetzen ionisierender Strahlen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 71 | 0 |
| `stgb-311-fission` | Der Täter bewirkt unter Verletzung seiner Pflichten Kernspaltungsvorgänge. | Handeln unter Verletzung verwaltungsrechtlicher Pflichten · Kernspaltungsvorgänge bewirkt · Freisetzen ionisierender Strahlen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 71 | 0 |
| `stgb-311-attempt` | Der Betreiber setzt zum Freisetzen an. | Handeln unter Verletzung verwaltungsrechtlicher Pflichten · Ionisierende Strahlen freigesetzt · Freisetzen ionisierender Strahlen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Der Versuch ist strafbar | 70 | 0 |
| `stgb-311-negligent-facility` | Beim Betrieb einer Anlage wird fahrlässig Strahlung freigesetzt, die außerhalb der Anlage schaden kann. | Fahrlässige Handlung im Sinne des Absatzes 1 · Fahrlässig beim Betrieb einer Anlage mit Eignung zur Schädigung außerhalb · Fahrlässiges Freisetzen ionisierender Strahlen: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 71 | 0 |
| `stgb-311-negligent-gross` | Außerhalb einer Anlage wird fahrlässig unter grober Pflichtverletzung Strahlung freigesetzt. | Fahrlässige Handlung im Sinne des Absatzes 1 · Fahrlässig in sonstigen Fällen unter grober Verletzung verwaltungsrechtlicher Pflichten · Fahrlässiges Freisetzen ionisierender Strahlen: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 71 | 0 |
| `stgb-311-negligent-plain` | Es wird fahrlässig Strahlung freigesetzt, weder grob pflichtwidrig noch mit Wirkung außerhalb der Anlage. | Fahrlässige Handlung im Sinne des Absatzes 1 | 73 | 0 |
| `stgb-311-no-breach` | Der Umgang mit der Strahlung verletzt keine verwaltungsrechtlichen Pflichten. | — | 74 | 0 |
| `stgb-312-faulty` | Der Hersteller liefert fehlerhafte Bauteile für ein Kernkraftwerk und gefährdet dadurch Menschen. | Fehlerhafte Herstellung einer kerntechnischen Anlage: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Fahrlässige oder leichtfertige Begehung in den Fällen des Absatzes 1 | 72 | 0 |
| `stgb-312-attempt` | Die fehlerhafte Lieferung wird begonnen, eine Gefahr entsteht noch nicht. | Der Versuch ist strafbar | 73 | 0 |
| `stgb-312-harm` | Die fehlerhafte Anlage verursacht eine schwere Gesundheitsschädigung. | Fehlerhafte Herstellung einer kerntechnischen Anlage: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Schwere oder massenhafte Gesundheitsschädigung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Fahrlässige oder leichtfertige Begehung in den Fällen des Absatzes 1 | 71 | 0 |
| `stgb-312-death` | Die fehlerhafte Anlage verursacht den Tod eines Menschen. | Fehlerhafte Herstellung einer kerntechnischen Anlage: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Tod eines Menschen verursacht: Freiheitsstrafe von 3 Jahren bis 15 Jahren · Fahrlässige oder leichtfertige Begehung in den Fällen des Absatzes 1 | 71 | 0 |
| `stgb-312-less-harm` | Die Gesundheitsschädigung vieler Menschen ist ein minder schwerer Fall. | Fehlerhafte Herstellung einer kerntechnischen Anlage: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Schwere oder massenhafte Gesundheitsschädigung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Minder schwerer Fall des Absatzes 3: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Fahrlässige oder leichtfertige Begehung in den Fällen des Absatzes 1 | 70 | 0 |
| `stgb-312-less-death` | Der Todesfall ist ein minder schwerer Fall. | Fehlerhafte Herstellung einer kerntechnischen Anlage: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Tod eines Menschen verursacht: Freiheitsstrafe von 3 Jahren bis 15 Jahren · Minder schwerer Fall des Absatzes 4: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Fahrlässige oder leichtfertige Begehung in den Fällen des Absatzes 1 | 70 | 0 |
| `stgb-312-negligent-danger` | Der Hersteller liefert vorsätzlich fehlerhaft, verursacht die Gefahr aber fahrlässig. | Fahrlässige oder leichtfertige Begehung in den Fällen des Absatzes 1 · Gefahr fahrlässig verursacht · Fahrlässige Gefahrverursachung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 71 | 0 |
| `stgb-312-reckless` | Der Hersteller liefert leichtfertig fehlerhaft und verursacht die Gefahr fahrlässig. | Fahrlässige oder leichtfertige Begehung in den Fällen des Absatzes 1 · Leichtfertig gehandelt, Gefahr fahrlässig verursacht · Fahrlässige Gefahrverursachung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 71 | 0 |
| `stgb-312-no-link` | Die Gefahr hängt nicht mit Kernspaltung oder Strahlung zusammen. | — | 74 | 0 |
| `stgb-313-flood` | Der Täter öffnet einen Deich und gefährdet dadurch Menschen. | Herbeiführen einer Überschwemmung mit Gefährdung: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 73 | 0 |
| `stgb-313-harm` | Die Überschwemmung verursacht eine schwere Gesundheitsschädigung. | Herbeiführen einer Überschwemmung mit Gefährdung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Überschwemmung mit schwerer oder massenhafter Gesundheitsschädigung (§ 308 Abs. 2): Freiheitsstrafe von 2 Jahren bis 15 Jahren | 72 | 0 |
| `stgb-313-death` | Die Überschwemmung führt leichtfertig verursacht zum Tod. | Herbeiführen einer Überschwemmung mit Gefährdung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Überschwemmung mit Tod (§ 308 Abs. 4): lebenslange Freiheitsstrafe oder Freiheitsstrafe nicht unter zehn Jahren | 72 | 0 |
| `stgb-313-less` | Die Überschwemmung ist ein minder schwerer Fall. | Herbeiführen einer Überschwemmung mit Gefährdung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Minder schwerer Fall (§ 308 Abs. 5), Grundfall: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 72 | 0 |
| `stgb-313-less-harm` | Die Überschwemmung verursacht eine schwere Gesundheitsschädigung, ist aber minder schwer. | Herbeiführen einer Überschwemmung mit Gefährdung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Überschwemmung mit schwerer oder massenhafter Gesundheitsschädigung (§ 308 Abs. 2): Freiheitsstrafe von 2 Jahren bis 15 Jahren · Minder schwerer Fall (§ 308 Abs. 5), Grundfall: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Minder schwerer Fall (§ 308 Abs. 5), Gesundheitsschädigung: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 70 | 0 |
| `stgb-313-negligent-danger` | Die Überschwemmung wird vorsätzlich herbeigeführt, die Gefahr fahrlässig verursacht. | Überschwemmung, Gefahr fahrlässig verursacht (§ 308 Abs. 6): Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 73 | 0 |
| `stgb-313-fully-negligent` | Die Überschwemmung und die Gefahr werden fahrlässig verursacht. | Fahrlässige Überschwemmung, Gefahr fahrlässig verursacht (§ 308 Abs. 7): Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 73 | 0 |
| `stgb-313-no-danger` | Die Überschwemmung gefährdet niemanden. | — | 74 | 0 |
| `stgb-314-water` | Der Täter vergiftet das Wasser eines Brunnens. | Vergiften, Beimischen oder Inverkehrbringen vergifteter Gegenstände · Wasser in gefassten Quellen, Brunnen, Leitungen oder Trinkwasserspeichern · Gemeingefährliche Vergiftung: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 71 | 0 |
| `stgb-314-goods-admixture` | Der Täter mischt Lebensmitteln im Handel gesundheitsschädliche Stoffe bei. | Vergiften, Beimischen oder Inverkehrbringen vergifteter Gegenstände · Gegenstände, die zum öffentlichen Verkauf oder Verbrauch bestimmt sind · Gemeingefährliche Vergiftung: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 71 | 0 |
| `stgb-314-sale` | Der Täter verkauft vergiftete Lebensmittel. | Vergiften, Beimischen oder Inverkehrbringen vergifteter Gegenstände · Gegenstände, die zum öffentlichen Verkauf oder Verbrauch bestimmt sind · Gemeingefährliche Vergiftung: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 71 | 0 |
| `stgb-314-harm` | Die Vergiftung verursacht eine schwere Gesundheitsschädigung. | Vergiften, Beimischen oder Inverkehrbringen vergifteter Gegenstände · Wasser in gefassten Quellen, Brunnen, Leitungen oder Trinkwasserspeichern · Gemeingefährliche Vergiftung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Vergiftung mit schwerer oder massenhafter Gesundheitsschädigung (§ 308 Abs. 2): Freiheitsstrafe von 2 Jahren bis 15 Jahren | 70 | 0 |
| `stgb-314-death` | Die Vergiftung führt leichtfertig verursacht zum Tod. | Vergiften, Beimischen oder Inverkehrbringen vergifteter Gegenstände · Wasser in gefassten Quellen, Brunnen, Leitungen oder Trinkwasserspeichern · Gemeingefährliche Vergiftung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Vergiftung mit Tod (§ 308 Abs. 4): lebenslange Freiheitsstrafe oder Freiheitsstrafe nicht unter zehn Jahren | 70 | 0 |
| `stgb-314-less` | Die Vergiftung ist ein minder schwerer Fall. | Vergiften, Beimischen oder Inverkehrbringen vergifteter Gegenstände · Wasser in gefassten Quellen, Brunnen, Leitungen oder Trinkwasserspeichern · Gemeingefährliche Vergiftung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Minder schwerer Fall (§ 308 Abs. 5): Freiheitsstrafe von 6 Monaten bis 5 Jahren | 70 | 0 |
| `stgb-314-no-act` | Das Wasser wird weder vergiftet noch mit schädlichen Stoffen versetzt. | Wasser in gefassten Quellen, Brunnen, Leitungen oder Trinkwasserspeichern | 73 | 0 |
| `stgb-314-not-public` | Der vergiftete Gegenstand ist weder Trinkwasser noch zum öffentlichen Verkauf bestimmt. | Vergiften, Beimischen oder Inverkehrbringen vergifteter Gegenstände | 73 | 0 |
| `stgb-314a-nuclear-abandoned` | Der Täter gibt die weitere Ausführung der Kernexplosion freiwillig auf. | Unternehmen einer Kernenergie-Explosion mit Gefährdung: Freiheitsstrafe von 5 Jahren bis 15 Jahren · Milderung nach § 49 Abs. 2 möglich: Freiheitsstrafe von 1 Monat bis 15 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 72 | 0 |
| `stgb-314a-not-voluntary` | Der Täter gibt auf, weil die Polizei eintrifft. | Unternehmen einer Kernenergie-Explosion mit Gefährdung: Freiheitsstrafe von 5 Jahren bis 15 Jahren | 73 | 0 |
| `stgb-314a-person-averted` | Der Täter wendet die Strahlengefahr freiwillig ab. | Missbrauch ionisierender Strahlen gegen einen Menschen: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Milderung nach § 49 Abs. 2 möglich: Freiheitsstrafe von 1 Monat bis 10 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen; Absehen von Strafe möglich | 72 | 0 |
| `stgb-314a-avert-before-damage` | Der Täter wendet die Explosionsgefahr freiwillig ab, bevor ein erheblicher Schaden entsteht. | Sprengstoffexplosion mit Gefährdung: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Milderung nach § 49 Abs. 2 möglich: Freiheitsstrafe von 1 Monat bis 10 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen; Absehen von Strafe möglich | 72 | 0 |
| `stgb-314a-after-damage` | Die Gefahr wird erst abgewendet, nachdem ein erheblicher Schaden entstanden ist. | Sprengstoffexplosion mit Gefährdung: Freiheitsstrafe von 1 Jahr bis 15 Jahren | 73 | 0 |
| `stgb-314a-by-others-effort` | Dritte wenden die Gefahr ab; der Täter hat sich freiwillig und ernsthaft darum bemüht. | Sprengstoffexplosion mit Gefährdung: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Milderung nach § 49 Abs. 2 möglich: Freiheitsstrafe von 1 Monat bis 10 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen; Absehen von Strafe möglich · Wird die Gefahr ohne Zutun des Täters abgewendet, genügt sein freiwilliges und ernsthaftes Bemühen | 71 | 0 |
| `stgb-314a-no-effort` | Dritte wenden die Gefahr ab; der Täter hat sich nicht ernsthaft bemüht. | Sprengstoffexplosion mit Gefährdung: Freiheitsstrafe von 1 Jahr bis 15 Jahren | 73 | 0 |
| `stgb-314a-negligent-explosion` | Der Täter wendet die Gefahr einer fahrlässigen Explosion freiwillig ab, bevor ein erheblicher Schaden entsteht. | Fahrlässige Explosion, Gefahr fahrlässig verursacht: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Keine Strafe: Gefahr freiwillig abgewendet, bevor ein erheblicher Schaden entsteht | 72 | 0 |
| `stgb-314a-preparation-abandoned` | Der Täter gibt die Vorbereitung freiwillig auf. | Vorbereitung eines Explosions- oder Strahlungsverbrechens · Vorbereitung eines bestimmten Unternehmens nach § 307 Abs. 1 oder § 309 Abs. 2: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Herstellen, Verschaffen, Befördern, Verwahren oder Überlassen der Stoffe ist strafbar · Keine Strafe wegen Vorbereitung: Ausführung freiwillig aufgegeben oder Gefahr abgewendet | 70 | 0 |

## Straftaten gegen die öffentliche Ordnung nach §§ 132a bis 145c StGB

[Quellenzuordnung](../sources/stgb-packages/public-order-three.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/PublicOrderThree.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 132a | 9 | 9 | 0 | 0 | als vollständig ausgewiesen |
| § 133 | 5 | 4 | 0 | 0 | als vollständig ausgewiesen |
| § 134 | 4 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 136 | 9 | 9 | 0 | 0 | als vollständig ausgewiesen |
| § 140 | 4 | 3 | 0 | 0 | als vollständig ausgewiesen |
| § 145 | 8 | 8 | 0 | 0 | als vollständig ausgewiesen |
| § 145a | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |
| § 145c | 4 | 4 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Modelliert sind §§ 132a, 133, 134, 136, 140, 145, 145a und 145c StGB. In diesen Paragraphen ist kein Absatz, Satz oder keine Nummer übersprungen. Die §§ 135, 137, 141, 143, 144 und 145b sind weggefallen und haben keinen Normtext.
- Vorsatz, Wissentlichkeit und Absicht, Unbefugtheit, die Art der geführten Bezeichnung oder getragenen Uniform und die Ähnlichkeit zum Verwechseln, Dienstlichkeit und Amtlichkeit der Verwahrung, Beschlagnahme und Siegelung, die Katalogtaten des § 140, Eignung zur Störung des öffentlichen Friedens, die Gefährdung des Maßregelzwecks, die Weisung nach § 68b Abs. 1 und die strafgerichtliche Untersagung sind Eingaben und werden nicht hergeleitet. Schuld wird nicht geprüft.
- Strafrahmen stehen nur als Text im Befund (Mitigation.Range). Keine der modellierten Vorschriften erklärt den Versuch für strafbar; er ist deshalb nicht modelliert, und die Vollendung folgt aus den Handlungsmerkmalen als Eingaben. Die Subsidiaritätsklausel des § 145 Abs. 2 (Tat in § 303 oder § 304 mit Strafe bedroht) ist als Eingabe geführt.
- § 132a Abs. 2 und 3 werden als eigene Handlungsformen gelesen: zum Verwechseln ähnliche Bezeichnungen und Uniformen sowie kirchliche Zeichen sind eigene Eingaben und treten neben die Nummern des Absatzes 1; die Einziehung nach Abs. 4 stellt nur die Voraussetzungen fest, nicht das Ermessen. § 133 Abs. 3 setzt einen Sachverhalt nach Abs. 1 oder 2 voraus. § 136 Abs. 3 wird als Ausschluss mit der Eingabe der nicht rechtmäßigen Diensthandlung geführt; § 136 Abs. 4 verweist auf § 113 Abs. 4, dessen drei Fälle (vermeidbarer Irrtum, unvermeidbarer Irrtum bei unzumutbarem und bei zumutbarem Rechtsbehelf) als Voraussetzungen festgestellt werden; Absehen bei geringer Schuld und die Ermessensausübung der Milderung nach § 49 Abs. 2 sind nicht Teil des Modells. § 145a Satz 2 stellt nur fest, dass der Antrag der Aufsichtsstelle vorliegt.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-132a-title` | Der Täter nennt sich unbefugt Doktor der Medizin. | Unbefugtes Führen oder Tragen · Amts- oder Dienstbezeichnung, akademischer Grad, Titel oder Würde · Missbrauch von Titeln, Berufsbezeichnungen und Abzeichen: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Wissentliches Handeln · Absicht oder Wissentlichkeit | 42 | 0 |
| `stgb-132a-profession` | Der Täter führt unbefugt die Berufsbezeichnung Rechtsanwalt. | Unbefugtes Führen oder Tragen · Aufgeführte Berufsbezeichnung · Missbrauch von Titeln, Berufsbezeichnungen und Abzeichen: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Wissentliches Handeln · Absicht oder Wissentlichkeit | 42 | 0 |
| `stgb-132a-expert` | Der Täter wirbt unbefugt als öffentlich bestellter Sachverständiger. | Unbefugtes Führen oder Tragen · Bezeichnung öffentlich bestellter Sachverständiger · Missbrauch von Titeln, Berufsbezeichnungen und Abzeichen: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Wissentliches Handeln · Absicht oder Wissentlichkeit | 42 | 0 |
| `stgb-132a-uniform` | Der Täter trägt unbefugt eine Polizeiuniform. | Unbefugtes Führen oder Tragen · Uniform, Amtskleidung oder Amtsabzeichen · Missbrauch von Titeln, Berufsbezeichnungen und Abzeichen: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Einziehung der Gegenstände nach Absatz 1 Nummer 4 möglich · Wissentliches Handeln · Absicht oder Wissentlichkeit | 41 | 0 |
| `stgb-132a-similar` | Der Täter führt eine dem Titel zum Verwechseln ähnliche Bezeichnung. | Unbefugtes Führen oder Tragen · Zum Verwechseln ähnliche Zeichen stehen gleich · Wissentliches Handeln · Absicht oder Wissentlichkeit | 43 | 0 |
| `stgb-132a-church-uniform` | Der Täter trägt unbefugt eine Amtstracht einer Kirche. | Unbefugtes Führen oder Tragen · Zeichen der Kirchen und Religionsgesellschaften des öffentlichen Rechts · Einziehung der Gegenstände nach Absatz 1 Nummer 4 möglich · Wissentliches Handeln · Absicht oder Wissentlichkeit | 42 | 0 |
| `stgb-132a-similar-uniform` | Der Täter trägt eine der Polizeiuniform zum Verwechseln ähnliche Uniform. | Unbefugtes Führen oder Tragen · Zum Verwechseln ähnliche Zeichen stehen gleich · Einziehung der Gegenstände nach Absatz 1 Nummer 4 möglich · Wissentliches Handeln · Absicht oder Wissentlichkeit | 42 | 0 |
| `stgb-132a-authorised` | Der Täter ist zum Führen des Titels befugt. | Amts- oder Dienstbezeichnung, akademischer Grad, Titel oder Würde · Wissentliches Handeln · Absicht oder Wissentlichkeit | 44 | 0 |
| `stgb-133-custody` | Der Täter zerstört eine Akte in der Verwahrung einer Behörde. | Sache in dienstlicher Verwahrung · Zerstören, Beschädigen, Unbrauchbarmachen oder der Verfügung Entziehen · Verwahrungsbruch: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Wissentliches Handeln · Zerstören, Beschädigen, Unbrauchbarmachen oder der Verstrickung Entziehen · Absicht oder Wissentlichkeit | 41 | 0 |
| `stgb-133-withdraw` | Der Täter entzieht die Akte der dienstlichen Verfügung. | Sache in dienstlicher Verwahrung · Zerstören, Beschädigen, Unbrauchbarmachen oder der Verfügung Entziehen · Verwahrungsbruch: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Wissentliches Handeln · Zerstören, Beschädigen, Unbrauchbarmachen oder der Verstrickung Entziehen · Absicht oder Wissentlichkeit | 41 | 0 |
| `stgb-133-church` | Der Täter beschädigt ein Kirchenbuch in amtlicher Verwahrung einer Kirche. | Zerstören, Beschädigen, Unbrauchbarmachen oder der Verfügung Entziehen · Verwahrungsbruch bei kirchlicher Verwahrung: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Wissentliches Handeln · Zerstören, Beschädigen, Unbrauchbarmachen oder der Verstrickung Entziehen · Absicht oder Wissentlichkeit | 42 | 0 |
| `stgb-133-entrusted` | Der Amtsträger zerstört die ihm anvertraute Akte. | Sache in dienstlicher Verwahrung · Zerstören, Beschädigen, Unbrauchbarmachen oder der Verfügung Entziehen · Verwahrungsbruch: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Verwahrungsbruch an anvertrauten Sachen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Wissentliches Handeln · Zerstören, Beschädigen, Unbrauchbarmachen oder der Verstrickung Entziehen · Absicht oder Wissentlichkeit | 40 | 0 |
| `stgb-133-no-custody` | Die Sache befindet sich nicht in dienstlicher Verwahrung. | Zerstören, Beschädigen, Unbrauchbarmachen oder der Verfügung Entziehen · Wissentliches Handeln · Zerstören, Beschädigen, Unbrauchbarmachen oder der Verstrickung Entziehen · Absicht oder Wissentlichkeit | 43 | 0 |
| `stgb-134-notice` | Der Täter reißt einen amtlichen Aushang ab. | Wissentliches Handeln · Öffentlich angeschlagenes oder ausgelegtes dienstliches Schriftstück · Zerstören, Beseitigen, Verunstalten, Unkenntlichmachen oder Entstellen · Verletzung amtlicher Bekanntmachungen: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Absicht oder Wissentlichkeit | 42 | 0 |
| `stgb-134-no-knowledge` | Der Täter handelt nicht wissentlich. | Öffentlich angeschlagenes oder ausgelegtes dienstliches Schriftstück · Zerstören, Beseitigen, Verunstalten, Unkenntlichmachen oder Entstellen | 46 | 0 |
| `stgb-136-seizure` | Der Schuldner schafft die gepfändete Sache beiseite. | Zerstören, Beschädigen, Unbrauchbarmachen oder der Verfügung Entziehen · Wissentliches Handeln · Gepfändete oder beschlagnahmte Sache · Zerstören, Beschädigen, Unbrauchbarmachen oder der Verstrickung Entziehen · Verstrickungsbruch: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Absicht oder Wissentlichkeit | 41 | 0 |
| `stgb-136-seal` | Der Täter löst das Siegel an der versiegelten Tür ab. | Wissentliches Handeln · Beschädigen, Ablösen oder Unkenntlichmachen eines dienstlichen Siegels · Siegelbruch: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Absicht oder Wissentlichkeit | 43 | 0 |
| `stgb-136-seal-void` | Der Täter hebt den Verschluss des Siegels auf, ohne es zu beschädigen. | Wissentliches Handeln · Unwirksammachen des durch ein Siegel bewirkten Verschlusses · Siegelbruch: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Absicht oder Wissentlichkeit | 43 | 0 |
| `stgb-136-unlawful` | Die Pfändung war keine rechtmäßige Diensthandlung. | Zerstören, Beschädigen, Unbrauchbarmachen oder der Verfügung Entziehen · Wissentliches Handeln · Gepfändete oder beschlagnahmte Sache · Zerstören, Beschädigen, Unbrauchbarmachen oder der Verstrickung Entziehen · Keine Strafbarkeit ohne rechtmäßige Diensthandlung · Absicht oder Wissentlichkeit | 41 | 0 |
| `stgb-136-unlawful-mistaken` | Die Pfändung war rechtswidrig, der Täter hielt sie für rechtmäßig. | Zerstören, Beschädigen, Unbrauchbarmachen oder der Verfügung Entziehen · Wissentliches Handeln · Gepfändete oder beschlagnahmte Sache · Zerstören, Beschädigen, Unbrauchbarmachen oder der Verstrickung Entziehen · Keine Strafbarkeit ohne rechtmäßige Diensthandlung · Irrige Annahme der Rechtmäßigkeit ändert daran nichts · Absicht oder Wissentlichkeit | 40 | 0 |
| `stgb-136-avoidable-error` | Der Täter hält die rechtmäßige Pfändung vermeidbar irrig für rechtswidrig. | Zerstören, Beschädigen, Unbrauchbarmachen oder der Verfügung Entziehen · Wissentliches Handeln · Gepfändete oder beschlagnahmte Sache · Zerstören, Beschädigen, Unbrauchbarmachen oder der Verstrickung Entziehen · Verstrickungsbruch: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Milderung oder Absehen von Strafe bei vermeidbarem Irrtum über die Rechtswidrigkeit möglich · Absicht oder Wissentlichkeit | 40 | 0 |
| `stgb-136-excused-error` | Der Täter irrt unvermeidbar, und ein Rechtsbehelf war ihm nicht zuzumuten. | Zerstören, Beschädigen, Unbrauchbarmachen oder der Verfügung Entziehen · Wissentliches Handeln · Gepfändete oder beschlagnahmte Sache · Zerstören, Beschädigen, Unbrauchbarmachen oder der Verstrickung Entziehen · Keine Strafbarkeit bei unvermeidbarem Irrtum und unzumutbarem Rechtsbehelf · Absicht oder Wissentlichkeit | 41 | 0 |
| `stgb-136-remedy-error` | Der Täter irrt unvermeidbar, ein Rechtsbehelf wäre aber zumutbar gewesen. | Zerstören, Beschädigen, Unbrauchbarmachen oder der Verfügung Entziehen · Wissentliches Handeln · Gepfändete oder beschlagnahmte Sache · Zerstören, Beschädigen, Unbrauchbarmachen oder der Verstrickung Entziehen · Verstrickungsbruch: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Milderung oder Absehen von Strafe bei unvermeidbarem Irrtum und zumutbarem Rechtsbehelf möglich · Absicht oder Wissentlichkeit | 40 | 0 |
| `stgb-140-reward` | Der Täter belohnt einen Dritten für eine begangene Straftat nach § 126 Absatz 1. | Wissentliches Handeln · Rechtswidrige Tat des Katalogs · Belohnen nach Begehung oder strafbarem Versuch · Belohnung und Billigung von Straftaten: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Absicht oder Wissentlichkeit | 42 | 0 |
| `stgb-140-approval` | Der Täter billigt öffentlich eine solche Tat in einer zur Friedensstörung geeigneten Weise. | Wissentliches Handeln · Rechtswidrige Tat des Katalogs · Öffentliches Billigen in einer zur Friedensstörung geeigneten Weise · Belohnung und Billigung von Straftaten: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Absicht oder Wissentlichkeit | 42 | 0 |
| `stgb-140-child-abuse` | Der Täter billigt öffentlich eine Tat nach § 176 Absatz 1. | Wissentliches Handeln · Rechtswidrige Tat des Katalogs · Öffentliches Billigen in einer zur Friedensstörung geeigneten Weise · Belohnung und Billigung von Straftaten: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Absicht oder Wissentlichkeit | 42 | 0 |
| `stgb-140-not-committed` | Die belohnte Tat wurde weder begangen noch in strafbarer Weise versucht. | Wissentliches Handeln · Rechtswidrige Tat des Katalogs · Absicht oder Wissentlichkeit | 44 | 0 |
| `stgb-140-private` | Das Billigen ist weder öffentlich noch durch einen Inhalt erfolgt. | Wissentliches Handeln · Rechtswidrige Tat des Katalogs · Absicht oder Wissentlichkeit | 44 | 0 |
| `stgb-145-alarm` | Der Täter wählt wissentlich grundlos den Notruf. | Wissentliches Handeln · Absicht oder Wissentlichkeit · Missbrauch von Notrufen oder Notzeichen · Missbrauch von Notrufen: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen | 43 | 0 |
| `stgb-145-feign` | Der Täter täuscht einen Unglücksfall vor. | Wissentliches Handeln · Absicht oder Wissentlichkeit · Vortäuschen einer Hilfsbedürftigkeit · Missbrauch von Notrufen: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen | 43 | 0 |
| `stgb-145-hazard` | Der Täter beseitigt ein Warnschild vor einer Gefahrenstelle. | Wissentliches Handeln · Absicht oder Wissentlichkeit · Beseitigen von Warn- oder Verbotszeichen · Beeinträchtigung von Unfallverhütungs- und Nothilfemitteln: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 43 | 0 |
| `stgb-145-protection` | Der Täter macht eine Schutzvorrichtung unbrauchbar. | Wissentliches Handeln · Absicht oder Wissentlichkeit · Beseitigen oder Unbrauchbarmachen von Schutzvorrichtungen oder Rettungsgeräten · Beeinträchtigung von Unfallverhütungs- und Nothilfemitteln: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 43 | 0 |
| `stgb-145-damage` | Die Tat ist zugleich als Sachbeschädigung strafbar. | Wissentliches Handeln · Absicht oder Wissentlichkeit · Beseitigen von Warn- oder Verbotszeichen | 44 | 0 |
| `stgb-145-negligent` | Der Täter handelt nicht absichtlich oder wissentlich. | Missbrauch von Notrufen oder Notzeichen | 47 | 0 |
| `stgb-145a-breach` | Der Verurteilte missachtet die Weisung, sich nicht in der Nähe der Schule aufzuhalten. | Wissentliches Handeln · Absicht oder Wissentlichkeit · Weisungsverstoß während der Führungsaufsicht mit Gefährdung des Maßregelzwecks · Verstoß gegen Weisungen während der Führungsaufsicht: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 43 | 0 |
| `stgb-145a-application` | Die Aufsichtsstelle hat Strafantrag gestellt. | Wissentliches Handeln · Absicht oder Wissentlichkeit · Weisungsverstoß während der Führungsaufsicht mit Gefährdung des Maßregelzwecks · Verstoß gegen Weisungen während der Führungsaufsicht: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Verfolgung nur auf Antrag der Aufsichtsstelle | 42 | 0 |
| `stgb-145a-no-danger` | Der Zweck der Maßregel wird nicht gefährdet. | Wissentliches Handeln · Absicht oder Wissentlichkeit | 45 | 0 |
| `stgb-145c-ban` | Der Täter übt trotz strafgerichtlichen Berufsverbots seinen Beruf aus. | Wissentliches Handeln · Absicht oder Wissentlichkeit · Ausüben eines Berufs oder Gewerbes · Strafgerichtliche Untersagung · Verstoß gegen das Berufsverbot: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen | 42 | 0 |
| `stgb-145c-via-other` | Der Täter lässt den Beruf durch einen Strohmann ausüben. | Wissentliches Handeln · Absicht oder Wissentlichkeit · Ausübenlassen durch einen anderen · Strafgerichtliche Untersagung · Verstoß gegen das Berufsverbot: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen | 42 | 0 |
| `stgb-145c-no-ban` | Dem Täter ist die Ausübung nicht strafgerichtlich untersagt. | Wissentliches Handeln · Absicht oder Wissentlichkeit · Ausüben eines Berufs oder Gewerbes | 44 | 0 |

## Straftaten gegen die öffentliche Ordnung nach §§ 126a bis 132 StGB

[Quellenzuordnung](../sources/stgb-packages/public-order-two.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/PublicOrderTwo.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 126a | 6 | 6 | 0 | 0 | als vollständig ausgewiesen |
| § 127 | 19 | 19 | 0 | 0 | als vollständig ausgewiesen |
| § 128 | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |
| § 129 | 16 | 16 | 0 | 0 | als vollständig ausgewiesen |
| § 129a | 23 | 23 | 0 | 0 | als vollständig ausgewiesen |
| § 129b | 6 | 6 | 0 | 0 | als vollständig ausgewiesen |
| § 130 | 16 | 16 | 0 | 0 | als vollständig ausgewiesen |
| § 130a | 6 | 6 | 0 | 0 | als vollständig ausgewiesen |
| § 131 | 9 | 9 | 0 | 0 | als vollständig ausgewiesen |
| § 132 | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Modelliert sind §§ 126a, 127, 128, 129, 129a, 129b, 130, 130a, 131 und 132 StGB. In diesen Paragraphen ist kein Absatz, Satz, keine Nummer und kein Buchstabe übersprungen; § 129a Absatz 1 Nummer 3 ist weggefallen und hat keinen Normtext.
- Vorsatz, Rechtswidrigkeit, Eignung zur Störung des öffentlichen Friedens, Eignung und Bestimmung der Verbreitung zur Gefährdung, Gruppen-, Waffen- und Inhaltsmerkmale, Zieltaten und Katalogtaten (§ 127 Satz 2 mit allen Buchstaben, § 129a Absatz 1 und 2, § 100b Absatz 2 StPO), Vereinigungsmerkmale, Rädelsführerschaft, Bestimmung zur Einschüchterung und Staatsschädigung, Inlandsbezug und Ermächtigung, Berichterstattung und Sorgeberechtigung sind Eingaben und werden nicht hergeleitet. Schuld wird nicht geprüft.
- Strafrahmen stehen nur als Text im Befund (Mitigation.Range). Der Versuch ist nur dort modelliert, wo das Gesetz ihn ausdrücklich für strafbar erklärt (§ 129 Abs. 4, § 129a Abs. 5 Satz 2, § 130 Abs. 7, § 131 Abs. 1 Satz 2). Besonders schwere Fälle (§ 129 Abs. 5 Satz 1) und minder schwere Fälle sind Eingaben der Gesamtwürdigung; das Regelbeispiel der Rädelsführerschaft ist festgestellt, solange die Indizwirkung nicht als widerlegt eingegeben ist.
- § 126a Abs. 1 und 2 schließen sich im Modell aus (Strafrahmen nach Abs. 2 nur bei nicht allgemein zugänglichen Daten). § 127 Abs. 3 und 4 verwenden die Tatbestandsmerkmale des Absatzes 1 ohne dessen Subsidiaritätsklausel, die nur den Strafrahmen des Absatzes 1 betrifft. § 128 verlangt Unbefugtheit für beide Handlungsformen. § 129a Abs. 2 wird einheitlich so gelesen, dass die Bestimmung zur Einschüchterung und die Eignung zur Staatsschädigung für Gründer und Mitglieder gelten; die Ausschlüsse des § 129 Abs. 3 gelten im Modell auch für den Versuch nach Abs. 4.
- Die Kann-Vorschriften (§ 129 Abs. 6 und 7, § 129a Abs. 6 bis 9, § 129b Abs. 1 Satz 4 und 5, Abs. 2) stellen nur fest, dass die Voraussetzungen vorliegen, nicht die Ermessensausübung. § 129 Abs. 7 letzter Halbsatz (keine Bestrafung bei erreichtem Ziel) ist auf das Bemühen nach Nummer 1 bezogen. Die Sozialadäquanzklausel des § 86 Abs. 4 (§§ 126a Abs. 3, 130 Abs. 8, 130a Abs. 3) ist als Eingabe geführt; sie gilt im Modell nicht für § 130 Abs. 1 und § 131. § 129b ist nur für Taten nach §§ 129 und 129a modelliert; die Eigenschaft als Vereinigung im Ausland und die Mitgliedschaft in der Europäischen Union sind Eingaben.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-126a-open` | Der Täter stellt die Anschrift einer Journalistin öffentlich ins Netz, damit andere sie angreifen. | Eignung zur Gefährdung durch Verbreiten personenbezogener Daten · Gefahr einer sonstigen rechtswidrigen Tat · Gefährdendes Verbreiten personenbezogener Daten: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 106 | 0 |
| `stgb-126a-closed` | Die verbreiteten Daten waren nicht allgemein zugänglich. | Eignung zur Gefährdung durch Verbreiten personenbezogener Daten · Gefahr einer sonstigen rechtswidrigen Tat · Gefährdendes Verbreiten nicht allgemein zugänglicher Daten: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 106 | 0 |
| `stgb-126a-felony` | Die Veröffentlichung setzt die Betroffene der Gefahr eines Verbrechens aus. | Eignung zur Gefährdung durch Verbreiten personenbezogener Daten · Gefahr eines Verbrechens · Gefährdendes Verbreiten personenbezogener Daten: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 106 | 0 |
| `stgb-126a-journalism` | Die Daten werden im Rahmen einer Berichterstattung verbreitet. | Eignung zur Gefährdung durch Verbreiten personenbezogener Daten · Gefahr einer sonstigen rechtswidrigen Tat · Sozialadäquanzklausel des § 86 Abs. 4 schließt die Strafbarkeit aus | 106 | 0 |
| `stgb-126a-unsuitable` | Die Veröffentlichung ist nach den Umständen nicht geeignet, eine Gefahr herbeizuführen. | Gefahr einer sonstigen rechtswidrigen Tat | 108 | 0 |
| `stgb-126a-no-danger` | Es droht keine der genannten Taten. | Eignung zur Gefährdung durch Verbreiten personenbezogener Daten | 108 | 0 |
| `stgb-127-weapons` | Der Betreiber eines Darknet-Markts bietet Waffen und Munition an. | Betreiben einer kriminellen Handelsplattform: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Zieltaten sind Verbrechen oder Vergehen des Katalogs · Zieltaten sind Vergehen des Katalogs · Vergehen nach dem Waffengesetz · Handelsplattform im Sinne der Vorschrift | 104 | 0 |
| `stgb-127-commercial` | Der Betreiber handelt gewerbsmäßig. | Betreiben einer kriminellen Handelsplattform: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Zieltaten sind Verbrechen oder Vergehen des Katalogs · Zieltaten sind Vergehen des Katalogs · Vergehen nach dem Waffengesetz · Handelsplattform im Sinne der Vorschrift · Gewerbsmäßiges oder bandenmäßiges Betreiben: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 103 | 0 |
| `stgb-127-felony-purpose` | Der Betreiber weiß, dass die Plattform Verbrechen ermöglichen soll. | Betreiben einer kriminellen Handelsplattform: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Zieltaten sind Verbrechen oder Vergehen des Katalogs · Zieltaten sind Verbrechen · Handelsplattform im Sinne der Vorschrift · Betreiben in Kenntnis des Verbrechenszwecks: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 104 | 0 |
| `stgb-127-heavier` | Die Tat ist in anderen Vorschriften mit schwererer Strafe bedroht. | Zieltaten sind Verbrechen oder Vergehen des Katalogs · Zieltaten sind Vergehen des Katalogs · Vergehen nach dem Waffengesetz · Handelsplattform im Sinne der Vorschrift | 105 | 0 |
| `stgb-127-no-listed-offence` | Auf der Plattform werden nur Taten außerhalb des Katalogs gefördert. | Handelsplattform im Sinne der Vorschrift | 108 | 0 |
| `stgb-127-no-infrastructure` | Es besteht keine virtuelle Infrastruktur zum Anbieten oder Austauschen. | Zieltaten sind Verbrechen oder Vergehen des Katalogs · Zieltaten sind Vergehen des Katalogs · Vergehen nach dem Waffengesetz | 106 | 0 |
| `stgb-127-drugs` | Auf der Plattform werden Betäubungsmittel gehandelt. | Betreiben einer kriminellen Handelsplattform: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Zieltaten sind Verbrechen oder Vergehen des Katalogs · Zieltaten sind Vergehen des Katalogs · Vergehen nach dem Betäubungsmittelgesetz · Handelsplattform im Sinne der Vorschrift | 104 | 0 |
| `stgb-127-medicines` | Auf der Plattform werden verbotene Arzneimittel gehandelt. | Betreiben einer kriminellen Handelsplattform: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Zieltaten sind Verbrechen oder Vergehen des Katalogs · Zieltaten sind Vergehen des Katalogs · Vergehen nach dem Arzneimittelgesetz · Handelsplattform im Sinne der Vorschrift | 104 | 0 |
| `stgb-127-explosives` | Auf der Plattform werden Sprengstoffe angeboten. | Betreiben einer kriminellen Handelsplattform: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Zieltaten sind Verbrechen oder Vergehen des Katalogs · Zieltaten sind Vergehen des Katalogs · Vergehen nach dem Sprengstoffgesetz · Handelsplattform im Sinne der Vorschrift | 104 | 0 |
| `stgb-127-trademarks` | Auf der Plattform werden gefälschte Markenwaren angeboten. | Betreiben einer kriminellen Handelsplattform: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Zieltaten sind Verbrechen oder Vergehen des Katalogs · Zieltaten sind Vergehen des Katalogs · Vergehen nach dem Markengesetz · Handelsplattform im Sinne der Vorschrift | 104 | 0 |
| `stgb-127-others` | Die Plattform fördert Taten nach Katalogtaten in den übrigen Buchstaben. | Betreiben einer kriminellen Handelsplattform: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Zieltaten sind Verbrechen oder Vergehen des Katalogs · Zieltaten sind Vergehen des Katalogs · Vergehen nach dem Strafgesetzbuch · Vergehen nach dem Anti-Doping-Gesetz · Vergehen nach dem Grundstoffüberwachungsgesetz · Vergehen nach dem Neue-psychoaktive-Stoffe-Gesetz · Vergehen nach dem Ausgangsstoffgesetz · Vergehen nach dem Kulturgutschutzgesetz · Vergehen nach dem Designgesetz · Handelsplattform im Sinne der Vorschrift | 98 | 0 |
| `stgb-128-form` | Der Täter bildet unbefugt eine Gruppe, die über Waffen verfügt. | Bilden oder Befehligen einer bewaffneten Gruppe · Bildung bewaffneter Gruppen: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 107 | 0 |
| `stgb-128-command` | Der Täter befehligt unbefugt die bewaffnete Gruppe. | Bilden oder Befehligen einer bewaffneten Gruppe · Bildung bewaffneter Gruppen: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 107 | 0 |
| `stgb-128-join` | Der Täter schließt sich der bewaffneten Gruppe an. | Anschließen, Versorgen oder Unterstützen einer bewaffneten Gruppe · Bildung bewaffneter Gruppen: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 107 | 0 |
| `stgb-128-supply` | Der Täter versorgt die bewaffnete Gruppe mit Waffen und Geld. | Anschließen, Versorgen oder Unterstützen einer bewaffneten Gruppe · Bildung bewaffneter Gruppen: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 107 | 0 |
| `stgb-128-support` | Der Täter unterstützt die bewaffnete Gruppe sonst. | Anschließen, Versorgen oder Unterstützen einer bewaffneten Gruppe · Bildung bewaffneter Gruppen: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 107 | 0 |
| `stgb-128-authorised` | Die Gruppe wird befugt gebildet. | — | 109 | 0 |
| `stgb-128-unarmed` | Die Gruppe verfügt über keine Waffen oder gefährlichen Werkzeuge. | — | 109 | 0 |
| `stgb-129-found` | Der Täter gründet eine Vereinigung von vier Personen, die Einbrüche begehen will. | Gründen oder Mitgliedschaft in einer kriminellen Vereinigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Vereinigung im Sinne der Vorschrift · Gründen einer Vereinigung | 106 | 0 |
| `stgb-129-member` | Der Täter beteiligt sich als Mitglied an der Einbrecherbande. | Gründen oder Mitgliedschaft in einer kriminellen Vereinigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Vereinigung im Sinne der Vorschrift | 107 | 0 |
| `stgb-129-support` | Der Täter unterstützt die Vereinigung. | Unterstützen oder Werben für eine kriminelle Vereinigung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Vereinigung im Sinne der Vorschrift | 107 | 0 |
| `stgb-129-recruit` | Der Täter wirbt um Mitglieder für die Vereinigung. | Unterstützen oder Werben für eine kriminelle Vereinigung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Vereinigung im Sinne der Vorschrift | 107 | 0 |
| `stgb-129-attempt` | Der Täter setzt zur Gründung an, die Vereinigung entsteht nicht. | Vereinigung im Sinne der Vorschrift · Der Versuch der Gründung ist strafbar | 107 | 0 |
| `stgb-129-party` | Die Vereinigung ist eine nicht verbotene politische Partei. | Vereinigung im Sinne der Vorschrift · Absatz 1 ist nicht anzuwenden · Ausschluss bei nicht verbotener politischer Partei · Gründen einer Vereinigung | 105 | 0 |
| `stgb-129-minor-purpose` | Straftaten sind nur ein Nebenzweck der Vereinigung. | Vereinigung im Sinne der Vorschrift · Absatz 1 ist nicht anzuwenden · Ausschluss bei untergeordneter Bedeutung der Straftaten · Gründen einer Vereinigung | 105 | 0 |
| `stgb-129-sec-84` | Die Straftaten betreffen nur die §§ 84 bis 87. | Vereinigung im Sinne der Vorschrift · Absatz 1 ist nicht anzuwenden · Ausschluss bei Straftaten nach den §§ 84 bis 87 · Gründen einer Vereinigung | 105 | 0 |
| `stgb-129-two-persons` | Es sind nur zwei Personen beteiligt. | — | 109 | 0 |
| `stgb-129-ringleader` | Der Täter ist Rädelsführer der Vereinigung. | Gründen oder Mitgliedschaft in einer kriminellen Vereinigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Vereinigung im Sinne der Vorschrift · Besonders schwerer Fall: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Regelbeispiel: Rädelsführer oder Hintermann · Gründen einer Vereinigung | 104 | 0 |
| `stgb-129-ringleader-rebutted` | Der Rädelsführer hat die Vereinigung nur kurz geführt, die Regelwirkung ist widerlegt. | Gründen oder Mitgliedschaft in einer kriminellen Vereinigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Vereinigung im Sinne der Vorschrift · Gründen einer Vereinigung | 106 | 0 |
| `stgb-129-severe` | Der Fall ist nach Gesamtwürdigung besonders schwer. | Gründen oder Mitgliedschaft in einer kriminellen Vereinigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Vereinigung im Sinne der Vorschrift · Besonders schwerer Fall: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Gründen einer Vereinigung | 105 | 0 |
| `stgb-129-catalogue` | Die Vereinigung will Katalogtaten des § 100b StPO begehen. | Gründen oder Mitgliedschaft in einer kriminellen Vereinigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Vereinigung im Sinne der Vorschrift · Katalogtaten des § 100b Abs. 2 StPO: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Gründen einer Vereinigung | 105 | 0 |
| `stgb-129-minor-guilt` | Die Schuld des Mitglieds ist gering und seine Mitwirkung untergeordnet. | Gründen oder Mitgliedschaft in einer kriminellen Vereinigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Vereinigung im Sinne der Vorschrift · Absehen von Strafe bei geringer Schuld möglich | 106 | 0 |
| `stgb-129-effort` | Der Täter bemüht sich ernsthaft und freiwillig, die Vereinigung zu verhindern. | Gründen oder Mitgliedschaft in einer kriminellen Vereinigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Vereinigung im Sinne der Vorschrift · Milderung nach § 49 Abs. 2 oder Absehen von Strafe möglich · Freiwilliges und ernsthaftes Bemühen · Gründen einer Vereinigung | 104 | 0 |
| `stgb-129-effort-success` | Der Täter erreicht sein Ziel, die Vereinigung löst sich auf. | Gründen oder Mitgliedschaft in einer kriminellen Vereinigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Vereinigung im Sinne der Vorschrift · Milderung nach § 49 Abs. 2 oder Absehen von Strafe möglich · Freiwilliges und ernsthaftes Bemühen · Keine Bestrafung, wenn das Ziel erreicht wird · Gründen einer Vereinigung | 103 | 0 |
| `stgb-129-disclosure` | Der Täter offenbart sein Wissen rechtzeitig einer Dienststelle. | Gründen oder Mitgliedschaft in einer kriminellen Vereinigung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Vereinigung im Sinne der Vorschrift · Milderung nach § 49 Abs. 2 oder Absehen von Strafe möglich · Rechtzeitige Offenbarung des Wissens · Gründen einer Vereinigung | 104 | 0 |
| `stgb-129a-found` | Der Täter gründet eine Vereinigung, die Morde begehen will. | Vereinigung im Sinne der Vorschrift · Gründen einer Vereinigung · Zweck: Tötungsdelikte oder Völkerrechtsverbrechen · Gründen oder Mitgliedschaft in einer terroristischen Vereinigung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Anordnung der Führungsaufsicht möglich | 104 | 0 |
| `stgb-129a-member` | Der Täter beteiligt sich als Mitglied an der Vereinigung. | Vereinigung im Sinne der Vorschrift · Zweck: Tötungsdelikte oder Völkerrechtsverbrechen · Gründen oder Mitgliedschaft in einer terroristischen Vereinigung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Anordnung der Führungsaufsicht möglich | 105 | 0 |
| `stgb-129a-kidnap` | Die Vereinigung bezweckt Geiselnahmen. | Vereinigung im Sinne der Vorschrift · Gründen einer Vereinigung · Zweck: Tötungsdelikte oder Völkerrechtsverbrechen · Zweck: erpresserischer Menschenraub oder Geiselnahme · Gründen oder Mitgliedschaft in einer terroristischen Vereinigung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Anordnung der Führungsaufsicht möglich | 103 | 0 |
| `stgb-129a-serious` | Die Vereinigung will Anschläge begehen, die die Bevölkerung einschüchtern und einen Staat erheblich schädigen können. | Vereinigung im Sinne der Vorschrift · Gründen einer Vereinigung · Gründen einer Vereinigung für schwere Straftaten: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Zweck: gefährliche oder schwere Körperverletzungen · Taten bestimmt, Bevölkerung einzuschüchtern oder Staat zu nötigen · Eignung, einen Staat erheblich zu schädigen · Anordnung der Führungsaufsicht möglich | 102 | 0 |
| `stgb-129a-serious-member` | Der Täter ist Mitglied der Vereinigung für Anschläge. | Vereinigung im Sinne der Vorschrift · Zweck: gefährliche oder schwere Körperverletzungen · Mitgliedschaft in einer Vereinigung für schwere Straftaten: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Taten bestimmt, Bevölkerung einzuschüchtern oder Staat zu nötigen · Eignung, einen Staat erheblich zu schädigen · Anordnung der Führungsaufsicht möglich | 103 | 0 |
| `stgb-129a-damage` | Die Vereinigung will Brandanschläge begehen und die Bevölkerung einschüchtern. | Vereinigung im Sinne der Vorschrift · Gründen einer Vereinigung · Gründen einer Vereinigung für schwere Straftaten: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Zweck: Sachbeschädigung oder gemeingefährliche Straftaten · Taten bestimmt, Bevölkerung einzuschüchtern oder Staat zu nötigen · Eignung, einen Staat erheblich zu schädigen · Anordnung der Führungsaufsicht möglich | 102 | 0 |
| `stgb-129a-environment` | Die Vereinigung will Umweltstraftaten begehen. | Vereinigung im Sinne der Vorschrift · Gründen einer Vereinigung · Gründen einer Vereinigung für schwere Straftaten: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Zweck: Umweltstraftaten · Taten bestimmt, Bevölkerung einzuschüchtern oder Staat zu nötigen · Eignung, einen Staat erheblich zu schädigen · Anordnung der Führungsaufsicht möglich | 102 | 0 |
| `stgb-129a-war-weapons` | Die Vereinigung will Straftaten nach dem Kriegswaffenkontrollgesetz begehen. | Vereinigung im Sinne der Vorschrift · Gründen einer Vereinigung · Gründen einer Vereinigung für schwere Straftaten: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Zweck: Straftaten nach dem Kriegswaffenkontrollgesetz · Taten bestimmt, Bevölkerung einzuschüchtern oder Staat zu nötigen · Eignung, einen Staat erheblich zu schädigen · Anordnung der Führungsaufsicht möglich | 102 | 0 |
| `stgb-129a-firearms` | Die Vereinigung will Straftaten nach dem Waffengesetz begehen. | Vereinigung im Sinne der Vorschrift · Gründen einer Vereinigung · Gründen einer Vereinigung für schwere Straftaten: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Zweck: Straftaten nach dem Waffengesetz · Taten bestimmt, Bevölkerung einzuschüchtern oder Staat zu nötigen · Eignung, einen Staat erheblich zu schädigen · Anordnung der Führungsaufsicht möglich | 102 | 0 |
| `stgb-129a-nuclear` | Die Vereinigung will Explosions- und Kerntechnikdelikte begehen. | Vereinigung im Sinne der Vorschrift · Gründen einer Vereinigung · Gründen einer Vereinigung für schwere Straftaten: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Zweck: Kern- und Strahlungsdelikte · Taten bestimmt, Bevölkerung einzuschüchtern oder Staat zu nötigen · Eignung, einen Staat erheblich zu schädigen · Anordnung der Führungsaufsicht möglich | 102 | 0 |
| `stgb-129a-no-aim` | Es fehlt die Bestimmung, die Bevölkerung einzuschüchtern oder den Staat zu nötigen. | Vereinigung im Sinne der Vorschrift · Gründen einer Vereinigung · Zweck: gefährliche oder schwere Körperverletzungen · Eignung, einen Staat erheblich zu schädigen | 105 | 0 |
| `stgb-129a-no-damage` | Die Taten können keinen Staat erheblich schädigen. | Vereinigung im Sinne der Vorschrift · Gründen einer Vereinigung · Zweck: gefährliche oder schwere Körperverletzungen · Taten bestimmt, Bevölkerung einzuschüchtern oder Staat zu nötigen | 105 | 0 |
| `stgb-129a-no-purpose` | Die Vereinigung verfolgt keinen der aufgeführten Zwecke. | Vereinigung im Sinne der Vorschrift · Gründen einer Vereinigung | 107 | 0 |
| `stgb-129a-threat` | Die Vereinigung bezweckt, die genannten Straftaten anzudrohen. | Vereinigung im Sinne der Vorschrift · Gründen einer Vereinigung · Vereinigung zum Androhen von Straftaten: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 106 | 0 |
| `stgb-129a-ringleader` | Der Täter ist Rädelsführer der terroristischen Vereinigung. | Vereinigung im Sinne der Vorschrift · Gründen einer Vereinigung · Zweck: Tötungsdelikte oder Völkerrechtsverbrechen · Gründen oder Mitgliedschaft in einer terroristischen Vereinigung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Rädelsführer in den Fällen der Absätze 1 und 2: Freiheitsstrafe von 3 Jahren bis 15 Jahren · Anordnung der Führungsaufsicht möglich | 103 | 0 |
| `stgb-129a-ringleader-threat` | Der Täter ist Rädelsführer einer Vereinigung zum Androhen von Straftaten. | Vereinigung im Sinne der Vorschrift · Gründen einer Vereinigung · Vereinigung zum Androhen von Straftaten: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Rädelsführer im Fall des Absatzes 3: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 105 | 0 |
| `stgb-129a-support` | Der Täter unterstützt die terroristische Vereinigung. | Vereinigung im Sinne der Vorschrift · Zweck: Tötungsdelikte oder Völkerrechtsverbrechen · Unterstützen in den Fällen der Absätze 1 und 2: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Anordnung der Führungsaufsicht möglich | 105 | 0 |
| `stgb-129a-support-threat` | Der Täter unterstützt eine Vereinigung zum Androhen von Straftaten. | Vereinigung im Sinne der Vorschrift · Unterstützen im Fall des Absatzes 3: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Anordnung der Führungsaufsicht möglich | 106 | 0 |
| `stgb-129a-attempt-support` | Der Täter setzt zum Unterstützen an. | Vereinigung im Sinne der Vorschrift · Zweck: Tötungsdelikte oder Völkerrechtsverbrechen · Der Versuch des Unterstützens ist strafbar · Anordnung der Führungsaufsicht möglich | 105 | 0 |
| `stgb-129a-recruit` | Der Täter wirbt um Mitglieder für die terroristische Vereinigung. | Vereinigung im Sinne der Vorschrift · Zweck: Tötungsdelikte oder Völkerrechtsverbrechen · Werben um Mitglieder oder Unterstützer: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Anordnung der Führungsaufsicht möglich | 105 | 0 |
| `stgb-129a-minor` | Die Schuld des Mitglieds ist gering. | Vereinigung im Sinne der Vorschrift · Gründen einer Vereinigung · Zweck: Tötungsdelikte oder Völkerrechtsverbrechen · Gründen oder Mitgliedschaft in einer terroristischen Vereinigung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Milderung nach § 49 Abs. 2 möglich: Freiheitsstrafe von 1 Monat bis 10 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Anordnung der Führungsaufsicht möglich | 103 | 0 |
| `stgb-129a-repentance` | Der Täter bemüht sich ernsthaft, die Vereinigung zu verhindern. | Vereinigung im Sinne der Vorschrift · Freiwilliges und ernsthaftes Bemühen · Gründen einer Vereinigung · Zweck: Tötungsdelikte oder Völkerrechtsverbrechen · Gründen oder Mitgliedschaft in einer terroristischen Vereinigung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Milderung oder Absehen von Strafe nach § 129 Abs. 7 möglich · Anordnung der Führungsaufsicht möglich | 102 | 0 |
| `stgb-129a-sentence` | Das Mitglied wird zu sechs Monaten Freiheitsstrafe verurteilt. | Vereinigung im Sinne der Vorschrift · Gründen einer Vereinigung · Zweck: Tötungsdelikte oder Völkerrechtsverbrechen · Gründen oder Mitgliedschaft in einer terroristischen Vereinigung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Aberkennung der Amtsfähigkeit und Wählbarkeit möglich · Anordnung der Führungsaufsicht möglich | 103 | 0 |
| `stgb-129a-short-sentence` | Das Mitglied wird zu fünf Monaten Freiheitsstrafe verurteilt. | Vereinigung im Sinne der Vorschrift · Gründen einer Vereinigung · Zweck: Tötungsdelikte oder Völkerrechtsverbrechen · Gründen oder Mitgliedschaft in einer terroristischen Vereinigung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Anordnung der Führungsaufsicht möglich | 104 | 0 |
| `stgb-129b-german` | Ein Deutscher gründet eine Vereinigung im Ausland und die Ermächtigung wird für den Einzelfall erteilt. | Vereinigung im Sinne der Vorschrift · Gründen einer Vereinigung · Zweck: Tötungsdelikte oder Völkerrechtsverbrechen · Gründen oder Mitgliedschaft in einer terroristischen Vereinigung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Anordnung der Führungsaufsicht möglich · §§ 129 und 129a gelten auch für Vereinigungen im Ausland · Vereinigungen außerhalb der Europäischen Union erfasst bei Inlandsbezug · Verfolgung nur mit Ermächtigung des Bundesministeriums der Justiz · Ermächtigung für den Einzelfall oder allgemein erteilt | 100 | 0 |
| `stgb-129b-general` | Die Ermächtigung wird für künftige Taten bezüglich der Vereinigung allgemein erteilt. | Vereinigung im Sinne der Vorschrift · Gründen einer Vereinigung · Zweck: Tötungsdelikte oder Völkerrechtsverbrechen · Gründen oder Mitgliedschaft in einer terroristischen Vereinigung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Anordnung der Führungsaufsicht möglich · §§ 129 und 129a gelten auch für Vereinigungen im Ausland · Vereinigungen außerhalb der Europäischen Union erfasst bei Inlandsbezug · Verfolgung nur mit Ermächtigung des Bundesministeriums der Justiz · Ermächtigung für den Einzelfall oder allgemein erteilt | 100 | 0 |
| `stgb-129b-eu` | Die Vereinigung hat ihren Sitz in einem anderen Mitgliedstaat der Europäischen Union. | Vereinigung im Sinne der Vorschrift · Gründen einer Vereinigung · Zweck: Tötungsdelikte oder Völkerrechtsverbrechen · Gründen oder Mitgliedschaft in einer terroristischen Vereinigung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Anordnung der Führungsaufsicht möglich · §§ 129 und 129a gelten auch für Vereinigungen im Ausland | 103 | 0 |
| `stgb-129b-no-link` | Die Vereinigung außerhalb der Europäischen Union hat keinen Inlandsbezug. | Vereinigung im Sinne der Vorschrift · Gründen einer Vereinigung · Zweck: Tötungsdelikte oder Völkerrechtsverbrechen · Gründen oder Mitgliedschaft in einer terroristischen Vereinigung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Anordnung der Führungsaufsicht möglich · §§ 129 und 129a gelten auch für Vereinigungen im Ausland | 103 | 0 |
| `stgb-129b-no-authorisation` | Es fehlt die Ermächtigung des Bundesministeriums der Justiz. | Vereinigung im Sinne der Vorschrift · Gründen einer Vereinigung · Zweck: Tötungsdelikte oder Völkerrechtsverbrechen · Gründen oder Mitgliedschaft in einer terroristischen Vereinigung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Anordnung der Führungsaufsicht möglich · §§ 129 und 129a gelten auch für Vereinigungen im Ausland · Vereinigungen außerhalb der Europäischen Union erfasst bei Inlandsbezug | 102 | 0 |
| `stgb-129b-criteria` | Die Vereinigung richtet sich gegen die Grundwerte und ist verwerflich. | Vereinigung im Sinne der Vorschrift · Gründen einer Vereinigung · Zweck: Tötungsdelikte oder Völkerrechtsverbrechen · Gründen oder Mitgliedschaft in einer terroristischen Vereinigung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Anordnung der Führungsaufsicht möglich · §§ 129 und 129a gelten auch für Vereinigungen im Ausland · Vereinigungen außerhalb der Europäischen Union erfasst bei Inlandsbezug · Ermächtigung kommt nach den Maßstäben des Satzes 5 in Betracht | 101 | 0 |
| `stgb-129b-confiscate` | Die Einziehung gegenüber Dritten nach § 74a kommt in Betracht. | Vereinigung im Sinne der Vorschrift · Gründen einer Vereinigung · Zweck: Tötungsdelikte oder Völkerrechtsverbrechen · Gründen oder Mitgliedschaft in einer terroristischen Vereinigung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Anordnung der Führungsaufsicht möglich · §§ 129 und 129a gelten auch für Vereinigungen im Ausland · Einziehung auch gegenüber Dritten nach § 74a | 102 | 0 |
| `stgb-130-incite` | Der Täter hetzt öffentlich gegen eine ethnische Gruppe. | Eignung zur Störung des öffentlichen Friedens · Aufstacheln zum Hass oder Auffordern zu Gewalt- oder Willkürmaßnahmen · Volksverhetzung: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 106 | 0 |
| `stgb-130-violence` | Der Täter fordert zu Gewaltmaßnahmen gegen eine religiöse Gruppe auf. | Eignung zur Störung des öffentlichen Friedens · Aufstacheln zum Hass oder Auffordern zu Gewalt- oder Willkürmaßnahmen · Volksverhetzung: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 106 | 0 |
| `stgb-130-dignity` | Der Täter beschimpft Angehörige einer Gruppe und greift ihre Menschenwürde an. | Eignung zur Störung des öffentlichen Friedens · Angriff auf die Menschenwürde · Volksverhetzung: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 106 | 0 |
| `stgb-130-no-peace` | Die Äußerung ist nicht geeignet, den öffentlichen Frieden zu stören. | Aufstacheln zum Hass oder Auffordern zu Gewalt- oder Willkürmaßnahmen | 108 | 0 |
| `stgb-130-no-group` | Die Äußerung richtet sich nicht gegen eine geschützte Gruppe. | Eignung zur Störung des öffentlichen Friedens | 108 | 0 |
| `stgb-130-hate-content` | Der Täter verbreitet einen Inhalt, der zum Hass gegen eine Gruppe aufstachelt. | Verbreiten von Hassinhalten: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Verbreiten, Zugänglichmachen oder Anbieten an Minderjährige · Inhalt stachelt zum Hass auf · Verbreiten oder öffentlich zugänglich machen | 105 | 0 |
| `stgb-130-violence-content` | Der Täter verbreitet einen Inhalt, der zu Gewalt gegen eine Gruppe auffordert. | Verbreiten von Hassinhalten: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Verbreiten, Zugänglichmachen oder Anbieten an Minderjährige · Inhalt fordert zu Gewalt- oder Willkürmaßnahmen auf · Verbreiten oder öffentlich zugänglich machen | 105 | 0 |
| `stgb-130-dignity-content` | Der Täter verbreitet einen Inhalt, der die Menschenwürde einer Gruppe angreift. | Verbreiten von Hassinhalten: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Verbreiten, Zugänglichmachen oder Anbieten an Minderjährige · Inhalt greift die Menschenwürde an · Verbreiten oder öffentlich zugänglich machen | 105 | 0 |
| `stgb-130-minor` | Der Täter überlässt einer Person unter achtzehn Jahren einen Hassinhalt. | Verbreiten von Hassinhalten: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Verbreiten, Zugänglichmachen oder Anbieten an Minderjährige · Inhalt stachelt zum Hass auf · Anbieten, Überlassen oder Zugänglichmachen an Minderjährige | 105 | 0 |
| `stgb-130-prepare` | Der Täter stellt Hassinhalte her, um sie zu verbreiten. | Verbreiten von Hassinhalten: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Inhalt stachelt zum Hass auf · Herstellen oder Vorbereiten der Verwendung eines Hassinhalts | 106 | 0 |
| `stgb-130-art` | Der Inhalt dient der Kunst und der Wissenschaft. | Verbreiten, Zugänglichmachen oder Anbieten an Minderjährige · Inhalt stachelt zum Hass auf · Sozialadäquanzklausel des § 86 Abs. 4 schließt die Strafbarkeit aus · Verbreiten oder öffentlich zugänglich machen | 105 | 0 |
| `stgb-130-attempt` | Der Täter setzt zum Verbreiten des Inhalts an. | Inhalt stachelt zum Hass auf · Der Versuch ist strafbar | 107 | 0 |
| `stgb-130-extended-content` | Der Täter verbreitet einen Inhalt, der den nationalsozialistischen Völkermord billigt. | Verbreiten, Zugänglichmachen oder Anbieten an Minderjährige · Inhalte der Absätze 3 bis 5 nach Absatz 2: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Verbreiten oder öffentlich zugänglich machen | 106 | 0 |
| `stgb-130-denial` | Der Täter leugnet öffentlich den nationalsozialistischen Völkermord. | Eignung zur Störung des öffentlichen Friedens · Billigen, Leugnen oder Verharmlosen nationalsozialistischen Völkermords: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 107 | 0 |
| `stgb-130-denial-history` | Der Täter leugnet den Völkermord in einem historischen Vortrag, der ihm Wissenschaft dient. | Eignung zur Störung des öffentlichen Friedens · Sozialadäquanzklausel des § 86 Abs. 4 schließt die Strafbarkeit aus | 107 | 0 |
| `stgb-130-denial-unsuitable` | Die Leugnung ist nicht geeignet, den öffentlichen Frieden zu stören. | — | 109 | 0 |
| `stgb-130-glorify` | Der Täter verherrlicht öffentlich die nationalsozialistische Gewaltherrschaft und stört den Frieden. | Verherrlichen der nationalsozialistischen Gewaltherrschaft: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 108 | 0 |
| `stgb-130-glorify-no-disturbance` | Der öffentliche Friede wird nicht gestört. | — | 109 | 0 |
| `stgb-130-international` | Der Täter leugnet öffentlich einen Völkermord gegen eine Gruppe. | Eignung zur Störung des öffentlichen Friedens · Billigen, Leugnen oder gröbliches Verharmlosen von Völkerrechtsverbrechen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 107 | 0 |
| `stgb-130-international-unsuitable` | Die Äußerung ist nicht geeignet, zu Hass aufzustacheln. | Eignung zur Störung des öffentlichen Friedens | 108 | 0 |
| `stgb-130a-spread` | Der Täter verbreitet eine Anleitung zu einem Mord und will damit Nachahmer wecken. | Verbreiten, Zugänglichmachen oder Anbieten an Minderjährige · Verbreiten einer Anleitung zu Straftaten: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Verbreiten eines als Anleitung geeigneten Inhalts · Verbreiten oder öffentlich zugänglich machen | 105 | 0 |
| `stgb-130a-public` | Der Täter gibt öffentlich eine Anleitung zum Bau einer Bombe, um andere zu Taten zu bewegen. | Ebenso strafbare Anleitungshandlungen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Öffentliches Geben einer Anleitung · Zweck, die Bereitschaft anderer zu fördern oder zu wecken | 106 | 0 |
| `stgb-130a-spread-purpose` | Der Täter verbreitet eine Anleitung, um die Bereitschaft anderer zu wecken. | Verbreiten, Zugänglichmachen oder Anbieten an Minderjährige · Ebenso strafbare Anleitungshandlungen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Verbreiten eines als Anleitung geeigneten Inhalts · Zweck, die Bereitschaft anderer zu fördern oder zu wecken · Verbreiten oder öffentlich zugänglich machen | 104 | 0 |
| `stgb-130a-teaching` | Die Anleitung dient der Lehre und Forschung. | Verbreiten, Zugänglichmachen oder Anbieten an Minderjährige · Verbreiten eines als Anleitung geeigneten Inhalts · Sozialadäquanzklausel des § 86 Abs. 4 schließt die Strafbarkeit aus · Verbreiten oder öffentlich zugänglich machen | 105 | 0 |
| `stgb-130a-no-determination` | Der Inhalt ist nicht dazu bestimmt, die Bereitschaft anderer zu wecken. | Verbreiten, Zugänglichmachen oder Anbieten an Minderjährige · Verbreiten eines als Anleitung geeigneten Inhalts · Verbreiten oder öffentlich zugänglich machen | 106 | 0 |
| `stgb-131-distribute` | Der Täter verbreitet ein Video, das grausame Gewalt verherrlicht. | Verbreiten, Zugänglichmachen oder Anbieten an Minderjährige · Gewaltdarstellung: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Inhalt schildert Gewalttätigkeiten verherrlichend oder die Menschenwürde verletzend · Verbreiten oder öffentlich zugänglich machen | 105 | 0 |
| `stgb-131-minor` | Der Täter überlässt einem Fünfzehnjährigen ein Gewaltvideo. | Verbreiten, Zugänglichmachen oder Anbieten an Minderjährige · Gewaltdarstellung: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Inhalt schildert Gewalttätigkeiten verherrlichend oder die Menschenwürde verletzend · Anbieten, Überlassen oder Zugänglichmachen an Minderjährige | 105 | 0 |
| `stgb-131-prepare` | Der Täter stellt das Gewaltvideo her, um es zu verbreiten. | Gewaltdarstellung: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Inhalt schildert Gewalttätigkeiten verherrlichend oder die Menschenwürde verletzend · Herstellen oder Vorbereiten der Verwendung des Inhalts | 106 | 0 |
| `stgb-131-attempt` | Der Täter setzt zum Verbreiten des Videos an. | Verbreiten, Zugänglichmachen oder Anbieten an Minderjährige · Gewaltdarstellung: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Inhalt schildert Gewalttätigkeiten verherrlichend oder die Menschenwürde verletzend · Verbreiten oder öffentlich zugänglich machen · Der Versuch ist strafbar | 104 | 0 |
| `stgb-131-news` | Das Video dient der Berichterstattung über das Zeitgeschehen. | Verbreiten, Zugänglichmachen oder Anbieten an Minderjährige · Inhalt schildert Gewalttätigkeiten verherrlichend oder die Menschenwürde verletzend · Verbreiten oder öffentlich zugänglich machen · Absatz 1 gilt nicht bei Berichterstattung über Zeitgeschehen oder Geschichte | 105 | 0 |
| `stgb-131-parent` | Der Vater überlässt seinem Kind das Video. | Verbreiten, Zugänglichmachen oder Anbieten an Minderjährige · Inhalt schildert Gewalttätigkeiten verherrlichend oder die Menschenwürde verletzend · Anbieten, Überlassen oder Zugänglichmachen an Minderjährige · Sorgeberechtigte sind vom Verbot des Anbietens an Minderjährige ausgenommen | 105 | 0 |
| `stgb-131-parent-breach` | Der Vater verletzt dabei gröblich seine Erziehungspflicht. | Verbreiten, Zugänglichmachen oder Anbieten an Minderjährige · Gewaltdarstellung: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Inhalt schildert Gewalttätigkeiten verherrlichend oder die Menschenwürde verletzend · Anbieten, Überlassen oder Zugänglichmachen an Minderjährige · Die Ausnahme entfällt bei gröblicher Verletzung der Erziehungspflicht | 104 | 0 |
| `stgb-131-neutral` | Die Darstellung verherrlicht oder verletzt die Menschenwürde nicht. | Verbreiten, Zugänglichmachen oder Anbieten an Minderjährige · Verbreiten oder öffentlich zugänglich machen | 107 | 0 |
| `stgb-132-assume` | Ein Unbefugter gibt sich als Polizeibeamter aus und nimmt Aufgaben des Amtes wahr. | Befassen mit der Ausübung eines öffentlichen Amtes · Amtsanmaßung: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 107 | 0 |
| `stgb-132-act` | Ein Unbefugter nimmt eine Pfändung vor, die nur ein Gerichtsvollzieher vornehmen darf. | Vornahme einer nur kraft Amtes zulässigen Handlung · Amtsanmaßung: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 107 | 0 |
| `stgb-132-authorised` | Der Handelnde ist befugt. | — | 109 | 0 |
| `stgb-132-no-act` | Es liegt keine amtsbezogene Handlung vor. | — | 109 | 0 |

## Straftaten gegen die öffentliche Ordnung nach §§ 124, 125, 125a, 126 StGB

[Quellenzuordnung](../sources/stgb-packages/public-order.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/PublicOrder.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 124 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 125 | 6 | 6 | 0 | 0 | als vollständig ausgewiesen |
| § 125a | 6 | 5 | 0 | 0 | als vollständig ausgewiesen |
| § 126 | 7 | 7 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Zusammenrottung, Öffentlichkeit, Absicht der Gewalttätigkeit, Beteiligung, Einwirken, Eignung zur Störung des öffentlichen Friedens, Androhung, Vortäuschen und Wissen des Täters sind Eingaben; die Auslegung dieser Begriffe, etwa wann eine Menge gewaltbereit ist, wird nicht geprüft.
- § 125 Abs. 2 ist über die Rechtmäßigkeit der Diensthandlung und den Irrtum nach § 113 Abs. 3, 4 abgebildet; ob die Handlung selbst nach § 113 oder § 114 strafbar ist, ist eine Eingabe, die Tatbestände dieser Vorschriften gehören zum Paket resisting-officers. Eine Subsidiaritätsklausel enthält § 125 Abs. 1 im geltenden Wortlaut nicht; Konkurrenzen sind nicht geführt.
- § 126 Abs. 1 ist als Liste geführt: die Art der angedrohten Tat ist eine Eingabe (Nummer 1 bis 8 oder keine); einzeln modelliert sind die Nummern 1, 3, 4, 6 und 7, die Nummern 2, 5 und 8 sind nur über die Gesamtliste erfasst. Ob die in den Nummern genannten Verweisungen erfüllt sind, wird nicht geprüft.
- Die Regelwirkung des § 125a kann durch eine Eingabe widerlegt werden; die Strafzumessung im Einzelfall ist nicht geführt.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-124-storming` | Eine Menschenmenge rottet sich öffentlich zusammen und dringt in der Absicht, mit vereinten Kräften Gewalt auszuüben, in das Rathaus ein; Kai Lorenz ist dabei. | Schwerer Hausfriedensbruch: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 18 | 0 |
| `stgb-124-no-violence-intent` | Die Menge zieht öffentlich in die Geschäftsräume einer Bank, um zu protestieren; niemand hat die Absicht, Gewalt zu üben. | — | 19 | 0 |
| `stgb-124-bystander` | Kai Lorenz sieht dem Eindringen der Menge nur vom Gehweg aus zu und nimmt nicht teil. | — | 19 | 0 |
| `stgb-125-violence` | Max Brandt wirft aus einer Menge heraus Pflastersteine auf Polizisten und Schaufenster. | Landfriedensbruch: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Beteiligung an Gewalttätigkeiten aus einer Menschenmenge | 17 | 0 |
| `stgb-125-threat` | Aus einer Menschenmenge heraus bedroht Max Brandt Passanten mit Prügeln. | Landfriedensbruch: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Beteiligung an Bedrohungen mit Gewalttätigkeit aus einer Menschenmenge | 17 | 0 |
| `stgb-125-influence` | Eva Lenz hetzt die gewaltbereite Menge mit dem Megafon auf, wirft aber selbst nichts. | Landfriedensbruch: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Einwirken auf die Menschenmenge, um ihre Gewaltbereitschaft zu fördern | 17 | 0 |
| `stgb-125-bystander` | Max Brandt steht neben der Menge, in der Gewalt ausbricht, ohne sich zu beteiligen oder einzuwirken. | — | 19 | 0 |
| `stgb-125-not-from-crowd` | Max Brandt schlägt allein ein Schaufenster ein; die Tat geht nicht von einer Menschenmenge aus. | — | 19 | 0 |
| `stgb-125-2-enforcement` | Aus der Menge heraus wird Gewalt gegen Polizisten bei einer rechtmäßigen Räumung geübt. | Landfriedensbruch: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Beteiligung an Gewalttätigkeiten aus einer Menschenmenge · Landfriedensbruch gegen eine rechtmäßige Vollstreckungshandlung (§ 113 Abs. 3, 4 sinngemäß) | 16 | 0 |
| `stgb-125-2-unlawful-act` | Die Polizeimaßnahme war rechtswidrig; die Gewalt gegen die Polizisten ist deshalb kein Landfriedensbruch. | Beteiligung an Gewalttätigkeiten aus einer Menschenmenge | 18 | 0 |
| `stgb-125-2-avoidable-mistake` | Nora Voss hält die rechtmäßige Räumung für rechtswidrig, der Irrtum war vermeidbar; die Strafbarkeit bleibt. | Landfriedensbruch: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Beteiligung an Gewalttätigkeiten aus einer Menschenmenge · Landfriedensbruch gegen eine rechtmäßige Vollstreckungshandlung (§ 113 Abs. 3, 4 sinngemäß) | 16 | 0 |
| `stgb-125-2-attack` | Aus der Menge heraus wird ein Polizist bei einer rechtmäßigen Festnahme tätlich angegriffen. | Landfriedensbruch: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Beteiligung an Gewalttätigkeiten aus einer Menschenmenge · Landfriedensbruch durch tätlichen Angriff bei einer Vollstreckungshandlung (§ 114) | 16 | 0 |
| `stgb-125a-firearm` | Max Brandt führt in der gewalttätigen Menge eine Pistole bei sich. | Landfriedensbruch: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Beteiligung an Gewalttätigkeiten aus einer Menschenmenge · Besonders schwerer Fall des Landfriedensbruchs: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Regelbeispiel: Schußwaffe bei sich geführt | 15 | 0 |
| `stgb-125a-weapon` | Max Brandt führt in der gewalttätigen Menge ein Messer bei sich. | Landfriedensbruch: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Beteiligung an Gewalttätigkeiten aus einer Menschenmenge · Besonders schwerer Fall des Landfriedensbruchs: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Regelbeispiel: andere Waffe oder gefährliches Werkzeug bei sich geführt | 15 | 0 |
| `stgb-125a-weapon-rebutted` | Max Brandt trägt ein Taschenmesser unbemerkt in der Tasche; die Regelwirkung entfällt. | Landfriedensbruch: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Beteiligung an Gewalttätigkeiten aus einer Menschenmenge · Regelbeispiel: andere Waffe oder gefährliches Werkzeug bei sich geführt | 16 | 0 |
| `stgb-125a-danger` | Ein Steinwurf aus der Menge bringt einen Polizisten in Lebensgefahr. | Landfriedensbruch: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Beteiligung an Gewalttätigkeiten aus einer Menschenmenge · Besonders schwerer Fall des Landfriedensbruchs: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Regelbeispiel: Gefahr des Todes oder einer schweren Gesundheitsschädigung | 15 | 0 |
| `stgb-125a-plunder` | Die Menge plündert Läden und richtet bedeutenden Schaden an fremden Sachen an. | Landfriedensbruch: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Beteiligung an Gewalttätigkeiten aus einer Menschenmenge · Besonders schwerer Fall des Landfriedensbruchs: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Regelbeispiel: Plündern oder bedeutender Sachschaden | 15 | 0 |
| `stgb-125a-plain` | Max Brandt wirft einen Stein auf ein Schaufenster; es liegt keines der Regelbeispiele vor. | Landfriedensbruch: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Beteiligung an Gewalttätigkeiten aus einer Menschenmenge | 17 | 0 |
| `stgb-126-homicide` | Tim Ernst kündigt in einem öffentlichen Chat an, Politiker zu ermorden, und stört damit den öffentlichen Frieden. | Androhung von Straftaten: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Androhung von Mord, Totschlag, Völkermord, Verbrechen gegen die Menschlichkeit oder Kriegsverbrechen | 17 | 0 |
| `stgb-126-bodily-harm` | Tim Ernst droht öffentlich damit, Fans des Gegners schwer zu verletzen. | Androhung von Straftaten: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Androhung einer gefährlichen oder schweren Körperverletzung | 17 | 0 |
| `stgb-126-robbery` | Tim Ernst droht öffentlich einen Raubüberfall auf eine Bank an. | Androhung von Straftaten: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Androhung von Raub oder räuberischer Erpressung | 17 | 0 |
| `stgb-126-arson` | Tim Ernst droht öffentlich damit, einen Bahnhof in Brand zu setzen. | Androhung von Straftaten: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Androhung eines gemeingefährlichen Verbrechens | 17 | 0 |
| `stgb-126-riot-threat` | Tim Ernst droht öffentlich damit, bei der Demonstration mit Waffen in die Menge zu gehen. | Androhung von Straftaten: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Androhung eines besonders schweren Falls des Landfriedensbruchs | 17 | 0 |
| `stgb-126-unsuitable` | Tim Ernst droht seinem Mitbewohner im Streit mit Mord; die Äußerung ist nicht geeignet, den öffentlichen Frieden zu stören. | — | 19 | 0 |
| `stgb-126-not-listed` | Tim Ernst droht öffentlich mit einer Ohrfeige; das ist keine in Absatz 1 genannte Tat. | — | 19 | 0 |
| `stgb-126-2-pretending` | Lea Mohr behauptet wider besseres Wissen öffentlich, ein Anschlag auf den Bahnhof stehe unmittelbar bevor. | Vortäuschen einer bevorstehenden Tat: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 18 | 0 |
| `stgb-126-2-honest` | Lea Mohr warnt öffentlich vor einem Anschlag, den sie für wahr hält; sie handelt nicht wider besseres Wissen. | — | 19 | 0 |

## Widerstand gegen und tätlicher Angriff auf Vollstreckungsbeamte nach §§ 113, 114 StGB

[Quellenzuordnung](../sources/stgb-packages/resisting-officers.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/ResistingOfficers.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 113 | 10 | 10 | 0 | 0 | als vollständig ausgewiesen |
| § 114 | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Modelliert sind § 113 Abs. 1 bis 4 und § 114 Abs. 1 bis 3 StGB.
- Amtsträgereigenschaft, Berufung zur Vollstreckung, Diensthandlung, Vollstreckungshandlung, Gewalt, tätlicher Angriff, Rechtmäßigkeit der Diensthandlung, Vermeidbarkeit und Zumutbarkeit von Rechtsbehelfen sind Eingaben; die Rechtmäßigkeit wird nicht anhand des Vollstreckungsrechts geprüft.
- Besonders schwere Fälle sind nur über die Regelbeispiele des § 113 Abs. 2 Satz 2 mit widerlegbarer Regelwirkung abgebildet; die Milderung nach § 113 Abs. 4 (§ 49 Abs. 2, Absehen von Strafe bei geringer Schuld) wird als Möglichkeit ausgewiesen, nicht als Strafzumessung.
- Bei § 114 gilt die Rechtmäßigkeitsregel nur, wenn die Diensthandlung eine Vollstreckungshandlung ist (Abs. 3); sonst bleibt die Rechtmäßigkeit unerheblich. Konkurrenzen zu §§ 223 ff. sind nicht Teil des Pakets.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-113-1-seizure` | Jan Roth stößt den Gerichtsvollzieher bei der Pfändung zur Seite und hindert ihn so an der Vollstreckung. | Widerstand gegen Vollstreckungsbeamte: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 4 | 0 |
| `stgb-113-3-unlawful-act` | Die Vollstreckungshandlung ist rechtswidrig, weil ein Durchsuchungsbeschluss fehlt; Jan Roth wehrt sich mit Gewalt. | — | 5 | 0 |
| `stgb-113-3-mistaken-lawful` | Wie zuvor, Jan Roth hält die Maßnahme zudem irrig für rechtmäßig; auch dann bleibt § 113 ausgeschlossen. | — | 5 | 0 |
| `stgb-113-1-passive` | Jan Roth setzt sich vor der Tür auf den Boden und lässt sich wegtragen, ohne Gewalt oder Drohung. | — | 5 | 0 |
| `stgb-113-4-avoidable` | Jan Roth hält die rechtmäßige Maßnahme für rechtswidrig, hätte sich aber leicht beim Amtsgericht erkundigen können. | Widerstand gegen Vollstreckungsbeamte: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Milderung oder Absehen bei Irrtum über die Rechtswidrigkeit: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 3 | 0 |
| `stgb-113-4-excused` | Jan Roth hält die rechtmäßige Maßnahme unvermeidbar für rechtswidrig; ein Rechtsbehelf wäre ihm nicht zumutbar gewesen. | — | 5 | 0 |
| `stgb-113-4-remedy-reasonable` | Wie zuvor, aber Jan Roth hätte den Rechtsweg ohne Nachteil beschreiten können. | Widerstand gegen Vollstreckungsbeamte: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Milderung oder Absehen bei Irrtum über die Rechtswidrigkeit: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 3 | 0 |
| `stgb-113-2-weapon` | Jan Roth bedroht den Beamten bei der Vollstreckung mit einem Messer. | Widerstand gegen Vollstreckungsbeamte: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall des Widerstands: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 3 | 0 |
| `stgb-113-2-rebutted` | Jan Roth führt ein Taschenmesser bei sich, das er nicht zeigt und nie einsetzt; die Regelwirkung entfällt. | Widerstand gegen Vollstreckungsbeamte: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 4 | 0 |
| `stgb-113-2-joint` | Zwei Täter blockieren gemeinsam gewaltsam die Zwangsräumung. | Widerstand gegen Vollstreckungsbeamte: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall des Widerstands: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 3 | 0 |
| `stgb-114-1-punch` | Ida Fuchs schlägt einem Polizisten bei der Festnahme ins Gesicht. | Tätlicher Angriff auf Vollstreckungsbeamte: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 4 | 0 |
| `stgb-114-1-unlawful-enforcement` | Ida Fuchs schlägt einen Polizisten bei einer rechtswidrigen Festnahme. | — | 5 | 0 |
| `stgb-114-1-patrol` | Ida Fuchs schlägt einen Polizisten bei einer Streifenfahrt, die keine Vollstreckungshandlung ist; Rechtmäßigkeit bleibt unerheblich. | Tätlicher Angriff auf Vollstreckungsbeamte: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 4 | 0 |
| `stgb-114-1-off-duty` | Ida Fuchs schlägt einen Polizisten im Urlaub bei einem privaten Streit. | — | 5 | 0 |
| `stgb-114-2-danger` | Ida Fuchs verletzt den Beamten bei der Festnahme lebensgefährlich. | Tätlicher Angriff auf Vollstreckungsbeamte: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Besonders schwerer Fall des tätlichen Angriffs: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 3 | 0 |

## Raub, schwerer Raub, Raub mit Todesfolge und räuberischer Diebstahl nach §§ 249–252 StGB

[Quellenzuordnung](../sources/stgb-packages/robbery.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/Robbery.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 249 | 2 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 250 | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |
| § 251 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 252 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Tatbestandsmerkmale, Qualifikationen, Leichtfertigkeit, minder schwere Fälle und das Betroffensein auf frischer Tat sind Eingaben; Gewalt, Drohung und die Wegnahme werden nicht weiter ausgelegt.
- Das Höchstmaß der zeitigen Freiheitsstrafe ist 15 Jahre (§ 38 Abs. 2). § 251 droht lebenslange Freiheitsstrafe oder nicht unter zehn Jahren an; modelliert ist der zeitige Rahmen von 10 bis 15 Jahren, die lebenslange Strafe wird nur im Text des Befunds genannt, Range.life steht für allein angedrohte lebenslange Strafe.
- Bei § 250 werden Absatz 2 und Absatz 3 vor Absatz 1 gewählt; die Verbindung mehrerer Qualifikationen und die Strafzumessung im Einzelnen sind nicht Teil des Pakets. Absatz 1 und Absatz 2 sind je als ein Satz ohne Einzelmodellierung der Nummern geführt.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-249-violence` | Der Täter schlägt das Opfer nieder und nimmt die Handtasche. | Raub: Freiheitsstrafe von 1 Jahr bis 15 Jahren | 4 | 0 |
| `stgb-249-threat` | Der Täter droht mit dem Tod und lässt sich die Geldbörse geben. | Raub: Freiheitsstrafe von 1 Jahr bis 15 Jahren | 4 | 0 |
| `stgb-249-less-severe` | Ein Schüler nimmt einem Mitschüler unter leichter Gewalt das Handy ab, minder schwerer Fall. | Raub: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 4 | 0 |
| `stgb-249-no-force` | Der Taschendieb zieht die Börse heimlich aus der Tasche. | — | 5 | 0 |
| `stgb-250-1-weapon-carried` | Der Täter führt bei dem Überfall ein Messer bei sich. | Raub: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Schwerer Raub nach Absatz 1: Freiheitsstrafe von 3 Jahren bis 15 Jahren | 3 | 0 |
| `stgb-250-1-no-weapon` | Der Täter überfällt das Opfer ohne Waffe oder Werkzeug. | Raub: Freiheitsstrafe von 1 Jahr bis 15 Jahren | 4 | 0 |
| `stgb-250-1-gang` | Zwei Bandenmitglieder rauben gemeinsam einen Geldtransport. | Raub: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Schwerer Raub nach Absatz 1: Freiheitsstrafe von 3 Jahren bis 15 Jahren | 3 | 0 |
| `stgb-250-2-weapon-used` | Der Täter sticht mit dem Messer zu. | Raub: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Schwerer Raub nach Absatz 1: Freiheitsstrafe von 3 Jahren bis 15 Jahren · Schwerer Raub nach Absatz 2: Freiheitsstrafe von 5 Jahren bis 15 Jahren | 2 | 0 |
| `stgb-250-3-less-severe` | Der Täter führt eine Spielzeugpistole mit Metallgriff bei sich, minder schwerer Fall. | Raub: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Schwerer Raub nach Absatz 1: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 3 | 0 |
| `stgb-251-grossly-negligent` | Das Opfer stirbt nach dem Niederschlagen, der Täter nahm den Tod leichtfertig in Kauf. | Raub: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Raub mit Todesfolge: lebenslange Freiheitsstrafe oder Freiheitsstrafe von 10 Jahren bis 15 Jahren | 3 | 0 |
| `stgb-251-not-negligent` | Das Opfer stirbt Tage später an einem nicht vorhersehbaren Herzfehler. | Raub: Freiheitsstrafe von 1 Jahr bis 15 Jahren | 4 | 0 |
| `stgb-252-retention` | Der Ladendieb schlägt den Detektiv nieder, um die Beute zu behalten. | Räuberischer Diebstahl, gleich einem Räuber zu bestrafen: Freiheitsstrafe von 1 Jahr bis 15 Jahren | 4 | 0 |
| `stgb-252-no-retention-intent` | Der gestellte Dieb schlägt aus Wut zu, die Beute lässt er fallen. | — | 5 | 0 |

## Computersabotage, Störung öffentlicher Betriebe und Störung von Telekommunikationsanlagen nach §§ 303b, 316b, 317 StGB

[Quellenzuordnung](../sources/stgb-packages/sabotage.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/Sabotage.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 303b | 12 | 10 | 0 | 0 | als vollständig ausgewiesen |
| § 316b | 7 | 5 | 0 | 0 | als vollständig ausgewiesen |
| § 317 | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Wesentliche Bedeutung der Datenverarbeitung, Erheblichkeit der Störung, Fremdheit und Öffentlichkeit des Betriebs, Nachteilszufügungsabsicht, Vorsatz und Fahrlässigkeit sind Eingaben; die Auslegung dieser Begriffe wird nicht geprüft.
- § 303b Abs. 1 Nr. 1 verweist auf § 303a Abs. 1: dessen Tatbestand ist hier als eine Eingabe geführt (Paket data-offences); Abs. 5 ist nur als Eingabe 'Vorbereitung im Sinne des § 202c' geführt, der Tatbestand des § 202c gehört nicht zum Paket.
- Die Regelwirkung der Regelbeispiele nach § 303b Abs. 4 und § 316b Abs. 3 kann durch eine Eingabe widerlegt werden; Strafzumessung im Einzelfall, Konkurrenzen und das Strafantragserfordernis (§ 303c) sind nicht geführt. Bei § 316b ist 'verhindert oder stört' als eine Eingabepaarung, bei § 317 'verhindert oder gefährdet' geführt; Gefährdungsgrad wird nicht geprüft.
- Fahrlässigkeit nach § 317 Abs. 3 ist als Eingabe geführt (Sorgfaltspflichtverletzung, Vorhersehbarkeit); beim Versuch wird Vorsatz vorausgesetzt.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-303b-nr1` | Jonas Wehr löscht rechtswidrig die Auftragsdatenbank, auf die ein Zulieferer angewiesen ist; der Betrieb steht still. | Computersabotage: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Computersabotage durch eine Tat nach § 303a Abs. 1 | 18 | 0 |
| `stgb-303b-nr2-flood` | Mira Falk überflutet den Shop eines Konkurrenten mit Anfragen, um ihm zu schaden. | Computersabotage: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Computersabotage durch Eingabe oder Übermittlung von Daten in Nachteilszufügungsabsicht | 18 | 0 |
| `stgb-303b-nr2-no-intent` | Mira Falk spielt versehentlich fehlerhafte Daten ein, ohne jemandem schaden zu wollen. | — | 20 | 0 |
| `stgb-303b-nr3-pc` | Tom Reuter zerschlägt den Rechner seines Nachbarn, der darauf seine Heimarbeit erledigt. | Computersabotage: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Computersabotage durch Angriff auf Datenverarbeitungsanlage oder Datenträger | 18 | 0 |
| `stgb-303b-not-essential` | Jonas Wehr löscht Spieldaten auf dem Rechner eines Bekannten; die Datenverarbeitung ist für ihn ohne wesentliche Bedeutung. | — | 20 | 0 |
| `stgb-303b-2-company` | Eva Lang zerstört den Server eines fremden Unternehmens. | Computersabotage: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Computersabotage durch Angriff auf Datenverarbeitungsanlage oder Datenträger · Computersabotage gegen fremden Betrieb, fremdes Unternehmen oder Behörde: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 17 | 0 |
| `stgb-303b-2-own-business` | Tom Reuter legt die Bestellsoftware seiner eigenen Firma lahm, auf die ein Kunde angewiesen ist; ein fremder Betrieb ist nicht betroffen. | Computersabotage: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Computersabotage durch Angriff auf Datenverarbeitungsanlage oder Datenträger | 18 | 0 |
| `stgb-303b-3-attempt` | Der Angriff auf den Server eines Unternehmens scheitert an der Firewall. | Der Versuch der Computersabotage ist strafbar | 19 | 0 |
| `stgb-303b-4-loss` | Eva Lang legt das Rechenzentrum eines fremden Unternehmens lahm; der Vermögensverlust ist gewaltig. | Computersabotage: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Computersabotage durch Angriff auf Datenverarbeitungsanlage oder Datenträger · Computersabotage gegen fremden Betrieb, fremdes Unternehmen oder Behörde: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall der Computersabotage: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Regelbeispiel: Vermögensverlust großen Ausmaßes | 15 | 0 |
| `stgb-303b-4-gang` | Eine Bande legt gewerbsmäßig fremde Unternehmen mit Erpressungssoftware lahm. | Computersabotage: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Computersabotage durch Angriff auf Datenverarbeitungsanlage oder Datenträger · Computersabotage gegen fremden Betrieb, fremdes Unternehmen oder Behörde: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall der Computersabotage: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Regelbeispiel: gewerbsmäßig oder als Mitglied einer Bande | 15 | 0 |
| `stgb-303b-4-supply` | Der Angriff auf das Rechenzentrum eines Versorgers lässt die Versorgung der Bevölkerung ausfallen. | Computersabotage: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Computersabotage durch Angriff auf Datenverarbeitungsanlage oder Datenträger · Computersabotage gegen fremden Betrieb, fremdes Unternehmen oder Behörde: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall der Computersabotage: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Regelbeispiel: Beeinträchtigung der Versorgung oder der Sicherheit | 15 | 0 |
| `stgb-303b-4-plain` | Eva Lang zerstört den Server eines fremden Unternehmens; es entsteht kein Regelbeispiel. | Computersabotage: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Computersabotage durch Angriff auf Datenverarbeitungsanlage oder Datenträger · Computersabotage gegen fremden Betrieb, fremdes Unternehmen oder Behörde: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 17 | 0 |
| `stgb-303b-5-preparation` | Jonas Wehr beschafft ein Programm zur Computersabotage. | Vorbereitung nach § 202c (Strafrahmen dort geregelt) | 19 | 0 |
| `stgb-316b-water` | Paul Bender zerstört eine Pumpe des Wasserwerks; die Versorgung steht. | Störung öffentlicher Betriebe: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Betrieb einer Versorgungsanlage oder eines lebenswichtigen Unternehmens | 18 | 0 |
| `stgb-316b-transport` | Sven Kurz stiehlt Fahrleitungskupfer der Bahn und stört den Verkehr. | Störung öffentlicher Betriebe: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Betrieb der öffentlichen Post oder des öffentlichen Verkehrs | 18 | 0 |
| `stgb-316b-order` | Der Täter zerstört die Funkanlage einer Feuerwehrleitstelle. | Störung öffentlicher Betriebe: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Betrieb einer Einrichtung der öffentlichen Ordnung oder Sicherheit | 18 | 0 |
| `stgb-316b-not-public` | Sven Kurz stiehlt Kabel am Werksbus einer Fabrik; es ist kein öffentlicher Verkehr betroffen. | — | 20 | 0 |
| `stgb-316b-2-attempt` | Der Anschlag auf die Pumpe scheitert, bevor der Betrieb gestört wird. | Der Versuch der Störung öffentlicher Betriebe ist strafbar | 19 | 0 |
| `stgb-316b-3-serious` | Pauls Anschlag lässt die Wasserversorgung der Stadt ausfallen. | Störung öffentlicher Betriebe: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Betrieb einer Versorgungsanlage oder eines lebenswichtigen Unternehmens · Besonders schwerer Fall der Störung öffentlicher Betriebe: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 17 | 0 |
| `stgb-316b-3-plain` | Nur die Verbindung eines Industriebetriebs mit der Bahn ist eine Stunde gestört; die Versorgung ist nicht betroffen. | Störung öffentlicher Betriebe: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Betrieb der öffentlichen Post oder des öffentlichen Verkehrs | 18 | 0 |
| `stgb-317-cable` | Uwe Haas kappt vorsätzlich ein Kabel des Telefonnetzes; der Betrieb fällt aus. | Störung von Telekommunikationsanlagen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 19 | 0 |
| `stgb-317-negligent` | Ein Baggerfahrer kappt fahrlässig ein Telefonkabel. | Fahrlässige Störung von Telekommunikationsanlagen: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen | 19 | 0 |
| `stgb-317-private` | Uwe Haas kappt die hauseigene Nebenstellenanlage einer Firma, die nicht öffentlichen Zwecken dient. | — | 20 | 0 |
| `stgb-317-attempt` | Uwe Haas wird beim Ansetzen der Zange gestört, das Kabel bleibt unversehrt. | Der Versuch der Störung von Telekommunikationsanlagen ist strafbar | 19 | 0 |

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

## Schwellen der Strafzumessung nach §§ 46a, 47, 59, 60 StGB

[Quellenzuordnung](../sources/stgb-packages/sentencing-thresholds.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/SentencingThresholds.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 46a | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 47 | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |
| § 59 | 2 | 2 | 0 | 0 | Teilinventar |
| § 60 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Die verwirkte Strafe ist Eingabe, ebenso alle Wertungen: Unerlässlichkeit der kurzen Freiheitsstrafe, Täter-Opfer-Ausgleich, Prognose, besondere Umstände, Verteidigung der Rechtsordnung und Schwere der Tatfolgen.
- Ob das Gericht von einer Kannvorschrift (§ 46a, § 59) Gebrauch macht, ist nicht modelliert; das Paket stellt nur fest, dass die Voraussetzungen vorliegen.
- Einziehung neben der Verwarnung (§ 59 Abs. 1 Satz 2, Abs. 2 Satz 1) und die weiteren Vorschriften zur Verwarnung (§§ 59a–59c) sind nicht modelliert.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-47-1-short` | Drei Monate verwirkt, keine besonderen Umstände. | — | 6 | 0 |
| `stgb-47-1-indispensable` | Drei Monate, die Freiheitsstrafe ist unerlässlich. | Die Freiheitsstrafe darf verhängt werden | 5 | 0 |
| `stgb-47-2-fine` | Das Gesetz droht nur Freiheitsstrafe ab drei Monaten an; drei Monate sind verwirkt. | Das Gericht verhängt Geldstrafe von mindestens 90 Tagessätzen | 5 | 0 |
| `stgb-46a-dispense` | Ein Jahr verwirkt, Täter-Opfer-Ausgleich gelungen. | Die Freiheitsstrafe darf verhängt werden · Die Strafe kann nach § 49 Abs. 1 gemildert werden · Das Gericht kann nach § 46a von Strafe absehen | 3 | 0 |
| `stgb-46a-too-high` | Dreizehn Monate verwirkt, Täter-Opfer-Ausgleich gelungen. | Die Freiheitsstrafe darf verhängt werden · Die Strafe kann nach § 49 Abs. 1 gemildert werden | 4 | 0 |
| `stgb-59-warning` | 90 Tagessätze, günstige Prognose und besondere Umstände. | Das Gericht kann verwarnen und die Verurteilung vorbehalten | 5 | 0 |
| `stgb-59-too-high` | 181 Tagessätze verwirkt. | — | 6 | 0 |
| `stgb-59-2-measure` | Neben der Verwarnung ist eine Maßregel angeordnet. | — | 6 | 0 |
| `stgb-60-dispense` | Der Täter wurde bei dem von ihm verschuldeten Unfall schwer verletzt; ein Jahr verwirkt. | Die Freiheitsstrafe darf verhängt werden · Das Gericht sieht von Strafe ab | 4 | 0 |
| `stgb-60-too-high` | Dreizehn Monate verwirkt. | Die Freiheitsstrafe darf verhängt werden | 5 | 0 |

## Landesverräterische und geheimdienstliche Agententätigkeit, friedensgefährdende Beziehungen, Nebenfolgen und Straftaten gegen ausländische Staaten nach §§ 98 bis 104a StGB

[Quellenzuordnung](../sources/stgb-packages/state-protection-four.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/StateProtectionFour.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 98 | 8 | 7 | 0 | 0 | als vollständig ausgewiesen |
| § 99 | 6 | 5 | 0 | 0 | als vollständig ausgewiesen |
| § 100 | 7 | 7 | 0 | 0 | als vollständig ausgewiesen |
| § 100a | 9 | 6 | 0 | 0 | als vollständig ausgewiesen |
| § 101 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 101a | 7 | 3 | 0 | 0 | als vollständig ausgewiesen |
| § 102 | 6 | 6 | 0 | 0 | als vollständig ausgewiesen |
| § 104 | 8 | 5 | 0 | 0 | als vollständig ausgewiesen |
| § 104a | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Modelliert sind §§ 98, 99, 100, 100a, 101, 101a, 102, 104 und 104a StGB. In diesen Paragraphen ist kein Absatz, Satz und keine Nummer übersprungen; § 103 ist weggefallen und trägt keinen Normtext. § 105 ff. StGB sind in diesem Paket nicht enthalten.
- Vorsatz, die fremde Macht und ihr Geheimdienst, die Richtung der Tätigkeit auf Staatsgeheimnisse beziehungsweise Tatsachen, Bereiterklärung, die Strafdrohung der §§ 94 bis 97b, Freiwilligkeit, Offenbarung gegenüber einer Dienststelle, das Drängen durch die fremde Macht, besonders schwere und minder schwere Fälle, Deutscheneigenschaft und Lebensgrundlage, Kriegsabsicht, Beziehungen, die Merkmale der Fälschung, Täuschungsabsicht und Gefahr, die verhängte Freiheitsstrafe, Gegenstandseigenschaft und Gegenstandsbezug, Erforderlichkeit der Einziehung, Person und Aufenthalt des Angegriffenen, Flaggen und Hoheitszeichen, Verunglimpfung sowie diplomatische Beziehungen und Strafverlangen sind Eingaben mit Voreinstellung unbekannt und werden nicht hergeleitet; eine unbekannte Eingabe stellt nie einen Befund fest. Schuld wird nirgends geprüft.
- Strafrahmen stehen nur als Text im Befund (Mitigation.Range). Die lebenslange Freiheitsstrafe der besonders schweren Fälle des § 100 Abs. 2 ist im Text als Zusatz zum zeitigen Rahmen von fünf bis fünfzehn Jahren geführt. Besonders schwere und minder schwere Fälle sind Eingabe; die Regelbeispiele (§ 98 Abs. 1 Satz 2 mit § 94 Abs. 2 Satz 2 Nr. 1, § 100 Abs. 2 Satz 2, § 100a Abs. 4 Satz 2) sind eigene Befunde, die nur die Tat und das Beispiel voraussetzen. Der Versuch ist nur dort modelliert, wo das Gesetz ihn ausdrücklich für strafbar erklärt (§ 100a Abs. 3, § 104 Abs. 2); er verlangt Vorsatz, unmittelbares Ansetzen und die Merkmale des jeweiligen Grundtatbestands ohne den Erfolg.
- § 98 Abs. 2 Satz 1, § 99 Abs. 3 (Verweisung auf § 98 Abs. 2), § 101 und § 102 Abs. 2 sowie § 101a sind Kann-Vorschriften: Der Befund stellt nur fest, dass die Voraussetzungen vorliegen, nicht die Ermessensausübung; die Milderung nach § 49 Abs. 2 steht als Strafrahmen (Mitigation.discretionary). § 98 Abs. 2 Satz 2 ist eine Muss-Vorschrift und als Straflosigkeitsbefund geführt. Die Subsidiaritätsklauseln der §§ 98 und 99 sind als Eingabe geführt, dass die Tat nach den genannten Vorschriften nicht mit Strafe bedroht ist; die §§ 94 bis 97b selbst liegen in einem anderen Paket und gehen als Eingabe ein (`threatened94or96`, `threatened94to97b`, `otherOffence`, `otherIntentional`).
- § 101 und § 101a beziehen sich auf den Zweiten Abschnitt (§§ 94 bis 101a); als Straftat dieses Abschnitts zählen hier die in diesem Paket modellierten Taten der §§ 98 bis 100a sowie, als Eingabe, die Taten der §§ 94 bis 97b. § 101a Satz 2 (§ 74a) ist nur als Hinweis auf die Einziehung bei einem Dritten geführt; die Voraussetzungen des § 74a, des § 74 Abs. 3 Satz 1 und des § 74b werden nicht geprüft. § 101a Satz 3 ist in zwei Befunde geteilt: die Einziehung der Gegenstände der Nummer 2 ohne die gewöhnlichen Voraussetzungen, wenn sie erforderlich ist, und die Fortgeltung bei Handeln ohne Schuld (rechtswidrige Tat statt Straftat).
- § 102 Abs. 1 ist als Vorsatztat mit den drei Opfergruppen als Alternativen gelesen; die Strafandrohung des besonders schweren Falls steht als eigener Befund. § 104 Abs. 1 Satz 1 verlangt Vorsatz, eine öffentlich gezeigte Flagge oder ein öffentlich angebrachtes Hoheitszeichen und eine der Tathandlungen oder beschimpfenden Unfug; Satz 2 verlangt öffentliche Zerstörung oder Beschädigung einer ausländischen Flagge mit Verunglimpfung, Satz 3 stellt zum Verwechseln ähnliche Flaggen gleich. § 104a ist als Verfolgungsvoraussetzung geführt: Verfolgbar ist eine Straftat der §§ 102 oder 104 nur, wenn diplomatische Beziehungen bestehen und ein Strafverlangen vorliegt; die Verfolgungsvoraussetzung gehört nicht zur Strafandrohung.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-98-agent` | Der Täter übt für eine fremde Macht eine auf Staatsgeheimnisse gerichtete Tätigkeit aus. | Tätigkeit für eine fremde Macht, gerichtet auf Staatsgeheimnisse · Landesverräterische Agententätigkeit: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat ist nicht in § 94 oder § 96 Abs. 1 mit Strafe bedroht · Straftat nach diesem Abschnitt begangen | 0 | 53 |
| `stgb-98-ready` | Der Täter erklärt sich gegenüber einem Mittelsmann der fremden Macht zu dieser Tätigkeit bereit. | Bereiterklärung gegenüber einer fremden Macht · Landesverräterische Agententätigkeit: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat ist nicht in § 94 oder § 96 Abs. 1 mit Strafe bedroht · Straftat nach diesem Abschnitt begangen | 0 | 53 |
| `stgb-98-no-aim` | Die Tätigkeit ist nicht auf Staatsgeheimnisse gerichtet. | Die Tat ist nicht in § 94 oder § 96 Abs. 1 mit Strafe bedroht | 1 | 55 |
| `stgb-98-no-intent` | Der Täter handelt nicht vorsätzlich. | Tätigkeit für eine fremde Macht, gerichtet auf Staatsgeheimnisse · Die Tat ist nicht in § 94 oder § 96 Abs. 1 mit Strafe bedroht | 26 | 29 |
| `stgb-98-treason` | Die Tat ist bereits nach § 94 oder § 96 Abs. 1 mit Strafe bedroht. | Tätigkeit für eine fremde Macht, gerichtet auf Staatsgeheimnisse | 6 | 50 |
| `stgb-98-severe` | Die Agententätigkeit ist ein besonders schwerer Fall. | Tätigkeit für eine fremde Macht, gerichtet auf Staatsgeheimnisse · Landesverräterische Agententätigkeit: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat ist nicht in § 94 oder § 96 Abs. 1 mit Strafe bedroht · Besonders schwerer Fall der Agententätigkeit: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Straftat nach diesem Abschnitt begangen | 0 | 52 |
| `stgb-98-abuse` | Der Täter missbraucht seine verantwortliche Stellung als Geheimnisträger. | Tätigkeit für eine fremde Macht, gerichtet auf Staatsgeheimnisse · Landesverräterische Agententätigkeit: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat ist nicht in § 94 oder § 96 Abs. 1 mit Strafe bedroht · Regelmäßig ein besonders schwerer Fall: Missbrauch einer verantwortlichen Stellung · Straftat nach diesem Abschnitt begangen | 0 | 52 |
| `stgb-98-regret` | Der Täter gibt sein Verhalten freiwillig auf und offenbart sein Wissen einer Dienststelle. | Tätigkeit für eine fremde Macht, gerichtet auf Staatsgeheimnisse · Landesverräterische Agententätigkeit: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat ist nicht in § 94 oder § 96 Abs. 1 mit Strafe bedroht · Milderung oder Absehen von Strafe möglich: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen oder Absehen von Strafe · Straftat nach diesem Abschnitt begangen | 0 | 52 |
| `stgb-98-silent` | Der Täter gibt auf, offenbart sein Wissen aber nicht. | Tätigkeit für eine fremde Macht, gerichtet auf Staatsgeheimnisse · Landesverräterische Agententätigkeit: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat ist nicht in § 94 oder § 96 Abs. 1 mit Strafe bedroht · Straftat nach diesem Abschnitt begangen | 2 | 51 |
| `stgb-98-coerced` | Die fremde Macht hat den Täter gedrängt; er gibt auf und offenbart unverzüglich. | Tätigkeit für eine fremde Macht, gerichtet auf Staatsgeheimnisse · Landesverräterische Agententätigkeit: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat ist nicht in § 94 oder § 96 Abs. 1 mit Strafe bedroht · Nicht nach dieser Vorschrift zu bestrafen · Straftat nach diesem Abschnitt begangen | 0 | 52 |
| `stgb-98-not-coerced` | Der Täter wurde nicht gedrängt. | Tätigkeit für eine fremde Macht, gerichtet auf Staatsgeheimnisse · Landesverräterische Agententätigkeit: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat ist nicht in § 94 oder § 96 Abs. 1 mit Strafe bedroht · Straftat nach diesem Abschnitt begangen | 2 | 51 |
| `stgb-98-late` | Der Täter offenbart sein Wissen nicht unverzüglich. | Tätigkeit für eine fremde Macht, gerichtet auf Staatsgeheimnisse · Landesverräterische Agententätigkeit: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat ist nicht in § 94 oder § 96 Abs. 1 mit Strafe bedroht · Straftat nach diesem Abschnitt begangen | 2 | 51 |
| `stgb-99-spy` | Der Täter übt für den Geheimdienst einer fremden Macht eine geheimdienstliche Tätigkeit aus. | Geheimdienstliche Tätigkeit für den Geheimdienst einer fremden Macht · Geheimdienstliche Agententätigkeit: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Die Tat ist nicht nach den §§ 94 bis 97b mit Strafe bedroht · Straftat nach diesem Abschnitt begangen | 0 | 53 |
| `stgb-99-ready` | Der Täter erklärt sich gegenüber dem Geheimdienst einer fremden Macht bereit. | Bereiterklärung gegenüber dem Geheimdienst einer fremden Macht · Geheimdienstliche Agententätigkeit: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Die Tat ist nicht nach den §§ 94 bis 97b mit Strafe bedroht · Straftat nach diesem Abschnitt begangen | 0 | 53 |
| `stgb-99-no-service` | Die Tätigkeit erfolgt nicht für einen Geheimdienst. | Die Tat ist nicht nach den §§ 94 bis 97b mit Strafe bedroht | 1 | 55 |
| `stgb-99-no-aim` | Die Tätigkeit ist nicht auf Mitteilung oder Lieferung gerichtet. | Die Tat ist nicht nach den §§ 94 bis 97b mit Strafe bedroht | 1 | 55 |
| `stgb-99-treason` | Die Tat ist bereits nach § 94 mit Strafe bedroht. | Geheimdienstliche Tätigkeit für den Geheimdienst einer fremden Macht | 5 | 51 |
| `stgb-99-minor` | Der Fall ist minder schwer. | Geheimdienstliche Tätigkeit für den Geheimdienst einer fremden Macht · Geheimdienstliche Agententätigkeit: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Die Tat ist nicht nach den §§ 94 bis 97b mit Strafe bedroht · Minder schwerer Fall der geheimdienstlichen Agententätigkeit: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Straftat nach diesem Abschnitt begangen | 0 | 52 |
| `stgb-99-regret` | Der Täter gibt auf und offenbart sein Wissen einer Dienststelle. | Geheimdienstliche Tätigkeit für den Geheimdienst einer fremden Macht · Geheimdienstliche Agententätigkeit: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Die Tat ist nicht nach den §§ 94 bis 97b mit Strafe bedroht · Milderung oder Absehen von Strafe möglich: Freiheitsstrafe von 1 Monat bis 10 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen oder Absehen von Strafe · Straftat nach diesem Abschnitt begangen | 0 | 52 |
| `stgb-99-coerced` | Der Geheimdienst hat den Täter gedrängt; er gibt auf und offenbart unverzüglich. | Geheimdienstliche Tätigkeit für den Geheimdienst einer fremden Macht · Geheimdienstliche Agententätigkeit: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Die Tat ist nicht nach den §§ 94 bis 97b mit Strafe bedroht · Nicht nach dieser Vorschrift zu bestrafen · Straftat nach diesem Abschnitt begangen | 0 | 52 |
| `stgb-99-not-coerced` | Der Täter wurde nicht gedrängt. | Geheimdienstliche Tätigkeit für den Geheimdienst einer fremden Macht · Geheimdienstliche Agententätigkeit: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Die Tat ist nicht nach den §§ 94 bis 97b mit Strafe bedroht · Straftat nach diesem Abschnitt begangen | 2 | 51 |
| `stgb-100-war` | Ein Deutscher mit Lebensgrundlage im Inland unterhält zu einer ausländischen Regierung Beziehungen, um einen Krieg herbeizuführen. | Deutscher mit Lebensgrundlage im Geltungsbereich · Absicht, einen Krieg oder ein bewaffnetes Unternehmen herbeizuführen · Beziehungen zu einer ausländischen Regierung, Vereinigung oder Einrichtung · Friedensgefährdende Beziehungen: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Straftat nach diesem Abschnitt begangen | 0 | 52 |
| `stgb-100-not-german` | Der Täter ist kein Deutscher. | Absicht, einen Krieg oder ein bewaffnetes Unternehmen herbeizuführen · Beziehungen zu einer ausländischen Regierung, Vereinigung oder Einrichtung | 5 | 50 |
| `stgb-100-abroad` | Der Täter hat seine Lebensgrundlage nicht im Inland. | Absicht, einen Krieg oder ein bewaffnetes Unternehmen herbeizuführen · Beziehungen zu einer ausländischen Regierung, Vereinigung oder Einrichtung | 5 | 50 |
| `stgb-100-no-purpose` | Dem Täter fehlt die Kriegsabsicht. | Deutscher mit Lebensgrundlage im Geltungsbereich · Beziehungen zu einer ausländischen Regierung, Vereinigung oder Einrichtung | 5 | 50 |
| `stgb-100-no-contact` | Der Täter kontaktiert keine Stelle außerhalb des Geltungsbereichs. | Deutscher mit Lebensgrundlage im Geltungsbereich · Absicht, einen Krieg oder ein bewaffnetes Unternehmen herbeizuführen | 5 | 50 |
| `stgb-100-no-relations` | Es kommt zu keinen Beziehungen. | Deutscher mit Lebensgrundlage im Geltungsbereich · Absicht, einen Krieg oder ein bewaffnetes Unternehmen herbeizuführen | 5 | 50 |
| `stgb-100-severe` | Die Tat ist ein besonders schwerer Fall. | Deutscher mit Lebensgrundlage im Geltungsbereich · Absicht, einen Krieg oder ein bewaffnetes Unternehmen herbeizuführen · Beziehungen zu einer ausländischen Regierung, Vereinigung oder Einrichtung · Friedensgefährdende Beziehungen: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Besonders schwerer Fall friedensgefährdender Beziehungen: lebenslange Freiheitsstrafe oder Freiheitsstrafe von 5 Jahren bis 15 Jahren · Straftat nach diesem Abschnitt begangen | 0 | 51 |
| `stgb-100-peril` | Die Tat führt eine schwere Gefahr für den Bestand der Bundesrepublik herbei. | Deutscher mit Lebensgrundlage im Geltungsbereich · Absicht, einen Krieg oder ein bewaffnetes Unternehmen herbeizuführen · Beziehungen zu einer ausländischen Regierung, Vereinigung oder Einrichtung · Friedensgefährdende Beziehungen: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Regelmäßig ein besonders schwerer Fall: schwere Gefahr für den Bestand · Straftat nach diesem Abschnitt begangen | 0 | 51 |
| `stgb-100-minor` | Der Fall ist minder schwer. | Deutscher mit Lebensgrundlage im Geltungsbereich · Absicht, einen Krieg oder ein bewaffnetes Unternehmen herbeizuführen · Beziehungen zu einer ausländischen Regierung, Vereinigung oder Einrichtung · Friedensgefährdende Beziehungen: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Minder schwerer Fall friedensgefährdender Beziehungen: Freiheitsstrafe von 1 Jahr bis 5 Jahren · Straftat nach diesem Abschnitt begangen | 0 | 51 |
| `stgb-100a-forgery` | Der Täter lässt wider besseres Wissen gefälschte Unterlagen an einen anderen gelangen, um eine fremde Macht zu täuschen. | Wissentlich gefälschte Gegenstände oder unwahre Behauptungen von Bedeutung · Gelangenlassen oder öffentliches Bekanntmachen · Absicht, eine fremde Macht zu täuschen · Gefahr eines schweren Nachteils · Landesverräterische Fälschung: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Straftat nach diesem Abschnitt begangen | 0 | 51 |
| `stgb-100a-honest` | Der Täter kennt die Fälschung nicht. | Gelangenlassen oder öffentliches Bekanntmachen · Absicht, eine fremde Macht zu täuschen · Gefahr eines schweren Nachteils | 2 | 52 |
| `stgb-100a-genuine` | Die Gegenstände sind echt. | Gelangenlassen oder öffentliches Bekanntmachen · Absicht, eine fremde Macht zu täuschen · Gefahr eines schweren Nachteils | 2 | 52 |
| `stgb-100a-trivial` | Die Gegenstände wären auch im Falle der Echtheit ohne Bedeutung. | Gelangenlassen oder öffentliches Bekanntmachen · Absicht, eine fremde Macht zu täuschen · Gefahr eines schweren Nachteils | 2 | 52 |
| `stgb-100a-no-passing` | Der Täter gibt die Gegenstände nicht weiter. | Wissentlich gefälschte Gegenstände oder unwahre Behauptungen von Bedeutung · Absicht, eine fremde Macht zu täuschen · Gefahr eines schweren Nachteils | 2 | 52 |
| `stgb-100a-no-deception` | Der Täter will keine fremde Macht täuschen. | Wissentlich gefälschte Gegenstände oder unwahre Behauptungen von Bedeutung · Gelangenlassen oder öffentliches Bekanntmachen · Gefahr eines schweren Nachteils | 2 | 52 |
| `stgb-100a-no-danger` | Es entsteht keine Gefahr eines schweren Nachteils. | Wissentlich gefälschte Gegenstände oder unwahre Behauptungen von Bedeutung · Gelangenlassen oder öffentliches Bekanntmachen · Absicht, eine fremde Macht zu täuschen | 2 | 52 |
| `stgb-100a-making` | Der Täter fälscht Gegenstände, um sie einer fremden Macht unterzuschieben und dadurch zu gefährden. | Herstellen oder Verschaffen von Fälschungen zur Täuschung: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Straftat nach diesem Abschnitt begangen | 0 | 55 |
| `stgb-100a-no-aim` | Der Täter will die Fälschung nicht weitergeben. | — | 1 | 56 |
| `stgb-100a-no-forging` | Der Täter fälscht und beschafft nichts. | — | 1 | 56 |
| `stgb-100a-attempt` | Der Täter setzt zur Weitergabe an; die Gefahr tritt nicht ein. | Wissentlich gefälschte Gegenstände oder unwahre Behauptungen von Bedeutung · Gelangenlassen oder öffentliches Bekanntmachen · Absicht, eine fremde Macht zu täuschen · Versuch ist strafbar | 2 | 51 |
| `stgb-100a-severe` | Die Fälschung ist ein besonders schwerer Fall. | Wissentlich gefälschte Gegenstände oder unwahre Behauptungen von Bedeutung · Gelangenlassen oder öffentliches Bekanntmachen · Absicht, eine fremde Macht zu täuschen · Gefahr eines schweren Nachteils · Landesverräterische Fälschung: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Besonders schwerer Fall der landesverräterischen Fälschung: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Straftat nach diesem Abschnitt begangen | 0 | 50 |
| `stgb-100a-gravest` | Die Tat bringt einen besonders schweren Nachteil. | Herstellen oder Verschaffen von Fälschungen zur Täuschung: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Regelmäßig ein besonders schwerer Fall: besonders schwerer Nachteil · Straftat nach diesem Abschnitt begangen | 0 | 54 |
| `stgb-101-side` | Der Täter wird wegen geheimdienstlicher Agententätigkeit zu acht Monaten verurteilt. | Geheimdienstliche Tätigkeit für den Geheimdienst einer fremden Macht · Geheimdienstliche Agententätigkeit: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Die Tat ist nicht nach den §§ 94 bis 97b mit Strafe bedroht · Voraussetzungen der Nebenfolgen liegen vor · Aberkennung der Amtsfähigkeit, der Wählbarkeit und des Stimmrechts (§ 45 Abs. 2 und 5) möglich · Straftat nach diesem Abschnitt begangen | 0 | 51 |
| `stgb-101-short` | Die Freiheitsstrafe beträgt weniger als sechs Monate. | Tätigkeit für eine fremde Macht, gerichtet auf Staatsgeheimnisse · Landesverräterische Agententätigkeit: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat ist nicht in § 94 oder § 96 Abs. 1 mit Strafe bedroht · Straftat nach diesem Abschnitt begangen | 4 | 49 |
| `stgb-101-other` | Verurteilt wird wegen einer vorsätzlichen Tat nach § 94. | Voraussetzungen der Nebenfolgen liegen vor · Aberkennung der Amtsfähigkeit, der Wählbarkeit und des Stimmrechts (§ 45 Abs. 2 und 5) möglich | 0 | 55 |
| `stgb-101-negligent` | Verurteilt wird wegen einer nicht vorsätzlichen Tat nach § 97. | Straftat nach diesem Abschnitt begangen | 0 | 56 |
| `stgb-101a-used` | Der Gegenstand diente zur Begehung der Tat. | Tätigkeit für eine fremde Macht, gerichtet auf Staatsgeheimnisse · Landesverräterische Agententätigkeit: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat ist nicht in § 94 oder § 96 Abs. 1 mit Strafe bedroht · Straftat nach diesem Abschnitt begangen · Tatprodukte, Tatmittel und Tatobjekte der Nummer 1 · Einziehung möglich | 0 | 51 |
| `stgb-101a-produced` | Der Gegenstand ist durch die Tat hervorgebracht worden. | Tätigkeit für eine fremde Macht, gerichtet auf Staatsgeheimnisse · Landesverräterische Agententätigkeit: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat ist nicht in § 94 oder § 96 Abs. 1 mit Strafe bedroht · Straftat nach diesem Abschnitt begangen · Tatprodukte, Tatmittel und Tatobjekte der Nummer 1 · Einziehung möglich | 0 | 51 |
| `stgb-101a-destined` | Der Gegenstand war zur Vorbereitung der Tat bestimmt. | Tätigkeit für eine fremde Macht, gerichtet auf Staatsgeheimnisse · Landesverräterische Agententätigkeit: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat ist nicht in § 94 oder § 96 Abs. 1 mit Strafe bedroht · Straftat nach diesem Abschnitt begangen · Tatprodukte, Tatmittel und Tatobjekte der Nummer 1 · Einziehung möglich | 0 | 51 |
| `stgb-101a-secret` | Der Gegenstand ist ein Staatsgeheimnis, auf das sich die Tat bezieht. | Tätigkeit für eine fremde Macht, gerichtet auf Staatsgeheimnisse · Landesverräterische Agententätigkeit: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat ist nicht in § 94 oder § 96 Abs. 1 mit Strafe bedroht · Straftat nach diesem Abschnitt begangen · Staatsgeheimnisse und Fälschungen, auf die sich die Tat bezieht · Einziehung möglich | 0 | 51 |
| `stgb-101a-forged` | Der Gegenstand ist eine Fälschung nach § 100a, auf die sich die Tat bezieht. | Wissentlich gefälschte Gegenstände oder unwahre Behauptungen von Bedeutung · Gelangenlassen oder öffentliches Bekanntmachen · Absicht, eine fremde Macht zu täuschen · Gefahr eines schweren Nachteils · Landesverräterische Fälschung: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Straftat nach diesem Abschnitt begangen · Staatsgeheimnisse und Fälschungen, auf die sich die Tat bezieht · Einziehung möglich | 0 | 49 |
| `stgb-101a-no-link` | Der Gegenstand ist ein Staatsgeheimnis, auf das sich die Tat nicht bezieht. | Tätigkeit für eine fremde Macht, gerichtet auf Staatsgeheimnisse · Landesverräterische Agententätigkeit: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat ist nicht in § 94 oder § 96 Abs. 1 mit Strafe bedroht · Straftat nach diesem Abschnitt begangen | 3 | 50 |
| `stgb-101a-third` | Der Gegenstand gehört einem Dritten. | Tätigkeit für eine fremde Macht, gerichtet auf Staatsgeheimnisse · Landesverräterische Agententätigkeit: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat ist nicht in § 94 oder § 96 Abs. 1 mit Strafe bedroht · Straftat nach diesem Abschnitt begangen · Tatprodukte, Tatmittel und Tatobjekte der Nummer 1 · Einziehung möglich · Einziehung auch bei einem Dritten nach § 74a möglich | 0 | 50 |
| `stgb-101a-necessary` | Die Einziehung des Staatsgeheimnisses ist zur Abwehr eines schweren Nachteils erforderlich. | Tätigkeit für eine fremde Macht, gerichtet auf Staatsgeheimnisse · Landesverräterische Agententätigkeit: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat ist nicht in § 94 oder § 96 Abs. 1 mit Strafe bedroht · Straftat nach diesem Abschnitt begangen · Staatsgeheimnisse und Fälschungen, auf die sich die Tat bezieht · Einziehung möglich · Einziehung auch ohne die Voraussetzungen des § 74 Abs. 3 Satz 1 und des § 74b | 0 | 50 |
| `stgb-101a-not-necessary` | Die Einziehung ist nicht erforderlich. | Tätigkeit für eine fremde Macht, gerichtet auf Staatsgeheimnisse · Landesverräterische Agententätigkeit: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat ist nicht in § 94 oder § 96 Abs. 1 mit Strafe bedroht · Straftat nach diesem Abschnitt begangen · Staatsgeheimnisse und Fälschungen, auf die sich die Tat bezieht · Einziehung möglich | 2 | 49 |
| `stgb-101a-no-fault` | Der Täter handelte ohne Schuld; die Einziehung ist erforderlich. | Staatsgeheimnisse und Fälschungen, auf die sich die Tat bezieht · Einziehung auch bei Handeln ohne Schuld | 0 | 55 |
| `stgb-101a-culpable` | Der Täter handelte schuldhaft. | Staatsgeheimnisse und Fälschungen, auf die sich die Tat bezieht | 1 | 55 |
| `stgb-101a-no-offence` | Es liegt keine Straftat dieses Abschnitts vor. | Tätigkeit für eine fremde Macht, gerichtet auf Staatsgeheimnisse · Die Tat ist nicht in § 94 oder § 96 Abs. 1 mit Strafe bedroht · Tatprodukte, Tatmittel und Tatobjekte der Nummer 1 | 26 | 28 |
| `stgb-102-head` | Der Täter greift ein ausländisches Staatsoberhaupt an, das sich amtlich im Inland aufhält. | Angriff auf Leib oder Leben eines ausländischen Staatsorgans oder Vertreters · Aufenthalt in amtlicher Eigenschaft im Inland · Angriff gegen Organe und Vertreter ausländischer Staaten: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 0 | 54 |
| `stgb-102-government` | Der Täter greift ein Mitglied einer ausländischen Regierung an. | Angriff auf Leib oder Leben eines ausländischen Staatsorgans oder Vertreters · Aufenthalt in amtlicher Eigenschaft im Inland · Angriff gegen Organe und Vertreter ausländischer Staaten: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 0 | 54 |
| `stgb-102-envoy` | Der Täter greift den beglaubigten Leiter einer ausländischen Vertretung an. | Angriff auf Leib oder Leben eines ausländischen Staatsorgans oder Vertreters · Aufenthalt in amtlicher Eigenschaft im Inland · Angriff gegen Organe und Vertreter ausländischer Staaten: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 0 | 54 |
| `stgb-102-private` | Das Opfer gehört keinem der geschützten Personenkreise an. | Aufenthalt in amtlicher Eigenschaft im Inland | 0 | 56 |
| `stgb-102-no-attack` | Es liegt kein Angriff auf Leib oder Leben vor. | Aufenthalt in amtlicher Eigenschaft im Inland | 5 | 51 |
| `stgb-102-private-stay` | Der Angegriffene hält sich nicht in amtlicher Eigenschaft im Inland auf. | Angriff auf Leib oder Leben eines ausländischen Staatsorgans oder Vertreters | 5 | 51 |
| `stgb-102-severe` | Der Angriff ist ein besonders schwerer Fall. | Angriff auf Leib oder Leben eines ausländischen Staatsorgans oder Vertreters · Aufenthalt in amtlicher Eigenschaft im Inland · Angriff gegen Organe und Vertreter ausländischer Staaten: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall des Angriffs: Freiheitsstrafe von 1 Jahr bis 15 Jahren | 0 | 53 |
| `stgb-102-side` | Der Täter wird zu sieben Monaten Freiheitsstrafe verurteilt. | Angriff auf Leib oder Leben eines ausländischen Staatsorgans oder Vertreters · Aufenthalt in amtlicher Eigenschaft im Inland · Angriff gegen Organe und Vertreter ausländischer Staaten: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Voraussetzungen der Nebenfolgen liegen vor · Aberkennung der Amtsfähigkeit, der Wählbarkeit und des Stimmrechts (§ 45 Abs. 2 und 5) möglich | 0 | 52 |
| `stgb-102-short` | Die Freiheitsstrafe beträgt weniger als sechs Monate. | Angriff auf Leib oder Leben eines ausländischen Staatsorgans oder Vertreters · Aufenthalt in amtlicher Eigenschaft im Inland · Angriff gegen Organe und Vertreter ausländischer Staaten: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 4 | 50 |
| `stgb-104-flag` | Der Täter entfernt eine öffentlich gezeigte Flagge eines ausländischen Staates. | Öffentlich gezeigte Flagge eines ausländischen Staates · Entfernen, Zerstören, Beschädigen oder Unkenntlichmachen · Verletzung von Flaggen und Hoheitszeichen ausländischer Staaten: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 0 | 54 |
| `stgb-104-emblem` | Der Täter beschädigt das Hoheitszeichen einer ausländischen Vertretung. | Öffentlich angebrachtes Hoheitszeichen eines ausländischen Staates · Entfernen, Zerstören, Beschädigen oder Unkenntlichmachen · Verletzung von Flaggen und Hoheitszeichen ausländischer Staaten: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 1 | 53 |
| `stgb-104-mischief` | Der Täter verübt beschimpfenden Unfug an der Flagge. | Öffentlich gezeigte Flagge eines ausländischen Staates · Beschimpfender Unfug an Flagge oder Hoheitszeichen · Verletzung von Flaggen und Hoheitszeichen ausländischer Staaten: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 1 | 53 |
| `stgb-104-no-object` | Die Flagge wird nicht öffentlich gezeigt und ist kein Hoheitszeichen. | Entfernen, Zerstören, Beschädigen oder Unkenntlichmachen | 1 | 55 |
| `stgb-104-no-act` | Der Täter lässt die Flagge unberührt. | Öffentlich gezeigte Flagge eines ausländischen Staates | 1 | 55 |
| `stgb-104-no-intent` | Der Täter handelt nicht vorsätzlich. | Öffentlich gezeigte Flagge eines ausländischen Staates · Entfernen, Zerstören, Beschädigen oder Unkenntlichmachen | 26 | 29 |
| `stgb-104-burning` | Der Täter verbrennt öffentlich eine ausländische Flagge und verunglimpft sie dadurch. | Öffentliches Zerstören oder Beschädigen einer Flagge mit Verunglimpfung: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 0 | 56 |
| `stgb-104-lookalike` | Die verbrannte Flagge ist einer ausländischen Flagge zum Verwechseln ähnlich. | Öffentliches Zerstören oder Beschädigen einer Flagge mit Verunglimpfung: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Zum Verwechseln ähnliche Flagge steht der Flagge gleich | 0 | 55 |
| `stgb-104-not-flag` | Der Gegenstand ist keine ausländische Flagge. | — | 0 | 57 |
| `stgb-104-private` | Die Flagge wird nicht öffentlich beschädigt. | — | 1 | 56 |
| `stgb-104-no-disparagement` | Die Beschädigung verunglimpft die Flagge nicht. | — | 1 | 56 |
| `stgb-104-attempt` | Der Täter setzt zum Entfernen der Flagge an. | Öffentlich gezeigte Flagge eines ausländischen Staates · Entfernen, Zerstören, Beschädigen oder Unkenntlichmachen · Verletzung von Flaggen und Hoheitszeichen ausländischer Staaten: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Versuch ist strafbar | 0 | 53 |
| `stgb-104a-prosecutable` | Es bestehen diplomatische Beziehungen und die ausländische Regierung verlangt die Strafverfolgung. | Angriff auf Leib oder Leben eines ausländischen Staatsorgans oder Vertreters · Aufenthalt in amtlicher Eigenschaft im Inland · Angriff gegen Organe und Vertreter ausländischer Staaten: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Verfolgung der Straftat nach diesem Abschnitt zulässig · Diplomatische Beziehungen zum anderen Staat · Strafverlangen der ausländischen Regierung | 0 | 51 |
| `stgb-104a-no-relations` | Es bestehen keine diplomatischen Beziehungen. | Angriff auf Leib oder Leben eines ausländischen Staatsorgans oder Vertreters · Aufenthalt in amtlicher Eigenschaft im Inland · Angriff gegen Organe und Vertreter ausländischer Staaten: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Strafverlangen der ausländischen Regierung | 2 | 51 |
| `stgb-104a-no-request` | Die ausländische Regierung hat kein Strafverlangen gestellt. | Angriff auf Leib oder Leben eines ausländischen Staatsorgans oder Vertreters · Aufenthalt in amtlicher Eigenschaft im Inland · Angriff gegen Organe und Vertreter ausländischer Staaten: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Diplomatische Beziehungen zum anderen Staat | 2 | 51 |
| `stgb-104a-no-offence` | Es liegt keine Straftat dieses Abschnitts vor. | Aufenthalt in amtlicher Eigenschaft im Inland · Diplomatische Beziehungen zum anderen Staat · Strafverlangen der ausländischen Regierung | 5 | 49 |
| `stgb-104a-flag` | Die Flaggenverletzung wird auf Strafverlangen verfolgt. | Öffentlich gezeigte Flagge eines ausländischen Staates · Entfernen, Zerstören, Beschädigen oder Unkenntlichmachen · Verletzung von Flaggen und Hoheitszeichen ausländischer Staaten: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Verfolgung der Straftat nach diesem Abschnitt zulässig · Diplomatische Beziehungen zum anderen Staat · Strafverlangen der ausländischen Regierung | 0 | 51 |

## Begriffe, Nebenfolgen und Einziehung sowie Landesverrat und Gefährdung der äußeren Sicherheit nach §§ 91a bis 97b StGB

[Quellenzuordnung](../sources/stgb-packages/state-protection-three.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/StateProtectionThree.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 91a | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 92 | 12 | 12 | 0 | 0 | als vollständig ausgewiesen |
| § 92a | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 92b | 5 | 5 | 0 | 0 | als vollständig ausgewiesen |
| § 93 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 94 | 10 | 10 | 0 | 0 | als vollständig ausgewiesen |
| § 95 | 7 | 7 | 0 | 0 | als vollständig ausgewiesen |
| § 96 | 5 | 5 | 0 | 0 | als vollständig ausgewiesen |
| § 97 | 5 | 5 | 0 | 0 | als vollständig ausgewiesen |
| § 97a | 3 | 3 | 0 | 0 | als vollständig ausgewiesen |
| § 97b | 8 | 8 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Modelliert sind §§ 91a, 92, 92a, 92b, 93, 94, 95, 96, 97, 97a und 97b StGB. In diesen Paragraphen ist kein Absatz, Satz und keine Nummer übersprungen; § 91b ist nicht Teil des geprüften Normstandes. Die §§ 98 ff. StGB sind in diesem Paket nicht enthalten.
- Vorsatz, die Tatsachen, aus denen sich ein Staatsgeheimnis ergibt (begrenzter Personenkreis, Geheimhaltungsbedürfnis, Verstoß gegen die freiheitliche demokratische Grundordnung oder gegen Rüstungsbeschränkungen), die Art der Weitergabe, die Absicht des § 94, die Gefahr eines schweren oder besonders schweren Nachteils, die amtliche Geheimhaltung, Leichtfertigkeit, die Vorstellungen des Täters nach § 97b, Dienststellung und Anrufung von Vorgesetzten oder Abgeordneten, der Ausnahmefall der Regelvermutung, die Ermächtigung, die Freiheitsstrafe von sechs Monaten, die Stellung des Gegenstands in § 92b sowie die Tat nach den §§ 84, 85 oder 87 sind Eingaben und werden nicht hergeleitet. Schuld wird nirgends geprüft.
- Strafrahmen stehen nur als Text im Befund (Mitigation.Range). Die lebenslange Freiheitsstrafe der besonders schweren Fälle des § 94 Abs. 2 ist im Text als Zusatz zum zeitigen Rahmen von fünf bis fünfzehn Jahren geführt. § 97a Satz 1 ist mit dem Rahmen des § 94 Abs. 1 geführt; die entsprechende Anwendung des § 94 Abs. 2 ist nicht gesondert modelliert. Der Versuch ist nur dort modelliert, wo das Gesetz ihn ausdrücklich für strafbar erklärt (§ 95 Abs. 2, § 96 Abs. 2 Satz 2); er verlangt Vorsatz und unmittelbares Ansetzen, in § 95 zusätzlich Geheimnis, amtliche Geheimhaltung, Weitergabe und die Abgrenzung zu § 94.
- § 92a und § 92b sind Kann-Vorschriften: Der Befund stellt nur fest, dass die Voraussetzungen vorliegen, nicht die Ermessensausübung. § 92b Satz 2 (§ 74a) ist nur als Hinweis auf die Einziehung bei einem Dritten geführt; die Voraussetzungen des § 74a werden nicht geprüft. Die Begriffsbestimmungen des § 92 sind als Definitionsbefunde ohne Strafrahmen geführt; die Nummern des Absatzes 2 stehen jeweils als Eingabe, dass der Gegenstand der bezeichnete Verfassungsgrundsatz ist.
- Staatsgeheimnis ist nur, was die Voraussetzungen des § 93 Abs. 1 erfüllt und nicht nach Absatz 2 ausgeschlossen ist. Das Verhältnis des § 95 zu § 94 ist als Subsidiarität geführt: Der Befund ist nur festgestellt, wenn § 94 nicht erfüllt ist. Besonders schwere Fälle sind Eingabe; die Regelbeispiele des § 94 Abs. 2 Satz 2 (und über § 95 Abs. 3 Satz 2 auch dort) sind eigene Befunde, die nur Tat und Beispiel voraussetzen. Für § 97 Abs. 1 und 2 ist die Vorsatz-Fahrlässigkeits-Kombination als vorsätzliches (Abs. 1) beziehungsweise leichtfertiges (Abs. 2) Gelangenlassen mit fahrlässig verursachter Gefahr gelesen; die Ermächtigung der Bundesregierung ist Verfolgungsvoraussetzung und gehört nicht zur Strafandrohung.
- § 97b Abs. 1 ist so gelesen: Die Tat der §§ 94 bis 97 wird trotz irriger Annahme eines illegalen Geheimnisses bestraft, wenn eine der drei Nummern erfüllt ist oder die Regelvermutung des Satzes 2 (keine vorherige Anrufung eines Mitglieds des Bundestages, kein Ausnahmefall) greift. § 97b Abs. 2 ist als zusätzlicher Bestrafungsgrund für Amtsträger, Soldaten der Bundeswehr, besonders Verpflichtete und nach § 353b Abs. 2 Verpflichtete geführt, die den Vorgesetzten nicht angerufen haben; die dienstliche Anvertrauung oder Zugänglichkeit ist Eingabe.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-91a-domestic` | Der Täter begeht eine Tat nach § 87 durch eine im Inland ausgeübte Tätigkeit. | Die §§ 84, 85 und 87 gelten für die Tat, weil sie durch eine inländische Tätigkeit begangen wurde · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 55 | 0 |
| `stgb-91a-abroad` | Die Tätigkeit wird nur im Ausland ausgeübt. | Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 56 | 0 |
| `stgb-92-independence` | Eine Handlung hebt die Freiheit der Bundesrepublik von fremder Botmäßigkeit auf. | Beeinträchtigung des Bestands der Bundesrepublik · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 55 | 0 |
| `stgb-92-unity` | Eine Handlung beseitigt die staatliche Einheit der Bundesrepublik. | Beeinträchtigung des Bestands der Bundesrepublik · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 55 | 0 |
| `stgb-92-territory` | Eine Handlung trennt ein zur Bundesrepublik gehörendes Gebiet ab. | Beeinträchtigung des Bestands der Bundesrepublik · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 55 | 0 |
| `stgb-92-no-impairment` | Keine der Handlungen beeinträchtigt den Bestand der Bundesrepublik. | Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 56 | 0 |
| `stgb-92-elections` | Der Gegenstand ist das Recht des Volkes, in Wahlen und Abstimmungen die Staatsgewalt auszuüben. | Verfassungsgrundsatz im Sinne dieses Gesetzes · Volkssouveränität und allgemeine, freie, geheime Wahl · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 54 | 0 |
| `stgb-92-binding` | Der Gegenstand ist die Bindung der Staatsgewalt an Gesetz und Recht. | Verfassungsgrundsatz im Sinne dieses Gesetzes · Bindung von Gesetzgebung, vollziehender Gewalt und Rechtsprechung · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 54 | 0 |
| `stgb-92-opposition` | Der Gegenstand ist das Recht auf parlamentarische Opposition. | Verfassungsgrundsatz im Sinne dieses Gesetzes · Parlamentarische Opposition · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 54 | 0 |
| `stgb-92-removable` | Der Gegenstand ist die Ablösbarkeit der Regierung. | Verfassungsgrundsatz im Sinne dieses Gesetzes · Ablösbarkeit und Verantwortlichkeit der Regierung · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 54 | 0 |
| `stgb-92-courts` | Der Gegenstand ist die Unabhängigkeit der Gerichte. | Verfassungsgrundsatz im Sinne dieses Gesetzes · Unabhängigkeit der Gerichte · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 54 | 0 |
| `stgb-92-tyranny` | Der Gegenstand ist der Ausschluß jeder Gewalt- und Willkürherrschaft. | Verfassungsgrundsatz im Sinne dieses Gesetzes · Ausschluß jeder Gewalt- und Willkürherrschaft · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 54 | 0 |
| `stgb-92-no-principle` | Der Gegenstand ist kein Verfassungsgrundsatz. | Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 56 | 0 |
| `stgb-92-efforts-existence` | Die Träger arbeiten darauf hin, den Bestand der Bundesrepublik zu beeinträchtigen. | Bestrebungen im Sinne dieses Gesetzes · Bestrebungen gegen den Bestand der Bundesrepublik · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 54 | 0 |
| `stgb-92-efforts-external` | Die Träger arbeiten darauf hin, die äußere Sicherheit zu beeinträchtigen. | Bestrebungen im Sinne dieses Gesetzes · Bestrebungen gegen die Sicherheit der Bundesrepublik · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 54 | 0 |
| `stgb-92-efforts-internal` | Die Träger arbeiten darauf hin, die innere Sicherheit zu beeinträchtigen. | Bestrebungen im Sinne dieses Gesetzes · Bestrebungen gegen die Sicherheit der Bundesrepublik · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 54 | 0 |
| `stgb-92-efforts-principle` | Die Träger arbeiten darauf hin, einen Verfassungsgrundsatz zu untergraben. | Bestrebungen im Sinne dieses Gesetzes · Bestrebungen gegen Verfassungsgrundsätze · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 54 | 0 |
| `stgb-92-no-efforts` | Die Träger arbeiten nicht darauf hin, die Sicherheit zu beeinträchtigen. | Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 56 | 0 |
| `stgb-92-no-principle-attack` | Die Träger greifen keinen Verfassungsgrundsatz an. | Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 56 | 0 |
| `stgb-92a-side` | Der Täter wird wegen einer Straftat dieses Abschnitts zu sieben Monaten Freiheitsstrafe verurteilt. | Voraussetzungen der Nebenfolgen liegen vor · Aberkennung der Amtsfähigkeit, der Wählbarkeit und des Stimmrechts (§ 45 Abs. 2 und 5) möglich · Straftat nach diesem Abschnitt begangen · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 53 | 0 |
| `stgb-92a-short` | Die Freiheitsstrafe beträgt weniger als sechs Monate. | Straftat nach diesem Abschnitt begangen · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 55 | 0 |
| `stgb-92a-other` | Die Verurteilung betrifft keine Straftat dieses Abschnitts. | Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 56 | 0 |
| `stgb-92b-used` | Der Täter gebrauchte den Gegenstand zur Begehung der Tat. | Straftat nach diesem Abschnitt begangen · Tatprodukte, Tatmittel und Tatobjekte der Nummer 1 · Einziehung möglich · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 53 | 0 |
| `stgb-92b-produced` | Der Gegenstand ist durch die Tat hervorgebracht worden. | Straftat nach diesem Abschnitt begangen · Tatprodukte, Tatmittel und Tatobjekte der Nummer 1 · Einziehung möglich · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 53 | 0 |
| `stgb-92b-destined` | Der Gegenstand war zur Vorbereitung der Tat bestimmt. | Straftat nach diesem Abschnitt begangen · Tatprodukte, Tatmittel und Tatobjekte der Nummer 1 · Einziehung möglich · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 53 | 0 |
| `stgb-92b-related` | Der Gegenstand ist Bezugsobjekt einer Tat nach § 86a. | Straftat nach diesem Abschnitt begangen · Beziehungsgegenstände der Nummer 2 · Einziehung möglich · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 53 | 0 |
| `stgb-92b-third` | Der Gegenstand gehört einem Dritten. | Straftat nach diesem Abschnitt begangen · Tatprodukte, Tatmittel und Tatobjekte der Nummer 1 · Einziehung möglich · Einziehung auch bei einem Dritten nach § 74a möglich · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 52 | 0 |
| `stgb-92b-no-link` | Der Gegenstand hat keine Beziehung zur Tat. | Straftat nach diesem Abschnitt begangen · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 55 | 0 |
| `stgb-92b-no-offence` | Es wurde keine Straftat dieses Abschnitts begangen. | Tatprodukte, Tatmittel und Tatobjekte der Nummer 1 · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 55 | 0 |
| `stgb-93-secret` | Eine nur wenigen zugängliche Tatsache muss vor einer fremden Macht geheimgehalten werden. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 54 | 0 |
| `stgb-93-open` | Die Tatsache ist allgemein zugänglich. | Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 56 | 0 |
| `stgb-93-no-need` | Die Geheimhaltung ist zur Abwehr eines schweren Nachteils nicht erforderlich. | Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 56 | 0 |
| `stgb-93-no-fact` | Es fehlt eine Tatsache, ein Gegenstand oder eine Erkenntnis. | Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 56 | 0 |
| `stgb-93-order` | Die Tatsache verstößt gegen die freiheitliche demokratische Grundordnung. | Verstoß gegen die freiheitliche demokratische Grundordnung oder Rüstungsbeschränkungen: kein Staatsgeheimnis · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 55 | 0 |
| `stgb-93-arms` | Die Tatsache verstößt unter Geheimhaltung gegenüber den Vertragspartnern gegen Rüstungsbeschränkungen. | Verstoß gegen die freiheitliche demokratische Grundordnung oder Rüstungsbeschränkungen: kein Staatsgeheimnis · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 55 | 0 |
| `stgb-93-arms-known` | Der Verstoß gegen Rüstungsbeschränkungen ist den Vertragspartnern bekannt. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 54 | 0 |
| `stgb-94-foreign` | Der Täter teilt einer fremden Macht ein Staatsgeheimnis mit, um die Bundesrepublik zu benachteiligen. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Mitteilen an eine fremde Macht oder ihren Mittelsmann · Absicht, die Bundesrepublik zu benachteiligen oder eine fremde Macht zu begünstigen · Gefahr eines schweren Nachteils für die äußere Sicherheit · Landesverrat: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 50 | 0 |
| `stgb-94-public` | Der Täter macht ein Staatsgeheimnis öffentlich bekannt, um eine fremde Macht zu begünstigen. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Gelangenlassen an einen Unbefugten oder öffentliches Bekanntmachen · Absicht, die Bundesrepublik zu benachteiligen oder eine fremde Macht zu begünstigen · Gefahr eines schweren Nachteils für die äußere Sicherheit · Landesverrat: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 50 | 0 |
| `stgb-94-no-secret` | Die mitgeteilte Tatsache ist kein Staatsgeheimnis. | Mitteilen an eine fremde Macht oder ihren Mittelsmann · Absicht, die Bundesrepublik zu benachteiligen oder eine fremde Macht zu begünstigen · Gefahr eines schweren Nachteils für die äußere Sicherheit · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 52 | 0 |
| `stgb-94-illegal` | Die mitgeteilte Tatsache verstößt gegen die freiheitliche demokratische Grundordnung. | Verstoß gegen die freiheitliche demokratische Grundordnung oder Rüstungsbeschränkungen: kein Staatsgeheimnis · Mitteilen an eine fremde Macht oder ihren Mittelsmann · Absicht, die Bundesrepublik zu benachteiligen oder eine fremde Macht zu begünstigen · Gefahr eines schweren Nachteils für die äußere Sicherheit · Tat ist nicht nach § 94 mit Strafe bedroht · Mitteilen eines illegalen Geheimnisses an eine fremde Macht · Verrat illegaler Geheimnisse, bestraft wie Landesverrat: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 49 | 0 |
| `stgb-94-no-disclosure` | Der Täter gibt das Geheimnis nicht weiter. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Absicht, die Bundesrepublik zu benachteiligen oder eine fremde Macht zu begünstigen · Gefahr eines schweren Nachteils für die äußere Sicherheit · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 51 | 0 |
| `stgb-94-no-purpose` | Dem Täter fehlt die Absicht zu benachteiligen oder zu begünstigen. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Mitteilen an eine fremde Macht oder ihren Mittelsmann · Gefahr eines schweren Nachteils für die äußere Sicherheit · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 51 | 0 |
| `stgb-94-no-danger` | Es entsteht keine Gefahr eines schweren Nachteils. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Mitteilen an eine fremde Macht oder ihren Mittelsmann · Absicht, die Bundesrepublik zu benachteiligen oder eine fremde Macht zu begünstigen · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 52 | 0 |
| `stgb-94-no-intent` | Der Täter handelt nicht vorsätzlich. | Staatsgeheimnis · Mitteilen an eine fremde Macht oder ihren Mittelsmann · Absicht, die Bundesrepublik zu benachteiligen oder eine fremde Macht zu begünstigen · Gefahr eines schweren Nachteils für die äußere Sicherheit · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 51 | 0 |
| `stgb-94-severe` | Der Täter begeht den Landesverrat in einem besonders schweren Fall. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Mitteilen an eine fremde Macht oder ihren Mittelsmann · Absicht, die Bundesrepublik zu benachteiligen oder eine fremde Macht zu begünstigen · Gefahr eines schweren Nachteils für die äußere Sicherheit · Landesverrat: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Besonders schwerer Fall des Landesverrats: lebenslange Freiheitsstrafe oder Freiheitsstrafe von 5 Jahren bis 15 Jahren · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 49 | 0 |
| `stgb-94-abuse` | Der Täter missbraucht seine verantwortliche Stellung als Geheimnisträger. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Mitteilen an eine fremde Macht oder ihren Mittelsmann · Absicht, die Bundesrepublik zu benachteiligen oder eine fremde Macht zu begünstigen · Gefahr eines schweren Nachteils für die äußere Sicherheit · Landesverrat: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Regelmäßig ein besonders schwerer Fall · Missbrauch einer verantwortlichen Stellung · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 48 | 0 |
| `stgb-94-gravest` | Die Tat bringt die Gefahr eines besonders schweren Nachteils. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Mitteilen an eine fremde Macht oder ihren Mittelsmann · Absicht, die Bundesrepublik zu benachteiligen oder eine fremde Macht zu begünstigen · Gefahr eines schweren Nachteils für die äußere Sicherheit · Landesverrat: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Regelmäßig ein besonders schwerer Fall · Gefahr eines besonders schweren Nachteils · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 48 | 0 |
| `stgb-94-abuse-no-treason` | Der Täter missbraucht eine Stellung, verrät aber nichts. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Mitteilen an eine fremde Macht oder ihren Mittelsmann · Absicht, die Bundesrepublik zu benachteiligen oder eine fremde Macht zu begünstigen · Missbrauch einer verantwortlichen Stellung · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 51 | 0 |
| `stgb-95-reveal` | Der Täter lässt ein amtlich geheimgehaltenes Staatsgeheimnis an einen Unbefugten gelangen. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Gelangenlassen an einen Unbefugten oder öffentliches Bekanntmachen · Gefahr eines schweren Nachteils für die äußere Sicherheit · Offenbaren eines amtlich geheimgehaltenen Staatsgeheimnisses · Offenbaren von Staatsgeheimnissen: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 49 | 0 |
| `stgb-95-not-official` | Das Geheimnis wird nicht amtlich geheimgehalten. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Gelangenlassen an einen Unbefugten oder öffentliches Bekanntmachen · Gefahr eines schweren Nachteils für die äußere Sicherheit · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 51 | 0 |
| `stgb-95-no-reach` | Das Geheimnis gelangt nicht an einen Unbefugten. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Gefahr eines schweren Nachteils für die äußere Sicherheit · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 52 | 0 |
| `stgb-95-no-danger` | Es entsteht keine Gefahr eines schweren Nachteils. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Gelangenlassen an einen Unbefugten oder öffentliches Bekanntmachen · Offenbaren eines amtlich geheimgehaltenen Staatsgeheimnisses · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 52 | 0 |
| `stgb-95-treason-instead` | Die Tat ist bereits als Landesverrat strafbar. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Mitteilen an eine fremde Macht oder ihren Mittelsmann · Gelangenlassen an einen Unbefugten oder öffentliches Bekanntmachen · Absicht, die Bundesrepublik zu benachteiligen oder eine fremde Macht zu begünstigen · Gefahr eines schweren Nachteils für die äußere Sicherheit · Landesverrat: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Offenbaren eines amtlich geheimgehaltenen Staatsgeheimnisses · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 48 | 0 |
| `stgb-95-attempt` | Der Täter setzt zum Offenbaren an, die Gefahr tritt nicht ein. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Gelangenlassen an einen Unbefugten oder öffentliches Bekanntmachen · Offenbaren eines amtlich geheimgehaltenen Staatsgeheimnisses · Tat ist nicht nach § 94 mit Strafe bedroht · Versuch ist strafbar · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 51 | 0 |
| `stgb-95-severe` | Das Offenbaren ist ein besonders schwerer Fall. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Gelangenlassen an einen Unbefugten oder öffentliches Bekanntmachen · Gefahr eines schweren Nachteils für die äußere Sicherheit · Offenbaren eines amtlich geheimgehaltenen Staatsgeheimnisses · Offenbaren von Staatsgeheimnissen: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Tat ist nicht nach § 94 mit Strafe bedroht · Besonders schwerer Fall des Offenbarens: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 48 | 0 |
| `stgb-95-abuse` | Der Täter missbraucht beim Offenbaren seine verantwortliche Stellung. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Gelangenlassen an einen Unbefugten oder öffentliches Bekanntmachen · Gefahr eines schweren Nachteils für die äußere Sicherheit · Missbrauch einer verantwortlichen Stellung · Offenbaren eines amtlich geheimgehaltenen Staatsgeheimnisses · Offenbaren von Staatsgeheimnissen: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Tat ist nicht nach § 94 mit Strafe bedroht · Regelmäßig ein besonders schwerer Fall nach § 94 Abs. 2 Satz 2 · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 47 | 0 |
| `stgb-96-spy` | Der Täter verschafft sich ein Staatsgeheimnis, um es zu verraten. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Tat ist nicht nach § 94 mit Strafe bedroht · Verschaffen eines Staatsgeheimnisses, um es zu verraten · Landesverräterische Ausspähung: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 52 | 0 |
| `stgb-96-no-purpose` | Der Täter verschafft sich das Geheimnis ohne Verratsabsicht. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 54 | 0 |
| `stgb-96-no-obtaining` | Der Täter verschafft sich das Geheimnis nicht. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 54 | 0 |
| `stgb-96-scout` | Der Täter verschafft sich ein amtlich geheimgehaltenes Staatsgeheimnis, um es zu offenbaren. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Tat ist nicht nach § 94 mit Strafe bedroht · Verschaffen eines amtlich geheimgehaltenen Staatsgeheimnisses, um es zu offenbaren · Auskundschaften von Staatsgeheimnissen: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 52 | 0 |
| `stgb-96-not-official` | Das Geheimnis wird nicht amtlich geheimgehalten. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 54 | 0 |
| `stgb-96-no-reveal` | Der Täter will das Geheimnis nicht offenbaren. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 54 | 0 |
| `stgb-96-attempt` | Der Täter setzt zum Verschaffen unmittelbar an. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Tat ist nicht nach § 94 mit Strafe bedroht · Versuch ist strafbar · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 53 | 0 |
| `stgb-97-careless` | Der Täter lässt ein amtlich geheimgehaltenes Staatsgeheimnis gelangen und gefährdet dadurch fahrlässig die Sicherheit. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Gelangenlassen an einen Unbefugten oder öffentliches Bekanntmachen · Offenbaren eines amtlich geheimgehaltenen Staatsgeheimnisses · Tat ist nicht nach § 94 mit Strafe bedroht · Gelangenlassen eines amtlich geheimgehaltenen Staatsgeheimnisses mit fahrlässiger Gefährdung · Preisgabe von Staatsgeheimnissen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 50 | 0 |
| `stgb-97-no-danger` | Die Gefahr wird nicht verursacht. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Gelangenlassen an einen Unbefugten oder öffentliches Bekanntmachen · Offenbaren eines amtlich geheimgehaltenen Staatsgeheimnisses · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 52 | 0 |
| `stgb-97-not-official` | Das Geheimnis wird nicht amtlich geheimgehalten. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Gelangenlassen an einen Unbefugten oder öffentliches Bekanntmachen · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 53 | 0 |
| `stgb-97-keeper` | Der Geheimnisträger lässt das Geheimnis leichtfertig gelangen. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Tat ist nicht nach § 94 mit Strafe bedroht · Leichtfertiges Gelangenlassen durch den Geheimnisträger mit fahrlässiger Gefährdung · Leichtfertige Preisgabe von Staatsgeheimnissen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 52 | 0 |
| `stgb-97-no-office` | Das Geheimnis war dem Täter nicht kraft Amtes zugänglich. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 54 | 0 |
| `stgb-97-not-gross` | Der Täter handelt nicht leichtfertig. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 54 | 0 |
| `stgb-97-authorised` | Die Bundesregierung hat die Ermächtigung zur Verfolgung erteilt. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Tat ist nicht nach § 94 mit Strafe bedroht · Leichtfertiges Gelangenlassen durch den Geheimnisträger mit fahrlässiger Gefährdung · Leichtfertige Preisgabe von Staatsgeheimnissen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Verfolgung nur mit Ermächtigung der Bundesregierung · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 51 | 0 |
| `stgb-97a-leak` | Der Täter teilt einer fremden Macht ein illegales Geheimnis mit. | Verstoß gegen die freiheitliche demokratische Grundordnung oder Rüstungsbeschränkungen: kein Staatsgeheimnis · Mitteilen an eine fremde Macht oder ihren Mittelsmann · Gefahr eines schweren Nachteils für die äußere Sicherheit · Tat ist nicht nach § 94 mit Strafe bedroht · Mitteilen eines illegalen Geheimnisses an eine fremde Macht · Verrat illegaler Geheimnisse, bestraft wie Landesverrat: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 50 | 0 |
| `stgb-97a-legal` | Das mitgeteilte Geheimnis ist ein Staatsgeheimnis. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Mitteilen an eine fremde Macht oder ihren Mittelsmann · Gefahr eines schweren Nachteils für die äußere Sicherheit · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 51 | 0 |
| `stgb-97a-no-foreign` | Das Geheimnis wird nicht an eine fremde Macht mitgeteilt. | Verstoß gegen die freiheitliche demokratische Grundordnung oder Rüstungsbeschränkungen: kein Staatsgeheimnis · Gefahr eines schweren Nachteils für die äußere Sicherheit · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 53 | 0 |
| `stgb-97a-no-danger` | Es entsteht keine Gefahr. | Verstoß gegen die freiheitliche demokratische Grundordnung oder Rüstungsbeschränkungen: kein Staatsgeheimnis · Mitteilen an eine fremde Macht oder ihren Mittelsmann · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 54 | 0 |
| `stgb-97a-buy` | Der Täter verschafft sich ein illegales Geheimnis, um es einer fremden Macht mitzuteilen. | Verstoß gegen die freiheitliche demokratische Grundordnung oder Rüstungsbeschränkungen: kein Staatsgeheimnis · Tat ist nicht nach § 94 mit Strafe bedroht · Verschaffen eines illegalen Geheimnisses, um es einer fremden Macht mitzuteilen: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 54 | 0 |
| `stgb-97a-no-plan` | Der Täter will das Geheimnis nicht weitergeben. | Verstoß gegen die freiheitliche demokratische Grundordnung oder Rüstungsbeschränkungen: kein Staatsgeheimnis · Tat ist nicht nach § 94 mit Strafe bedroht · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 55 | 0 |
| `stgb-97b-careless-mistake` | Der Täter irrt über die Illegalität, der Irrtum ist nicht vorzuwerfen, er handelt aber ohne Abhilfeabsicht. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Mitteilen an eine fremde Macht oder ihren Mittelsmann · Absicht, die Bundesrepublik zu benachteiligen oder eine fremde Macht zu begünstigen · Gefahr eines schweren Nachteils für die äußere Sicherheit · Landesverrat: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Tat der §§ 94 bis 97 in irriger Annahme eines illegalen Geheimnisses · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Bestrafung nach den §§ 94 bis 97 · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 48 | 0 |
| `stgb-97b-blamable` | Der Irrtum ist dem Täter vorzuwerfen. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Mitteilen an eine fremde Macht oder ihren Mittelsmann · Absicht, die Bundesrepublik zu benachteiligen oder eine fremde Macht zu begünstigen · Gefahr eines schweren Nachteils für die äußere Sicherheit · Landesverrat: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Tat der §§ 94 bis 97 in irriger Annahme eines illegalen Geheimnisses · Der Irrtum ist vorzuwerfen · Bestrafung nach den §§ 94 bis 97 | 50 | 0 |
| `stgb-97b-excused` | Der Täter wollte den vermeintlichen Verstoß abstellen, handelte angemessen und rief zuvor einen Abgeordneten an. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Mitteilen an eine fremde Macht oder ihren Mittelsmann · Absicht, die Bundesrepublik zu benachteiligen oder eine fremde Macht zu begünstigen · Gefahr eines schweren Nachteils für die äußere Sicherheit · Landesverrat: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Tat der §§ 94 bis 97 in irriger Annahme eines illegalen Geheimnisses | 52 | 0 |
| `stgb-97b-no-counter` | Der Täter wollte dem vermeintlichen Verstoß nicht entgegenwirken. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Mitteilen an eine fremde Macht oder ihren Mittelsmann · Absicht, die Bundesrepublik zu benachteiligen oder eine fremde Macht zu begünstigen · Gefahr eines schweren Nachteils für die äußere Sicherheit · Landesverrat: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Tat der §§ 94 bis 97 in irriger Annahme eines illegalen Geheimnisses · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Bestrafung nach den §§ 94 bis 97 | 50 | 0 |
| `stgb-97b-inappropriate` | Die Tat war kein angemessenes Mittel. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Mitteilen an eine fremde Macht oder ihren Mittelsmann · Absicht, die Bundesrepublik zu benachteiligen oder eine fremde Macht zu begünstigen · Gefahr eines schweren Nachteils für die äußere Sicherheit · Landesverrat: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Tat der §§ 94 bis 97 in irriger Annahme eines illegalen Geheimnisses · Kein angemessenes Mittel zu diesem Zweck · Bestrafung nach den §§ 94 bis 97 | 50 | 0 |
| `stgb-97b-no-member` | Der Täter rief zuvor kein Mitglied des Bundestages an. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Mitteilen an eine fremde Macht oder ihren Mittelsmann · Absicht, die Bundesrepublik zu benachteiligen oder eine fremde Macht zu begünstigen · Gefahr eines schweren Nachteils für die äußere Sicherheit · Landesverrat: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Tat der §§ 94 bis 97 in irriger Annahme eines illegalen Geheimnisses · Bestrafung nach den §§ 94 bis 97 · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 50 | 0 |
| `stgb-97b-exception` | Trotz fehlender Anrufung liegt ein Ausnahmefall vor. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Mitteilen an eine fremde Macht oder ihren Mittelsmann · Absicht, die Bundesrepublik zu benachteiligen oder eine fremde Macht zu begünstigen · Gefahr eines schweren Nachteils für die äußere Sicherheit · Landesverrat: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Tat der §§ 94 bis 97 in irriger Annahme eines illegalen Geheimnisses | 52 | 0 |
| `stgb-97b-no-mistake` | Der Täter irrt nicht. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Mitteilen an eine fremde Macht oder ihren Mittelsmann · Absicht, die Bundesrepublik zu benachteiligen oder eine fremde Macht zu begünstigen · Gefahr eines schweren Nachteils für die äußere Sicherheit · Landesverrat: Freiheitsstrafe von 1 Jahr bis 15 Jahren | 53 | 0 |
| `stgb-97b-official` | Der Amtsträger rief seinen Dienstvorgesetzten nicht an. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Mitteilen an eine fremde Macht oder ihren Mittelsmann · Absicht, die Bundesrepublik zu benachteiligen oder eine fremde Macht zu begünstigen · Gefahr eines schweren Nachteils für die äußere Sicherheit · Landesverrat: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Tat der §§ 94 bis 97 in irriger Annahme eines illegalen Geheimnisses · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Bestrafung nach den §§ 94 bis 97 · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages · Amtsträger oder Soldat ohne vorherige Anrufung des Vorgesetzten bestraft | 47 | 0 |
| `stgb-97b-soldier` | Der Soldat rief seinen Disziplinarvorgesetzten nicht an. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Mitteilen an eine fremde Macht oder ihren Mittelsmann · Absicht, die Bundesrepublik zu benachteiligen oder eine fremde Macht zu begünstigen · Gefahr eines schweren Nachteils für die äußere Sicherheit · Landesverrat: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Tat der §§ 94 bis 97 in irriger Annahme eines illegalen Geheimnisses · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Bestrafung nach den §§ 94 bis 97 · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages · Amtsträger oder Soldat ohne vorherige Anrufung des Vorgesetzten bestraft | 47 | 0 |
| `stgb-97b-superior-asked` | Der Amtsträger hat zuvor seinen Dienstvorgesetzten angerufen. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Mitteilen an eine fremde Macht oder ihren Mittelsmann · Absicht, die Bundesrepublik zu benachteiligen oder eine fremde Macht zu begünstigen · Gefahr eines schweren Nachteils für die äußere Sicherheit · Landesverrat: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Tat der §§ 94 bis 97 in irriger Annahme eines illegalen Geheimnisses · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Bestrafung nach den §§ 94 bis 97 · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 48 | 0 |
| `stgb-97b-not-entrusted` | Das Geheimnis war dem Täter nicht dienstlich anvertraut. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Mitteilen an eine fremde Macht oder ihren Mittelsmann · Absicht, die Bundesrepublik zu benachteiligen oder eine fremde Macht zu begünstigen · Gefahr eines schweren Nachteils für die äußere Sicherheit · Landesverrat: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Tat der §§ 94 bis 97 in irriger Annahme eines illegalen Geheimnisses · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Bestrafung nach den §§ 94 bis 97 · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 48 | 0 |
| `stgb-97b-duty-bound` | Ein besonders Verpflichteter rief seinen Vorgesetzten nicht an. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Mitteilen an eine fremde Macht oder ihren Mittelsmann · Absicht, die Bundesrepublik zu benachteiligen oder eine fremde Macht zu begünstigen · Gefahr eines schweren Nachteils für die äußere Sicherheit · Landesverrat: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Tat der §§ 94 bis 97 in irriger Annahme eines illegalen Geheimnisses · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Bestrafung nach den §§ 94 bis 97 · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages · Besonders Verpflichtete ohne vorherige Anrufung des Vorgesetzten bestraft | 47 | 0 |
| `stgb-97b-353b` | Ein nach § 353b Abs. 2 Verpflichteter rief seinen Vorgesetzten nicht an. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Mitteilen an eine fremde Macht oder ihren Mittelsmann · Absicht, die Bundesrepublik zu benachteiligen oder eine fremde Macht zu begünstigen · Gefahr eines schweren Nachteils für die äußere Sicherheit · Landesverrat: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Tat der §§ 94 bis 97 in irriger Annahme eines illegalen Geheimnisses · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Bestrafung nach den §§ 94 bis 97 · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages · Besonders Verpflichtete ohne vorherige Anrufung des Vorgesetzten bestraft | 47 | 0 |
| `stgb-97b-no-status` | Der Täter ist weder Amtsträger noch Soldat noch besonders verpflichtet. | Staatsgeheimnis · Verfügung über ein Staatsgeheimnis · Mitteilen an eine fremde Macht oder ihren Mittelsmann · Absicht, die Bundesrepublik zu benachteiligen oder eine fremde Macht zu begünstigen · Gefahr eines schweren Nachteils für die äußere Sicherheit · Landesverrat: Freiheitsstrafe von 1 Jahr bis 15 Jahren · Tat der §§ 94 bis 97 in irriger Annahme eines illegalen Geheimnisses · Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken · Kein angemessenes Mittel zu diesem Zweck · Bestrafung nach den §§ 94 bis 97 · Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages | 48 | 0 |

## Verfassungsfeindliche Sabotage, Verunglimpfung und terroristische Vorbereitung nach §§ 87 bis 91 StGB

[Quellenzuordnung](../sources/stgb-packages/state-protection-two.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/StateProtectionTwo.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 87 | 13 | 13 | 0 | 0 | als vollständig ausgewiesen |
| § 87a | 4 | 4 | 0 | 0 | als vollständig ausgewiesen |
| § 88 | 9 | 9 | 0 | 0 | als vollständig ausgewiesen |
| § 89 | 6 | 6 | 0 | 0 | als vollständig ausgewiesen |
| § 89a | 14 | 14 | 0 | 0 | Teilinventar |
| § 89b | 4 | 4 | 0 | 0 | Teilinventar |
| § 89c | 3 | 3 | 0 | 0 | Teilinventar |
| § 90 | 7 | 7 | 0 | 0 | als vollständig ausgewiesen |
| § 90a | 7 | 7 | 0 | 0 | als vollständig ausgewiesen |
| § 90b | 4 | 4 | 0 | 0 | als vollständig ausgewiesen |
| § 90c | 4 | 4 | 0 | 0 | als vollständig ausgewiesen |
| § 91 | 8 | 8 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Modelliert sind §§ 87, 87a, 88, 89, 89a, 89b, 89c, 90, 90a, 90b, 90c und 91 StGB. Ohne Lücke geführt sind §§ 87, 87a, 88, 89, 90, 90a, 90b, 90c und 91. Teilinventar bleiben § 89a (ohne Absatz 1 Satz 2 Nummern 1 bis 9, Absätze 2 Nummer 4 und 5 Buchstaben, 2a, 2b, 3, 4, 6), § 89b (ohne Absätze 3 und 4) und § 89c (ohne Absätze 2 bis 8). §§ 91a, 92, 92a und 92b StGB sind in diesem Paket nicht enthalten.
- Vorsatz, der Auftrag einer Stelle außerhalb des Geltungsbereichs, die Sabotageabsicht, die einzelnen Vorbereitungs- und Tathandlungen, die Eigenschaft von Zielobjekt, Verfassungsorgan, Inhalt und Vereinigung, die Zielrichtung des Einsatzes für Bestrebungen gegen den Bestand oder die Sicherheit der Bundesrepublik, die Öffentlichkeit der Äußerung, der privilegierte Zweck, die Ermächtigung, die geringe Schuld und der minder schwere Fall sind Eingaben und werden nicht hergeleitet. Die Straftatbestände, auf die § 87 Abs. 2 Nr. 1 und § 89a Abs. 1 Satz 2 Nr. 1 bis 8 verweisen, werden nicht geprüft; sie stehen als Eingabe. Schuld wird nirgends geprüft.
- Strafrahmen stehen nur als Text im Befund (Mitigation.Range). Der Versuch ist nur dort modelliert, wo das Gesetz ihn ausdrücklich für strafbar erklärt (§ 88 Abs. 2, § 89 Abs. 2, § 90a Abs. 2 Satz 2, § 90c Abs. 2 Satz 2, § 91 Abs. 3); er verlangt Vorsatz und unmittelbares Ansetzen, in § 88 zusätzlich die Täterstellung, den räumlichen Geltungsbereich, ein Zielobjekt und den verfassungsfeindlichen Einsatz.
- Die Kann-Vorschriften der §§ 87 Abs. 3, 89 Abs. 3, 89a Abs. 7, 89b Abs. 5, 90 Abs. 2 und 91 Abs. 4 stellen nur fest, dass die Voraussetzungen vorliegen, nicht die Ermessensausübung. § 89 Abs. 3 verweist auf § 86 Abs. 5 und ist als Absehen von Strafe bei geringer Schuld geführt. § 87a Abs. 2 ist wie Absatz 1 mit der Subsidiaritätsklausel gelesen. § 89a Abs. 2 Nr. 4 und 5 führt das Ausreisen und Einreisen zum terroristischen Zweck als eine Tatsache, ohne die Buchstaben a und b zu trennen; die Absicht nach Absatz 1 Satz 1 wird nur für Absatz 2 Nr. 1 bis 3 verlangt.
- Die Ermächtigungserfordernisse (§ 90 Abs. 4, § 90b Abs. 2) sind als Verfolgungsvoraussetzung geführt: Der Befund ist nur festgestellt, wenn der Tatbestand erfüllt ist und die Ermächtigung vorliegt; sie gehört nicht zum Tatbestand der Strafandrohung. § 91 Abs. 2 schließt nur Absatz 1 Nr. 1 aus; Nr. 2 bleibt strafbar, auch bei privilegiertem Zweck. Der Einsatz für Bestrebungen gegen den Bestand oder die Sicherheit der Bundesrepublik ist eine einzige Eingabe; sie steht für „absichtlich oder wissentlich“ in § 87 Abs. 1 und für „absichtlich“ in den §§ 88, 89, 90 Abs. 3, 90a Abs. 3 und 90b. In § 90 Abs. 3 sind Verleumdung und verfassungsfeindlicher Einsatz getrennte Alternativen.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-87-standby` | Der Täter hält sich auf Weisung einer ausländischen Stelle bereit, Sabotage zu begehen. | Auftrag einer ausländischen Stelle zur Vorbereitung von Sabotage befolgt · Bereithalten zur Sabotage auf Weisung · Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Agententätigkeit zu Sabotagezwecken: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Keine schwerere Strafdrohung in anderen Vorschriften · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 75 | 0 |
| `stgb-87-scouting` | Der Täter kundschaftet für einen ausländischen Auftraggeber Sabotageobjekte aus. | Auftrag einer ausländischen Stelle zur Vorbereitung von Sabotage befolgt · Auskundschaften von Sabotageobjekten · Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Agententätigkeit zu Sabotagezwecken: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Keine schwerere Strafdrohung in anderen Vorschriften · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 75 | 0 |
| `stgb-87-means` | Der Täter verwahrt Sabotagemittel für einen ausländischen Auftraggeber. | Auftrag einer ausländischen Stelle zur Vorbereitung von Sabotage befolgt · Umgang mit Sabotagemitteln · Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Agententätigkeit zu Sabotagezwecken: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Keine schwerere Strafdrohung in anderen Vorschriften · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 75 | 0 |
| `stgb-87-depots` | Der Täter richtet ein Lager für Sabotagemittel ein. | Auftrag einer ausländischen Stelle zur Vorbereitung von Sabotage befolgt · Lager oder Stützpunkte für Sabotagemittel · Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Agententätigkeit zu Sabotagezwecken: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Keine schwerere Strafdrohung in anderen Vorschriften · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 75 | 0 |
| `stgb-87-training` | Der Täter lässt sich zu Sabotagehandlungen schulen. | Auftrag einer ausländischen Stelle zur Vorbereitung von Sabotage befolgt · Schulung zu Sabotagehandlungen · Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Agententätigkeit zu Sabotagezwecken: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Keine schwerere Strafdrohung in anderen Vorschriften · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 75 | 0 |
| `stgb-87-link` | Der Täter hält die Verbindung zwischen dem Sabotageagenten und dem Auftraggeber aufrecht. | Auftrag einer ausländischen Stelle zur Vorbereitung von Sabotage befolgt · Verbindung zwischen Sabotageagent und Auftraggeber · Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Agententätigkeit zu Sabotagezwecken: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Keine schwerere Strafdrohung in anderen Vorschriften · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 75 | 0 |
| `stgb-87-no-order` | Es fehlt der Auftrag einer Stelle außerhalb des Geltungsbereichs. | Bereithalten zur Sabotage auf Weisung · Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Keine schwerere Strafdrohung in anderen Vorschriften · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 77 | 0 |
| `stgb-87-not-planned` | Die Sabotage soll nicht im Geltungsbereich begangen werden. | Bereithalten zur Sabotage auf Weisung · Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Keine schwerere Strafdrohung in anderen Vorschriften · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 77 | 0 |
| `stgb-87-no-conduct` | Der Täter vollzieht keine der genannten Handlungen. | Auftrag einer ausländischen Stelle zur Vorbereitung von Sabotage befolgt · Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Keine schwerere Strafdrohung in anderen Vorschriften · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 77 | 0 |
| `stgb-87-no-aim` | Der Täter setzt sich nicht für Bestrebungen gegen den Bestand der Bundesrepublik ein. | Auftrag einer ausländischen Stelle zur Vorbereitung von Sabotage befolgt · Bereithalten zur Sabotage auf Weisung · Keine schwerere Strafdrohung in anderen Vorschriften | 80 | 0 |
| `stgb-87-norm` | Die Handlung verwirklicht einen der genannten Straftatbestände. | Auftrag einer ausländischen Stelle zur Vorbereitung von Sabotage befolgt · Bereithalten zur Sabotage auf Weisung · Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Agententätigkeit zu Sabotagezwecken: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Sabotagehandlung im Sinne des Absatzes 1 · Handlung, die einen der genannten Straftatbestände verwirklicht · Keine schwerere Strafdrohung in anderen Vorschriften · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 73 | 0 |
| `stgb-87-enterprise` | Die Handlung stört durch Entzug von Energie den Betrieb eines wichtigen Unternehmens. | Sabotagehandlung im Sinne des Absatzes 1 · Störung eines wichtigen Unternehmens durch Eingriff in Betriebssache oder Energie · Keine schwerere Strafdrohung in anderen Vorschriften | 80 | 0 |
| `stgb-87-enterprise-thing` | Der Betrieb wird durch Beschädigen einer Betriebssache gestört. | Sabotagehandlung im Sinne des Absatzes 1 · Störung eines wichtigen Unternehmens durch Eingriff in Betriebssache oder Energie · Keine schwerere Strafdrohung in anderen Vorschriften | 80 | 0 |
| `stgb-87-enterprise-undisrupted` | Der Betrieb des wichtigen Unternehmens wird nicht gestört. | Keine schwerere Strafdrohung in anderen Vorschriften | 82 | 0 |
| `stgb-87-regret` | Der Täter gibt sein Verhalten auf und offenbart rechtzeitig sein Wissen einer Dienststelle. | Auftrag einer ausländischen Stelle zur Vorbereitung von Sabotage befolgt · Bereithalten zur Sabotage auf Weisung · Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Agententätigkeit zu Sabotagezwecken: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Absehen von Strafe bei Aufgabe und rechtzeitiger Offenbarung möglich · Keine schwerere Strafdrohung in anderen Vorschriften · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 74 | 0 |
| `stgb-87-late-disclosure` | Der Täter offenbart sein Wissen zu spät. | Auftrag einer ausländischen Stelle zur Vorbereitung von Sabotage befolgt · Bereithalten zur Sabotage auf Weisung · Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Agententätigkeit zu Sabotagezwecken: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Keine schwerere Strafdrohung in anderen Vorschriften · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 75 | 0 |
| `stgb-87-involuntary` | Der Täter gibt sein Verhalten nur unter Zwang auf. | Auftrag einer ausländischen Stelle zur Vorbereitung von Sabotage befolgt · Bereithalten zur Sabotage auf Weisung · Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Agententätigkeit zu Sabotagezwecken: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Keine schwerere Strafdrohung in anderen Vorschriften · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 75 | 0 |
| `stgb-87a-mandate` | Der Täter begeht im Auftrag einer fremden Macht im Inland eine vorsätzliche rechtswidrige Tat. | Auftrag einer fremden Macht durch Inlandstat befolgt · Keine schwerere Strafdrohung in anderen Vorschriften · Ausübung fremder Einflussnahme: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 80 | 0 |
| `stgb-87a-heavier` | Die Tat ist in einer anderen Vorschrift mit schwererer Strafe bedroht. | Auftrag einer fremden Macht durch Inlandstat befolgt | 82 | 0 |
| `stgb-87a-no-mandate` | Der Täter handelt ohne Auftrag einer staatlichen Stelle. | Keine schwerere Strafdrohung in anderen Vorschriften | 82 | 0 |
| `stgb-87a-no-offence` | Der Täter begeht keine Tat im Inland. | Keine schwerere Strafdrohung in anderen Vorschriften | 82 | 0 |
| `stgb-87a-sponsor` | Der Täter erteilt einen solchen Auftrag. | Keine schwerere Strafdrohung in anderen Vorschriften · Erteilen eines solchen Auftrags: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 81 | 0 |
| `stgb-87a-sponsor-heavier` | Der Auftraggeber begeht eine mit schwererer Strafe bedrohte Tat. | — | 83 | 0 |
| `stgb-88-leader` | Der Rädelsführer legt absichtlich den öffentlichen Verkehr lahm. | Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Keine schwerere Strafdrohung in anderen Vorschriften · Störhandlungen als Rädelsführer, Hintermann oder einzelner absichtlich bewirkt · Post oder öffentlicher Verkehr · Außer Tätigkeit gesetzt oder den Zwecken entzogen · Verfassungsfeindliche Sabotage: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 74 | 0 |
| `stgb-88-single` | Der einzelne Täter handelt ohne Gruppe. | Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Keine schwerere Strafdrohung in anderen Vorschriften · Störhandlungen als Rädelsführer, Hintermann oder einzelner absichtlich bewirkt · Post oder öffentlicher Verkehr · Außer Tätigkeit gesetzt oder den Zwecken entzogen · Verfassungsfeindliche Sabotage: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 74 | 0 |
| `stgb-88-telecom` | Der Täter legt eine öffentliche Telekommunikationsanlage lahm. | Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Keine schwerere Strafdrohung in anderen Vorschriften · Störhandlungen als Rädelsführer, Hintermann oder einzelner absichtlich bewirkt · Öffentliche Telekommunikationsanlagen · Außer Tätigkeit gesetzt oder den Zwecken entzogen · Verfassungsfeindliche Sabotage: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 74 | 0 |
| `stgb-88-supply` | Der Täter unterbricht die öffentliche Wasserversorgung. | Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Keine schwerere Strafdrohung in anderen Vorschriften · Störhandlungen als Rädelsführer, Hintermann oder einzelner absichtlich bewirkt · Öffentliche Versorgung oder lebenswichtige Unternehmen · Außer Tätigkeit gesetzt oder den Zwecken entzogen · Verfassungsfeindliche Sabotage: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 74 | 0 |
| `stgb-88-security` | Der Täter legt eine Dienststelle der öffentlichen Sicherheit lahm. | Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Keine schwerere Strafdrohung in anderen Vorschriften · Störhandlungen als Rädelsführer, Hintermann oder einzelner absichtlich bewirkt · Einrichtungen der öffentlichen Sicherheit oder Ordnung · Außer Tätigkeit gesetzt oder den Zwecken entzogen · Verfassungsfeindliche Sabotage: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 74 | 0 |
| `stgb-88-no-leader` | Der Täter ist weder Rädelsführer noch Hintermann noch einzelner Täter. | Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Keine schwerere Strafdrohung in anderen Vorschriften · Post oder öffentlicher Verkehr · Außer Tätigkeit gesetzt oder den Zwecken entzogen · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 76 | 0 |
| `stgb-88-no-cause` | Der Täter bewirkt die Störung nicht absichtlich. | Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Keine schwerere Strafdrohung in anderen Vorschriften · Post oder öffentlicher Verkehr · Außer Tätigkeit gesetzt oder den Zwecken entzogen · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 76 | 0 |
| `stgb-88-abroad` | Die Störung tritt nicht im Geltungsbereich ein. | Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Keine schwerere Strafdrohung in anderen Vorschriften · Post oder öffentlicher Verkehr · Außer Tätigkeit gesetzt oder den Zwecken entzogen · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 76 | 0 |
| `stgb-88-no-target` | Die Störung betrifft keines der genannten Objekte. | Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Keine schwerere Strafdrohung in anderen Vorschriften · Störhandlungen als Rädelsführer, Hintermann oder einzelner absichtlich bewirkt · Außer Tätigkeit gesetzt oder den Zwecken entzogen · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 76 | 0 |
| `stgb-88-no-effect` | Das Objekt wird nicht außer Tätigkeit gesetzt. | Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Keine schwerere Strafdrohung in anderen Vorschriften · Störhandlungen als Rädelsführer, Hintermann oder einzelner absichtlich bewirkt · Post oder öffentlicher Verkehr · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 76 | 0 |
| `stgb-88-no-aim` | Der Täter setzt sich nicht für verfassungsfeindliche Bestrebungen ein. | Keine schwerere Strafdrohung in anderen Vorschriften · Störhandlungen als Rädelsführer, Hintermann oder einzelner absichtlich bewirkt · Post oder öffentlicher Verkehr · Außer Tätigkeit gesetzt oder den Zwecken entzogen | 79 | 0 |
| `stgb-88-attempt` | Der Rädelsführer setzt unmittelbar an, bewirkt die Störung aber nicht. | Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Keine schwerere Strafdrohung in anderen Vorschriften · Störhandlungen als Rädelsführer, Hintermann oder einzelner absichtlich bewirkt · Post oder öffentlicher Verkehr · Versuch ist strafbar · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 75 | 0 |
| `stgb-89-influence` | Der Täter wirkt planmäßig auf Soldaten ein, um ihre Bereitschaft zum Schutz des Staates zu untergraben. | Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Keine schwerere Strafdrohung in anderen Vorschriften · Planmäßiges Einwirken auf Bundeswehr oder Sicherheitsorgane · Untergraben der pflichtmäßigen Bereitschaft zum Schutz der Sicherheit · Verfassungsfeindliche Einwirkung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 75 | 0 |
| `stgb-89-no-influence` | Der Täter wirkt nicht auf Angehörige der Bundeswehr oder eines Sicherheitsorgans ein. | Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Keine schwerere Strafdrohung in anderen Vorschriften · Untergraben der pflichtmäßigen Bereitschaft zum Schutz der Sicherheit · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 77 | 0 |
| `stgb-89-no-undermining` | Die Einwirkung zielt nicht darauf, die Bereitschaft zu untergraben. | Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Keine schwerere Strafdrohung in anderen Vorschriften · Planmäßiges Einwirken auf Bundeswehr oder Sicherheitsorgane · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 77 | 0 |
| `stgb-89-no-aim` | Der Täter setzt sich nicht für verfassungsfeindliche Bestrebungen ein. | Keine schwerere Strafdrohung in anderen Vorschriften · Planmäßiges Einwirken auf Bundeswehr oder Sicherheitsorgane · Untergraben der pflichtmäßigen Bereitschaft zum Schutz der Sicherheit | 80 | 0 |
| `stgb-89-attempt` | Der Täter setzt zur Einwirkung unmittelbar an. | Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Keine schwerere Strafdrohung in anderen Vorschriften · Planmäßiges Einwirken auf Bundeswehr oder Sicherheitsorgane · Untergraben der pflichtmäßigen Bereitschaft zum Schutz der Sicherheit · Verfassungsfeindliche Einwirkung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Versuch ist strafbar · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 74 | 0 |
| `stgb-89-low-guilt` | Der Täter handelt mit geringer Schuld. | Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Keine schwerere Strafdrohung in anderen Vorschriften · Planmäßiges Einwirken auf Bundeswehr oder Sicherheitsorgane · Untergraben der pflichtmäßigen Bereitschaft zum Schutz der Sicherheit · Verfassungsfeindliche Einwirkung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Absehen von Strafe bei geringer Schuld möglich · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 74 | 0 |
| `stgb-89a-instruct` | Der Täter lässt sich in Sprengstoffherstellung unterweisen, um einen Anschlag zu begehen. | Keine schwerere Strafdrohung in anderen Vorschriften · Vorbereitung einer terroristischen Straftat · Absicht, die Tat selbst zu begehen, oder Wissen um einen wirksamen Beitrag · Vorbereitung einer terroristischen Straftat: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Bestimmung zur Einschüchterung oder Nötigung und Eignung zur erheblichen Schädigung · Nur bei einer der genannten Vorbereitungshandlungen · Unterweisen oder Sich-unterweisen-Lassen | 76 | 0 |
| `stgb-89a-weapons` | Der Täter stellt Sprengvorrichtungen in der Absicht her, einen Anschlag zu begehen. | Keine schwerere Strafdrohung in anderen Vorschriften · Vorbereitung einer terroristischen Straftat · Absicht, die Tat selbst zu begehen, oder Wissen um einen wirksamen Beitrag · Vorbereitung einer terroristischen Straftat: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Bestimmung zur Einschüchterung oder Nötigung und Eignung zur erheblichen Schädigung · Nur bei einer der genannten Vorbereitungshandlungen · Herstellen oder Verschaffen von Waffen, Stoffen oder Vorrichtungen | 76 | 0 |
| `stgb-89a-materials` | Der Täter verschafft sich wesentliche Stoffe für Sprengvorrichtungen. | Keine schwerere Strafdrohung in anderen Vorschriften · Vorbereitung einer terroristischen Straftat · Absicht, die Tat selbst zu begehen, oder Wissen um einen wirksamen Beitrag · Vorbereitung einer terroristischen Straftat: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Bestimmung zur Einschüchterung oder Nötigung und Eignung zur erheblichen Schädigung · Nur bei einer der genannten Vorbereitungshandlungen · Verschaffen oder Verwahren wesentlicher Gegenstände | 76 | 0 |
| `stgb-89a-departure` | Der Täter reist aus, um sich an einer terroristischen Straftat zu beteiligen. | Keine schwerere Strafdrohung in anderen Vorschriften · Vorbereitung einer terroristischen Straftat · Vorbereitung einer terroristischen Straftat: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Bestimmung zur Einschüchterung oder Nötigung und Eignung zur erheblichen Schädigung · Nur bei einer der genannten Vorbereitungshandlungen · Ausreise zu terroristischem Zweck | 77 | 0 |
| `stgb-89a-entry` | Der Täter reist ein, um eine terroristische Straftat zu begehen. | Keine schwerere Strafdrohung in anderen Vorschriften · Vorbereitung einer terroristischen Straftat · Vorbereitung einer terroristischen Straftat: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Bestimmung zur Einschüchterung oder Nötigung und Eignung zur erheblichen Schädigung · Nur bei einer der genannten Vorbereitungshandlungen · Einreise zu terroristischem Zweck | 77 | 0 |
| `stgb-89a-contribution` | Der Täter weiß, dass seine Unterweisung einen wirksamen Beitrag zur Tat eines anderen leistet. | Keine schwerere Strafdrohung in anderen Vorschriften · Vorbereitung einer terroristischen Straftat · Absicht, die Tat selbst zu begehen, oder Wissen um einen wirksamen Beitrag · Vorbereitung einer terroristischen Straftat: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Bestimmung zur Einschüchterung oder Nötigung und Eignung zur erheblichen Schädigung · Nur bei einer der genannten Vorbereitungshandlungen · Unterweisen oder Sich-unterweisen-Lassen | 76 | 0 |
| `stgb-89a-no-intent` | Dem Täter fehlt die Absicht und das Wissen um einen Tatbeitrag. | Keine schwerere Strafdrohung in anderen Vorschriften · Vorbereitung einer terroristischen Straftat · Bestimmung zur Einschüchterung oder Nötigung und Eignung zur erheblichen Schädigung · Unterweisen oder Sich-unterweisen-Lassen | 79 | 0 |
| `stgb-89a-no-offence` | Die vorbereitete Tat ist keine terroristische Straftat der Nummern 1 bis 8. | Keine schwerere Strafdrohung in anderen Vorschriften · Absicht, die Tat selbst zu begehen, oder Wissen um einen wirksamen Beitrag · Bestimmung zur Einschüchterung oder Nötigung und Eignung zur erheblichen Schädigung · Nur bei einer der genannten Vorbereitungshandlungen · Unterweisen oder Sich-unterweisen-Lassen | 78 | 0 |
| `stgb-89a-no-purpose` | Die Tat ist nicht bestimmt, die Bevölkerung einzuschüchtern oder eine Behörde zu nötigen. | Keine schwerere Strafdrohung in anderen Vorschriften · Vorbereitung einer terroristischen Straftat · Absicht, die Tat selbst zu begehen, oder Wissen um einen wirksamen Beitrag · Nur bei einer der genannten Vorbereitungshandlungen · Unterweisen oder Sich-unterweisen-Lassen | 78 | 0 |
| `stgb-89a-no-harm` | Die Tat kann keinen Staat erheblich schädigen. | Keine schwerere Strafdrohung in anderen Vorschriften · Vorbereitung einer terroristischen Straftat · Absicht, die Tat selbst zu begehen, oder Wissen um einen wirksamen Beitrag · Nur bei einer der genannten Vorbereitungshandlungen · Unterweisen oder Sich-unterweisen-Lassen | 78 | 0 |
| `stgb-89a-no-act` | Der Täter nimmt keine der genannten Vorbereitungshandlungen vor. | Keine schwerere Strafdrohung in anderen Vorschriften · Vorbereitung einer terroristischen Straftat · Absicht, die Tat selbst zu begehen, oder Wissen um einen wirksamen Beitrag · Bestimmung zur Einschüchterung oder Nötigung und Eignung zur erheblichen Schädigung | 79 | 0 |
| `stgb-89a-less-severe` | Die Vorbereitung ist ein minder schwerer Fall. | Keine schwerere Strafdrohung in anderen Vorschriften · Vorbereitung einer terroristischen Straftat · Absicht, die Tat selbst zu begehen, oder Wissen um einen wirksamen Beitrag · Vorbereitung einer terroristischen Straftat: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Bestimmung zur Einschüchterung oder Nötigung und Eignung zur erheblichen Schädigung · Nur bei einer der genannten Vorbereitungshandlungen · Unterweisen oder Sich-unterweisen-Lassen · Minder schwerer Fall der Vorbereitung: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 75 | 0 |
| `stgb-89a-regret` | Der Täter gibt die Vorbereitung auf und wendet die von ihm verursachte Gefahr ab. | Keine schwerere Strafdrohung in anderen Vorschriften · Vorbereitung einer terroristischen Straftat · Absicht, die Tat selbst zu begehen, oder Wissen um einen wirksamen Beitrag · Vorbereitung einer terroristischen Straftat: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Bestimmung zur Einschüchterung oder Nötigung und Eignung zur erheblichen Schädigung · Nur bei einer der genannten Vorbereitungshandlungen · Unterweisen oder Sich-unterweisen-Lassen · Milderung nach § 49 Abs. 2 (Freiheitsstrafe von 1 Monat bis 10 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen) oder Absehen von Strafe möglich | 75 | 0 |
| `stgb-89a-prevent` | Der Täter verhindert freiwillig die Vollendung der Tat. | Keine schwerere Strafdrohung in anderen Vorschriften · Vorbereitung einer terroristischen Straftat · Absicht, die Tat selbst zu begehen, oder Wissen um einen wirksamen Beitrag · Vorbereitung einer terroristischen Straftat: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Bestimmung zur Einschüchterung oder Nötigung und Eignung zur erheblichen Schädigung · Nur bei einer der genannten Vorbereitungshandlungen · Unterweisen oder Sich-unterweisen-Lassen · Milderung nach § 49 Abs. 2 (Freiheitsstrafe von 1 Monat bis 10 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen) oder Absehen von Strafe möglich | 75 | 0 |
| `stgb-89a-involuntary` | Der Täter gibt die Vorbereitung nur unter Zwang auf. | Keine schwerere Strafdrohung in anderen Vorschriften · Vorbereitung einer terroristischen Straftat · Absicht, die Tat selbst zu begehen, oder Wissen um einen wirksamen Beitrag · Vorbereitung einer terroristischen Straftat: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Bestimmung zur Einschüchterung oder Nötigung und Eignung zur erheblichen Schädigung · Nur bei einer der genannten Vorbereitungshandlungen · Unterweisen oder Sich-unterweisen-Lassen | 76 | 0 |
| `stgb-89a-danger-remains` | Die Gefahr bleibt bestehen. | Keine schwerere Strafdrohung in anderen Vorschriften · Vorbereitung einer terroristischen Straftat · Absicht, die Tat selbst zu begehen, oder Wissen um einen wirksamen Beitrag · Vorbereitung einer terroristischen Straftat: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Bestimmung zur Einschüchterung oder Nötigung und Eignung zur erheblichen Schädigung · Nur bei einer der genannten Vorbereitungshandlungen · Unterweisen oder Sich-unterweisen-Lassen | 76 | 0 |
| `stgb-89a-effort` | Die Gefahr schwindet ohne Zutun, der Täter bemüht sich freiwillig und ernsthaft. | Keine schwerere Strafdrohung in anderen Vorschriften · Vorbereitung einer terroristischen Straftat · Absicht, die Tat selbst zu begehen, oder Wissen um einen wirksamen Beitrag · Vorbereitung einer terroristischen Straftat: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Bestimmung zur Einschüchterung oder Nötigung und Eignung zur erheblichen Schädigung · Nur bei einer der genannten Vorbereitungshandlungen · Unterweisen oder Sich-unterweisen-Lassen · Milderung nach § 49 Abs. 2 (Freiheitsstrafe von 1 Monat bis 10 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen) oder Absehen von Strafe möglich | 75 | 0 |
| `stgb-89a-no-effort` | Die Gefahr schwindet ohne Zutun, ein ernsthaftes Bemühen fehlt. | Keine schwerere Strafdrohung in anderen Vorschriften · Vorbereitung einer terroristischen Straftat · Absicht, die Tat selbst zu begehen, oder Wissen um einen wirksamen Beitrag · Vorbereitung einer terroristischen Straftat: Freiheitsstrafe von 6 Monaten bis 10 Jahren · Bestimmung zur Einschüchterung oder Nötigung und Eignung zur erheblichen Schädigung · Nur bei einer der genannten Vorbereitungshandlungen · Unterweisen oder Sich-unterweisen-Lassen | 76 | 0 |
| `stgb-89a-threat` | Der Täter droht an, eine terroristische Straftat zu begehen. | Keine schwerere Strafdrohung in anderen Vorschriften · Androhen einer terroristischen Straftat: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 81 | 0 |
| `stgb-89a-no-threat` | Der Täter droht nichts an. | Keine schwerere Strafdrohung in anderen Vorschriften | 82 | 0 |
| `stgb-89b-contact` | Der Täter nimmt zu einer terroristischen Vereinigung Kontakt auf, um sich unterweisen zu lassen. | Keine schwerere Strafdrohung in anderen Vorschriften · Beziehungen zu einer terroristischen Vereinigung in Unterweisungsabsicht · Aufnahme von Beziehungen zur Begehung einer terroristischen Straftat: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 80 | 0 |
| `stgb-89b-professional` | Der Kontakt dient ausschließlich rechtmäßigen beruflichen Pflichten. | Keine schwerere Strafdrohung in anderen Vorschriften · Beziehungen zu einer terroristischen Vereinigung in Unterweisungsabsicht · Ausschluss bei ausschließlich rechtmäßigen beruflichen oder dienstlichen Pflichten · Ausschließlich rechtmäßige berufliche oder dienstliche Pflichten | 79 | 0 |
| `stgb-89b-no-aim` | Der Täter hat nicht die Absicht, sich unterweisen zu lassen. | Keine schwerere Strafdrohung in anderen Vorschriften | 82 | 0 |
| `stgb-89b-no-contact` | Der Täter nimmt keine Beziehungen zu der Vereinigung auf. | Keine schwerere Strafdrohung in anderen Vorschriften | 82 | 0 |
| `stgb-89b-low-guilt` | Der Täter handelt mit geringer Schuld. | Keine schwerere Strafdrohung in anderen Vorschriften · Beziehungen zu einer terroristischen Vereinigung in Unterweisungsabsicht · Aufnahme von Beziehungen zur Begehung einer terroristischen Straftat: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Absehen von Strafe bei geringer Schuld möglich | 79 | 0 |
| `stgb-89c-finance` | Der Täter sammelt Geld in dem Wissen, dass es für einen Anschlag verwendet wird. | Keine schwerere Strafdrohung in anderen Vorschriften · Vermögenswerte mit Wissen um die Verwendung zu einer terroristischen Straftat · Terrorismusfinanzierung: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 80 | 0 |
| `stgb-89c-no-knowledge` | Der Täter weiß nicht, wofür das Geld verwendet wird. | Keine schwerere Strafdrohung in anderen Vorschriften | 82 | 0 |
| `stgb-89c-no-target` | Das Geld soll keiner terroristischen Straftat dienen. | Keine schwerere Strafdrohung in anderen Vorschriften | 82 | 0 |
| `stgb-89c-no-collection` | Der Täter sammelt, nimmt entgegen oder stellt nichts zur Verfügung. | Keine schwerere Strafdrohung in anderen Vorschriften | 82 | 0 |
| `stgb-89c-self` | Der Täter sammelt Geld, um selbst einen Anschlag zu begehen. | Keine schwerere Strafdrohung in anderen Vorschriften · Vermögenswerte, um selbst eine terroristische Straftat zu begehen: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 81 | 0 |
| `stgb-90-insult` | Der Täter beschimpft öffentlich den Bundespräsidenten. | Keine schwerere Strafdrohung in anderen Vorschriften · Öffentliche Verunglimpfung des Bundespräsidenten · Verunglimpfung des Bundespräsidenten: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Öffentlich, in einer Versammlung oder durch Verbreiten eines Inhalts | 79 | 0 |
| `stgb-90-private` | Der Täter äußert sich nur im privaten Gespräch. | Keine schwerere Strafdrohung in anderen Vorschriften | 82 | 0 |
| `stgb-90-no-insult` | Die Äußerung verunglimpft den Bundespräsidenten nicht. | Keine schwerere Strafdrohung in anderen Vorschriften · Öffentlich, in einer Versammlung oder durch Verbreiten eines Inhalts | 81 | 0 |
| `stgb-90-slander` | Die Äußerung ist eine Verleumdung. | Keine schwerere Strafdrohung in anderen Vorschriften · Öffentliche Verunglimpfung des Bundespräsidenten · Verunglimpfung des Bundespräsidenten: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Qualifizierte Verunglimpfung des Bundespräsidenten: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Die Tat ist eine Verleumdung · Öffentlich, in einer Versammlung oder durch Verbreiten eines Inhalts | 77 | 0 |
| `stgb-90-aim` | Der Täter setzt sich durch die Tat für Bestrebungen gegen den Bestand der Bundesrepublik ein. | Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Keine schwerere Strafdrohung in anderen Vorschriften · Öffentliche Verunglimpfung des Bundespräsidenten · Verunglimpfung des Bundespräsidenten: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Qualifizierte Verunglimpfung des Bundespräsidenten: Freiheitsstrafe von 6 Monaten bis 5 Jahren · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik · Öffentlich, in einer Versammlung oder durch Verbreiten eines Inhalts | 73 | 0 |
| `stgb-90-less-severe` | Die Tat ist ein minder schwerer Fall. | Keine schwerere Strafdrohung in anderen Vorschriften · Öffentliche Verunglimpfung des Bundespräsidenten · Verunglimpfung des Bundespräsidenten: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Milderung nach § 49 Abs. 2 (Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen) oder Absehen von Strafe möglich · Öffentlich, in einer Versammlung oder durch Verbreiten eines Inhalts | 78 | 0 |
| `stgb-90-defamation-188` | Die Voraussetzungen des § 188 liegen vor. | Keine schwerere Strafdrohung in anderen Vorschriften · Öffentliche Verunglimpfung des Bundespräsidenten · Verunglimpfung des Bundespräsidenten: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Öffentlich, in einer Versammlung oder durch Verbreiten eines Inhalts | 79 | 0 |
| `stgb-90-authorised` | Der Bundespräsident hat die Ermächtigung zur Verfolgung erteilt. | Keine schwerere Strafdrohung in anderen Vorschriften · Öffentliche Verunglimpfung des Bundespräsidenten · Verunglimpfung des Bundespräsidenten: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Verfolgung nur mit Ermächtigung des Bundespräsidenten · Öffentlich, in einer Versammlung oder durch Verbreiten eines Inhalts | 78 | 0 |
| `stgb-90a-state` | Der Täter beschimpft öffentlich die Bundesrepublik. | Keine schwerere Strafdrohung in anderen Vorschriften · Öffentlich, in einer Versammlung oder durch Verbreiten eines Inhalts · Beschimpfen oder böswilliges Verächtlichmachen des Staates · Verunglimpfung des Staates und seiner Symbole: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 79 | 0 |
| `stgb-90a-symbols` | Der Täter verunglimpft öffentlich die Bundesflagge. | Keine schwerere Strafdrohung in anderen Vorschriften · Öffentlich, in einer Versammlung oder durch Verbreiten eines Inhalts · Verunglimpfen der Farben, Flagge, Wappen oder Hymne · Verunglimpfung des Staates und seiner Symbole: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 79 | 0 |
| `stgb-90a-private` | Die Äußerung ist nicht öffentlich. | Keine schwerere Strafdrohung in anderen Vorschriften · Beschimpfen oder böswilliges Verächtlichmachen des Staates | 81 | 0 |
| `stgb-90a-no-insult` | Die Äußerung beschimpft den Staat nicht. | Keine schwerere Strafdrohung in anderen Vorschriften · Öffentlich, in einer Versammlung oder durch Verbreiten eines Inhalts | 81 | 0 |
| `stgb-90a-flag` | Der Täter reißt die öffentlich gezeigte Bundesflagge herunter. | Keine schwerere Strafdrohung in anderen Vorschriften · Entfernen oder Beschädigen einer Flagge oder eines Hoheitszeichens: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 81 | 0 |
| `stgb-90a-no-flag` | Der Täter entfernt keine öffentlich gezeigte Flagge. | Keine schwerere Strafdrohung in anderen Vorschriften | 82 | 0 |
| `stgb-90a-attempt` | Der Täter setzt zum Entfernen der Flagge an. | Keine schwerere Strafdrohung in anderen Vorschriften · Versuch ist strafbar | 81 | 0 |
| `stgb-90a-aim` | Der Täter verunglimpft die Bundesflagge, um die Bundesrepublik zu bekämpfen. | Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Keine schwerere Strafdrohung in anderen Vorschriften · Öffentlich, in einer Versammlung oder durch Verbreiten eines Inhalts · Verunglimpfen der Farben, Flagge, Wappen oder Hymne · Verunglimpfung des Staates und seiner Symbole: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Verunglimpfung des Staates mit verfassungsfeindlichem Einsatz: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 74 | 0 |
| `stgb-90b-organ` | Der Täter verunglimpft öffentlich das Verfassungsgericht in einer das Ansehen des Staates gefährdenden Weise. | Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Keine schwerere Strafdrohung in anderen Vorschriften · Öffentlich, in einer Versammlung oder durch Verbreiten eines Inhalts · Öffentliche Verunglimpfung eines Verfassungsorgans in das Ansehen gefährdender Weise · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik · Verfassungsfeindliche Verunglimpfung von Verfassungsorganen: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 75 | 0 |
| `stgb-90b-no-danger` | Die Verunglimpfung gefährdet das Ansehen des Staates nicht. | Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Keine schwerere Strafdrohung in anderen Vorschriften · Öffentlich, in einer Versammlung oder durch Verbreiten eines Inhalts · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 77 | 0 |
| `stgb-90b-no-aim` | Der Täter setzt sich nicht für verfassungsfeindliche Bestrebungen ein. | Keine schwerere Strafdrohung in anderen Vorschriften · Öffentlich, in einer Versammlung oder durch Verbreiten eines Inhalts · Öffentliche Verunglimpfung eines Verfassungsorgans in das Ansehen gefährdender Weise | 80 | 0 |
| `stgb-90b-no-organ` | Die Äußerung betrifft kein Verfassungsorgan. | Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Keine schwerere Strafdrohung in anderen Vorschriften · Öffentlich, in einer Versammlung oder durch Verbreiten eines Inhalts · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik | 77 | 0 |
| `stgb-90b-authorised` | Das betroffene Verfassungsorgan hat die Ermächtigung erteilt. | Einsatz für Bestrebungen gegen Bestand oder Sicherheit · Keine schwerere Strafdrohung in anderen Vorschriften · Öffentlich, in einer Versammlung oder durch Verbreiten eines Inhalts · Öffentliche Verunglimpfung eines Verfassungsorgans in das Ansehen gefährdender Weise · Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik · Verfassungsfeindliche Verunglimpfung von Verfassungsorganen: Freiheitsstrafe von 3 Monaten bis 5 Jahren · Verfolgung nur mit Ermächtigung des Verfassungsorgans oder Mitglieds | 74 | 0 |
| `stgb-90c-union` | Der Täter verunglimpft öffentlich die Flagge der Europäischen Union. | Keine schwerere Strafdrohung in anderen Vorschriften · Öffentlich, in einer Versammlung oder durch Verbreiten eines Inhalts · Verunglimpfung der Flagge oder Hymne der Europäischen Union · Verunglimpfung von Symbolen der Europäischen Union: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 79 | 0 |
| `stgb-90c-private` | Die Äußerung ist nicht öffentlich. | Keine schwerere Strafdrohung in anderen Vorschriften | 82 | 0 |
| `stgb-90c-no-insult` | Die Flagge oder Hymne wird nicht verunglimpft. | Keine schwerere Strafdrohung in anderen Vorschriften · Öffentlich, in einer Versammlung oder durch Verbreiten eines Inhalts | 81 | 0 |
| `stgb-90c-flag` | Der Täter zerstört eine öffentlich gezeigte Unionsflagge. | Keine schwerere Strafdrohung in anderen Vorschriften · Entfernen oder Beschädigen einer Unionsflagge: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 81 | 0 |
| `stgb-90c-no-flag` | Der Täter entfernt keine öffentlich gezeigte Unionsflagge. | Keine schwerere Strafdrohung in anderen Vorschriften | 82 | 0 |
| `stgb-90c-attempt` | Der Täter setzt zum Beschädigen der Unionsflagge an. | Keine schwerere Strafdrohung in anderen Vorschriften · Versuch ist strafbar | 81 | 0 |
| `stgb-91-manual` | Der Täter verbreitet eine Anleitung zum Bombenbau in einer Weise, die die Bereitschaft zu Anschlägen fördert. | Keine schwerere Strafdrohung in anderen Vorschriften · Anleitung zur Begehung einer terroristischen Straftat: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Anpreisen oder Zugänglichmachen einer Anleitung | 80 | 0 |
| `stgb-91-no-guide` | Der Inhalt eignet sich nicht als Anleitung. | Keine schwerere Strafdrohung in anderen Vorschriften | 82 | 0 |
| `stgb-91-no-promotion` | Der Täter macht den Inhalt niemandem zugänglich. | Keine schwerere Strafdrohung in anderen Vorschriften | 82 | 0 |
| `stgb-91-no-fostering` | Die Umstände der Verbreitung sind nicht geeignet, die Bereitschaft zu fördern. | Keine schwerere Strafdrohung in anderen Vorschriften | 82 | 0 |
| `stgb-91-science` | Der Täter verbreitet den Inhalt zu wissenschaftlichen Zwecken. | Keine schwerere Strafdrohung in anderen Vorschriften · Anpreisen oder Zugänglichmachen einer Anleitung · Nummer 1 ist bei privilegiertem Zweck oder beruflicher Pflicht nicht anzuwenden · Staatsbürgerliche Aufklärung, Kunst, Wissenschaft, Forschung oder Berichterstattung | 79 | 0 |
| `stgb-91-reporting` | Der Täter berichtet über Vorgänge des Zeitgeschehens. | Keine schwerere Strafdrohung in anderen Vorschriften · Anpreisen oder Zugänglichmachen einer Anleitung · Nummer 1 ist bei privilegiertem Zweck oder beruflicher Pflicht nicht anzuwenden · Staatsbürgerliche Aufklärung, Kunst, Wissenschaft, Forschung oder Berichterstattung | 79 | 0 |
| `stgb-91-duties` | Der Täter handelt ausschließlich in Erfüllung beruflicher Pflichten. | Keine schwerere Strafdrohung in anderen Vorschriften · Anpreisen oder Zugänglichmachen einer Anleitung · Nummer 1 ist bei privilegiertem Zweck oder beruflicher Pflicht nicht anzuwenden · Ausschließlich rechtmäßige berufliche oder dienstliche Pflichten | 79 | 0 |
| `stgb-91-download` | Der Täter lädt eine Anleitung herunter, um einen Anschlag zu begehen. | Keine schwerere Strafdrohung in anderen Vorschriften · Anleitung zur Begehung einer terroristischen Straftat: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Sich-Verschaffen einer Anleitung, um eine Tat zu begehen | 80 | 0 |
| `stgb-91-no-obtaining` | Der Täter verschafft sich den Inhalt nicht. | Keine schwerere Strafdrohung in anderen Vorschriften | 82 | 0 |
| `stgb-91-no-purpose` | Der Täter hat nicht den Zweck, eine Straftat zu begehen. | Keine schwerere Strafdrohung in anderen Vorschriften | 82 | 0 |
| `stgb-91-science-download` | Der Täter verschafft sich den Inhalt für einen Anschlag und als Forscher. | Keine schwerere Strafdrohung in anderen Vorschriften · Anleitung zur Begehung einer terroristischen Straftat: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Sich-Verschaffen einer Anleitung, um eine Tat zu begehen · Staatsbürgerliche Aufklärung, Kunst, Wissenschaft, Forschung oder Berichterstattung | 79 | 0 |
| `stgb-91-attempt` | Der Täter setzt zum Anpreisen der Anleitung unmittelbar an. | Keine schwerere Strafdrohung in anderen Vorschriften · Versuch der Nummer 1 ist strafbar | 81 | 0 |
| `stgb-91-low-guilt` | Der Täter handelt mit geringer Schuld. | Keine schwerere Strafdrohung in anderen Vorschriften · Anleitung zur Begehung einer terroristischen Straftat: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Anpreisen oder Zugänglichmachen einer Anleitung · Absehen von Strafe bei geringer Schuld möglich | 79 | 0 |

## Friedensverrat, Hochverrat und Gefährdung des demokratischen Rechtsstaates nach §§ 80a bis 86a StGB

[Quellenzuordnung](../sources/stgb-packages/state-protection.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/StateProtection.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 80a | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 81 | 5 | 5 | 0 | 0 | als vollständig ausgewiesen |
| § 82 | 5 | 4 | 0 | 0 | als vollständig ausgewiesen |
| § 83 | 5 | 5 | 0 | 0 | als vollständig ausgewiesen |
| § 83a | 7 | 7 | 0 | 0 | als vollständig ausgewiesen |
| § 84 | 14 | 14 | 0 | 0 | als vollständig ausgewiesen |
| § 85 | 11 | 11 | 0 | 0 | als vollständig ausgewiesen |
| § 86 | 12 | 12 | 0 | 0 | als vollständig ausgewiesen |
| § 86a | 7 | 7 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Modelliert sind §§ 80a, 81, 82, 83, 83a, 84, 85, 86 und 86a StGB; § 80 ist weggefallen und hat keinen Normtext. In diesen Paragraphen ist kein Absatz, Satz und keine Nummer übersprungen. Die §§ 87 bis 92b StGB sind in diesem Paket nicht enthalten.
- Vorsatz, die Gewalt oder Drohung mit Gewalt, das Unternehmen im Sinne des § 11 Abs. 1 Nr. 6, die Zielrichtung der Tat, die Bestimmtheit des vorbereiteten Unternehmens und seine hochverräterische Natur, Rädelsführerschaft, die Verbotsentscheidungen und Feststellungen des Bundesverfassungsgerichts und der Verwaltung, die Eigenschaft eines Gegenstands als Propagandamittel oder Kennzeichen samt seiner Zielrichtung, die Handlungsformen des Verbreitens, Herstellens und Verwendens, der privilegierte Zweck der Sozialadäquanzklausel, die geringe Schuld, die untergeordnete Mitwirkung und der minder schwere Fall sind Eingaben und werden nicht hergeleitet. Schuld wird nirgends geprüft.
- Strafrahmen stehen nur als Text im Befund (Mitigation.Range). Die lebenslange Freiheitsstrafe des § 81 Abs. 1 ist im Text als Zusatz zum zeitigen Rahmen von zehn bis fünfzehn Jahren geführt. Der Versuch ist nur dort modelliert, wo das Gesetz ihn ausdrücklich für strafbar erklärt (§ 84 Abs. 1 Satz 2, § 85 Abs. 1 Satz 2); er verlangt Vorsatz, Rädelsführerschaft, den räumlichen Geltungsbereich, die Zielpartei oder -vereinigung und unmittelbares Ansetzen. Das Unternehmen der §§ 81 und 82 erfasst Versuch und Vollendung und ist als Eingabe geführt. § 83 Abs. 1 und 2 setzen ein hochverräterisches Unternehmen im Sinne der §§ 81 und 82 als Eingabe voraus.
- Die Kann-Vorschriften der §§ 83a, 84 Abs. 4 und 5, 85 Abs. 3, 86 Abs. 5 und 86a Abs. 3 stellen nur fest, dass die Voraussetzungen vorliegen, nicht die Ermessensausübung; die Milderung nach § 49 Abs. 2 wird als Strafrahmen mit Mitigation.discretionary angezeigt. In § 83a gilt das freiwillige und ernsthafte Bemühen des Absatzes 3 als Ersatz für das Abwenden der Gefahr oder das Verhindern der Vollendung, wenn der Erfolg ohne Zutun des Täters eintritt. § 84 Abs. 5 Halbsatz 2 (keine Strafe) verlangt im Modell das freiwillige, ernsthafte Bemühen und das erreichte Ziel. § 84 Abs. 3 Satz 2 (Art. 18 GG) und die Verweisung des § 85 Abs. 3 auf § 84 Abs. 4 und 5 sind eigene Aussagen; Abs. 3 des § 85 ist in drei Rechtsfolgen (geringe Schuld, Bemühen, keine Strafe) aufgeteilt.
- Die Sozialadäquanzklausel des § 86 Abs. 4, auf die § 86a Abs. 3 verweist, ist als Ausschluss geführt: Der Tatbestand der Absätze 1 und 2 ist nur festgestellt, wenn keiner der sechs Zwecke (staatsbürgerliche Aufklärung, Abwehr verfassungswidriger Bestrebungen, Kunst oder Wissenschaft, Forschung oder Lehre, Berichterstattung, ähnliche Zwecke) vorliegt; die Klausel selbst ist festgestellt, wenn der Tatbestand im Übrigen erfüllt ist und ein solcher Zweck vorliegt. § 86a Abs. 2 Satz 2 stellt zum Verwechseln ähnliche Kennzeichen gleich; ein ähnliches Kennzeichen genügt im Tatbestand des § 86a Abs. 1.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-80a-incite` | Der Täter fordert in einer Rede im Inland öffentlich zum Angriffskrieg auf. | Aufstacheln zum Verbrechen der Aggression im Geltungsbereich · Aufstacheln zum Verbrechen der Aggression: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 66 | 0 |
| `stgb-80a-private` | Der Täter äußert sich nur im Gespräch unter vier Augen. | — | 68 | 0 |
| `stgb-80a-abroad` | Der Täter äußert sich im Ausland außerhalb des Geltungsbereichs. | — | 68 | 0 |
| `stgb-81-order` | Der Täter unternimmt es, mit Gewalt die verfassungsmäßige Ordnung zu stürzen. | Unternehmen mit Gewalt oder Drohung mit Gewalt · Änderung der verfassungsmäßigen Ordnung des Grundgesetzes · Hochverrat gegen den Bund: lebenslange Freiheitsstrafe oder Freiheitsstrafe von 10 Jahren bis 15 Jahren | 64 | 0 |
| `stgb-81-existence` | Der Täter unternimmt es, mit Gewalt den Bestand der Bundesrepublik zu beeinträchtigen. | Unternehmen mit Gewalt oder Drohung mit Gewalt · Beeinträchtigung des Bestands der Bundesrepublik · Hochverrat gegen den Bund: lebenslange Freiheitsstrafe oder Freiheitsstrafe von 10 Jahren bis 15 Jahren | 64 | 0 |
| `stgb-81-threat` | Der Täter droht mit Gewalt, um die Bundesrepublik zu beeinträchtigen. | Unternehmen mit Gewalt oder Drohung mit Gewalt · Beeinträchtigung des Bestands der Bundesrepublik · Hochverrat gegen den Bund: lebenslange Freiheitsstrafe oder Freiheitsstrafe von 10 Jahren bis 15 Jahren | 64 | 0 |
| `stgb-81-less-severe` | Der Hochverrat ist nach Gesamtwürdigung ein minder schwerer Fall. | Unternehmen mit Gewalt oder Drohung mit Gewalt · Beeinträchtigung des Bestands der Bundesrepublik · Hochverrat gegen den Bund: lebenslange Freiheitsstrafe oder Freiheitsstrafe von 10 Jahren bis 15 Jahren · Minder schwerer Fall des Hochverrats gegen den Bund: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 63 | 0 |
| `stgb-81-no-force` | Der Täter setzt weder Gewalt noch Drohung mit Gewalt ein. | Beeinträchtigung des Bestands der Bundesrepublik | 67 | 0 |
| `stgb-81-no-aim` | Die Gewalt verfolgt weder das eine noch das andere Ziel. | Unternehmen mit Gewalt oder Drohung mit Gewalt | 66 | 0 |
| `stgb-81-no-undertaking` | Der Täter hat das Unternehmen nicht ins Werk gesetzt. | Beeinträchtigung des Bestands der Bundesrepublik | 67 | 0 |
| `stgb-82-territory` | Der Täter unternimmt es, mit Drohung mit Gewalt ein Land einem anderen einzuverleiben. | Unternehmen mit Gewalt oder Drohung mit Gewalt · Einverleibung oder Abtrennung von Landesgebiet · Hochverrat gegen ein Land: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 64 | 0 |
| `stgb-82-order` | Der Täter unternimmt es, mit Gewalt die Verfassungsordnung eines Landes zu ändern. | Unternehmen mit Gewalt oder Drohung mit Gewalt · Änderung der verfassungsmäßigen Ordnung eines Landes · Hochverrat gegen ein Land: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 64 | 0 |
| `stgb-82-less-severe` | Der Hochverrat gegen ein Land ist ein minder schwerer Fall. | Unternehmen mit Gewalt oder Drohung mit Gewalt · Einverleibung oder Abtrennung von Landesgebiet · Hochverrat gegen ein Land: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Minder schwerer Fall des Hochverrats gegen ein Land: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 63 | 0 |
| `stgb-82-no-aim` | Die Tat richtet sich nur gegen den Bund, nicht gegen ein Land. | Unternehmen mit Gewalt oder Drohung mit Gewalt · Beeinträchtigung des Bestands der Bundesrepublik · Hochverrat gegen den Bund: lebenslange Freiheitsstrafe oder Freiheitsstrafe von 10 Jahren bis 15 Jahren | 64 | 0 |
| `stgb-83-federal` | Der Täter bereitet einen bestimmten Umsturz gegen den Bund vor. | Vorbereiten eines bestimmten hochverräterischen Unternehmens gegen den Bund · Vorbereitung eines hochverräterischen Unternehmens gegen den Bund: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 66 | 0 |
| `stgb-83-federal-less` | Die Vorbereitung gegen den Bund ist ein minder schwerer Fall. | Vorbereiten eines bestimmten hochverräterischen Unternehmens gegen den Bund · Vorbereitung eines hochverräterischen Unternehmens gegen den Bund: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Minder schwerer Fall der Vorbereitung gegen den Bund: Freiheitsstrafe von 1 Jahr bis 5 Jahren | 65 | 0 |
| `stgb-83-land` | Der Täter bereitet einen bestimmten Umsturz gegen ein Land vor. | Vorbereiten eines bestimmten hochverräterischen Unternehmens gegen ein Land · Vorbereitung eines hochverräterischen Unternehmens gegen ein Land: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 66 | 0 |
| `stgb-83-not-specific` | Das vorbereitete Unternehmen ist nicht bestimmt. | — | 68 | 0 |
| `stgb-83-no-preparation` | Der Täter bereitet nichts vor. | — | 68 | 0 |
| `stgb-83a-abandon` | Der Täter gibt die Ausführung auf und wendet die erkannte Gefahr ab. | Unternehmen mit Gewalt oder Drohung mit Gewalt · Beeinträchtigung des Bestands der Bundesrepublik · Hochverrat gegen den Bund: lebenslange Freiheitsstrafe oder Freiheitsstrafe von 10 Jahren bis 15 Jahren · Tätige Reue bei Hochverrat: Milderung nach § 49 Abs. 2 (Freiheitsstrafe von 1 Monat bis 15 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen) oder Absehen von Strafe möglich (§ 82: Milderung nach § 49 Abs. 2 (Freiheitsstrafe von 1 Monat bis 10 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen) oder Absehen von Strafe möglich) · Aufgeben der weiteren Ausführung und Abwenden der Gefahr | 62 | 0 |
| `stgb-83a-prevent` | Der Täter verhindert freiwillig die Vollendung der Tat. | Unternehmen mit Gewalt oder Drohung mit Gewalt · Beeinträchtigung des Bestands der Bundesrepublik · Hochverrat gegen den Bund: lebenslange Freiheitsstrafe oder Freiheitsstrafe von 10 Jahren bis 15 Jahren · Tätige Reue bei Hochverrat: Milderung nach § 49 Abs. 2 (Freiheitsstrafe von 1 Monat bis 15 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen) oder Absehen von Strafe möglich (§ 82: Milderung nach § 49 Abs. 2 (Freiheitsstrafe von 1 Monat bis 10 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen) oder Absehen von Strafe möglich) · Freiwilliges Verhindern der Vollendung | 61 | 0 |
| `stgb-83a-effort` | Die Gefahr schwindet ohne sein Zutun, er hat sich aber freiwillig und ernsthaft bemüht. | Unternehmen mit Gewalt oder Drohung mit Gewalt · Änderung der verfassungsmäßigen Ordnung des Grundgesetzes · Hochverrat gegen den Bund: lebenslange Freiheitsstrafe oder Freiheitsstrafe von 10 Jahren bis 15 Jahren · Tätige Reue bei Hochverrat: Milderung nach § 49 Abs. 2 (Freiheitsstrafe von 1 Monat bis 15 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen) oder Absehen von Strafe möglich (§ 82: Milderung nach § 49 Abs. 2 (Freiheitsstrafe von 1 Monat bis 10 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen) oder Absehen von Strafe möglich) · Aufgeben der weiteren Ausführung und Abwenden der Gefahr · Freiwilliges Verhindern der Vollendung · Freiwilliges und ernsthaftes Bemühen genügt | 59 | 0 |
| `stgb-83a-preparation` | Der Täter gibt sein Vorhaben auf und wendet die von ihm verursachte Gefahr ab. | Vorbereiten eines bestimmten hochverräterischen Unternehmens gegen den Bund · Vorbereitung eines hochverräterischen Unternehmens gegen den Bund: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Aufgeben der weiteren Ausführung und Abwenden der Gefahr · Tätige Reue bei der Vorbereitung: Milderung nach § 49 Abs. 2 (Freiheitsstrafe von 1 Monat bis 10 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen) oder Absehen von Strafe möglich · Aufgeben des Vorhabens und Abwenden der verursachten Gefahr | 63 | 0 |
| `stgb-83a-involuntary` | Der Täter gibt die Tat nur unter äußerem Zwang auf. | Unternehmen mit Gewalt oder Drohung mit Gewalt · Beeinträchtigung des Bestands der Bundesrepublik · Hochverrat gegen den Bund: lebenslange Freiheitsstrafe oder Freiheitsstrafe von 10 Jahren bis 15 Jahren | 64 | 0 |
| `stgb-83a-no-effort` | Die Gefahr schwindet ohne sein Zutun, ein ernsthaftes Bemühen fehlt. | Unternehmen mit Gewalt oder Drohung mit Gewalt · Beeinträchtigung des Bestands der Bundesrepublik · Hochverrat gegen den Bund: lebenslange Freiheitsstrafe oder Freiheitsstrafe von 10 Jahren bis 15 Jahren | 64 | 0 |
| `stgb-83a-no-caused-danger` | Die Gefahr bei der Vorbereitung hat der Täter nicht verursacht. | Vorbereiten eines bestimmten hochverräterischen Unternehmens gegen den Bund · Vorbereitung eines hochverräterischen Unternehmens gegen den Bund: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Aufgeben der weiteren Ausführung und Abwenden der Gefahr | 65 | 0 |
| `stgb-84-banned` | Der Rädelsführer hält eine für verfassungswidrig erklärte Partei zusammen. | Rädelsführer oder Hintermann hält den Zusammenhalt aufrecht · Vom Bundesverfassungsgericht für verfassungswidrig erklärte Partei · Fortführung einer für verfassungswidrig erklärten Partei: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 64 | 0 |
| `stgb-84-successor` | Der Hintermann hält die Ersatzorganisation einer verbotenen Partei zusammen. | Rädelsführer oder Hintermann hält den Zusammenhalt aufrecht · Ersatzorganisation einer verbotenen Partei · Fortführung einer für verfassungswidrig erklärten Partei: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 64 | 0 |
| `stgb-84-attempt` | Der Rädelsführer setzt zur Fortführung der verbotenen Partei an. | Vom Bundesverfassungsgericht für verfassungswidrig erklärte Partei · Versuch der Fortführung ist strafbar | 66 | 0 |
| `stgb-84-no-leader` | Der Täter ist weder Rädelsführer noch Hintermann. | Vom Bundesverfassungsgericht für verfassungswidrig erklärte Partei | 67 | 0 |
| `stgb-84-no-party` | Die Partei ist nicht verboten und keine Ersatzorganisation. | Rädelsführer oder Hintermann hält den Zusammenhalt aufrecht | 66 | 0 |
| `stgb-84-member` | Der Täter betätigt sich als Mitglied der verbotenen Partei. | Vom Bundesverfassungsgericht für verfassungswidrig erklärte Partei · Betätigung als Mitglied einer solchen Partei · Mitgliedschaft oder Unterstützung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 65 | 0 |
| `stgb-84-support` | Der Täter unterstützt die weitere Betätigung der verbotenen Partei. | Vom Bundesverfassungsgericht für verfassungswidrig erklärte Partei · Unterstützen des Zusammenhalts oder der weiteren Betätigung · Mitgliedschaft oder Unterstützung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 65 | 0 |
| `stgb-84-decision` | Der Täter handelt einer Sachentscheidung des Bundesverfassungsgerichts zuwider. | Zuwiderhandeln gegen eine Sachentscheidung oder vollziehbare Maßnahme · Zuwiderhandeln gegen Entscheidungen des Bundesverfassungsgerichts: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 66 | 0 |
| `stgb-84-article-18` | Die Sachentscheidung ist im Verfahren nach Artikel 18 des Grundgesetzes ergangen. | Zuwiderhandeln gegen Entscheidungen des Bundesverfassungsgerichts: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Verfahren nach Artikel 18 des Grundgesetzes steht gleich | 66 | 0 |
| `stgb-84-measure` | Der Täter missachtet eine vollziehbare Maßnahme im Vollzug der Entscheidung. | Zuwiderhandeln gegen eine Sachentscheidung oder vollziehbare Maßnahme · Zuwiderhandeln gegen Entscheidungen des Bundesverfassungsgerichts: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 66 | 0 |
| `stgb-84-minor-participant` | Der Mitläufer hat nur geringe Schuld und eine untergeordnete Rolle. | Vom Bundesverfassungsgericht für verfassungswidrig erklärte Partei · Betätigung als Mitglied einer solchen Partei · Mitgliedschaft oder Unterstützung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Milderung oder Absehen von Strafe bei geringer Schuld und untergeordneter Mitwirkung | 64 | 0 |
| `stgb-84-major-participant` | Der Mitläufer hat geringe Schuld, spielte aber keine untergeordnete Rolle. | Vom Bundesverfassungsgericht für verfassungswidrig erklärte Partei · Betätigung als Mitglied einer solchen Partei · Mitgliedschaft oder Unterstützung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 65 | 0 |
| `stgb-84-repentance` | Das Mitglied bemüht sich freiwillig und ernsthaft, das Fortbestehen der Partei zu verhindern. | Vom Bundesverfassungsgericht für verfassungswidrig erklärte Partei · Betätigung als Mitglied einer solchen Partei · Mitgliedschaft oder Unterstützung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Milderung oder Absehen von Strafe bei freiwilligem und ernsthaftem Bemühen | 64 | 0 |
| `stgb-84-goal-reached` | Das Bemühen führt dazu, dass die Partei nicht fortbesteht. | Vom Bundesverfassungsgericht für verfassungswidrig erklärte Partei · Betätigung als Mitglied einer solchen Partei · Mitgliedschaft oder Unterstützung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Milderung oder Absehen von Strafe bei freiwilligem und ernsthaftem Bemühen · Keine Strafe, wenn das Ziel erreicht wird | 63 | 0 |
| `stgb-84-involuntary-effort` | Das Bemühen des Mitglieds geschieht unfreiwillig. | Vom Bundesverfassungsgericht für verfassungswidrig erklärte Partei · Betätigung als Mitglied einer solchen Partei · Mitgliedschaft oder Unterstützung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 65 | 0 |
| `stgb-85-successor-party` | Der Rädelsführer hält die nach dem Parteiengesetz festgestellte Ersatzorganisation zusammen. | Rädelsführer oder Hintermann hält den Zusammenhalt aufrecht · Ersatzorganisation einer verbotenen Partei nach § 33 Abs. 3 ParteiG · Verstoß gegen ein Vereinigungsverbot: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 64 | 0 |
| `stgb-85-banned-association` | Der Hintermann hält eine unanfechtbar verbotene Vereinigung zusammen. | Rädelsführer oder Hintermann hält den Zusammenhalt aufrecht · Verbotene Vereinigung oder ihre Ersatzorganisation · Verstoß gegen ein Vereinigungsverbot: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 64 | 0 |
| `stgb-85-successor-association` | Der Rädelsführer führt die Ersatzorganisation einer verbotenen Vereinigung. | Rädelsführer oder Hintermann hält den Zusammenhalt aufrecht · Verbotene Vereinigung oder ihre Ersatzorganisation · Verstoß gegen ein Vereinigungsverbot: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 64 | 0 |
| `stgb-85-attempt` | Der Rädelsführer setzt zur Fortführung der verbotenen Vereinigung an. | Ersatzorganisation einer verbotenen Partei nach § 33 Abs. 3 ParteiG · Versuch des Verstoßes ist strafbar | 66 | 0 |
| `stgb-85-no-ban` | Die Vereinigung ist weder verboten noch Ersatzorganisation. | Rädelsführer oder Hintermann hält den Zusammenhalt aufrecht | 66 | 0 |
| `stgb-85-member` | Der Täter betätigt sich als Mitglied der verbotenen Vereinigung. | Verbotene Vereinigung oder ihre Ersatzorganisation · Betätigung als Mitglied einer solchen Partei oder Vereinigung · Mitgliedschaft oder Unterstützung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 65 | 0 |
| `stgb-85-support` | Der Täter unterstützt die verbotene Vereinigung. | Verbotene Vereinigung oder ihre Ersatzorganisation · Unterstützen des Zusammenhalts oder der weiteren Betätigung · Mitgliedschaft oder Unterstützung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 65 | 0 |
| `stgb-85-minor-participant` | Der Mitläufer der Vereinigung hat geringe Schuld und untergeordnete Bedeutung. | Verbotene Vereinigung oder ihre Ersatzorganisation · Betätigung als Mitglied einer solchen Partei oder Vereinigung · Mitgliedschaft oder Unterstützung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · § 84 Abs. 4: Milderung oder Absehen bei geringer Schuld und untergeordneter Mitwirkung | 64 | 0 |
| `stgb-85-repentance` | Das Mitglied bemüht sich freiwillig und ernsthaft, das Fortbestehen der Vereinigung zu verhindern. | Verbotene Vereinigung oder ihre Ersatzorganisation · Betätigung als Mitglied einer solchen Partei oder Vereinigung · Mitgliedschaft oder Unterstützung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · § 84 Abs. 5 Halbsatz 1: Milderung oder Absehen bei freiwilligem und ernsthaftem Bemühen | 64 | 0 |
| `stgb-85-goal-reached` | Das Bemühen führt dazu, dass die Vereinigung nicht fortbesteht. | Verbotene Vereinigung oder ihre Ersatzorganisation · Betätigung als Mitglied einer solchen Partei oder Vereinigung · Mitgliedschaft oder Unterstützung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · § 84 Abs. 5 Halbsatz 1: Milderung oder Absehen bei freiwilligem und ernsthaftem Bemühen · § 84 Abs. 5 Halbsatz 2: Keine Strafe, wenn das Ziel erreicht wird | 63 | 0 |
| `stgb-86-party` | Der Täter verteilt im Inland Flugblätter einer verbotenen Partei. | Propagandamittel einer verbotenen Partei · Verbreiten, Zugänglichmachen oder Herstellen zur Verbreitung · Verbreiten von Propagandamitteln: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Inhalt gegen die freiheitliche demokratische Grundordnung gerichtet | 63 | 0 |
| `stgb-86-association` | Der Täter macht Schriften einer verbotenen Vereinigung öffentlich zugänglich. | Propagandamittel einer verbotenen Vereinigung · Verbreiten, Zugänglichmachen oder Herstellen zur Verbreitung · Verbreiten von Propagandamitteln: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Inhalt gegen die freiheitliche demokratische Grundordnung gerichtet | 63 | 0 |
| `stgb-86-foreign` | Der Täter führt Material einer ausländischen Stelle für eine verbotene Vereinigung ein. | Propagandamittel einer ausländischen Stelle für diese Organisationen · Verbreiten, Zugänglichmachen oder Herstellen zur Verbreitung · Verbreiten von Propagandamitteln: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Inhalt gegen die freiheitliche demokratische Grundordnung gerichtet | 63 | 0 |
| `stgb-86-nazi` | Der Täter hält Schriften vorrätig, die nationalsozialistische Bestrebungen fortsetzen sollen. | Inhalt zur Fortsetzung nationalsozialistischer Bestrebungen · Verbreiten, Zugänglichmachen oder Herstellen zur Verbreitung · Verbreiten von Propagandamitteln: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Inhalt gegen die freiheitliche demokratische Grundordnung gerichtet | 63 | 0 |
| `stgb-86-annex` | Der Täter verbreitet Propagandamittel einer in der EU-Terrorliste aufgeführten Organisation. | Verbreiten, Zugänglichmachen oder Herstellen zur Verbreitung · Propagandamittel einer Organisation nach der EU-Terrorliste: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Inhalt gegen Bestand oder Sicherheit eines Staates gerichtet | 64 | 0 |
| `stgb-86-science` | Der Historiker verbreitet das Propagandamittel zu Lehrzwecken. | Propagandamittel einer verbotenen Partei · Verbreiten, Zugänglichmachen oder Herstellen zur Verbreitung · Inhalt gegen die freiheitliche demokratische Grundordnung gerichtet · Sozialadäquanzklausel: Tatbestand ausgeschlossen | 63 | 0 |
| `stgb-86-reporting` | Die Zeitung zeigt das Propagandamittel in einer Berichterstattung über das Zeitgeschehen. | Propagandamittel einer verbotenen Partei · Verbreiten, Zugänglichmachen oder Herstellen zur Verbreitung · Inhalt gegen die freiheitliche demokratische Grundordnung gerichtet · Sozialadäquanzklausel: Tatbestand ausgeschlossen | 63 | 0 |
| `stgb-86-annex-science` | Die Forscherin verbreitet das Material der aufgeführten Organisation zu Forschungszwecken. | Verbreiten, Zugänglichmachen oder Herstellen zur Verbreitung · Inhalt gegen Bestand oder Sicherheit eines Staates gerichtet · Sozialadäquanzklausel: Tatbestand ausgeschlossen | 64 | 0 |
| `stgb-86-no-content` | Der Inhalt richtet sich nicht gegen die freiheitliche demokratische Grundordnung. | Propagandamittel einer verbotenen Partei · Verbreiten, Zugänglichmachen oder Herstellen zur Verbreitung | 65 | 0 |
| `stgb-86-no-state-content` | Der Inhalt der aufgeführten Organisation richtet sich nicht gegen Bestand oder Sicherheit eines Staates. | Verbreiten, Zugänglichmachen oder Herstellen zur Verbreitung | 66 | 0 |
| `stgb-86-no-handling` | Der Täter besitzt das Propagandamittel nur und gibt es nicht weiter. | Propagandamittel einer verbotenen Partei · Inhalt gegen die freiheitliche demokratische Grundordnung gerichtet | 66 | 0 |
| `stgb-86-low-guilt` | Der Täter verbreitet das Propagandamittel mit geringer Schuld. | Propagandamittel einer verbotenen Partei · Verbreiten, Zugänglichmachen oder Herstellen zur Verbreitung · Verbreiten von Propagandamitteln: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Inhalt gegen die freiheitliche demokratische Grundordnung gerichtet · Absehen von Strafe bei geringer Schuld möglich | 62 | 0 |
| `stgb-86a-spread` | Der Täter verbreitet im Inland Fahnen einer verbotenen Organisation. | Verwenden von Kennzeichen verbotener Organisationen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Verbreiten oder Verwenden von Kennzeichen im Inland · Kennzeichen sind namentlich Fahnen, Abzeichen, Uniformstücke, Parolen und Grußformen | 65 | 0 |
| `stgb-86a-use` | Der Täter zeigt öffentlich in einer Versammlung ein Kennzeichen einer verbotenen Organisation. | Verwenden von Kennzeichen verbotener Organisationen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Verbreiten oder Verwenden von Kennzeichen im Inland · Kennzeichen sind namentlich Fahnen, Abzeichen, Uniformstücke, Parolen und Grußformen | 65 | 0 |
| `stgb-86a-produce` | Der Täter stellt Aufkleber mit dem Kennzeichen her, um sie zu verbreiten. | Verwenden von Kennzeichen verbotener Organisationen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Herstellen, Vorrätighalten, Ein- oder Ausführen eines Inhalts mit Kennzeichen · Kennzeichen sind namentlich Fahnen, Abzeichen, Uniformstücke, Parolen und Grußformen | 65 | 0 |
| `stgb-86a-similar` | Der Täter verbreitet ein dem Kennzeichen zum Verwechseln ähnliches Abzeichen. | Verwenden von Kennzeichen verbotener Organisationen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Verbreiten oder Verwenden von Kennzeichen im Inland · Zum Verwechseln ähnliche Kennzeichen stehen gleich | 65 | 0 |
| `stgb-86a-science` | Das Museum zeigt das Kennzeichen zu wissenschaftlichen Zwecken. | Verbreiten oder Verwenden von Kennzeichen im Inland · Kennzeichen sind namentlich Fahnen, Abzeichen, Uniformstücke, Parolen und Grußformen · Sozialadäquanzklausel: Tatbestand ausgeschlossen | 65 | 0 |
| `stgb-86a-no-organisation` | Das Zeichen gehört keiner der bezeichneten Organisationen. | Kennzeichen sind namentlich Fahnen, Abzeichen, Uniformstücke, Parolen und Grußformen | 67 | 0 |
| `stgb-86a-not-symbol` | Das Zeichen ist weder Kennzeichen noch ihm zum Verwechseln ähnlich. | — | 68 | 0 |
| `stgb-86a-abroad` | Der Täter verbreitet das Kennzeichen nur außerhalb des Inlands. | Kennzeichen sind namentlich Fahnen, Abzeichen, Uniformstücke, Parolen und Grußformen | 67 | 0 |
| `stgb-86a-low-guilt` | Der Täter verwendet das Kennzeichen mit geringer Schuld. | Verwenden von Kennzeichen verbotener Organisationen: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Verbreiten oder Verwenden von Kennzeichen im Inland · Kennzeichen sind namentlich Fahnen, Abzeichen, Uniformstücke, Parolen und Grußformen · Absehen von Strafe bei geringer Schuld möglich | 64 | 0 |

## Diebstahl, besonders schwerer Fall, qualifizierter Diebstahl und Antragserfordernis nach §§ 242–244, 248a StGB

[Quellenzuordnung](../sources/stgb-packages/theft.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/Theft.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 242 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 243 | 3 | 2 | 0 | 0 | Teilinventar |
| § 244 | 3 | 0 | 0 | 0 | Teilinventar |
| § 248a | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Tatbestandsmerkmale, Geringwertigkeit, verwirklichte Regelbeispiele und Qualifikationsmerkmale sind Eingaben; die Wertgrenze der Geringwertigkeit ist gesetzlich nicht bestimmt.
- Ob ein unbenannter besonders schwerer Fall vorliegt, ist nicht modelliert; die Regelwirkung kann als widerlegt eingegeben werden.
- Unterschlagung (§ 246), Haus- und Familiendiebstahl (§ 247) und die Einzelheiten der Regelbeispiele und Qualifikationen sind nicht Teil des Pakets.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-242-shoplifting` | Ladendiebstahl einer Tafel Schokolade. | Diebstahl: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt | 2 | 0 |
| `stgb-248a-public-interest` | Geringwertige Sache, die Staatsanwaltschaft bejaht das öffentliche Interesse. | Diebstahl: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 3 | 0 |
| `stgb-242-attempt` | Der Täter wird vor der Wegnahme gestellt. | Versuchter Diebstahl: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 3 | 0 |
| `stgb-242-borrowing` | Der Täter will das Fahrrad nur kurz benutzen und zurückbringen. | — | 4 | 0 |
| `stgb-243-break-in` | Einbruch in einen Geschäftsraum. | Diebstahl: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall des Diebstahls: Freiheitsstrafe von 3 Monaten bis 10 Jahren | 2 | 0 |
| `stgb-243-2-petty` | Einbruch in einen Geschäftsraum, erbeutet wird nur eine geringwertige Sache. | Diebstahl: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt | 2 | 0 |
| `stgb-243-7-weapon` | Diebstahl einer erlaubnispflichtigen Handfeuerwaffe von geringem Wert. | Diebstahl: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall des Diebstahls: Freiheitsstrafe von 3 Monaten bis 10 Jahren · Die Tat wird nur auf Antrag verfolgt | 1 | 0 |
| `stgb-244-weapon` | Der Ladendieb führt ein Messer bei sich. | Diebstahl: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Diebstahl mit Waffen, Bandendiebstahl oder Wohnungseinbruchdiebstahl: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 2 | 0 |
| `stgb-244-4-flat` | Einbruch in eine dauerhaft genutzte Privatwohnung. | Diebstahl: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Diebstahl mit Waffen, Bandendiebstahl oder Wohnungseinbruchdiebstahl: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 2 | 0 |
| `stgb-244-3-less-severe` | Einbruch in eine leerstehende Ferienwohnung, minder schwerer Fall. | Diebstahl: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Diebstahl mit Waffen, Bandendiebstahl oder Wohnungseinbruchdiebstahl: Freiheitsstrafe von 3 Monaten bis 5 Jahren | 2 | 0 |

## Gesetzlichkeit, zeitliche und örtliche Geltung nach §§ 1–4, 8, 9 StGB

[Quellenzuordnung](../sources/stgb-packages/time-and-place.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/TimeAndPlace.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 1 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 2 | 7 | 3 | 0 | 0 | als vollständig ausgewiesen |
| § 3 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 4 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 8 | 2 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 9 | 3 | 1 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Die Fassungen einer Strafvorschrift werden mit Inkrafttreten und einem festgestellten Rang der Strafdrohung erfasst; welche Fassung milder ist, ist eine Wertung im Einzelfall und geht als Rang ein. Rang 0 bedeutet, dass die Tat nicht mehr mit Strafe bedroht ist.
- § 1 wird gegen die beim Beginn der Handlung geltende Fassung geprüft. Ob eine Vorschrift ein Zeitgesetz ist und ob ein Gesetz nach § 2 Abs. 4 Satz 2 etwas anderes bestimmt, ist festgestellt.
- Die Örtlichkeit nach §§ 3, 4 und 9 beruht auf festgestellten Handlungs- und Erfolgsorten. Die Auslandstaten nach §§ 5–7 sind nicht Teil des Pakets.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-2-milder-later` | Nach der Tat wird die Strafdrohung erst verschärft und vor dem Urteil gemildert. | Die Tat kann bestraft werden · Strafe, Nebenfolgen und Einziehung richten sich nach der Fassung F2026 · Über Maßregeln wird nach der Fassung F2026 entschieden | 0 | 0 |
| `stgb-2-harsher-later` | Die Strafdrohung wird nach der Tat verschärft. | Die Tat kann bestraft werden · Strafe, Nebenfolgen und Einziehung richten sich nach der Fassung F2020 · Über Maßregeln wird nach der Fassung F2025 entschieden | 0 | 0 |
| `stgb-2-2-continuing` | Die Tat dauert über eine Verschärfung hinaus an. | Die Tat kann bestraft werden · Strafe, Nebenfolgen und Einziehung richten sich nach der Fassung F2025 · Über Maßregeln wird nach der Fassung F2025 entschieden | 0 | 0 |
| `stgb-2-3-repealed` | Die Strafvorschrift wird vor dem Urteil aufgehoben. | Strafe, Nebenfolgen und Einziehung richten sich nach der Fassung Aufhebung2026 · Über Maßregeln wird nach der Fassung Aufhebung2026 entschieden | 1 | 0 |
| `stgb-1-retroactive` | Die Handlung lag vor dem Inkrafttreten der Strafvorschrift. | — | 3 | 0 |
| `stgb-2-4-temporary` | Verstoß gegen ein befristetes Gesetz, das vor dem Urteil ausläuft. | Die Tat kann bestraft werden · Strafe, Nebenfolgen und Einziehung richten sich nach der Fassung Zeitgesetz2025 · Über Maßregeln wird nach der Fassung Auslaufen2025 entschieden | 0 | 0 |
| `stgb-2-4-exception` | Das Auslaufgesetz bestimmt, dass Altfälle nicht mehr verfolgt werden. | Strafe, Nebenfolgen und Einziehung richten sich nach der Fassung Auslaufen2025 · Über Maßregeln wird nach der Fassung Auslaufen2025 entschieden | 1 | 0 |
| `stgb-9-1-result-in-germany` | Ein Schuss über die Grenze trifft im Inland. | Das deutsche Strafrecht gilt für die Tat | 0 | 0 |
| `stgb-4-flag` | Die Tat geschieht im Ausland an Bord eines Schiffs unter deutscher Flagge. | Das deutsche Strafrecht gilt für die Tat | 0 | 0 |
| `stgb-3-foreign` | Handlung und Erfolg liegen vollständig im Ausland. | — | 1 | 0 |
| `stgb-9-2-domestic-helper` | Ein Gehilfe unterstützt von Köln aus eine Auslandstat, die am Tatort straflos ist. | Das deutsche Strafrecht gilt für die Teilnahme | 0 | 0 |

## Gefährliche Eingriffe in den Straßenverkehr und räuberischer Angriff auf Kraftfahrer nach §§ 315b, 316a StGB

[Quellenzuordnung](../sources/stgb-packages/traffic-interference.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/TrafficInterference.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 315b | 11 | 11 | 0 | 0 | als vollständig ausgewiesen |
| § 316a | 5 | 5 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Modelliert sind § 315b Abs. 1 bis 5 und § 316a Abs. 1 bis 3. § 315b Abs. 3 ist als Merkmal der Eingabe modelliert: Ob die Voraussetzungen des § 315 Abs. 3 (Absicht, einen Unglücksfall herbeizuführen oder eine andere Straftat zu ermöglichen oder zu verdecken, oder Gefährdung einer großen Zahl von Menschen) vorliegen, wird nicht hergeleitet.
- Verkehrsfremder Eingriff (Außeneingriff oder Inneneingriff mit Schädigungsvorsatz, nicht bloßes Fehlverhalten im Verkehr), konkrete Gefahr, Vorsatz und Fahrlässigkeit, Tatentschluss und unmittelbares Ansetzen, minder schwerer Fall sowie Todesfolge (wenigstens leichtfertig) sind festgestellte Eingaben und werden nicht aus Sachverhaltsdetails abgeleitet.
- Bei § 316a sind Raubabsicht, Kraftfahrzeug, Opferstellung, Angriff und das Ausnutzen der besonderen Verhältnisse des Straßenverkehrs Eingaben; Raub, räuberischer Diebstahl und räuberische Erpressung (§§ 249, 250, 252, 255) werden nicht geprüft. Das Ausnutzen wird nur als Verkehrseinbindung des Opfers plus Ausnutzen abgebildet. Strafrahmen: Mindest- und Höchstdauer in Monaten (Höchstmaß 15 Jahre bei zeitiger Freiheitsstrafe); Konkurrenzen und Strafzumessung bleiben außer Betracht.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-315b-nr1` | Karl lockert nachts die Radmuttern an einem fremden Auto auf einem Parkplatz an der Straße; der später fahrende Halter verliert ein Rad und gerät in Lebensgefahr. | Gefährlicher Eingriff durch Zerstören oder Beschädigen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 0 |
| `stgb-315b-nr2` | Karl legt einen Baumstamm quer auf eine Landstraße; ein Motorradfahrer kann nur knapp bremsen. | Gefährlicher Eingriff durch Hindernisbereiten: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 0 |
| `stgb-315b-nr3` | Karl wirft von einer Brücke Steine auf die Autobahn und beschädigt ein Fahrzeug von bedeutendem Wert. | Gefährlicher Eingriff durch ähnlichen Eingriff: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 0 |
| `stgb-315b-foreign-missing` | Karl überholt auf der Landstraße riskant und drängt einen Radfahrer ab; es liegt nur ein Verkehrsverstoß, kein verkehrsfeindlicher Eingriff vor. | — | 8 | 0 |
| `stgb-315b-no-danger` | Karl legt einen Baumstamm quer auf die Straße, doch ein Passant räumt ihn weg, bevor jemand gefährdet wird. | — | 8 | 0 |
| `stgb-315b-attempt` | Karl will einen Pkw von der Brücke aus mit einem Stein treffen; der Stein verfehlt die Fahrbahn. | Versuchter gefährlicher Eingriff in den Straßenverkehr | 7 | 0 |
| `stgb-315b-3-qualified` | Karl legt das Hindernis in der Absicht aus, einen Unfall herbeizuführen, um den Fahrer auszurauben. | Gefährlicher Eingriff durch Hindernisbereiten: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Qualifizierter gefährlicher Eingriff: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 6 | 0 |
| `stgb-315b-3-minor` | Der Täter legt das Hindernis in Unfallabsicht, der Eingriff ist aber ungewöhnlich harmlos. | Gefährlicher Eingriff durch Hindernisbereiten: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Qualifizierter gefährlicher Eingriff: Freiheitsstrafe von 1 Jahr bis 10 Jahren · Minder schwerer Fall der Qualifikation: Freiheitsstrafe von 6 Monaten bis 5 Jahren | 5 | 0 |
| `stgb-315b-4-negligent-danger` | Karl legt vorsätzlich ein Hindernis aus und rechnet fahrlässig nicht damit, dass jemand gefährdet wird. | Vorsätzlicher Eingriff, fahrlässig verursachte Gefahr: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 0 |
| `stgb-315b-5-negligent-both` | Karl lässt beim Schneiden einer Hecke fahrlässig Äste auf die Fahrbahn fallen und gefährdet fahrlässig einen Radfahrer. | Fahrlässiger Eingriff und fahrlässig verursachte Gefahr: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 7 | 0 |
| `stgb-316a-1-robbery` | Max steigt an der Ampel in ein fremdes Auto, würgt die Fahrerin und nimmt ihr bei laufendem Verkehr die Handtasche ab. | Räuberischer Angriff auf Kraftfahrer: Freiheitsstrafe von 5 Jahren bis 15 Jahren | 2 | 0 |
| `stgb-316a-1-standing` | Max überfällt den Fahrer, der geparkt hat, ausgestiegen ist und Einkäufe verlädt; der Fahrer ist nicht mit Verkehrsvorgängen befasst. | — | 3 | 0 |
| `stgb-316a-1-no-purpose` | Max schlägt in der Fahrt auf den Fahrer ein, weil er sich über dessen Fahrweise ärgert; Raubabsicht fehlt. | — | 3 | 0 |
| `stgb-316a-2-minor` | Max bedroht den Fahrer an der Ampel nur kurz mit der Faust und erbeutet fünf Euro. | Räuberischer Angriff auf Kraftfahrer: Freiheitsstrafe von 5 Jahren bis 15 Jahren · Minder schwerer Fall: Freiheitsstrafe von 1 Jahr bis 10 Jahren | 1 | 0 |
| `stgb-316a-3-death` | Der Überfallene verliert bei dem Angriff die Kontrolle über das Auto und stirbt; Max hat dies wenigstens leichtfertig verursacht. | Räuberischer Angriff auf Kraftfahrer: Freiheitsstrafe von 5 Jahren bis 15 Jahren · Räuberischer Angriff mit Todesfolge: lebenslange Freiheitsstrafe | 1 | 0 |
| `stgb-316a-3-no-reckless` | Der Fahrer stirbt durch einen vom Angriff unabhängigen Herzinfarkt. | Räuberischer Angriff auf Kraftfahrer: Freiheitsstrafe von 5 Jahren bis 15 Jahren | 2 | 0 |

## Unerlaubtes Entfernen vom Unfallort, Gefährdung des Straßenverkehrs und Trunkenheit im Verkehr nach §§ 142, 315c, 316 StGB

[Quellenzuordnung](../sources/stgb-packages/traffic-offences.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/TrafficOffences.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 142 | 12 | 5 | 0 | 0 | als vollständig ausgewiesen |
| § 315c | 8 | 4 | 0 | 0 | Teilinventar |
| § 316 | 4 | 3 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Unfall, Unfallbeteiligung, Feststellungsinteresse, angemessene Wartezeit, Bereitschaft Dritter und Unverzüglichkeit sind Eingaben; die angemessene Wartezeit wird nicht berechnet.
- Die tätige Reue nach § 142 Abs. 4 wird als Pflichtmilderung nach § 49 Abs. 1 ausgewiesen; das Absehen von Strafe liegt im Ermessen des Gerichts und wird nur genannt.
- Fahruntüchtigkeit ist Eingabe; Blutalkoholgrenzwerte stehen nicht im Gesetz und sind nicht modelliert. Die konkrete Gefahr für Leib oder Leben oder fremde Sachen von bedeutendem Wert ist Eingabe.
- Die Verstöße des § 315c Abs. 1 Nr. 2 Buchst. a bis g werden nur als Nummern 1 bis 7 unterschieden; der Versuch nach § 315c Abs. 2 ist nicht modelliert.
- § 316 tritt zurück, wenn § 315c Abs. 1 oder 3 verwirklicht ist oder die Tat nach § 315a (Eingabe) strafbar ist; § 315a selbst ist nicht modelliert.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-142-leaving` | Die Fahrerin streift ein parkendes Auto und fährt weiter, ohne zu warten. | Unerlaubtes Entfernen vom Unfallort: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Unfallbeteiligter im Sinne des § 142 | 3 | 0 |
| `stgb-142-waited` | Die Fahrerin wartet eine Stunde, niemand erscheint, dann fährt sie ohne Nachricht weg. | Unerlaubtes Entfernen durch unterlassene nachträgliche Feststellung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Unfallbeteiligter im Sinne des § 142 | 3 | 0 |
| `stgb-142-justified` | Die verletzte Fahrerin lässt sich ins Krankenhaus fahren und meldet sich nicht. | Unerlaubtes Entfernen durch unterlassene nachträgliche Feststellung: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Unfallbeteiligter im Sinne des § 142 | 3 | 0 |
| `stgb-142-enabled-later` | Die verletzte Fahrerin meldet sich aus dem Krankenhaus sofort bei der Polizei. | Die Pflicht zur nachträglichen Ermöglichung der Feststellungen ist erfüllt · Unfallbeteiligter im Sinne des § 142 | 3 | 0 |
| `stgb-142-no-interest` | Die Fahrerin rollt gegen einen Poller, der unbeschädigt bleibt, und fährt weiter. | Unfallbeteiligter im Sinne des § 142 | 4 | 0 |
| `stgb-142-relief` | Die Fahrerin streift nachts ein parkendes Auto und meldet sich am Morgen bei der Polizei. | Unerlaubtes Entfernen vom Unfallort: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Pflicht zur nachträglichen Ermöglichung der Feststellungen ist erfüllt · Pflichtmilderung nach § 49 Abs. 1 (Freiheitsstrafe von 1 Monat bis 2 Jahren und 3 Monaten oder Geldstrafe von 5 bis 270 Tagessätzen) oder Absehen von Strafe · Unfallbeteiligter im Sinne des § 142 | 1 | 0 |
| `stgb-142-frustrated` | Die Fahrerin meldet sich bei der Polizei, trinkt aber vorher Alkohol nach, um die Feststellung zu vereiteln. | Unerlaubtes Entfernen vom Unfallort: Freiheitsstrafe von 1 Monat bis 3 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Unfallbeteiligter im Sinne des § 142 | 3 | 0 |
| `stgb-142-not-participant` | Ein Fußgänger entfernt sich, dessen Verhalten den Unfall nicht verursacht haben kann. | — | 5 | 0 |
| `stgb-316-no-danger` | Der Fahrer ist alkoholbedingt fahruntüchtig und wird bei einer Kontrolle angehalten. | Trunkenheit im Verkehr: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen | 6 | 0 |
| `stgb-316-private-ground` | Der Betrunkene fährt auf seinem eigenen Grundstück. | — | 7 | 0 |
| `stgb-316-2-negligent` | Der Fahrer glaubt nach dem Abend, wieder fahrtüchtig zu sein. | Fahrlässige Trunkenheit im Verkehr: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen | 6 | 0 |
| `stgb-315c-1-drunk-danger` | Der betrunkene Fahrer schneidet einen Radfahrer, der gerade noch ausweicht. | Gefährdung des Straßenverkehrs durch Fahruntüchtigkeit: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · § 316 tritt hinter § 315a oder § 315c zurück | 5 | 0 |
| `stgb-315c-1-overtaking` | Ein nüchterner Fahrer überholt vor einer Kuppe, ein Gegenverkehrsfahrer muss ausweichen. | Gefährdung des Straßenverkehrs durch grob verkehrswidriges Verhalten: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 6 | 0 |
| `stgb-315c-no-danger` | Ein nüchterner Fahrer überholt verbotswidrig, aber es kommt niemand in Gefahr. | — | 7 | 0 |
| `stgb-315c-3-1-negligent-danger` | Der Fahrer fährt vorsätzlich betrunken und gefährdet fahrlässig einen Fußgänger. | Vorsätzliche Handlung, fahrlässig verursachte Gefahr: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · § 316 tritt hinter § 315a oder § 315c zurück | 5 | 0 |
| `stgb-315c-3-2-negligent-both` | Der Fahrer hält sich fahrlässig für fahrtüchtig und gefährdet fahrlässig einen Radfahrer. | Fahrlässige Handlung und fahrlässig verursachte Gefahr: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · § 316 tritt hinter § 315a oder § 315c zurück | 5 | 0 |

## Hausfriedensbruch und Sachbeschädigung mit Strafantrag nach §§ 123, 303, 303c StGB

[Quellenzuordnung](../sources/stgb-packages/trespass-and-damage.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/TrespassAndDamage.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 123 | 2 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 303 | 3 | 2 | 0 | 0 | als vollständig ausgewiesen |
| § 303c | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Tatbestandsmerkmale, Einverständnis, Aufforderung, Erheblichkeit und Dauer der Veränderung sowie das besondere öffentliche Interesse sind Eingaben.
- Von § 303c sind nur die Fälle des § 303 modelliert; §§ 303a und 303b sind nicht Teil des Pakets.
- Der Strafantrag nach § 123 Abs. 2 ist nicht modelliert: Berechtigung, Frist und Form fehlen; das öffentliche Interesse ersetzt ihn dort nicht.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-123-garden` | Nina Berg steigt ohne Erlaubnis über den Zaun in einen fremden Garten. | Hausfriedensbruch: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt | 4 | 0 |
| `stgb-123-consent` | Der Eigentümer hat Nina Berg in den Garten eingeladen. | — | 6 | 0 |
| `stgb-123-refuses-to-leave` | Tom Eck bleibt nach Ladenschluss trotz Aufforderung im Geschäft. | Hausfriedensbruch: Freiheitsstrafe von 1 Monat bis 1 Jahr oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt | 4 | 0 |
| `stgb-123-leaves` | Tom Eck verlässt das Geschäft auf die Aufforderung hin. | — | 6 | 0 |
| `stgb-303-window` | Karl Rau wirft eine fremde Fensterscheibe ein. | Sachbeschädigung: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt | 4 | 0 |
| `stgb-303-own-thing` | Karl Rau zerschlägt sein eigenes Fenster. | — | 6 | 0 |
| `stgb-303-attempt` | Der Stein verfehlt die Scheibe. | Der Versuch ist strafbar · Die Tat wird nur auf Antrag verfolgt | 4 | 0 |
| `stgb-303-graffiti` | Max Lutz sprüht dauerhaft ein Graffiti auf eine fremde Hauswand. | Veränderung des Erscheinungsbildes: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Die Tat wird nur auf Antrag verfolgt | 4 | 0 |
| `stgb-303-graffiti-temporary` | Max Lutz zeichnet mit Kreide, der nächste Regen wäscht es ab. | — | 6 | 0 |
| `stgb-303c-public-interest` | Die Staatsanwaltschaft bejaht das besondere öffentliche Interesse an der Scheibe. | Sachbeschädigung: Freiheitsstrafe von 1 Monat bis 2 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 5 | 0 |

## Vorenthalten und Veruntreuen von Arbeitsentgelt nach § 266a StGB

[Quellenzuordnung](../sources/stgb-packages/wage-withholding.json) · [Lean-Modul](../GermanLegalLean/Statutes/StGB/WageWithholding.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 266a | 12 | 12 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Modelliert sind § 266a Abs. 1 bis 3, Abs. 4 Satz 1 und Satz 2 Nr. 1, Abs. 5 sowie Abs. 6 Satz 1 und 2. Abs. 4 Satz 2 Nr. 2 bis 5 (Belege, Bande, Amtsträger) und Abs. 6 Satz 3 (entsprechende Anwendung auf Abs. 3) sind übersprungen; der Abschnitt ist deshalb nicht vollständig.
- Arbeitgebereigenschaft, Fälligkeit, Zahlungsmöglichkeit, Unrichtigkeit der Angaben, Mitteilungspflicht, Einbehalt, Gewerbs-, Eigennutz- und Ausmaßmerkmale sowie Mitteilung, Darlegung und Nachentrichtung sind Eingaben und werden nicht hergeleitet; die Abgrenzung von Beiträgen und Arbeitsentgelt, Scheinselbständigkeit und die Zurechnung bei Vertretern (§ 14) werden nicht geprüft.
- Die fehlende Zahlungsmöglichkeit zur Fälligkeit ist als ungeschriebenes Merkmal des Vorenthaltens nach Abs. 1 angenommen (Unterlassungsdelikt); bei Abs. 2 wird sie nicht geprüft. Der Satz 'Absehen von Strafe' (Abs. 6 Satz 1) ist als Kann-Befugnis des Gerichts festgestellt, nicht als Rechtsfolge; Abs. 6 gilt im Modell nur für Abs. 1 und 2.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `stgb-266a-unpaid-wages` | Der Arbeitgeber zahlt keinen Lohn und führt die Arbeitnehmerbeiträge trotzdem nicht ab; die Beiträge sind fällig. | Vorenthalten von Arbeitnehmerbeiträgen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 8 | 0 |
| `stgb-266a-wages-paid` | Der Arbeitgeber zahlt den vollen Lohn, behält die Arbeitnehmeranteile ein und führt sie nicht ab. | Vorenthalten von Arbeitnehmerbeiträgen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 8 | 0 |
| `stgb-266a-cannot-pay` | Der Arbeitgeber ist zur Fälligkeit zahlungsunfähig und hat keine Mittel mehr, die Beiträge zu zahlen. | — | 9 | 0 |
| `stgb-266a-false-statements` | Der Arbeitgeber meldet Beschäftigte unvollständig an; die Arbeitgeberanteile werden nicht gezahlt. | Vorenthalten von Arbeitgeberbeiträgen durch unrichtige Angaben: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 8 | 0 |
| `stgb-266a-silence` | Der Arbeitgeber verschweigt der Einzugsstelle pflichtwidrig die Beschäftigung eines Minijobbers; Arbeitgeberanteile fehlen. | Vorenthalten von Arbeitgeberbeiträgen durch pflichtwidriges Unterlassen der Mitteilung: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 8 | 0 |
| `stgb-266a-no-deception` | Die Arbeitgeberanteile werden nicht gezahlt, die Beschäftigten sind aber ordnungsgemäß gemeldet; es fehlt Täuschung oder Schweigen. | — | 9 | 0 |
| `stgb-266a-withheld-third` | Der Arbeitgeber behält Beiträge zur betrieblichen Altersversorgung ein, zahlt sie nicht aus und sagt den Beschäftigten nichts. | Veruntreuen einbehaltener Lohnteile: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 8 | 0 |
| `stgb-266a-employee-informed` | Der Arbeitgeber behält Teile ein, zahlt sie nicht weiter, unterrichtet die Beschäftigten aber rechtzeitig. | — | 9 | 0 |
| `stgb-266a-income-tax` | Der Arbeitgeber behält Lohnsteuer ein und zahlt sie nicht ab; § 266a Abs. 3 erfasst sie nicht. | Einbehaltene Lohnsteuer fällt nicht unter Abs. 3 | 8 | 0 |
| `stgb-266a-homework-client` | Der Auftraggeber eines Heimarbeiters führt die Beiträge nicht ab; er ist kein Arbeitgeber, steht ihm aber gleich. | Vorenthalten von Arbeitnehmerbeiträgen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Der Täter steht dem Arbeitgeber gleich | 7 | 0 |
| `stgb-266a-large-scale` | Der Arbeitgeber enthält aus grobem Eigennutz Beiträge in großem Ausmaß vor. | Vorenthalten von Arbeitnehmerbeiträgen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Besonders schwerer Fall: Freiheitsstrafe von 6 Monaten bis 10 Jahren | 7 | 0 |
| `stgb-266a-small-scale` | Der Arbeitgeber handelt aus Eigennutz, das Ausmaß ist aber nicht groß; kein Regelbeispiel. | Vorenthalten von Arbeitnehmerbeiträgen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 8 | 0 |
| `stgb-266a-notified-in-time` | Der Arbeitgeber teilt rechtzeitig schriftlich die Höhe mit und legt seine ernsthaften Bemühungen dar, zahlt aber nicht nach. | Vorenthalten von Arbeitnehmerbeiträgen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Das Gericht kann von Strafe absehen | 7 | 0 |
| `stgb-266a-notified-and-paid` | Wie zuvor; die Beiträge werden innerhalb der von der Einzugsstelle gesetzten Frist nachentrichtet. | Vorenthalten von Arbeitnehmerbeiträgen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen · Das Gericht kann von Strafe absehen · Der Täter wird insoweit nicht bestraft | 6 | 0 |
| `stgb-266a-no-reason` | Der Arbeitgeber teilt die Höhe mit, legt aber nicht dar, warum er nicht zahlen kann. | Vorenthalten von Arbeitnehmerbeiträgen: Freiheitsstrafe von 1 Monat bis 5 Jahren oder Geldstrafe von 5 bis 360 Tagessätzen | 8 | 0 |
