# Modellierungsstand der AGG-Normpakete

Die Quellenprüfung bindet jede Paketaussage an `agg-gii-xml-20260506175555` und an ihren Textausschnitt. Absatz und Listennummer stammen aus dem XML. Satznummern bezeichnen die fachlich zugeordneten Sätze des Wortlauts. [Quellenmanifest](../sources/agg-manifest.json) · [Maschinenlesbarer Bericht](agg-pakete.json) · [Vollständige Fallbelege als JSON-Archiv](agg-pakete-faelle.json.gz)

23 der 42 Paragraphen mit Quellentext haben mindestens eine verknüpfte ausführbare Regel. Die Normpakete enthalten 84 modellierte Aussagen. Der Prämissenstatus ist 0 Aussagen zugeordnet. Offen sind 0. Für 12 Paragraphen ist das Aussageninventar fachlich als vollständig ausgewiesen. Davon sind bei 12 Paragraphen alle inventarisierten Aussagen im jeweils angegebenen Umfang modelliert. Die Zähler beziehen sich auf das Aussageninventar. Offene Sachverhaltsmerkmale stehen bei den einzelnen Fällen. Der JSON-Bericht weist die Regelbindung jedes Paragraphen mit Quellentext unter `paragraphCoverage` einzeln aus.

Lean prüfte 54 Beweisterme und 110 Regelbezeichner. Der Bericht bestätigt die Quellenrückverweise aus 70 ausgeführten Fällen. Die JSON-Verknüpfungen zu auditierten Theoremen beziehen sich auf die dem Fall zugeordneten Aussagen. Den Beweisumfang bestimmt der jeweilige Satz in Lean.

Für 22 der 84 modellierten Paketaussagen enthalten die ausdrücklich zugeordneten Fälle sowohl einen gestützten als auch einen widerlegten Folgenbefund mit direktem Bezug auf dieselbe Aussage. Der JSON-Bericht nennt diese Fall-IDs und offene Befunde je Aussage in `caseEvidenceByStatus`. Die Übersicht macht sichtbar, wo ein dokumentierter widerlegender Fallbefund fehlt.

| Buch | Paragraphen mit Quellentext | Mit Regelbindung | Ohne Regelbindung |
|---|---:|---:|---:|
| 1 · Allgemeiner Teil | 5 | 5 | 0 |
| 2 · Schutz der Beschäftigten vor Benachteiligung | 13 | 12 | 1 |
| 3 · Schutz vor Benachteiligung im Zivilrechtsverkehr | 3 | 3 | 0 |
| 4 · Rechtsschutz | 2 | 2 | 0 |
| 5 · Sonderregelungen für öffentlich-rechtliche Dienstverhältnisse | 1 | 0 | 1 |
| 6 · Antidiskriminierungsstelle des Bundes und Unabhängige Bundesbeauftragte oder Unabhängiger Bundesbeauftragter für Antidiskriminierung | 15 | 0 | 15 |
| 7 · Schlussvorschriften | 3 | 1 | 2 |

## Zivilrechtliches Benachteiligungsverbot, zulässige unterschiedliche Behandlung, Ansprüche und Beweislast nach §§ 19–22 AGG

[Quellenzuordnung](../sources/agg-packages/civil-non-discrimination.json) · [Lean-Modul](../GermanLegalLean/Statutes/AGG/CivilNonDiscrimination.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 19 | 8 | 3 | 0 | 0 | Teilinventar |
| § 20 | 3 | 0 | 0 | 0 | Teilinventar |
| § 21 | 8 | 0 | 0 | 0 | Teilinventar |
| § 22 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Der Benachteiligungsgrund ist als Zahl codiert (1 = Rasse oder ethnische Herkunft, 2 = Geschlecht, 3 = Religion, 4 = Behinderung, 5 = Alter, 6 = sexuelle Identität in der Reihenfolge des § 19 Abs. 1). Ob ein Schuldverhältnis zu § 2 Abs. 1 Nr. 5 bis 8 gehört und ob ein sachlicher Grund, ein Massengeschäft oder eine privatrechtliche Versicherung vorliegt, ist festgestellte Eingabe.
- § 19 Abs. 5 Satz 2 (Beispiel des Wohnens auf demselben Grundstück) ist kein eigener Zweig. § 19 Abs. 5 Satz 3 ist eine Regelvermutung („in der Regel“); ihr Vorliegen und die Vermietung zum nicht nur vorübergehenden Gebrauch sind Eingaben, die Zahl von 50 Wohnungen ist die einzige numerisch geprüfte Grenze.
- § 20 Abs. 1 Nr. 1 bis 4 sind nicht einzeln modelliert; der sachliche Grund ist Eingabe. Bei § 20 Abs. 2 Satz 2 prüft der Zweig nur den Grundcode 2 bis 6 und die risikoadäquate Kalkulation; ob der konkrete Grund in der Aufzählung des Satzes 2 (ohne Geschlecht und Rasse) steht und ob eine versicherungsmathematisch ermittelte Risikobewertung unter Heranziehung statistischer Erhebungen vorliegt, ist Eingabe.
- § 21 Abs. 3 (Ansprüche aus unerlaubter Handlung) ist nicht modelliert, daher ist das Inventar des § 21 unvollständig. Die Fristzweige stellen Verstoß und Monatszahl fest; Art und Zeitpunkt der Geltendmachung sind Eingabe. Das Vertretenmüssen und alle Schadensarten sind festgestellte Eingaben.
- § 22 modelliert nur die Beweislastverteilung beim Beweis von Indizien. Ob Indizien eine Benachteiligung vermuten lassen und ob die andere Partei einen Verstoß widerlegt, ist Eingabe; der Gegenbeweis ist keine Guard-Bedingung.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `agg-civil-19-mass` | Ein Massengeschäft wird ohne Ansehen der Person verweigert; Ausschlussgründe liegen nicht vor. | Die Benachteiligung ist bei einem Massengeschäft unzulässig. | 9 | 0 |
| `agg-civil-19-insurance` | Eine privatrechtliche Versicherung wird wegen eines in § 19 Abs. 1 genannten Grundes verweigert; Ausschlussgründe liegen nicht vor. | Die Benachteiligung bei einer privatrechtlichen Versicherung ist unzulässig. | 9 | 0 |
| `agg-civil-19-race-other` | Ein sonstiges Schuldverhältnis im Sinne des § 2 Abs. 1 Nr. 5 bis 8 wird aus Gründen der Rasse oder wegen der ethnischen Herkunft verweigert. | Die Benachteiligung aus Gründen der Rasse oder wegen der ethnischen Herkunft ist auch bei diesem sonstigen Schuldverhältnis unzulässig. | 9 | 0 |
| `agg-civil-19-housing` | Bei der Vermietung von Wohnraum dient die unterschiedliche Behandlung ausgewogenen Siedlungsstrukturen. | Die unterschiedliche Behandlung bei der Vermietung von Wohnraum ist zulässig. | 9 | 0 |
| `agg-civil-19-family` | Das Schuldverhältnis ist ein familienrechtliches Schuldverhältnis. | Die Vorschriften dieses Abschnitts finden auf das familien- oder erbrechtliche Schuldverhältnis keine Anwendung. | 9 | 0 |
| `agg-civil-19-closeness` | Die Parteien begründen ein besonderes Nähe- oder Vertrauensverhältnis. | Die Vorschriften dieses Abschnitts finden wegen des besonderen Nähe- oder Vertrauensverhältnisses keine Anwendung. | 9 | 0 |
| `agg-civil-19-small-landlord` | Der Vermieter vermietet insgesamt 50 Wohnungen zum nicht nur vorübergehenden Gebrauch. | Die Vermietung ist in der Regel kein Geschäft im Sinne des § 19 Abs. 1 Nr. 1. | 9 | 0 |
| `agg-civil-20-objective` | Für eine unterschiedliche Behandlung wegen der Religion (Code 3) liegt ein sachlicher Grund vor. | Eine Verletzung des Benachteiligungsverbots ist nicht gegeben. | 9 | 0 |
| `agg-civil-20-pregnancy` | Kosten im Zusammenhang mit Schwangerschaft und Mutterschaft sollen zu unterschiedlichen Prämien führen. | Schwangerschafts- und Mutterschaftskosten dürfen nicht zu unterschiedlichen Prämien oder Leistungen führen. | 9 | 0 |
| `agg-civil-20-insurance-risk` | Eine Versicherung behandelt wegen einer Behinderung (Code 4) unterschiedlich und beruft sich auf risikoadäquate Kalkulation. | Die Benachteiligung bei einer privatrechtlichen Versicherung ist unzulässig. · Die unterschiedliche Behandlung bei der Versicherung ist zulässig. | 8 | 0 |
| `agg-civil-21-damages-timely` | Wegen eines festgestellten Verstoßes ist ein Schaden entstanden; der Benachteiligende hat ihn zu vertreten und der Anspruch wird nach einem Monat geltend gemacht. | Der Benachteiligte kann die Beseitigung der Beeinträchtigung verlangen. · Der Benachteiligende ist verpflichtet, den entstandenen Schaden zu ersetzen. · Der Anspruch ist innerhalb der Frist von zwei Monaten geltend gemacht. | 4 | 0 |
| `agg-civil-21-injunction-nonpecuniary` | Wegen eines Verstoßes sind weitere Beeinträchtigungen zu besorgen und ein Nichtvermögensschaden ist entstanden; der Anspruch wird nach einem Monat geltend gemacht. | Der Benachteiligte kann die Beseitigung der Beeinträchtigung verlangen. · Der Benachteiligte kann auf Unterlassung klagen. · Der Benachteiligte kann eine angemessene Entschädigung in Geld verlangen. · Der Anspruch ist innerhalb der Frist von zwei Monaten geltend gemacht. | 3 | 0 |
| `agg-civil-21-no-invocation` | Der Benachteiligende beruft sich auf eine vom Benachteiligungsverbot abweichende Vereinbarung. | Der Benachteiligte kann die Beseitigung der Beeinträchtigung verlangen. · Der Benachteiligende kann sich auf die abweichende Vereinbarung nicht berufen. · Der Anspruch ist innerhalb der Frist von zwei Monaten geltend gemacht. | 4 | 0 |
| `agg-civil-21-late-without-fault` | Der Anspruch wird erst nach drei Monaten geltend gemacht; die Benachteiligte war ohne Verschulden an der Frist verhindert. | Der Benachteiligte kann die Beseitigung der Beeinträchtigung verlangen. · Der Benachteiligende ist verpflichtet, den entstandenen Schaden zu ersetzen. · Nach Ablauf der Frist kann der Anspruch geltend gemacht werden, weil der Benachteiligte ohne Verschulden verhindert war. | 4 | 0 |
| `agg-civil-22-burden-shift` | Eine Partei beweist Indizien, die eine Benachteiligung vermuten lassen. | Die andere Partei trägt die Beweislast dafür, dass kein Verstoß gegen die Bestimmungen zum Schutz vor Benachteiligung vorgelegen hat. | 0 | 0 |
| `agg-civil-22-no-indicia` | Eine Partei beweist keine Indizien, die eine Benachteiligung vermuten lassen. | — | 1 | 0 |

## Begriffsbestimmungen, mehrgründige Behandlung und positive Maßnahmen nach §§ 3–5 AGG

[Quellenzuordnung](../sources/agg-packages/definitions.json) · [Lean-Modul](../GermanLegalLean/Statutes/AGG/Definitions.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 3 | 8 | 3 | 0 | 0 | als vollständig ausgewiesen |
| § 4 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 5 | 1 | 0 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Die in § 1 genannten Gründe werden nicht einzeln aufgezählt; ob ein Grund in § 1 genannt ist, ist eine festgestellte Prämisse (Evidence). Ebenso sind weniger günstige Behandlung, vergleichbare Situation, Würdeverletzung, Umfeld, bezweckt-oder-bewirkt-Wirkung und die Eignung beziehungsweise Angemessenheit von Maßnahmen einzelfällig festzustellende Evidence-Werte, keine ableitbaren Rechtsfragen.
- Die Rechtfertigung einer mittelbaren Benachteiligung (§ 3 Abs. 2 Satz 1) wird aus den drei festgestellten Elementen rechtmäßiges Ziel, sachliche Rechtfertigung und angemessene/erforderliche Mittel zu einem Evidence-Wert justificationEstablished zusammengefasst: nur drei bejahte Elemente ergeben ein bejahtes Ergebnis, ein verneintes Element ein verneintes, sonst bleibt der Stand offen. Welche Elemente der Rechtfertigung im Einzelnen tragen oder fehlen, ist nicht gesondert ausgewiesen.
- Das Feld nach § 2 Abs. 1 Nr. 1 bis 4 ist nur eine Nat-Zahl mit der Prüfung 1 ≤ Feld ≤ 4; der Anwendungsbereich des § 2 selbst wird nicht modelliert. Für die sexuelle Belästigung (§ 3 Abs. 4) wird das gekennzeichnete Umfeld nicht als eigenes Tatbestandsmerkmal verlangt, weil der Wortlaut es mit insbesondere einführt; verlangt werden Feld, unerwünschtes sexuell bestimmtes Verhalten, bezweckt-oder-bewirkt-Wirkung und Würdeverletzung.
- § 4 wird nur als Deckungsregel modelliert: Bei mindestens zwei Gründen ist eine Rechtfertigung nur möglich, wenn sie sich auf alle Gründe erstreckt. Die Rechtfertigungsgründe der §§ 8 bis 10 und 20 selbst und die Frage, ob sie im Einzelnen eingreifen, sind nicht Teil dieses Pakets; die Zahl der Gründe ist eine Nat-Eingabe, die Gründe werden nicht einzeln benannt.
- § 5 wird nur als Zulässigkeitsroute modelliert (geeignete und angemessene Maßnahme mit dem Ziel, bestehende Nachteile zu verhindern oder auszugleichen). Ob ein Nachteil besteht und ob die Maßnahme geeignet und angemessen ist, sind festgestellte Prämissen.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `agg-definitions-direct` | Weniger günstige Behandlung wegen eines §-1-Grunds gegenüber einer vergleichbaren Situation. | Unmittelbare Benachteiligung | 1 | 0 |
| `agg-definitions-pregnancy` | Ungünstigere Behandlung einer Frau wegen Schwangerschaft in Bezug auf § 2 Abs. 1 Nr. 2. | Unmittelbare Benachteiligung wegen Schwangerschaft oder Mutterschaft | 1 | 0 |
| `agg-definitions-indirect` | Neutrale Teilzeitregel kann Personen wegen eines §-1-Grunds besonders benachteiligen; eine Rechtfertigung ist verneint. | Mittelbare Benachteiligung | 1 | 0 |
| `agg-definitions-indirect-justified` | Dieselbe neutrale Regel ist durch ein rechtmäßiges Ziel sachlich gerechtfertigt und die Mittel sind angemessen und erforderlich. | Keine mittelbare Benachteiligung (sachlich gerechtfertigt) | 1 | 0 |
| `agg-definitions-harassment` | Unerwünschte Verhaltensweisen mit Grundbezug verletzen die Würde und schaffen ein gekennzeichnetes Umfeld. | Belästigung als Benachteiligung | 0 | 0 |
| `agg-definitions-sexual` | Unerwünschtes sexuell bestimmtes Verhalten in Bezug auf § 2 Abs. 1 Nr. 2 verletzt die Würde. | Sexuelle Belästigung als Benachteiligung in Bezug auf § 2 Abs. 1 Nr. 1 bis 4 | 0 | 0 |
| `agg-definitions-sexual-field-5` | Gleiches sexuell bestimmtes Verhalten, aber außerhalb von § 2 Abs. 1 Nr. 1 bis 4 (Feld 5). | — | 1 | 0 |
| `agg-definitions-instruction` | Eine Anweisung zur Benachteiligung aus einem §-1-Grund ist erteilt. | Anweisung zur Benachteiligung gilt als Benachteiligung | 1 | 0 |
| `agg-definitions-instruction-employee-nr1-to-4` | Anweisung in Bezug auf § 2 Abs. 1 Nr. 3, einen Beschäftigten zu benachteiligen. | Anweisung zur Benachteiligung gilt als Benachteiligung · Anweisung in Bezug auf § 2 Abs. 1 Nr. 1 bis 4 liegt insbesondere vor | 0 | 0 |
| `agg-definitions-multiple-grounds-covers-all` | Behandlung wegen zweier Gründe; die Rechtfertigung erstreckt sich auf beide. | Rechtfertigung ist möglich, weil sie sich auf alle Gründe erstreckt | 1 | 0 |
| `agg-definitions-multiple-grounds-not-covers-all` | Behandlung wegen dreier Gründe; die Rechtfertigung erstreckt sich nicht auf alle Gründe. | Keine Rechtfertigung über diesen Weg, weil sich die Rechtfertigung nicht auf alle Gründe erstreckt | 1 | 0 |
| `agg-definitions-positive-measures` | Geeignete und angemessene Maßnahme, um bestehende Nachteile wegen eines §-1-Grunds auszugleichen. | Unterschiedliche Behandlung ist zulässig (positive Maßnahme) | 0 | 0 |

## Maßnahmen und Pflichten des Arbeitgebers, Beschwerderecht, Leistungsverweigerungsrecht und Entschädigung nach §§ 11–15 AGG

[Quellenzuordnung](../sources/agg-packages/employer-duties.json) · [Lean-Modul](../GermanLegalLean/Statutes/AGG/EmployerDuties.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 11 | 1 | 0 | 0 | 0 | als vollständig ausgewiesen |
| § 12 | 6 | 0 | 0 | 0 | Teilinventar |
| § 13 | 2 | 0 | 0 | 0 | als vollständig ausgewiesen |
| § 14 | 1 | 0 | 0 | 0 | als vollständig ausgewiesen |
| § 15 | 8 | 4 | 0 | 0 | Teilinventar |

### Modellgrenzen

- § 12 Abs. 2 Satz 1 ist eine Soll-Vorschrift und wird nicht als harte Pflicht modelliert; modelliert ist nur Abs. 2 Satz 2 (Schulung als Erfüllung nach Abs. 1). Die Art der Bekanntmachung (§ 12 Abs. 5 Satz 2) ist nicht modelliert.
- § 15 Abs. 5 bleibt unberücksichtigt; ein Anspruch aus anderen Rechtsvorschriften (otherLawClaim) ist nur Eingabe. § 15 Abs. 6 ist ohne die Ausnahme für einen anderen Rechtsgrund modelliert.
- Die Zwei-Monate-Frist (§ 15 Abs. 4) wird über die Eingabe monthsElapsed ab dem festgestellten Beginn nach Abs. 4 Satz 2 gezählt; eine Kalenderberechnung und abweichende Tarifvereinbarungen sind nicht modelliert.
- Monatsgehalt, Entschädigung und Schaden sind Eingaben; die Angemessenheit der Entschädigung und die Schadenshöhe werden nicht berechnet (§ 15 Abs. 1, Abs. 2 Satz 1), nur die Drei-Monats-Obergrenze des Abs. 2 Satz 2 geprüft.
- Alle Tatbestandsmerkmale (Verstoß, Verursachung, Vertretenmüssen, Belästigung, Erforderlichkeit, Eignung und Angemessenheit der Maßnahmen) sind festgestellte Evidence-Eingaben; Beweislastregeln (§ 22), § 13 Abs. 2 und § 273 BGB (§ 14) sind nicht Teil des Pakets.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `agg-employer-ad-violates` | Die Ausschreibung verstößt gegen § 7 Abs. 1. | Arbeitsplatz darf nicht unter Verstoß gegen § 7 Abs. 1 ausgeschrieben werden | 0 | 0 |
| `agg-employer-training-fulfilment` | Die Beschäftigten sind zum Zwecke der Verhinderung von Benachteiligung geschult; erforderliche und vorbeugende Maßnahmen sind getroffen und die Bekanntmachung ist erfolgt. | Die erforderlichen Maßnahmen zum Schutz vor Benachteiligungen sind getroffen; der Schutz umfasst auch vorbeugende Maßnahmen · Die Schulung gilt als Erfüllung der Pflichten des Arbeitgebers nach § 12 Abs. 1 · Dieses Gesetz und die Informationen über die zuständigen Beschwerdestellen sind im Betrieb oder in der Dienststelle bekannt gemacht | 2 | 0 |
| `agg-employer-stop-breach` | Beschäftigte verstoßen gegen das Benachteiligungsverbot; der Arbeitgeber ergreift geeignete Maßnahmen zur Unterbindung. | Die erforderlichen Maßnahmen zum Schutz vor Benachteiligungen sind getroffen; der Schutz umfasst auch vorbeugende Maßnahmen · Der Arbeitgeber ergreift die im Einzelfall geeigneten, erforderlichen und angemessenen Maßnahmen zur Unterbindung der Benachteiligung · Dieses Gesetz und die Informationen über die zuständigen Beschwerdestellen sind im Betrieb oder in der Dienststelle bekannt gemacht | 2 | 0 |
| `agg-employer-third-party-protection` | Beschäftigte werden durch Dritte benachteiligt; der Arbeitgeber ergreift Schutzmaßnahmen. | Die erforderlichen Maßnahmen zum Schutz vor Benachteiligungen sind getroffen; der Schutz umfasst auch vorbeugende Maßnahmen · Der Arbeitgeber ergreift die im Einzelfall geeigneten, erforderlichen und angemessenen Maßnahmen zum Schutz der Beschäftigten vor Benachteiligung durch Dritte · Dieses Gesetz und die Informationen über die zuständigen Beschwerdestellen sind im Betrieb oder in der Dienststelle bekannt gemacht | 2 | 0 |
| `agg-employer-complaint-notified` | Die Beschwerde ist geprüft und das Ergebnis ist mitgeteilt. | Die Beschäftigten haben das Recht, sich bei den zuständigen Stellen des Betriebs zu beschweren, wenn sie sich benachteiligt fühlen · Die Beschwerde ist geprüft und das Ergebnis ist der beschwerdeführenden Person mitgeteilt | 0 | 0 |
| `agg-employer-refusal-of-work` | Der Arbeitgeber bleibt untätig; die betroffene Person stellt ihre Tätigkeit zum eigenen Schutz ein. | Die betroffenen Beschäftigten sind berechtigt, ihre Tätigkeit ohne Verlust des Arbeitsentgelts einzustellen, soweit dies zu ihrem Schutz erforderlich ist | 0 | 0 |
| `agg-employer-damages-timely-written` | Der Anspruch wird innerhalb von zwei Monaten schriftlich geltend gemacht; die Entschädigung bleibt unter drei Monatsgehältern. | Der Arbeitgeber ist verpflichtet, den durch den Verstoß entstandenen Schaden zu ersetzen · Wegen eines Schadens, der kein Vermögensschaden ist, kann eine angemessene Entschädigung in Geld verlangt werden · Die Entschädigung darf bei einer Nichteinstellung drei Monatsgehälter nicht übersteigen · Bei Anwendung kollektivrechtlicher Vereinbarungen besteht eine Entschädigungspflicht nur bei Vorsatz oder grober Fahrlässigkeit, die hier vorliegen · Der Anspruch ist innerhalb von zwei Monaten schriftlich geltend gemacht · kein Anspruch auf Begründung des Beschäftigungsverhältnisses | 1 | 0 |
| `agg-employer-cap-exceeded` | Die Entschädigung von 4.000 Euro übersteigt drei Monatsgehälter von je 1.000 Euro. | Der Arbeitgeber ist verpflichtet, den durch den Verstoß entstandenen Schaden zu ersetzen · Wegen eines Schadens, der kein Vermögensschaden ist, kann eine angemessene Entschädigung in Geld verlangt werden · Bei Anwendung kollektivrechtlicher Vereinbarungen besteht eine Entschädigungspflicht nur bei Vorsatz oder grober Fahrlässigkeit, die hier vorliegen · Der Anspruch ist innerhalb von zwei Monaten schriftlich geltend gemacht · kein Anspruch auf Begründung des Beschäftigungsverhältnisses | 2 | 0 |
| `agg-employer-late-claim` | Der Anspruch wird erst nach drei Monaten geltend gemacht. | Der Arbeitgeber ist verpflichtet, den durch den Verstoß entstandenen Schaden zu ersetzen · Wegen eines Schadens, der kein Vermögensschaden ist, kann eine angemessene Entschädigung in Geld verlangt werden · Die Entschädigung darf bei einer Nichteinstellung drei Monatsgehälter nicht übersteigen · Bei Anwendung kollektivrechtlicher Vereinbarungen besteht eine Entschädigungspflicht nur bei Vorsatz oder grober Fahrlässigkeit, die hier vorliegen · kein Anspruch auf Begründung des Beschäftigungsverhältnisses | 2 | 0 |
| `agg-employer-non-responsible` | Der Arbeitgeber hat die Pflichtverletzung nicht zu vertreten. | Kein Schadensersatzanspruch nach § 15 Abs. 1, wenn der Arbeitgeber die Pflichtverletzung nicht zu vertreten hat · Wegen eines Schadens, der kein Vermögensschaden ist, kann eine angemessene Entschädigung in Geld verlangt werden · Die Entschädigung darf bei einer Nichteinstellung drei Monatsgehälter nicht übersteigen · Bei Anwendung kollektivrechtlicher Vereinbarungen besteht eine Entschädigungspflicht nur bei Vorsatz oder grober Fahrlässigkeit, die hier vorliegen · Der Anspruch ist innerhalb von zwei Monaten schriftlich geltend gemacht · kein Anspruch auf Begründung des Beschäftigungsverhältnisses | 1 | 0 |

## Persönlicher Anwendungsbereich, Benachteiligungsverbot und Rechtfertigungen nach §§ 6–10 AGG

[Quellenzuordnung](../sources/agg-packages/employment-prohibition.json) · [Lean-Modul](../GermanLegalLean/Statutes/AGG/EmploymentProhibition.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 6 | 6 | 0 | 0 | 0 | Teilinventar |
| § 7 | 4 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 8 | 2 | 0 | 0 | 0 | als vollständig ausgewiesen |
| § 9 | 2 | 0 | 0 | 0 | Teilinventar |
| § 10 | 2 | 2 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Die Einordnung einer Person in die Kategorien des § 6 Abs. 1 Satz 1, als Bewerberin oder Bewerber beziehungsweise ehemalige Beschäftigte, als Selbstständige oder Organmitglied sowie der Bezug zu Zugang zur Erwerbstätigkeit oder beruflichem Aufstieg sind Evidence-Eingaben. § 6 Abs. 1 Satz 1 Nr. 2 und Nr. 3 werden in dieser Kategorie gebündelt und nicht als eigene Aussagen verankert; daher ist die Inventarisierung zu § 6 unvollständig.
- Wer Arbeitgeber im Sinne des § 6 Abs. 2 ist, wer Beschäftigte einem Dritten zur Arbeitsleistung überlässt und wer Auftraggeber oder Zwischenmeister für in Heimarbeit Beschäftigte ist, sind Evidence-Eingaben.
- Ob eine Benachteiligung wegen eines Grundes nach § 1 erfolgt, ob dieser Grund nur angenommen wird, ob eine Bestimmung gegen § 7 Abs. 1 verstößt und ob Arbeitgeber oder Beschäftigte benachteiligen, sind Evidence-Eingaben.
- Bei § 8 Abs. 2 wird das gesetzlich angeordnete negative Ergebnis modelliert: Die geringere Vergütung für gleiche oder gleichwertige Arbeit und die Berufung auf besondere Schutzvorschriften sind Evidence-Eingaben; der Zweig sagt aus, dass die geringere Vergütung dadurch nicht gerechtfertigt wird.
- Alle Rechtfertigungsvoraussetzungen der §§ 8 bis 10 sind Evidence-Eingaben und müssen für den jeweiligen Zweig ausdrücklich mit .yes festgestellt sein: wesentliche und entscheidende berufliche Anforderung, rechtmäßiger Zweck und angemessene Anforderung (§ 8 Abs. 1); Arbeitgeber nach § 9 Abs. 1 und gerechtfertigte berufliche Anforderung wegen einer bestimmten Religion oder Weltanschauung (§ 9 Abs. 2 verlangt zusätzlich das verlangte loyale und aufrichtige Verhalten); objektive und angemessene Behandlung, legitimes Ziel sowie angemessene und erforderliche Mittel (§ 10).
- Die Inventarisierung zu § 9 ist unvollständig: Die übrigen tatbestandlichen Elemente des § 9 Abs. 1 und Abs. 2, insbesondere die einbezogenen Religionsgemeinschaften, zugeordneten Einrichtungen und Vereinigungen sowie Selbstverständnis und Selbstbestimmungsrecht, werden nicht gesondert modelliert, sondern in den Evidence-Eingaben gebündelt.
- Die Inventarisierung zu § 10 ist unvollständig: Nur die Sätze 1 und 2 sind modelliert; die in Satz 3 mit Nr. 1 bis 6 beispielhaft genannten unterschiedlichen Behandlungen sind nicht modelliert.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `agg-employment-employee` | Eine Arbeitnehmerin ist Beschäftigte nach § 6 Abs. 1. | Mara Lehmann ist Beschäftigte oder Beschäftigter im Sinne von § 6 Abs. 1 | 2 | 0 |
| `agg-employment-applicant` | Ein Bewerber für ein Beschäftigungsverhältnis gilt als Beschäftigter nach § 6 Abs. 1 Satz 2. | Ben Aydın gilt als Beschäftigte oder Beschäftigter im Sinne von § 6 Abs. 1 Satz 2 | 2 | 0 |
| `agg-employment-employer` | Eine juristische Person beschäftigt Personen nach § 6 Abs. 1 und ist Arbeitgeberin. | Beispiel GmbH ist Arbeitgeber im Sinne von § 6 Abs. 2 Satz 1 | 2 | 0 |
| `agg-employment-lender-as-employer` | Beschäftigte werden einem Dritten zur Arbeitsleistung überlassen; auch der Dritte gilt als Arbeitgeber. | Verleih AG gilt als Arbeitgeber, weil Beschäftigte einem Dritten zur Arbeitsleistung überlassen werden (§ 6 Abs. 2 Satz 2) | 2 | 0 |
| `agg-employment-homework-principal` | Für in Heimarbeit Beschäftigte tritt der Auftraggeber an die Stelle des Arbeitgebers. | An die Stelle des Arbeitgebers tritt für die in Heimarbeit Beschäftigten der Auftraggeber oder Zwischenmeister: Auftraggeber Heimtextil (§ 6 Abs. 2 Satz 3) | 2 | 0 |
| `agg-employment-self-employed-access` | Eine Selbstständige ist nur bei Bedingungen für den Zugang zur Erwerbstätigkeit betroffen. | Für Selbstständige Carla Roth gelten die Vorschriften dieses Abschnitts bei Zugang zur Erwerbstätigkeit und beruflichem Aufstieg entsprechend (§ 6 Abs. 3) | 2 | 0 |
| `agg-employment-must-not-disadvantage` | Eine Beschäftigte wird wegen eines § 1-Grundes benachteiligt; das ist verboten. | Nora Seidel darf wegen eines in § 1 genannten Grundes nicht benachteiligt werden (§ 7 Abs. 1) | 3 | 0 |
| `agg-employment-assumed-ground` | Die benachteiligende Person nimmt einen § 1-Grund nur an; das Verbot gilt trotzdem. | Nora Seidel darf wegen eines in § 1 genannten Grundes nicht benachteiligt werden (§ 7 Abs. 1) · Der Schutz des § 7 Abs. 1 gilt für Nora Seidel auch, wenn der Grund nach § 1 nur angenommen wurde | 2 | 0 |
| `agg-employment-clause-ineffective` | Eine Bestimmung in einer Vereinbarung verstößt gegen § 7 Abs. 1 und ist unwirksam. | Klausel im Arbeitsvertrag von Nora Seidel darf wegen eines in § 1 genannten Grundes nicht benachteiligt werden (§ 7 Abs. 1) · Die Bestimmung bei Klausel im Arbeitsvertrag von Nora Seidel ist unwirksam (§ 7 Abs. 2) | 2 | 0 |
| `agg-employment-breach-of-duties` | Die Benachteiligung durch den Arbeitgeber verletzt vertragliche Pflichten. | Nora Seidel darf wegen eines in § 1 genannten Grundes nicht benachteiligt werden (§ 7 Abs. 1) · Die Benachteiligung von Nora Seidel ist eine Verletzung vertraglicher Pflichten (§ 7 Abs. 3) | 2 | 0 |
| `agg-employment-essential-justified` | Eine wesentliche und entscheidende berufliche Anforderung mit rechtmäßigem Zweck und angemessener Anforderung rechtfertigt die Behandlung (§ 8 Abs. 1). | Die unterschiedliche Behandlung von Tischler mit Leitungsaufgabe ist nach § 8 Abs. 1 zulässig | 4 | 0 |
| `agg-employment-lower-pay-protective-rules` | Für gleiche Arbeit wird weniger gezahlt und dies mit besonderen Schutzvorschriften versucht zu rechtfertigen; das rechtfertigt die geringere Vergütung nicht (§ 8 Abs. 2). | Die geringere Vergütung für Beschäftigte mit geringerem Lohn wird durch besondere Schutzvorschriften nicht gerechtfertigt (§ 8 Abs. 2) | 4 | 0 |
| `agg-employment-religion-justified` | Eine bestimmte Religion stellt bei einem Arbeitgeber nach § 9 Abs. 1 eine gerechtfertigte berufliche Anforderung dar. | Die unterschiedliche Behandlung von Gemeindereferentin wegen der Religion ist nach § 9 Abs. 1 zulässig | 4 | 0 |
| `agg-employment-loyal-conduct` | Ein loyales und aufrichtiges Verhalten wird im Sinne des Selbstverständnisses verlangt; § 9 Abs. 2 lässt das Verlangen unberührt. | § 9 Abs. 2 berührt nicht das Recht, von Gemeindereferentin ein loyales und aufrichtiges Verhalten zu verlangen | 4 | 0 |
| `agg-employment-age-justified` | Die Behandlung wegen des Alters ist objektiv und angemessen, durch ein legitimes Ziel gerechtfertigt und die Mittel sind angemessen und erforderlich (§ 10). | Die unterschiedliche Behandlung von ältere Bewerberin wegen des Alters ist nach § 10 zulässig | 4 | 0 |
| `agg-employment-age-not-necessary` | Die Behandlung wegen des Alters ist objektiv und angemessen und hat ein legitimes Ziel, aber die Mittel sind nicht erforderlich. | — | 5 | 0 |

## Maßregelungsverbot, Mitgliedschaft in Vereinigungen, Antidiskriminierungsverbände und Unabdingbarkeit nach §§ 16, 18, 23, 31 AGG

[Quellenzuordnung](../sources/agg-packages/retaliation-and-associations.json) · [Lean-Modul](../GermanLegalLean/Statutes/AGG/RetaliationAndAssociations.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 16 | 4 | 0 | 0 | 0 | als vollständig ausgewiesen |
| § 18 | 2 | 0 | 0 | 0 | Teilinventar |
| § 23 | 4 | 1 | 0 | 0 | Teilinventar |
| § 31 | 1 | 0 | 0 | 0 | als vollständig ausgewiesen |

### Modellgrenzen

- Die tatsächlichen Voraussetzungen – Inanspruchnahme oder Weigerung, Benachteiligung, Unterstützung oder Zeugenaussage, Zurückweisung oder Duldung und die darauf gestützte Entscheidung, die Indizien, der Verstoß gegen § 7 Abs. 1, die Eigenschaften des Verbands und die Zugehörigkeit zu den geschützten Personen – sind festgestellte Vorgaben als Evidence oder Zahlen; ihre Würdigung und die Kausalität sind nicht modelliert.
- § 22 ist in diesem Paket nicht modelliert; § 16 Abs. 3 verweist entsprechend auf die Beweislastregel des § 22, die im Zivilpaket modelliert ist. Der Zweig dieses Pakets stützt sich nur auf die in § 16 Abs. 3 selbst genannte entsprechende Geltung und zitiert keine Aussage zu § 22 aus einem anderen Paket.
- § 18 Abs. 1: Die Aufzählung der Vereinigungsarten in Absatz 1 Nr. 1 und 2 sowie ihrer Zusammenschlüsse ist nicht einzeln modelliert, sondern als eine festgestellte Angabe zur Art der Vereinigung zusammen mit dem grundlegenden Interesse erfasst; die Inventur für § 18 ist deshalb unvollständig.
- § 23 Abs. 4 (besondere Klagerechte und Vertretungsbefugnisse von Verbänden zugunsten behinderter Menschen) und § 23 Abs. 2 Satz 2 (die übrigen Vorschriften der Verfahrensordnungen, insbesondere zum Ausschluss weiteren Vortrags von Beiständen) sind nicht modelliert; die Inventur für § 23 ist deshalb unvollständig. Die Mitglieder- und Verbandszahlen sind Eingaben.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `agg-retaliation-rights-exercised` | Eine Beschäftigte nimmt Rechte nach diesem Abschnitt in Anspruch und wird deswegen benachteiligt. | Benachteiligung wegen der Inanspruchnahme von Rechten oder wegen der Weigerung, eine gegen diesen Abschnitt verstoßende Anweisung auszuführen, ist verboten. | 0 | 3 |
| `agg-retaliation-witness-retaliation` | Eine Zeugin wird wegen ihrer Aussage für die Beschäftigte benachteiligt. | Gleiches Maßregelungsverbot für Personen, die Beschäftigte hierbei unterstützen oder als Zeuginnen oder Zeugen aussagen. | 1 | 2 |
| `agg-retaliation-tolerance-as-basis` | Die Duldung benachteiligenden Verhaltens soll Grundlage einer diese Beschäftigte berührenden Entscheidung werden. | Die Zurückweisung oder Duldung benachteiligender Verhaltensweisen darf nicht als Grundlage für eine Entscheidung herangezogen werden, die diese Beschäftigten berührt. | 0 | 3 |
| `agg-retaliation-burden-corresponding` | Die Indizien für eine Maßregelung sind bewiesen; § 22 soll entsprechend gelten. | Für die Beweislast gilt § 22 entsprechend. | 0 | 3 |
| `agg-retaliation-membership-claim` | Die Ablehnung der Mitgliedschaft verstößt gegen § 7 Abs. 1; die Vereinigung fällt unter § 18 Abs. 1 und ein grundlegendes Interesse besteht. | Die Vorschriften dieses Abschnitts gelten entsprechend für die Mitgliedschaft oder die Mitwirkung in der bezeichneten Vereinigung. · Anspruch auf Mitgliedschaft oder Mitwirkung in den in Absatz 1 genannten Vereinigungen. | 0 | 0 |
| `agg-retaliation-association-75-members-beistand` | Ein Antidiskriminierungsverband mit 75 Mitgliedern tritt im Rahmen seines Satzungszwecks als Beistand auf. | Die Befugnisse nach den Absätzen 2 bis 4 stehen dem Antidiskriminierungsverband zu. · Der Antidiskriminierungsverband ist befugt, im Rahmen seines Satzungszwecks in gerichtlichen Verfahren als Beistand Benachteiligter in der Verhandlung aufzutreten. · Dem Antidiskriminierungsverband ist im Rahmen seines Satzungszwecks die Besorgung von Rechtsangelegenheiten Benachteiligter gestattet. | 0 | 0 |
| `agg-retaliation-association-seven-associations-rechtsbesorgung` | Ein Zusammenschluss aus sieben Verbänden besorgt im Rahmen seines Satzungszwecks Rechtsangelegenheiten Benachteiligter. | Die Befugnisse nach den Absätzen 2 bis 4 stehen dem Antidiskriminierungsverband zu. · Der Antidiskriminierungsverband ist befugt, im Rahmen seines Satzungszwecks in gerichtlichen Verfahren als Beistand Benachteiligter in der Verhandlung aufzutreten. · Dem Antidiskriminierungsverband ist im Rahmen seines Satzungszwecks die Besorgung von Rechtsangelegenheiten Benachteiligter gestattet. | 0 | 0 |
| `agg-retaliation-association-below-threshold` | Ein Verband mit 74 Mitgliedern und sechs Mitgliedsverbänden erreicht die Schwelle des § 23 Abs. 1 Satz 2 nicht. | — | 3 | 0 |
| `agg-retaliation-deviation-to-disadvantage` | Von diesem Gesetz soll zuungunsten einer geschützten Person abgewichen werden. | Von den Vorschriften dieses Gesetzes kann nicht zu Ungunsten der geschützten Personen abgewichen werden. | 0 | 0 |

## Ziel, Gründe und Anwendungsbereich nach §§ 1, 2 AGG

[Quellenzuordnung](../sources/agg-packages/scope-and-goals.json) · [Lean-Modul](../GermanLegalLean/Statutes/AGG/ScopeAndGoals.lean)

| Fundstelle | Modelliert | Mit gestütztem und widerlegtem Fallbefund | Prämisse | Offen | Aussageninventar |
|---|---:|---:|---:|---:|---|
| § 1 | 1 | 1 | 0 | 0 | als vollständig ausgewiesen |
| § 2 | 8 | 5 | 0 | 0 | Teilinventar |

### Modellgrenzen

- Die sechs Gründe des § 1 werden als Nummerncode 1 bis 6 und die Felder des § 2 Abs. 1 als Nummerncode 1 bis 8 erfasst. Nur Nr. 1, 2 und 8 sind einzeln als Aussage modelliert; Nr. 3 bis 7 sind nicht einzeln benannt, die Feldliste ist daher nur als Bereich 1 bis 8 modelliert und die Inventur für § 2 ist unvollständig.
- Ob eine Benachteiligung aus dem Grund vorliegt, ist als Gegenstand unterstellt und nicht gesondert als Evidence erfasst. Ob eine Kündigung, eine Leistung nach dem Sozialgesetzbuch oder betriebliche Altersvorsorge vorliegt, ist eine festgestellte Einstufung (Evidence); bei unknown bleibt die Unzulässigkeit offen.
- Rechtfertigungen (§§ 8 ff., 20 AGG), die Benachteiligung selbst und § 2 Abs. 3 Satz 2 sind nicht modelliert; § 2 Abs. 3 wird nur als Grundsatzast mit benanntem Gegenstand und gelistetem Grund abgebildet.

| Ausgeführter Fall | Sachverhalt | Gestützte Ergebnisse | Widerlegt | Offen |
|---|---|---|---:|---:|
| `agg-scope-hiring-access` | Rasse oder ethnische Herkunft (Code 1) beim Zugang zu Erwerbstätigkeit (Nr. 1). | Ziel des Gesetzes ist, Benachteiligungen wegen Rasse oder ethnische Herkunft zu verhindern oder zu beseitigen · Benachteiligung aus einem in § 1 genannten Grund ist nach Maßgabe dieses Gesetzes unzulässig · Unzulässig ist die Benachteiligung beim Zugang zu unselbstständiger und selbstständiger Erwerbstätigkeit · Sonstige Benachteiligungsverbote bleiben unberührt | 5 | 0 |
| `agg-scope-employment-conditions` | Geschlecht (Code 2) bei den Beschäftigungsbedingungen (Nr. 2). | Ziel des Gesetzes ist, Benachteiligungen wegen Geschlecht zu verhindern oder zu beseitigen · Benachteiligung aus einem in § 1 genannten Grund ist nach Maßgabe dieses Gesetzes unzulässig · Unzulässig ist die Benachteiligung bei den Beschäftigungs- und Arbeitsbedingungen · Sonstige Benachteiligungsverbote bleiben unberührt | 5 | 0 |
| `agg-scope-goods-services-housing` | Sexuelle Identität (Code 6) beim Zugang zu Wohnraum (Nr. 8). | Ziel des Gesetzes ist, Benachteiligungen wegen sexuelle Identität zu verhindern oder zu beseitigen · Benachteiligung aus einem in § 1 genannten Grund ist nach Maßgabe dieses Gesetzes unzulässig · Unzulässig ist die Benachteiligung beim Zugang zu Gütern und Dienstleistungen einschließlich Wohnraum · Sonstige Benachteiligungsverbote bleiben unberührt | 5 | 0 |
| `agg-scope-dismissal` | Es liegt eine Kündigung vor; es gilt ausschließlich der Kündigungsschutz. | Ziel des Gesetzes ist, Benachteiligungen wegen Rasse oder ethnische Herkunft zu verhindern oder zu beseitigen · Sonstige Benachteiligungsverbote bleiben unberührt · Für Kündigungen gelten ausschließlich die Bestimmungen zum allgemeinen und besonderen Kündigungsschutz | 6 | 0 |
| `agg-scope-sgb-benefit` | Leistung nach dem Sozialgesetzbuch im Feld Sozialschutz (Nr. 5). | Ziel des Gesetzes ist, Benachteiligungen wegen Behinderung zu verhindern oder zu beseitigen · Für Leistungen nach dem Sozialgesetzbuch gelten § 33c des Ersten Buches und § 19a des Vierten Buches Sozialgesetzbuch · Sonstige Benachteiligungsverbote bleiben unberührt | 6 | 0 |
| `agg-scope-occupational-pension` | Betriebliche Altersvorsorge im Feld der Beschäftigungsbedingungen (Nr. 2). | Ziel des Gesetzes ist, Benachteiligungen wegen Alter zu verhindern oder zu beseitigen · Für die betriebliche Altersvorsorge gilt das Betriebsrentengesetz · Sonstige Benachteiligungsverbote bleiben unberührt | 6 | 0 |
| `agg-scope-boundary` | Grundcode 7 und Feld 9 liegen außerhalb der Listen der §§ 1, 2 Abs. 1. | — | 9 | 0 |
