# Quellen und Prüfung des HGB

Die Normpakete verwenden das archivierte XML vom 4. Dezember 2026 aus Gesetze im Internet. Das Quellenmanifest bindet ZIP und XML über SHA-256. Die Inventur erfasst fünf Bücher, 31 Abschnitte, 663 Paragraphen mit Normtext und die einzelnen sowie zusammengefassten Wegfallkennzeichnungen. Die Ausgangsfassung ist eine nichtamtliche Konsolidierung. Ihre zeitliche Anwendbarkeit auf den konkreten Fall wird eigens festgestellt. [Quellenmanifest](../sources/hgb-manifest.json) · [Inventur](../reports/hgb-inventar.md)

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

## Gegenproben zum Registerabschnitt

§ 8 prüft die gerichtliche elektronische Führung und den Schutz der Bezeichnung für andere Datensammlungen. Die Gegenprobe prüft eine gerichtlich geführte Kopie und eine erst nach dem Stichtag in Verkehr gebrachte Sammlung. Das archivierte EHUG belegt die Fassung in Art. 1 Nr. 2 sowie das allgemeine Inkrafttreten am 1. Januar 2007 nach Art. 13 Abs. 2. Die konkrete Fassung und ihr zeitlicher Anwendungsbereich bleiben in den Fällen ausgewiesen. [Archiviertes EHUG, BGBl. I 2006 S. 2553](../sources/originals/bgbl-2006-i-52-s2553/bgbl106s2553nd.pdf) · [Lean-Gegenproben](../GermanLegalLean/Verification/HGBRegisterCounterexamples.lean)

§ 8a prüft die beiden Wirksamkeitsbedingungen für dieselbe Eintragung und den Vorrang einer inhaltlich einschlägigen Bundesverordnung. Die Gegenproben prüfen die spätere Speicheraufnahme und eine Übertragung aus einem anderen Land. [§ 387 FamFG](https://www.gesetze-im-internet.de/famfg/__387.html) · [Quellenakte](../sources/hgb-packages/commercial-register-entry.json)

§ 8b bindet die vierzehn Zugangsgruppen an eigene Listennummern. Die Gegenproben prüfen die Zuständigkeit für Originaldaten, die Zweckbindung der Weitergabe, die Reichweite der WpHG-Verweisungen, eine Ersatzübermittlung ohne Übermittlungspflicht und die zeitlichen Grenzen von Beleihung und Datenaustausch. Art. 88 EGHGB grenzt die Geschäftsjahre vor 2022 und den Beginn des Austauschs nach § 9c ab. Das amtliche Änderungsblatt zur eBAnzV belegt die Befristung bis Ende 2031 und das Inkrafttreten der Verlängerung. [Quellenakte](../sources/hgb-packages/company-register.json) · [BGBl. 2025 I Nr. 366](../sources/originals/bgbl-2025-i-366/regelungstext.pdf)

§ 9 prüft einzelne Abrufe zum selben Registerblatt, Zuständigkeit und Vermittlung sowie elektronische Übermittlung, Ausdrucke, Abschriften und Negativbescheinigungen. Der Zehnjahrestest verwendet den Antragszeitpunkt. Für die kalendarisch mehrdeutige Grenze am Schalttag ist ein eigener rechtlicher Befund nötig. Die Gegenproben prüfen einen Abruf des falschen Registerblatts, den Unterschied zwischen Antrags- und Entscheidungszeit, die Zuständigkeit für eine Beglaubigung und offene Registerbefunde. [Quellenakte](../sources/hgb-packages/commercial-register-access.json) · [BT-Drs. 19/30523, S. 100](../sources/originals/bt-drs-19-30523/1930523.pdf) · [BGH, II ZB 7/23, Rn. 32 und 54](https://juris.bundesgerichtshof.de/cgi-bin/rechtsprechung/document.py?Art=en&Blank=1.pdf&Datum=Aktuell&Gericht=bgh&Sort=12288&anz=1300&nr=137055&pos=4#page=25)

§ 9a prüft die Voraussetzungen und Wirkungen der Beleihung, das Dienstsiegel und die getrennten Regelungswege für Datenübermittlung und Registerbetrieb. Die Gegenproben prüfen den Ablauf der Befristung, das Verhältnis von Bundesratszustimmung und Einvernehmen des Bundesministeriums der Finanzen sowie die Eignung des Beliehenen bei einer kürzeren Befristung. Die Fälle unterscheiden den regulären Mindestzeitraum von der rechtlich begründeten Ausnahme. [Quellenakte](../sources/hgb-packages/company-register-authority.json) · [BGBl. 2025 I Nr. 366](../sources/originals/bgbl-2025-i-366/regelungstext.pdf)

§ 9b prüft den öffentlichen Zugang über das Europäische Justizportal, die EUID und die Meldungen zwischen den Registern. Die Gegenproben betreffen unzuständige Übermittlung von Rechnungslegungsdaten, eine gleichlautende Eintragungsnummer in einem anderen Register, die Zuordnung zur inländischen Zweigniederlassung und die zeitliche Reihenfolge der Offenlegung und Übermittlung. Das UmRUG belegt die Erweiterung zum 1. März 2023. EU-Richtlinie und Durchführungsverordnung sind mit amtlichen PDFs und Fundstellen gebunden. [Quellenakte](../sources/hgb-packages/european-register-network.json) · [BGBl. 2023 I Nr. 51](../sources/originals/bgbl-2023-i-51/regelungstext.pdf)

§ 9c unterscheidet Zuständigkeit für ein eingehendes Ersuchen, eigene Ersuchen auf Gerichtsanfrage, die Herkunft der Registerdaten und die gesetzlich beschränkte Antwort. Eine einschlägige Registerinformation und eine weiter wirksame Disqualifikation werden getrennt geprüft. Die Gegenproben betreffen unpassende Tätigkeitsverbote, widersprüchliche Registerbefunde, verfrühte Rückmeldungen, Daten eines anderen Vorgangs und den zeitlichen Beginn der Verordnungsermächtigung. Art. 2 der Durchführungsverordnung (EU) 2021/1042 leitet die im Gesetz verbliebene Bezugnahme auf die aufgehobene Verordnung (EU) 2020/2244 um. [Quellenakte](../sources/hgb-packages/director-disqualification-exchange.json) · [ABl. L 225, S. 7](../sources/originals/eu-32021r1042/32021R1042.pdf)

§ 9d prüft den Katalog der ESAP-Sammelstelle und die Ermächtigung zum Erlass von Übermittlungsvorschriften. Die Erstfassung gilt ab dem 10. Juli 2026 mit der zuvor erfolgten mittelbaren Änderung. Das Standortfördergesetz belegt die Ablösung des Katalogs am 10. Januar 2028 und die weitere Änderung am 10. Januar 2030. Die Benennung und der Geltungsbeginn der einzelnen Übermittlungspflicht werden getrennt geprüft. Die Gegenproben betreffen eine noch nicht anwendbare Übermittlung, das fehlende Einvernehmen des Bundesministeriums der Finanzen und einen erst von einer künftigen Fassung erfassten Verordnungsgegenstand. [Quellenakte](../sources/hgb-packages/european-access-point.json) · [BGBl. 2025 I Nr. 69](../sources/originals/bgbl-2025-i-69/regelungstext.pdf) · [BGBl. 2026 I Nr. 33](../sources/originals/bgbl-2026-i-33/regelungstext.pdf)

§ 10 prüft den Zeitpunkt der Bekanntmachung im bestimmten Registersystem und die unverzügliche Bereitstellung. Die Vermutung zum Tagesablauf wird durch belegte frühere Abrufbarkeit oder belegte spätere erstmalige Abrufbarkeit widerlegt. Die Gegenproben betreffen ein anderes Portal, einen Abruf vor Wirksamkeit der Eintragung, einen offenen Erstzeitpunkt und das Inkrafttreten der Neuregelung am 1. August 2022. Die Fallbelege geben den ermittelten Bekanntmachungszeitpunkt an. [Quellenakte](../sources/hgb-packages/commercial-register-publication.json) · [BGBl. I 2021 S. 3338](../sources/originals/bgbl-2021-i-52-s3338/bgbl1_2021_52.pdf) · [BT-Drs. 19/28177, S. 94–95](../sources/originals/bt-drs-19-28177/1928177.pdf)

§ 10a prüft die mögliche Einsicht als Erfüllungsform für Auskunft und Kopie sowie die Reichweite der Registerausnahmen für konkrete Empfänger, Berichtigung und Widerspruch. Die Gegenproben betreffen unvollständige Einsicht, eine Offenlegung ohne nachgewiesenen Bezug, die Zuordnung eines Berichtigungsverfahrens zum Gegenstand und selbständige Löschungsbegehren nach Art. 17 DS-GVO. Der BGH-Beschluss zum Austausch von Dokumenten belegt die Trennung von Registerberichtigung und unionsrechtlicher Löschung. Die amtlichen Texte belegen die Einführung 2018 und die Anpassung an die Registerbekanntmachung 2022. [Quellenakte](../sources/hgb-packages/commercial-register-privacy.json) · [BGH, II ZB 2/25](../sources/originals/bgh-ii-zb-2-25/II_ZB___2-25.pdf) · [BGBl. I 2017 S. 2541](../sources/originals/bgbl-2017-i-49-s2541/bgbl1_2017_49.pdf)

§ 11 prüft die freiwillige ergänzende Übersetzung, ihre Zuordnung und Kennzeichnung, die Registereinsicht sowie den Drittschutz bei Abweichungen. Die Fälle prüfen auch das Entfernen eines veralteten Hinweises nach Einreichung einer aktualisierten Übersetzung. Die Gegenproben betreffen den Beitrittszeitpunkt Kroatiens, ein abweichendes Registerblatt und den Nachweis der Kenntnis gerade des betroffenen Dritten. Art. 21 der Gesellschaftsrechtsrichtlinie und das EHUG belegen den Anwendungsrahmen. [Quellenakte](../sources/hgb-packages/commercial-register-translation.json) · [BT-Drs. 16/960, S. 44–45](../sources/originals/bt-drs-16-960/1600960.pdf) · [Richtlinie (EU) 2017/1132](../sources/originals/eu-32017l1132/32017L1132.pdf)

§ 12 prüft elektronischen Zugang, öffentliche Beglaubigung, Videobeglaubigung, Vollmachtsurkunde und notarielle Ersatzbescheinigung. Für den Rechtsnachfolgenachweis werden öffentliche Urkunden und die tatsächliche Tunlichkeit getrennt erfasst. Für Dokumente prüfen die Fälle Durchsuchbarkeit, die zulässige elektronische Aufzeichnung und das zugehörige elektronische Zeugnis. Die Gegenproben betreffen unpassende Vollmachts- oder Dokumentbezüge, eine vorzeitig oder erst nach der Einreichung vorgenommene Videobeurkundung sowie das Fehlen einer Bestätigung der Notareigenschaft. Die verkündete Neufassung des § 12 Abs. 1 ab 1. Januar 2027 ist mit eigener Zeitbedingung für die Videobeurkundung der Vollmacht nachgewiesen. [Quellenakte](../sources/hgb-packages/commercial-register-filing.json) · [BGBl. I 2022 S. 1146](../sources/originals/bgbl-2022-i-26-s1146/bgbl1_2022_26.pdf) · [BGBl. 2026 I Nr. 361](../sources/originals/bgbl-2026-i-361/bgbl-2026-361.pdf)

§ 13 prüft die Anmeldung einer inländischen Zweigniederlassung, die Zuständigkeit nach Rechtsform, die Angabe der inländischen Geschäftsanschrift und eines verwendeten Firmenzusatzes sowie Änderung und Aufhebung. Die Gegenproben betreffen ein abweichendes Sitzgericht, ein anderes Registerblatt und die Trennung von offensichtlicher Nichterrichtung und anderen Eintragungshindernissen. Das EHUG belegt die ausschließliche Zuständigkeit des Hauptniederlassungs- oder Sitzgerichts. Das MoMiG belegt die Ergänzung um die Geschäftsanschrift. [Quellenakte](../sources/hgb-packages/domestic-branch-registration.json) · [OLG Düsseldorf, 3 W 124/25](../sources/originals/olg-duesseldorf-3-w-124-25/3_W_124_25_Beschluss_20251007.html) · [BGBl. I 2008 S. 2026](../sources/originals/bgbl-2008-i-48-s2026/bgbl1_2008_48.pdf)

§ 13a prüft die Weiterleitung der BRIS-Daten durch die Landesjustizverwaltung, die Bestätigung durch das Registergericht und die unverzügliche Eintragung der konkret empfangenen Angaben von Amts wegen. Die Fälle unterscheiden Errichtung, Aufhebung, Löschung sowie Änderungen von Firma, Anschrift oder Kennung. Die Gegenproben betreffen unvollständige Eintragungsdaten trotz bestätigten Eingangs, vorzeitige Weiterleitung und eine gleichlautende Angabe zu einer anderen Zweigniederlassung. [Quellenakte](../sources/hgb-packages/european-branch-registration.json) · [BT-Drs. 19/28177, S. 97–98](../sources/originals/bt-drs-19-28177/1928177.pdf) · [Durchführungsverordnung (EU) 2021/1042](../sources/originals/eu-32021r1042/32021R1042.pdf)

§ 13d prüft Anmeldungen, Einreichungen und Eintragungen beim Gericht der inländischen Zweigniederlassung. Die Errichtungseintragung nennt den Ort, die inländische Geschäftsanschrift und einen tatsächlich verwendeten Firmenzusatz. Die Fälle prüfen die entsprechende Hauptniederlassungs- oder Sitzregel, die gesetzlich ausgenommenen Kapitalgesellschaftsformen und eine im konkreten Fall notwendige Abweichung wegen ausländischen Rechts. Die Gegenproben betreffen die fortgeltende inländische Zuständigkeit bei einer ausländischen Kapitalgesellschaft, die inländische Geschäftsanschrift trotz abweichenden Auslandsrechts und die Abgrenzung von Bekanntmachung und Errichtungseintragung. [Quellenakte](../sources/hgb-packages/foreign-company-branch-registration.json) · [BGBl. I 1993 S. 1282](../sources/originals/bgbl-1993-i-39-s1282/bgbl1_1993_39.pdf) · [BGBl. I 2008 S. 2026](../sources/originals/bgbl-2008-i-48-s2026/bgbl1_2008_48.pdf)

§ 13e prüft Anmeldeorgan, Existenznachweis und Pflichtangaben zur inländischen Zweigniederlassung ausländischer Kapitalgesellschaften. Für Dritte wird die tatsächliche Kenntnis vom Wegfall der Empfangsbefugnis eigenständig geprüft. Die Fälle unterscheiden die Löschung im zuständigen Register von ihrer Bekanntmachung sowie die Anschriften der Zweigniederlassung und der Empfangsperson. Die Drittstaatenprüfung umfasst Einwilligungsvorbehalt, einschlägiges Berufs- oder Gewerbeverbot und qualifizierende Verurteilung. Weitere Fälle betreffen Insolvenzanmeldungen, das gewählte Register für die Satzung und die Verweise in den übrigen Zweigniederlassungsregistern. Für BRIS-Daten entscheidet beim Anmeldungsabgleich der Eingang beim Gericht. Die Gegenproben betreffen eine fremde oder verfrühte Bekanntmachung, getrennte Zustellungsanschriften und eine Anmeldung zwischen den beiden Eingangszeitpunkten. [Quellenakte](../sources/hgb-packages/foreign-capital-company-branch.json) · [BGBl. I 2014 S. 2409](../sources/originals/bgbl-2014-i-63-s2409/bgbl1_2014_63.pdf) · [BT-Drs. 19/28177, S. 98–99](../sources/originals/bt-drs-19-28177/1928177.pdf)

§ 13f prüft die beglaubigte Satzungsabschrift und Übersetzung, Angaben zur Vorstandsvertretung, die gerichtliche Bekanntmachung am Sitz und zusätzliche Gründungsangaben innerhalb von zwei Jahren. Die Fälle unterscheiden Erstbestellung und spätere Änderungen des Vorstands, die EU- und EWR-Ausnahmen von der Versicherungspflicht, die Registerangaben, die vollständige bescheinigte Satzungsänderung und die Bezugnahme auf eingereichte Urkunden. Die Anmeldung der Auflösung, die Abwickler, der Abschluss der Abwicklung und die Aufhebung der Zweigniederlassung haben eigene Voraussetzungen. Die entsprechende Anwendung auf die KGaA berücksichtigt die Zuständigkeit persönlich haftender Gesellschafter. Die Gegenproben betreffen eine Sitzeintragung am Schalttag, den Nachweis der Beglaubigung bei gewähltem Register und fortgeltende Anforderungen bei einem von der Versicherung befreiten Vorstand. [Quellenakte](../sources/hgb-packages/foreign-stock-company-branch.json) · [BGBl. I 2006 S. 2553](../sources/originals/bgbl-2006-i-52-s2553/bgbl106s2553nd.pdf) · [BT-Drs. 19/28177, S. 99](../sources/originals/bt-drs-19-28177/1928177.pdf)

§ 13g prüft die öffentlich beglaubigte Vertragsabschrift und Übersetzung, die Legitimation der Geschäftsführer, die EU- und EWR-Ausnahmen von der Versicherungspflicht sowie die Anschrift und Vertretungsbefugnisse. Die Fälle prüfen die Nennbeträge und Gegenstände vereinbarter Sacheinlagen für Errichtungsanmeldungen innerhalb von zwei Jahren. Weitere Fälle betreffen Eintragungsinhalt, bescheinigten Vertragswortlaut, Bezugnahme auf eingereichte Urkunden, Geschäftsführerwechsel, Auflösung, Liquidatoren, Schlussrechnung und Aufhebung der Zweigniederlassung. Die Gegenproben betreffen fehlende Geschäftsführerlegitimation trotz Versicherungsausnahme, den richtigen Sitzeintrag mit einer Schaltjahrgrenze und den Unterschied zwischen Personen- und Befugniswechseln bei Liquidatoren. [Quellenakte](../sources/hgb-packages/foreign-limited-company-branch.json) · [BGBl. I 2008 S. 2026](../sources/originals/bgbl-2008-i-48-s2026/bgbl1_2008_48.pdf) · [BT-Drs. 19/28177, S. 98–99](../sources/originals/bt-drs-19-28177/1928177.pdf)

§ 13h prüft die Anmeldung beim bisherigen Gericht und die Weitergabe von Amts wegen mit den bisherigen Eintragungen und Urkunden. Bei einer Verlegung in einen anderen Gerichtsbezirk prüft das neue Gericht die materiellen Voraussetzungen und die Firmenunterscheidbarkeit am neuen Ort oder in der neuen Gemeinde. Es übernimmt die Altangaben ohne erneute Sachprüfung. Bei einem Ortswechsel im selben Bezirk prüft das bisherige Gericht und führt sein Registerblatt fort. Die Fälle und Gegenproben erfassen einen formalen Anmeldemangel, Firmen in anderen örtlichen Registerarten und den Zeitpunkt, zu dem das bisherige Gericht nach Mitteilung der neuen Eintragung sein Blatt ändert. [Quellenakte](../sources/hgb-packages/domestic-seat-relocation.json) · [KG, 22 W 15/23](../sources/originals/kg-22-w-15-23/hgb-kg-22-w-15-23.pdf) · [BGBl. I 2021 S. 3436](../sources/originals/bgbl-2021-i-53-s3436/hgb-mopeg-bgbl.pdf)

§ 14 prüft die fällige Anmelde- oder Einreichungspflicht, die ordnungsgemäße Androhung mit Fristsetzung und die Festsetzung durch das zuständige Registergericht. Die Fälle unterscheiden bereits erfüllte Pflichten, formwidrige oder fremde Eingaben, einen fristgerechten Einspruch und die begründete Herabsetzung oder das Absehen nach Einspruchsverwerfung. Weitere Prüfungen betreffen die wirksame erneute Androhung und die Höchstgrenze von 5.000 Euro je Zwangsgeld. Die Gegenproben betreffen dieselbe Pflicht und denselben Adressaten in Androhung und Beschluss, den Einspruch am Fristende und zwei Festsetzungen mit derselben Einzelhöchstgrenze. [Quellenakte](../sources/hgb-packages/commercial-register-coercion.json) · [BGBl. I 2008 S. 2586](../sources/originals/bgbl-2008-i-61-s2586/hgb-famfg-2008-bgbl.pdf) · [OLG München, 31 Wx 59/23 e](../sources/originals/olg-muenchen-31-wx-59-23/hgb-olg-muenchen-31-wx-59-23.pdf)

§ 15 prüft fehlende, zutreffende und unrichtige Eintragungen zusammen mit ihrer Bekanntmachung. Die Fälle unterscheiden positive Kenntnis von fehlendem Nachweis des Kennenmüssens sowie die eigenständige Grenze des Missbrauchs der Vertretungsmacht. Die Gegenproben betreffen eine fremde Bekanntmachung, die Schutzfrist bei der Tagesendvermutung und bei belegter späterer Abrufbarkeit, den Ausschluss aller drei Wirkungen für Auslandszweigniederlassungsangaben auf dem Blatt der Kapitalgesellschaft sowie die getrennten Prüfungen von Zurechnung und Kenntnis. Für Absatz 3 ist die gewählte Rechtsauffassung bei streitiger Zurechnung ausgewiesen. [Quellenakte](../sources/hgb-packages/commercial-register-publicity.json) · [BGH, II ZR 220/22](../sources/originals/bgh-ii-zr-220-22/II_ZR_220-22.pdf) · [OLG Brandenburg, 5 U 66/11](https://gerichtsentscheidungen.brandenburg.de/gerichtsentscheidung/9710)

§ 15a prüft die Anmeldungspflicht der juristischen Person und die Erreichbarkeit an der eingetragenen Geschäftsanschrift, an eingetragenen Empfangsanschriften und an ohne Ermittlungen bekannten anderen inländischen Anschriften. Das Amtsgericht richtet sich nach dem Bezirk der eingetragenen Geschäftsanschrift. Die Fälle prüfen Bewilligung, Benachrichtigung, öffentliche Zugänglichkeit und Fristablauf nach der ZPO unter Berücksichtigung von Wochenenden und örtlichen Feiertagen. Die Gegenproben betreffen eine erreichbare Empfangsperson, die Abnahme vor Ende des Monatszeitraums sowie die selbständigen Wege nach § 132 BGB. [Quellenakte](../sources/hgb-packages/public-service-on-companies.json) · [BGBl. I 2008 S. 2026](../sources/originals/bgbl-2008-i-48-s2026/bgbl1_2008_48.pdf) · [BT-Drs. 16/6140, S. 50–51](../sources/originals/bt-drs-16-6140/1606140.pdf)

§ 16 prüft, wann eine rechtskräftige oder vollstreckbare Entscheidung des Prozessgerichts die Mitwirkung einer bestimmten Person ersetzt. Die übrigen Beteiligten melden den Gegenstand elektronisch in öffentlich beglaubigter Form an. Für eine bereits auf den Titel gestützte Eintragung wird die spätere Aufhebung auf Antrag eines Beteiligten in derselben Spalte vermerkt. Eine Amtslöschung beurteilt sich nach § 395 FamFG. Absatz 2 prüft den rechtzeitigen, fortbestehenden Widerspruch der Person, die die Unzulässigkeitsentscheidung erwirkt hat. Die Gegenproben betreffen den später aufgehobenen Titel, verspätete oder doppelte Anmeldungen sowie Widersprüche, die über den Entscheidungsausspruch hinausgehen. [Quellenakte](../sources/hgb-packages/registration-by-judgment.json) · [KG, 22 W 84/21](../sources/originals/kg-22-w-84-21/22_W_84-21.pdf) · [KG, 22 W 38/23, Rn. 24–28](https://recht.nulegal.eu/rechtsprechung/kg/2023-10-19/22-w-38-23#rd_24)

## Handelsfirma

§ 17 ordnet die Firma dem Kaufmann zu, der den Namen für seine Geschäfte und als Unterschriftsnamen führt. Die Fälle unterscheiden den eingetragenen oder tatsächlich geführten Namen von einem Werbekennzeichen, einem früheren Namen und einer Bezeichnung ohne geklärte Zuordnung. Absatz 2 prüft die Bezeichnung des Unternehmensträgers auf Kläger- und Beklagtenseite. Die Gegenproben betreffen den Registereintrag eines fremden Inhabers, dieselbe Bezeichnung bei verschiedenen Unternehmensträgern und die Bezeichnung desselben Einzelkaufmanns unter Firma oder bürgerlichem Namen. [Quellenakte](../sources/hgb-packages/commercial-firm.json) · [BGBl. I 1998 S. 1474](../sources/originals/bgbl-1998-i-38-s1474/bgbl1_1998_38.pdf) · [OLG Düsseldorf, I-24 W 44/09](https://nrwe.justiz.nrw.de/olgs/duesseldorf/j2009/I_24_W_44_09beschluss20091029.html)

§ 18 prüft die Artikulierbarkeit der Gesamtfirma als Name und ihre originäre Unterscheidungskraft. Die Fälle erfassen aussprechbare Buchstabenfolgen, grafische Sonderzeichen und Domains mit oder ohne eigenständig unterscheidungskräftigen Kern. Bei geschäftlichen Angaben werden die Verständnismöglichkeiten des durchschnittlichen Angehörigen des angesprochenen Verkehrskreises, die Richtigkeit und die Wesentlichkeit geprüft. Die zusätzliche Ersichtlichkeit in der Registerprüfung ist ein eigener Befund. [Quellenakte](../sources/hgb-packages/firm-name-criteria.json) · [BGH, II ZB 15/21](../sources/originals/bgh-ii-zb-15-21/II_ZB_15-21.pdf) · [BGH, II ZB 9/24](../sources/originals/bgh-ii-zb-9-24/II_ZB_9-24.pdf) · [OLG Düsseldorf, 3 Wx 104/23](https://nrwe.justiz.nrw.de/olgs/duesseldorf/j2023/3_Wx_104_23_Beschluss_20230815.html)

§ 19 prüft die Rechtsformzusätze der Einzelkaufleute, offenen Handelsgesellschaften und Kommanditgesellschaften auch bei Firmenfortführung. Der gesonderte Haftungshinweis hängt von der persönlichen gesellschaftsrechtlichen Haftung natürlicher Personen ab. Die Prüfung umfasst mehrstufige Haftungsketten, die Abgrenzung zu beschränkt haftenden Beteiligten und offene Haftungsverhältnisse. [Quellenakte](../sources/hgb-packages/firm-legal-form.json) · [BT-Drs. 13/8444, S. 55–56](../sources/originals/bt-drs-13-8444/1308444.pdf) · [OLG Hamm, 30 U 142/06](https://nrwe.justiz.nrw.de/olgs/hamm/j2007/30_U_142_06urteil20070330.html)

§ 21 prüft die Fortführung der bisherigen Firma nach einer wirksamen Änderung des Namens desselben Inhabers oder Gesellschafters. Die Fälle unterscheiden bereits belegte Firmenführung, die spätere Neubildung einer Firma und den Wechsel des Unternehmensträgers. [Quellenakte](../sources/hgb-packages/firm-continuation-on-name-change.json) · [BGBl. I 1998 S. 1474](../sources/originals/bgbl-1998-i-38-s1474/bgbl1_1998_38.pdf)

§ 22 prüft den Erwerb des bestehenden Handelsgeschäfts unter Lebenden oder von Todes wegen, die wirksame ausdrückliche Zustimmung des bisherigen Inhabers oder der verfügungsbefugten Erben und die Fortführung mit oder ohne Nachfolgezusatz. Die entsprechende Anwendung erfasst Pacht, Nießbrauch und vergleichbare wirksame Überlassungen. Die Gegenproben betreffen Einzelgegenstände ohne Betrieb, einen anderen Erwerber und einen Nachfolgezusatz trotz fehlender Einwilligung in die Fortführung durch den Pächter. [Quellenakte](../sources/hgb-packages/firm-continuation-on-acquisition.json) · [BGH, II ZB 21/17](../sources/originals/bgh-ii-zb-21-17/II_ZB_21-17.pdf)

§ 23 prüft, ob die Firma isoliert veräußert wird. Mitübertragung setzt das konkret zugeordnete Handelsgeschäft und denselben Erwerber voraus. Die Fälle unterscheiden den Übergang einzelner Vermögensgegenstände und eine vorübergehende Nutzungsgestattung zur Abwicklung. [Quellenakte](../sources/hgb-packages/firm-transfer-with-business.json) · [BGH, II ZB 21/17, Rn. 19](../sources/originals/bgh-ii-zb-21-17/II_ZB_21-17.pdf)

§ 24 prüft die Fortführung der bisherigen Firma bei Aufnahme, Eintritt oder Ausscheiden eines Gesellschafters. Ein im Namen bezeichneter ausgeschiedener Gesellschafter oder seine verfügungsbefugten Erben müssen ausdrücklich zustimmen. Die Gegenproben betreffen den gleichzeitigen Eintritt einer anderen Person, eine auf eine fremde Firma bezogene Erklärung und mehrere ausscheidende Namensträger. [Quellenakte](../sources/hgb-packages/firm-continuation-on-partner-change.json) · [BGBl. I 1998 S. 1474](../sources/originals/bgbl-1998-i-38-s1474/bgbl1_1998_38.pdf) · [BGH, II ZR 142/88](https://dejure.org/1989,1661)

§ 25 prüft die Haftung des Erwerbers für betriebliche Altverbindlichkeiten und die Forderungsfiktion gegenüber dem Schuldner. Die Fälle unterscheiden tatsächliche Firmenfortführung, werbende Bezeichnung und Erwerb aus einer eröffneten Insolvenz einschließlich Eigenverwaltung. Eine abweichende Vereinbarung wirkt bei zeitnaher Eintragung und Bekanntmachung oder rechtzeitiger Einzelmitteilung. Ohne Firmenfortführung werden ein besonderer Verpflichtungsgrund und eine handelsübliche Kundmachung durch den Erwerber geprüft. [Quellenakte](../sources/hgb-packages/acquirer-liability-on-firm-continuation.json) · [BGH, II ZR 457/18](../sources/originals/bgh-ii-zr-457-18/II_ZR_457-18.pdf) · [OLG Hamm, 27 W 9/14](https://nrwe.justiz.nrw.de/olgs/hamm/j2014/27_W_9_14_Beschluss_20140227.html)

§ 26 prüft Fälligkeit und wirksame Titulierung oder Vollstreckung innerhalb der Fünfjahresfrist für den früheren Inhaber. Je nach Grundlage der Erwerberhaftung beginnt die Frist nach Eintragung beim Gericht der Hauptniederlassung oder nach handelsüblicher Kundmachung. Die Fälle erfassen den Verwaltungsakt für öffentliche Forderungen, das schriftliche Anerkenntnis, die Hemmung durch Rechtsverfolgung oder höhere Gewalt, die Ablaufhemmung und die Folgen einer aufgehobenen Vollstreckung. [Quellenakte](../sources/hgb-packages/former-holder-after-liability.json) · [BGBl. I 2001 S. 3138](../sources/originals/bgbl-2001-i-61-s3138/bgbl101s3138.pdf) · [BT-Drs. 14/6040, S. 280](../sources/originals/bt-drs-14-6040/1406040.pdf)

§ 27 prüft die tatsächliche Fortführung eines Nachlassgeschäfts durch den Erben oder eine für ihn wirksam bevollmächtigte Person. Ausgehend von der Kenntnis des Erbanfalls berechnet die Prüfung die Dreimonatsfrist, die mögliche Ablaufhemmung nach § 210 BGB und eine längere Ausschlagungsfrist. Die Fälle unterscheiden endgültige Einstellung, vorübergehende Unterbrechung und weitere Betriebsführung in anderer Eigenschaft. Beim einseitigen Haftungsausschluss ist die gewählte Rechtsauffassung ausgewiesen. [Quellenakte](../sources/hgb-packages/heir-business-liability.json) · [BGBl. I 2001 S. 3138](../sources/originals/bgbl-2001-i-61-s3138/bgbl101s3138.pdf) · [BGH, II ZR 46/59](https://learn.jura.uni-passau.de/files/BGHZ%2030%2C%20391.pdf)

§ 28 prüft den Eintritt als Gesellschafter in das Geschäft eines Einzelkaufmanns, die Haftung der Gesellschaft auch bei Firmenwechsel und die Forderungsfiktion gegenüber dem jeweiligen Schuldner. Fälle zum Haftungsausschluss prüfen dessen Eintragung und Bekanntmachung oder die Mitteilung an den Dritten. Wird der bisherige Inhaber Kommanditist, verwendet die Prüfung die Fristregeln des § 26 und weist eine eigenständige Kommanditistenhaftung gesondert aus. [Quellenakte](../sources/hgb-packages/partnership-admission-liability.json) · [BGBl. I 1994 S. 560](../sources/originals/bgbl-1994-i-18-s560/bgbl1_1994_18.pdf) · [BGH, IX ZR 65/01](../sources/originals/bgh-ix-zr-65-01/IX_ZR_65-01.pdf)

§ 29 prüft die Anmeldepflicht des Kaufmanns, das für die Handelsniederlassung zuständige Registergericht und die Angabe von Firma, Ort und inländischer Geschäftsanschrift. Die Erfüllungsprüfung verwendet die Formregeln des § 12. Die Fälle unterscheiden eine vollständige Anmeldung, einzelne fehlende oder falsche Angaben sowie den noch offenen Status eines Kleingewerbes. [Quellenakte](../sources/hgb-packages/initial-firm-registration.json) · [BGBl. I 2008 S. 2026](../sources/originals/bgbl-2008-i-48-s2026/bgbl1_2008_48.pdf) · [BT-Drs. 16/6140](../sources/originals/bt-drs-16-6140/1606140.pdf)

§ 30 prüft die örtliche Unterscheidbarkeit gegenüber fortbestehenden Voreintragungen in den fünf gesetzlich bestimmten Registern. Gesonderte Fälle prüfen Zusätze bei gleichnamigen Kaufleuten und Zweigniederlassungen sowie wirksame Landesbestimmungen über benachbarte Orte oder Gemeinden. Eine unvollständige Registersuche kann das Ergebnis offenlassen. [Quellenakte](../sources/hgb-packages/local-firm-distinction.json) · [BGBl. I 2021 S. 3436](../sources/originals/bgbl-2021-i-53-s3436/hgb-mopeg-bgbl.pdf) · [BGH, II ZB 21/17](../sources/originals/bgh-ii-zb-21-17/II_ZB_21-17.pdf)

§ 31 prüft Änderungen der Firma, der Inhaber, des Niederlassungsorts und der inländischen Geschäftsanschrift sowie die Anmeldung des Erlöschens. Die Fälle unterscheiden den fehlgeschlagenen Zwangsweg nach § 14 und die gesonderte Eintragungsreife nach § 393 FamFG. Die Formprüfung ordnet den elektronischen Eingang in §§ 29 und 31 dem zuständigen Gericht zu. [Quellenakte](../sources/hgb-packages/firm-register-changes.json) · [BGBl. I 2008 S. 2026](../sources/originals/bgbl-2008-i-48-s2026/bgbl1_2008_48.pdf) · [BGBl. I 2008 S. 2586](../sources/originals/bgbl-2008-i-61-s2586/hgb-famfg-2008-bgbl.pdf)

§ 32 prüft die Eintragung von Amts wegen für die bezeichneten Insolvenzentscheidungen. Die Fälle unterscheiden Bestellung und Aufhebung qualifizierter Sicherungsmaßnahmen, Eigenverwaltung, Verfahrensbeendigung und Planüberwachung. Die Prüfung nach § 15 berücksichtigt den Ausschluss auch bei fehlender oder fehlerhafter Insolvenzregisterangabe. [Quellenakte](../sources/hgb-packages/insolvency-register.json) · [BGBl. I 1994 S. 2911](../sources/originals/bgbl-1994-i-70-s2911/bgbl194s2911.pdf) · [BGBl. I 1998 S. 3836](../sources/originals/bgbl-1998-i-85-s3836/bgbl1_1998_85.pdf) · [BGBl. I 2021 S. 3338](../sources/originals/bgbl-2021-i-52-s3338/bgbl1_2021_52.pdf)

§ 33 prüft die Anmeldung durch sämtliche Vorstandsmitglieder, die Satzung und Bestellungsurkunden, die Vertretungsmacht und die vollständigen Registerangaben. Für die Zweigniederlassung verwendet die Prüfung § 13 und prüft das Handeln durch den vertretungsbefugten Vorstand. Die entsprechende Geltung von § 37a wird aus der Eintragungspflicht kraft Gewerbebetriebs hergeleitet. [Quellenakte](../sources/hgb-packages/legal-entity-registration.json) · [BGBl. I 2001 S. 3422](../sources/originals/bgbl-2001-i-66-s3422/bgbl1_2001_66.pdf) · [BT-Drs. 14/6855](../sources/originals/bt-drs-14-6855/1406855.pdf)

§ 34 prüft Änderungen der Registerangaben und der Satzung, die Auflösung sowie Angaben zu Liquidatoren. Fälle unterscheiden die Bezugnahme auf eingereichte Änderungsurkunden, den Wechsel des zuständigen Anmeldeorgans und die Eintragung gerichtlicher Bestellungen von Amts wegen. Insolvenzentscheidungen verwenden denselben Entscheidungskatalog wie § 32. [Quellenakte](../sources/hgb-packages/legal-entity-register-changes.json) · [BGBl. I 1998 S. 1474](../sources/originals/bgbl-1998-i-38-s1474/bgbl1_1998_38.pdf) · [BGBl. I 2001 S. 3422](../sources/originals/bgbl-2001-i-66-s3422/bgbl1_2001_66.pdf)

§ 37 prüft den unbefugten Gebrauch als Firma und die Voraussetzungen der Ordnungsgeldfestsetzung nach Bekanntmachung, Einspruchsverfahren und späterer Zuwiderhandlung. Der privatrechtliche Unterlassungsanspruch setzt eine unmittelbare Beeinträchtigung voraus. Ein nach anderer Vorschrift begründeter Schadensersatzanspruch wird gesondert beurteilt. [Quellenakte](../sources/hgb-packages/unauthorised-firm-use.json) · [BGBl. I 2008 S. 2586](../sources/originals/bgbl-2008-i-61-s2586/hgb-famfg-2008-bgbl.pdf) · [BGH, II ZB 13/23](https://kvasir.legal/dec/bund/KORE300502024)

§ 37a prüft die Pflichtangaben in adressierten Geschäftsbriefen auf Papier und in elektronischen Textformen. Die Fallprüfung unterscheidet den Vordruck im laufenden Geschäft, den Bestellschein und die entsprechende Anwendung auf juristische Personen nach § 33. Bei Pflichtverletzungen prüft sie die Voraussetzungen der Zwangsgeldfestsetzung und die Höchstgrenze von 5.000 Euro. [Quellenakte](../sources/hgb-packages/business-letters.json) · [BGBl. I 1998 S. 1474](../sources/originals/bgbl-1998-i-38-s1474/bgbl1_1998_38.pdf) · [BGBl. I 2006 S. 2553](../sources/originals/bgbl-2006-i-52-s2553/bgbl106s2553nd.pdf)

## Prokura und Handlungsvollmacht

§ 48 prüft den Kaufmann und den für ihn befugten gesetzlichen Vertreter, die ausdrückliche und zugegangene Erklärung sowie die Bestellung mehrerer verschiedener Personen zur Gesamtprokura. Die Fallprüfung unterscheidet den materiellen Erteilungsakt, die Registereintragung und die Handlungsvollmacht. [Quellenakte](../sources/hgb-packages/procuration-grant.json) · [§ 48 HGB](https://www.gesetze-im-internet.de/hgb/__48.html)

§ 49 prüft den sachlichen Umfang der Prokura bei gerichtlichen und außergerichtlichen Geschäften sowie die besondere Befugnis zur Veräußerung oder Belastung von Grundstücken. Fälle prüfen Grundstück, Geschäft, Vertretungsbefugte und zeitliche Wirksamkeit der Ermächtigung. Für Fremdgrundstücke sind die Auslegungen des KG und des OLG Hamm getrennt ausführbar. [Quellenakte](../sources/hgb-packages/procuration-scope.json) · [KG, 1 W 26/21](../sources/originals/kg-1-w-26-21/1_W_26-21.pdf) · [OLG Hamm, I-15 Wx 117/11](https://nrwe.justiz.nrw.de/olgs/hamm/j2011/I_15_Wx_117_11beschluss20111013.html)

§ 50 prüft die Außenwirkung interner Weisungen, ausdrücklich beschränkte Niederlassungsprokura und den tatsächlich geführten Niederlassungszusatz. Fälle zu Kollusion und evidentem Missbrauch unterscheiden den Umfang der Vertretungsmacht von der Bindung des Geschäftsherrn. [Quellenakte](../sources/hgb-packages/procuration-limits.json) · [BVerwG, 6 P 4.07](../sources/originals/bverwg-6-p-4-07/100108B6P4.07.0.pdf)

§ 51 prüft Firmenwortlaut, Namen und Prokurazusatz bei schriftlicher Zeichnung. Die Fälle prüfen die tatsächliche Vertretungsmacht und die Mitwirkung bei Gesamtprokura gesondert. [Quellenakte](../sources/hgb-packages/procurist-signing.json) · [BAG, 2 AZR 567/13](../sources/originals/bag-2-azr-567-13/2-AZR-567-13.pdf)

§ 52 prüft Widerruf, fortbestehende Vergütung, Unübertragbarkeit und den Fortbestand beim Tod des Geschäftsinhabers. Die Fälle unterscheiden Abgabe und Zugang der Widerrufserklärung sowie den Tod des Geschäftsinhabers und einen eigenständigen Erlöschensgrund. [Quellenakte](../sources/hgb-packages/procuration-lifecycle.json)

§ 53 prüft die Anmeldung von Erteilung, Gesamtprokura und Erlöschen unter Wiederverwendung des § 12 HGB. Die Fälle unterscheiden elektronische Anmeldung, materiellen Bestand und den Schutz des Geschäftsgegners nach § 15 HGB. [Quellenakte](../sources/hgb-packages/procuration-registration.json) · [BAG, 2 AZR 567/13](../sources/originals/bag-2-azr-567-13/2-AZR-567-13.pdf)

§ 54 unterscheidet Betriebs-, Art- und Einzelermächtigung, die gesetzlichen Ausnahmegeschäfte und sonstige Beschränkungen, die dem Geschäftsgegner bekannt waren oder bekannt sein mussten. [Quellenakte](../sources/hgb-packages/commercial-authority.json) · [LAG Hamm, 9 Sa 555/06](../sources/originals/lag-hamm-9-sa-555-06/9-Sa-555-06.pdf)

§ 55 prüft Abschlussvollmacht für Handelsvertreter und auswärts tätige Handlungsgehilfen, Vollmachten zur Vertragsänderung und zum Inkasso sowie den gesetzlichen Empfang von Mängelerklärungen und die Befugnis zur Beweissicherung. [Quellenakte](../sources/hgb-packages/field-commercial-authority.json) · [BT-Drs. 1/3856, S. 43–44](../sources/originals/bt-drs-1-3856/0103856.pdf#page=43)

§ 56 prüft gewöhnliche Verkäufe und Empfangnahmen im Laden oder offenen Warenlager. Die Fälle unterscheiden Tätigkeiten mit Wissen und Willen des Inhabers und Kenntnis oder Kennenmüssen einer fehlenden Vollmacht. [Quellenakte](../sources/hgb-packages/shop-authority.json) · [OLG Düsseldorf, I-1 U 239/07](../sources/originals/olg-duesseldorf-1-u-239-07/I-1-U-239-07.pdf)

§ 57 prüft den erforderlichen Vollmachtszusatz und das Verbot eines Prokurazusatzes. Die Fallproben unterscheiden die Zeichnungspflicht von der Zurechnung einer konkreten Vertretererklärung. [Quellenakte](../sources/hgb-packages/commercial-agent-signing.json)

§ 58 prüft die Übertragung einer bestehenden Handlungsvollmacht und die Zustimmung des konkreten Inhabers. Die Fallproben unterscheiden Einwilligung, Genehmigung, Neuerteilung und Untervollmacht. [Quellenakte](../sources/hgb-packages/commercial-authority-transfer.json)

## Bußgeldvorschriften

§ 104a verwendet die Übermittlungspflicht nach § 8b Abs. 3 Satz 1 Nr. 2 HGB. Das Paket prüft Zuwiderhandlung und persönliche Vorwerfbarkeit, den Regelrahmen der Geldbuße einschließlich § 17 OWiG und die sachliche Zuständigkeit der BaFin. [Quellenakte](../sources/hgb-packages/company-register-fine.json) · [BT-Drs. 16/2498, S. 54](../sources/originals/bt-drs-16-2498/1602498.pdf#page=54)

## Offene Handelsgesellschaft

§ 105 prüft den Zweck des Handelsgewerbes unter gemeinschaftlicher Firma und die unbeschränkte Haftung gegenüber Gesellschaftsgläubigern. Die Fälle unterscheiden Rechtsform und Entstehung nach außen sowie die entsprechende Anwendung des BGB-Gesellschaftsrechts bei Vorrang der OHG-Sonderregeln. [Quellenakte](../sources/hgb-packages/general-partnership.json) · [BGBl. I 2021 S. 3457](../sources/originals/bgbl-2021-i-53-s3436/hgb-mopeg-bgbl.pdf#page=22)

§ 106 prüft Erstanmeldung und vollständige Registerangaben, den identitätswahrenden Statuswechsel mit Vermerk und Abgabe, Mitteilungen an das Ausgangsgericht sowie die Anmeldung von Änderungen durch die jeweils erforderlichen Beteiligten. [Quellenakte](../sources/hgb-packages/general-partnership-registration.json) · [BT-Drs. 19/27635, S. 222–223](../sources/originals/bt-drs-19-27635/1927635.pdf#page=222)

§ 107 prüft die freiwillige Eintragung kleingewerblicher, eigenvermögensverwaltender und berufsrechtlich zugelassener freiberuflicher Gesellschaften. Die Fälle prüfen auch den Wechsel einer eingetragenen OHG zur GbR und die dafür maßgebliche aktuelle Gewerbetätigkeit. [Quellenakte](../sources/hgb-packages/optional-partnership-registration.json) · [BT-Drs. 19/27635, S. 223–225](../sources/originals/bt-drs-19-27635/1927635.pdf#page=223)

§ 108 prüft die Gestaltungsfreiheit für das OHG-Innenverhältnis. Die Fälle unterscheiden wirksame abweichende Gesellschaftsverträge, gesetzlich zwingende Grenzen und Vorschriften außerhalb des Zweiten Titels. [Quellenakte](../sources/hgb-packages/partnership-contract-freedom.json) · [BT-Drs. 19/27635, S. 225](../sources/originals/bt-drs-19-27635/1927635.pdf#page=225)

§ 109 prüft Versammlung, Einberufungsbefugnis, Zugang und Inhalt der Einladung, das gesetzliche Einstimmigkeitserfordernis sowie die Beschlussfähigkeit bei vereinbarter Mehrheit. [Quellenakte](../sources/hgb-packages/partnership-resolutions.json) · [BGBl. I 2021 S. 3458](../sources/originals/bgbl-2021-i-53-s3436/hgb-mopeg-bgbl.pdf#page=23)

§ 110 unterscheidet anfechtbare Rechtsverstöße von der anfänglichen Nichtigkeit wegen unverzichtbarer Inhaltsvorgaben oder rechtskräftiger Nichtigerklärung. Die Fälle prüfen auch, wann Nichtigkeit ohne gesonderte Nichtigkeitsklage erheblich ist. [Quellenakte](../sources/hgb-packages/partnership-resolution-defects.json) · [BT-Drs. 19/27635, S. 227–230](../sources/originals/bt-drs-19-27635/1927635.pdf#page=227)

§ 111 prüft Anfechtungsbefugnis durch eigene Mitgliedschaft oder Rechtsnachfolge und das berechtigte Interesse bei einem späteren Ausscheiden. [Quellenakte](../sources/hgb-packages/partnership-challenge-standing.json) · [BT-Drs. 19/27635, S. 230](../sources/originals/bt-drs-19-27635/1927635.pdf#page=230)

§ 112 berechnet die Anfechtungsfrist ab Bekanntgabe mit der gesetzlichen Untergrenze für vereinbarte Fristen. Die Prüfung berücksichtigt Verhandlungshemmung, die Monatsfrist nach ihrem Scheitern, das Fristende an arbeitsfreien Tagen und die beiden Berechnungen zum Bekanntgabetag. [Quellenakte](../sources/hgb-packages/partnership-challenge-deadline.json) · [BT-Drs. 19/27635, S. 230–232](../sources/originals/bt-drs-19-27635/1927635.pdf#page=230)

§ 113 prüft ausschließliche Zuständigkeit, richtige Beklagte und gemeinschaftliche Sondervertretung. Das Modell erfasst Unterrichtung und gerichtliche Kontrolle, Verhandlungstermin, Prozessverbindung, Streitwertfestsetzung und die erweiterte Rechtskraft zugunsten und zulasten aller erfassten Gesellschafter. [Quellenakte](../sources/hgb-packages/partnership-challenge-procedure.json) · [BT-Drs. 19/27635, S. 232–235](../sources/originals/bt-drs-19-27635/1927635.pdf#page=232)

§ 114 wendet Klagebefugnis und Verfahren der Anfechtungsklage auf die Nichtigkeitsklage entsprechend an. Die Klagefrist des § 112 gilt nur für die Anfechtung. Das Modell prüft die Prozessverbindung bei demselben Beschlussstreit und die Rechtskraft eines feststellenden Urteils. [Quellenakte](../sources/hgb-packages/partnership-nullity-procedure.json) · [BT-Drs. 19/27635, S. 235](../sources/originals/bt-drs-19-27635/1927635.pdf#page=235)

§ 115 verbindet die Anfechtung der förmlich festgestellten Ablehnung mit der Feststellung des rechtmäßig beschlossenen Vorschlags. Das Modell prüft die Identität des Vorschlags und wendet Klagebefugnis, Frist und Verfahrensregeln der Anfechtung entsprechend an. [Quellenakte](../sources/hgb-packages/partnership-combined-declaration.json) · [BT-Drs. 19/27635, S. 235–236](../sources/originals/bt-drs-19-27635/1927635.pdf#page=235)

§ 116 prüft Geschäftsführungsbefugnis im gewöhnlichen und außergewöhnlichen Betrieb, Zustimmung zur Prokura, Einzel- und Gesamtgeschäftsführung sowie Widerspruch. Das Modell erfasst gerichtliche Entziehung und Kündigung aus wichtigem Grund einschließlich des Ersatzes bei Kündigung zur Unzeit. [Quellenakte](../sources/hgb-packages/partnership-management.json) · [BT-Drs. 19/27635, S. 237](../sources/originals/bt-drs-19-27635/1927635.pdf#page=237)

§ 117 prüft das Wettbewerbsverbot für Geschäfte im Handelszweig und die persönlich haftende Beteiligung an einer gleichartigen Gesellschaft. Das Modell unterscheidet Einwilligungen für die konkrete Tätigkeit und die gesetzliche Einwilligungsfiktion für eine bei Eingehung bekannte fortdauernde Beteiligung. [Quellenakte](../sources/hgb-packages/partnership-competition.json) · [BT-Drs. 19/27635, S. 238](../sources/originals/bt-drs-19-27635/1927635.pdf#page=238)

§ 118 prüft Schadensersatz oder an dessen Stelle Eintritt, Herausgabe und Abtretung. Die Fallprüfung erfasst den Beschluss der übrigen Gesellschafter, die Drei-Monats- und Fünfjahresfrist, Hemmung und fortbestehende Ausschließungs- und Auflösungsrechte. [Quellenakte](../sources/hgb-packages/partnership-competition-remedies.json) · [BT-Drs. 19/27635, S. 238](../sources/originals/bt-drs-19-27635/1927635.pdf#page=238) · [BAG, 10 AZR 8/19, Rn. 79](../sources/originals/bag-10-azr-8-19/10-AZR-8-19.pdf#page=26)

§ 119 prüft den gesetzlichen Zinsanspruch für ersatzfähige Aufwendungen und Verluste sowie für verspätete Einzahlung, verspätete Ablieferung und unbefugte Entnahme von Gesellschaftsgeld. Zinsbeginn und weitergehender Schaden werden anhand des konkreten Vorgangs geprüft. [Quellenakte](../sources/hgb-packages/partnership-interest.json) · [BT-Drs. 19/27635, S. 238](../sources/originals/bt-drs-19-27635/1927635.pdf#page=238)

§ 120 prüft die Pflicht der geschäftsführungsbefugten Gesellschafter zur Aufstellung von Bilanz und Gewinn- und Verlustrechnung. Das Modell ermittelt die einzelnen Anteile nach Beteiligungsquote, Beitragsquote oder Kopfteilung und schreibt Gewinn beziehungsweise Verlust dem Kapitalanteil exakt zu oder davon ab. [Quellenakte](../sources/hgb-packages/partnership-annual-accounts.json) · [BT-Drs. 19/27635, S. 238–239](../sources/originals/bt-drs-19-27635/1927635.pdf#page=238)

§ 121 prüft die verbindliche Feststellung eines konkret aufgestellten Jahresabschlusses durch die Gesellschafter. Die Abstimmung berücksichtigt das gesetzliche Einstimmigkeitserfordernis und wirksame Mehrheitsklauseln. Die Fallprüfung unterscheidet einen anfechtbaren Beschluss von einer feststehenden Nichtigerklärung oder Aussetzung. [Quellenakte](../sources/hgb-packages/partnership-accounts-approval.json) · [BT-Drs. 19/27635, S. 240](../sources/originals/bt-drs-19-27635/1927635.pdf#page=240) · [BGH, II ZR 245/05, Rn. 6 und 9](https://www.anwalt24.de/urteile/bgh/2007-01-15/ii-zr-245_05)

## Handlungsgehilfen und Handlungslehrlinge

§ 59 prüft die Anstellung zu entgeltlichen kaufmännischen Diensten und den Vorrang besonderer Vereinbarungen für Dienstleistungsart, Umfang und Vergütung. Die Fallproben unterscheiden einen festgestellten, fehlenden oder ungeklärten Ortsgebrauch. [Quellenakte](../sources/hgb-packages/commercial-employee-terms.json)

§ 60 prüft das Wettbewerbsverbot im bestehenden Dienstverhältnis und den Umfang einer bei Einstellung vermuteten Einwilligung. Die Fälle unterscheiden Wettbewerbsgeschäfte, Vorbereitung und Hilfstätigkeiten. [BAG, 10 AZR 8/19, Rn. 54](../sources/originals/bag-10-azr-8-19/10-AZR-8-19.pdf#page=18) [Quellenakte](../sources/hgb-packages/employee-competition.json)

§ 61 HGB knüpft an den nach § 60 ermittelten Wettbewerbsverstoß an. Das Paket trennt Schadensersatz, Eintritt ins Eigengeschäft, Herausgabe und Abtretung. Für Einzelgeschäfte berechnet es die beiden regulären Verjährungsfristen nach Kalender einschließlich Monatsverkürzung und örtlichem Werktag. [Quellenakte](../sources/hgb-packages/employee-competition-remedies.json)

§ 62 HGB unterscheidet den Schutz im Betrieb von den zusätzlichen Pflichten bei Aufnahme in den Haushalt. Die Prüfung ordnet gesundheitliche und immaterielle Schutzinteressen der konkreten Maßnahme zu, prüft den Verweis auf §§ 842–846 BGB und berücksichtigt die Unwirksamkeit vertraglicher Vorabbeschränkungen. [Quellenakte](../sources/hgb-packages/employee-protection.json)

§ 64 HGB bestimmt für zustehendes Monatsgehalt den Zahlungstermin aus dem konkreten Kalendermonat und dem örtlichen Feiertagskalender. Eine spätere Abrede lässt die gesetzliche Fälligkeit bestehen. Fälle prüfen den Schaltfebruar, einen Ostersonntag mit anschließendem Feiertag und eine frühere Zahlungsvereinbarung. [Quellenakte](../sources/hgb-packages/employee-salary-date.json)

§ 65 prüft die geschäftsbezogene Provisionsabrede und die genaue Reichweite des Verweises auf § 87 Abs. 1 und 3 sowie §§ 87a bis 87c. Die Fälle unterscheiden den Abschluss während und nach dem Dienstverhältnis sowie gesonderte Umsatzprämien. [BAG, 8 AZR 67/15, Rn. 77–78](../sources/originals/bag-8-azr-67-15/8-AZR-67-15.pdf) [Quellenakte](../sources/hgb-packages/employee-commission.json)

§ 74 prüft Schriftform, Übergabe der unterzeichneten Urkunde sowie die Entschädigungszusage und deren Mindesthöhe für jedes Verbotsjahr. Die Fallproben unterscheiden fehlende Zusage, Unterdeckung und ausgebliebene Übergabe. [BAG, 10 AZR 448/15](../sources/originals/bag-10-azr-448-15/10-AZR-448-15.pdf) · [BAG, 8 AZR 498/20](../sources/originals/bag-8-azr-498-20/8-AZR-498-20.pdf) [Quellenakte](../sources/hgb-packages/employee-noncompete.json)

§ 74a prüft die Reichweite für eine bezeichnete Tätigkeit und einen konkreten Tag. Die Beispiele prüfen die kalendarische Zweijahresgrenze, Teilunverbindlichkeit, die Nichtigkeitsgründe bei Abschluss und die zusätzliche Sittenwidrigkeitskontrolle. [Quellenakte](../sources/hgb-packages/employee-noncompete-limits.json)

§ 74b ermittelt den Monatsendtermin und berechnet die Bemessungsgrundlage aus festen Bezügen, Provisionen und anderen wechselnden Vergütungen. Der exakte Bruch berücksichtigt die Laufzeit der bei Beendigung maßgeblichen Vergütungsregel und schließt besonderen dienstbedingten Auslagenersatz aus. [Quellenakte](../sources/hgb-packages/employee-compensation-basis.json)

§ 74c ermittelt den Abzug für tatsächlichen und böswillig unterlassenen anderweitigen Arbeitserwerb. Die Fälle prüfen beide Schwellen, den erzwungenen Wohnsitzwechsel, die Dauer der Strafverbüßung und das Auskunftsverlangen des Prinzipals. [BAG, 10 AZR 340/18](../sources/originals/bag-10-azr-340-18/10-AZR-340-18.pdf) [Quellenakte](../sources/hgb-packages/employee-compensation-offset.json)

§ 75 prüft die schriftliche und fristgerechte Lossagung nach Kündigung. Die Fälle unterscheiden den erheblichen persönlichen Anlass und die bei der Kündigung erklärte volle Leistungszusage. Absatz 3 gilt in seiner Neufassung seit dem 1. Januar 2025. [BGBl. 2024 I Nr. 323](../sources/originals/bgbl-2024-i-323/regelungstext.pdf) · [BAG, 10 AZR 260/14, Rn. 12–15](../sources/originals/bag-10-azr-260-14/10-AZR-260-14.pdf) [Quellenakte](../sources/hgb-packages/employee-noncompete-termination.json)

§ 75a verknüpft den schriftlichen Verzicht des Prinzipals mit dem Zugang vor Dienstende. Für die Entschädigung prüft das Modell das vollständige Kalenderjahr einschließlich des Fristendes bei Zugang am Schalttag. [Quellenakte](../sources/hgb-packages/employee-covenant-waiver.json)

§ 75c bindet die Vertragsstrafe für eine verletzte Wettbewerbsunterlassung an die BGB-Regeln zu Verwirkung, Wahl, Mindestschaden, Mehrschaden und gerichtlicher Herabsetzung. Absatz 2 schließt Erfüllung und Mehrschaden bereits kraft einer gesondert belegten entschädigungsunabhängigen Bindung aus. Ein fehlendes Entschädigungsversprechen allein trägt diese Ausnahme nicht. [Quellenakte](../sources/hgb-packages/employee-covenant-penalty.json)

§ 75d vergleicht den Anspruch oder die Bindungsdauer aus der Abrede mit dem gesetzlichen Maß und prüft, wer sich auf die Abrede beruft. Für Verrechnungen und sonstige Umgehungen zählt der Zweck der konkreten Gestaltung. Die Fälle unterscheiden eine günstige Abweichung, nominell ausreichende Entschädigung mit Rückzahlungsklausel und eine Verrechnung mit offenem Zweck. [Quellenakte](../sources/hgb-packages/employee-covenant-mandatory-terms.json)

§ 75f erfasst unbedingte und bedingte Einstellungssperren, den freien Rücktritt beider Arbeitgeber sowie Klage und Einrede. Die Gegenproben zu BGH I ZR 245/12 unterscheiden einfache Abwerbeverbote, strafbewehrte Unterlassung nach unlauterer Abwerbung und Nebenabreden eines gemeinsamen Vertriebs. Für den gewöhnlichen Nachschutz berechnet das Modell zwei Kalenderjahre ab Kooperationsende. [Quellenakte](../sources/hgb-packages/inter-employer-hiring-restraints.json)

§ 75g nutzt die Handlungstypen des § 55 Abs. 4 für den Außendienstvermittler und das bestehende Modell der Beschränkungen einer Handlungsvollmacht. Die Fälle unterscheiden Mängelerklärung, Zurverfügungstellung, Beweissicherung und Geschäftsabschluss. Eine Beschränkung muss die geprüfte Handlung treffen und dem Dritten bekannt oder erkennbar sein. [Quellenakte](../sources/hgb-packages/employee-mediation-authority.json)

§ 75h prüft die Genehmigungsfiktion nach einem vollmachtlosen Abschluss durch den Vermittlungs- oder Abschlussgehilfen. Die Fälle prüfen gemischten Außendienst, wesentliche Vertragsangaben, tatsächliche Kenntnis des Vollmachtsmangels und den Zugang der Ablehnung innerhalb der angemessenen Überlegungsfrist. [BGH, VIII ZR 88/05](../sources/originals/bgh-viii-zr-88-05/VIII-ZR-88-05.pdf) [Quellenakte](../sources/hgb-packages/employee-contract-ratification.json)

§ 82a verknüpft die unentgeltliche kaufmännische Ausbildung mit dem Entgeltbezug der einzelnen Wettbewerbsregel. Die Fallproben unterscheiden ausstehende Zahlung und fehlenden Anspruch anhand der §§ 17 und 26 BBiG. [Quellenakte](../sources/hgb-packages/commercial-trainee-covenant.json)

§ 83 prüft den Charakter der Dienste im Handelsgewerbe und den Bestand eines Arbeitsverhältnisses. An einer angestellten Lageristin zeigen die Fälle, wie § 110 GewO die Wettbewerbsregeln des HGB in Bezug nimmt. [BAG, 4 ABR 16/22, Rn. 31 und 33](../sources/originals/bag-4-abr-16-22/4-ABR-16-22.pdf) [Quellenakte](../sources/hgb-packages/noncommercial-employee.json)

Die Inventur führt weggefallene Normen (§§ 63, 73, 75b und 75e) sowie weggefallene Bereiche (§§ 66–72 und 76–82) mit ihrem Status. [Abschnittsinventar](../reports/hgb-inventar.md)

## Handelsvertreter

§ 84 prüft Dauerauftrag, Vermittlung oder Abschluss in fremdem Namen und beide Merkmale der Selbständigkeit. Die Fallproben erfassen Untervertretung und Kleingewerbe. [Quellenakte](../sources/hgb-packages/commercial-agent-status.json)

§ 85 erfasst die unterschriebene Dokumentation des ursprünglichen Vertrags und seiner Nachträge sowie den zwingenden Anspruch beider Seiten. [Quellenakte](../sources/hgb-packages/agent-contract-record.json)

§ 86 prüft die Bemühungs- und Interessenpflicht, erforderliche Nachrichten und die unverzügliche Mitteilung einzelner Geschäfte sowie die zwingenden Pflichten nach Absätzen 1 und 2. [Quellenakte](../sources/hgb-packages/agent-duties.json)

§ 86a prüft erforderliche Unterlagen und Nachrichten, die verschiedenen Anlässe zur unverzüglichen Mitteilung sowie die Reichweite des Abweichungsverbots. [Quellenakte](../sources/hgb-packages/principal-agent-support.json)

§ 86b ordnet die besondere Vergütung dem bestimmten Geschäft zu und trennt ihre Entstehung beim Geschäftsschluss von den Ausnahmen des Absatzes 3. [Quellenakte](../sources/hgb-packages/agent-del-credere.json)

§ 87 trennt persönliche und bezirksbezogene Provisionsgründe, die zeitlichen Alternativen nach Vertragsende, den Vorrang eines Vorgängers, die Billigkeitsteilung und das Inkasso. Der verbleibende Provisionsanteil ist in Basispunkten prüfbar. [Quellenakte](../sources/hgb-packages/agent-commission-entitlement.json)

§ 87a behandelt Ausführung und Ausfall je Geschäftstranche, den angemessenen Vorschuss, die Rückzahlung empfangener Provision und beide Monatsendtermine. Die Fälle prüfen auch Schaltjahr, Teilgeschäft und nachteilige Abreden. [Quellenakte](../sources/hgb-packages/agent-commission-accrual.json)

§ 87b berechnet den Provisionssatz, die Entgeltgrundlage und das Entgelt jedes Nutzungsabschnitts. Bei unbestimmter Laufzeit wird die Fortsetzung für jeden weiteren Kündigungsabschnitt geprüft. [Quellenakte](../sources/hgb-packages/agent-commission-amount.json)

§ 87c prüft den Abrechnungsturnus und beide Zeitgrenzen, den Buchauszug je Geschäft, die Mitteilung wesentlicher Umstände und die Einsicht in erforderliche Unterlagen. Eigene Regeln bilden die Wahl des Einsichtswegs und den Schutz vor vertraglichen Einschränkungen ab. [Quellenakte](../sources/hgb-packages/agent-commission-accounts.json)

§ 87d verbindet die konkret entstandene Aufwendung im regelmäßigen Betrieb mit der einschlägigen Handelsübung. [Quellenakte](../sources/hgb-packages/agent-ordinary-expenses.json)

§ 88 ist im gepinnten Normstand als weggefallen erfasst. [Inventur](../reports/hgb-inventar.md)

§ 88a prüft die Grenzen des Vorausverzichts auf gesetzliche Rechte und die nachvertragliche Beschränkung an bereitgestellten Unterlagen. Der Standardfall ruft die bestehende Regel des § 273 BGB auf. [Quellenakte](../sources/hgb-packages/agent-retention.json)

§ 89 HGB. Friststufen, Monatsendtermin, Mindest- und Gleichlauffristen sowie beiderseitige Fortsetzung werden am Zugangsdatum berechnet. [Quellenakte](../sources/hgb-packages/agent-ordinary-notice.json)

§ 89a HGB. Die beiderseitige außerordentliche Kündigung, ihr zwingender Charakter und der durch die Aufhebung entstandene Schaden werden getrennt geprüft. [Quellenakte](../sources/hgb-packages/agent-extraordinary-termination.json)

§ 89b HGB. Der Ausgleich verbindet geworbene oder wesentlich erweiterte Geschäfte mit fortdauernden Vorteilen, Billigkeit, gesetzlichen Ausschlüssen, Jahresfrist und den branchenspezifischen Höchstbeträgen. [Quellenakte](../sources/hgb-packages/agent-indemnity.json)

§ 90 HGB. Geschäfts- und Betriebsgeheimnisse, Kenntniserwerb, Verwertung und Mitteilung werden auch für zeitlich belegte Handlungen nach Vertragsende geprüft. [Quellenakte](../sources/hgb-packages/agent-secrets.json)

§ 90a erfasst Form, Aushändigung und Grenzen der nachvertraglichen Wettbewerbsabrede. Der Verzicht, die sechsmonatige Entschädigungspflicht und die fristgebundene Lossagung werden getrennt geprüft. Zur zeitlichen Anwendbarkeit und zum verbleibenden Umfang individualvertraglicher Abreden siehe [BGH, Urteil vom 25. Oktober 2012, VII ZR 56/11, Rn. 24–42](https://juris.bundesgerichtshof.de/cgi-bin/rechtsprechung/document.py?Art=en&Blank=1.pdf&Datum=2012-10&Gericht=bgh&Seite=1&anz=303&nr=62285&pos=58). [Quellenakte](../sources/hgb-packages/agent-noncompetition.json)

§ 91 erstreckt die Regeln des § 55 auf die Abschlussvollmacht beim unternehmerischen Nichtkaufmann. Für die Mängelerklärungen und die Beweissicherung prüft das Paket die gesetzliche Ermächtigung auch bei bloßer Vermittlung sowie die Wirkung einer Beschränkung gegenüber Dritten. [Quellenakte](../sources/hgb-packages/agent-statutory-authority.json)

§ 91a HGB. Die Genehmigungsfiktion für Vermittlungs- und Abschlussvertreter wird anhand von Vollmacht, Kenntnis, vollständiger Benachrichtigung und rechtzeitiger Ablehnung gegenüber dem Dritten geprüft. [Quellenakte](../sources/hgb-packages/agent-ratification.json)

§ 92 unterscheidet den Versicherungs- und Bausparkassenvertrieb, die Zurechnung des einzelnen Geschäfts und den Eingang der provisionsbegründenden Zahlung. [Quellenakte](../sources/hgb-packages/insurance-agency.json)

§ 92a prüft die Einfirmenbindung, den Erlass und die Bindungswirkung einer Mindestleistungsverordnung sowie Schuldnerschaft und Innenausgleich bei verbundenen Versicherern. [Quellenakte](../sources/hgb-packages/dependent-agent-minimum.json)

§ 92b verknüpft die Verkehrsauffassung mit der ausdrücklichen Betrauung. Die Fälle prüfen den Zugang zum Monatsende, die Gleichheit abweichender Fristen und den vertraglichen Ausschluss des Vorschusses auch im Versicherungs- und Bausparvertrieb. [Quellenakte](../sources/hgb-packages/part-time-agency.json)

§ 92c prüft vereinbarte Tätigkeitsgebiete und die vier Schifffahrtsgeschäfte. Eine konkrete Abrede wird dem Mandat und der betroffenen Abschnittsvorschrift zugeordnet. Die Fälle trennen die gesetzliche Abweichungsmöglichkeit vom tatsächlichen Vertragsschluss. [Quellenakte](../sources/hgb-packages/agency-derogation.json)

## Handelsmakler

§ 93 bestimmt den Status des Handelsmaklers nach Auftrag, Tätigkeit und Geschäftsgegenstand. Die Fallproben betreffen auch Grundstücksvermittlung, dauernde Betrauung und kleingewerbliche Tätigkeit. [Quellenakte](../sources/hgb-packages/broker-status.json)

§ 94 erfasst Inhalt und Zustellung der Schlußnote, den Austausch der unterschriebenen Exemplare und die Benachrichtigung bei Verweigerung. [Quellenakte](../sources/hgb-packages/broker-closing-note.json)

§ 95 regelt den Vorbehalt der späteren Benennung, die Frist nach Ortsgebrauch oder Angemessenheit und die Folgen einer unterbliebenen oder beanstandeten Benennung. Die Fälle prüfen auch das Erfüllungsverlangen und den Ausschluss nach Aufforderung. [Quellenakte](../sources/hgb-packages/broker-reserved-party.json)

§ 96 prüft die Aufbewahrung und Kennzeichnung genau der bei einem Warenverkauf nach Probe ausgehändigten Probe. Die Fälle unterscheiden die Anerkennung der Ware, eine noch offene Beschaffenheitsfrage und eine andere Vereinbarung oder einen abweichenden Ortsgebrauch. [Quellenakte](../sources/hgb-packages/broker-samples.json)

§ 97 unterscheidet die Stellung als Handelsmakler von einer gesonderten Ermächtigung zur Entgegennahme der geschuldeten Leistung. [Quellenakte](../sources/hgb-packages/broker-receipt.json)

§ 98 prüft für jede Partei den Zusammenhang zwischen der schuldhaften Pflichtverletzung des Handelsmaklers und ihrem Schaden. [Quellenakte](../sources/hgb-packages/broker-liability.json)

§ 99 berücksichtigt zuerst die Vereinbarung, danach den abweichenden Ortsgebrauch und schließlich die gesetzliche Teilung des Maklerlohns. Der BGH bestätigt den Vorrang der Parteivereinbarung (Beschluss vom 9. Mai 2018, I ZB 77/17, Rn. 28). [Quellenakte](../sources/hgb-packages/broker-fees.json)

§ 100 modelliert die Pflicht zur Führung des Tagebuchs, zur täglichen Eintragung in Zeitfolge, zu den Geschäftsangaben und zur täglichen Unterschrift. Die Aufbewahrungspflicht für ein vorhandenes Tagebuch gilt bereits vor dem Beginn des zehnjährigen Fristlaufs. Feststehende Fehler und Lücken in den Belegen werden getrennt ausgewertet. [Quellenakte](../sources/hgb-packages/broker-diary.json)

§ 101 prüft für den einzelnen Geschäftsabschluss den Anspruch jeder Partei auf einen Auszug sowie die Übereinstimmung mit den Tagebucheinträgen und die Unterschrift des Maklers. [Quellenakte](../sources/hgb-packages/broker-diary-extract.json)

§ 102 bildet die gerichtliche Befugnis zur Vorlegung des Tagebuchs im laufenden Rechtsstreit ab. Die Fälle unterscheiden den Erlasszeitpunkt vom späteren Beurteilungszeitpunkt. [Quellenakte](../sources/hgb-packages/broker-diary-production.json)

§ 103 unterscheidet die unterlassene oder fehlerhafte Tagebuchführung von der vorzeitigen Vernichtung. Die Quellenakte belegt Schuldform, Bußgeldrahmen und die mögliche Überschreitung der Regelhöchstgrenze bei wirtschaftlichem Vorteil anhand des OWiG. [Quellenakte](../sources/hgb-packages/broker-diary-penalty.json)

§ 104 bestimmt für jede betroffene Pflicht, wie sich die Vermittlung von Waren im Kleinverkehr und die Vermittlung von Versicherungs- oder Bausparverträgen auswirken. [Quellenakte](../sources/hgb-packages/broker-retail-exemption.json)

## Stille Gesellschaft

§ 230 prüft die vereinbarte Vermögenseinlage in das Handelsgewerbe eines anderen, ihren Übergang auf den Geschäftsinhaber und die Zuordnung der Betriebsgeschäfte im Außenverhältnis. [Quellenakte](../sources/hgb-packages/silent-partnership.json) · [BFH, VIII R 17/19](../sources/originals/bfh-viii-r-17-19/entscheidung.pdf#page=3)

§ 231 prüft den angemessenen Gewinn- und Verlustanteil bei Vertragslücken, den zulässigen Ausschluss der Verlustbeteiligung und das Verbot des vollständigen Gewinnausschlusses. [Quellenakte](../sources/hgb-packages/silent-partnership-sharing.json) · [BFH, I R 4/14](../sources/originals/bfh-i-r-4-14/entscheidung.pdf#page=2)

§ 232 prüft den Jahresabschluss der Beteiligung, den auszahlbaren Gewinnanteil, die begrenzte Verlustbeteiligung, die Deckung früherer Verluste und die vereinbarte Einlageerhöhung aus nicht erhobenem Gewinn. [Quellenakte](../sources/hgb-packages/silent-partnership-annual.json) · [BFH, I R 62/08](../sources/originals/bfh-i-r-62-08/entscheidung.pdf#page=3)

§ 233 wendet § 166 HGB auf die stille Gesellschaft an. Das Paket prüft die Abschrift des Jahresabschlusses, die Einsicht in zugehörige Geschäftsunterlagen, die für Mitgliedschaftsrechte erforderliche Auskunft sowie die Wirksamkeit vertraglicher Einschränkungen. Der Inhaber des Handelsgeschäfts ist Anspruchsgegner. [Quellenakte](../sources/hgb-packages/silent-partnership-information.json) · [BT-Drs. 19/27635, S. 259](../sources/originals/bt-drs-19-27635/1927635.pdf#page=259)

§ 234 prüft anhand von §§ 132 und 133 HGB die ordentliche und außerordentliche Kündigung durch Gesellschafter, die Kündigung durch Privatgläubiger des stillen Gesellschafters und den Fortbestand beim Tod des stillen Gesellschafters. Die Fälle unterscheiden Kündigungserklärung, Fristablauf zum Geschäftsjahresende, Schadensersatz wegen Kündigung zur Unzeit und vertragliche Einschränkungen. [Quellenakte](../sources/hgb-packages/silent-partnership-termination.json) · [BT-Drs. 19/27635, S. 259–260](../sources/originals/bt-drs-19-27635/1927635.pdf#page=259)

§ 235 prüft die Auseinandersetzung nach Auflösung, die Zahlung eines fälligen Guthabens in Geld, die Abwicklung schwebender Betriebsgeschäfte und die daraus folgenden Rechte zum Geschäftsjahresschluss. [Quellenakte](../sources/hgb-packages/silent-partnership-settlement.json) · [BGH, II ZR 140/15](../sources/originals/bgh-ii-zr-140-15/entscheidung.html#rd_16) · [OLG Köln, 18 U 204/13](../sources/originals/olg-koeln-18-u-204-13/entscheidung.html)

§ 236 prüft den Anspruch aus der geleisteten Einlage nach Verlustanrechnung und die Einzahlung rückständiger Einlage zur Insolvenzmasse. Bei erst nach Eröffnung fälligen Raten bleibt eine ergebnisrelevante offene Auslegung sichtbar. [Quellenakte](../sources/hgb-packages/silent-partnership-insolvency.json) · [BGH, IX ZR 191/11](../sources/originals/bgh-ix-zr-191-11/entscheidung.html#rd_24) · [BGH, II ZR 284/15](../sources/originals/bgh-ii-zr-284-15/entscheidung.html#rd_20)

## Handelskauf

§ 373 prüft die Hinterlegung und den Selbsthilfeverkauf bei Annahmeverzug des Käufers. Das Paket unterscheidet den Verkauf im Wege öffentlicher Versteigerung und den freihändigen Verkauf zum laufenden Preis, die Androhung und die Benachrichtigungen sowie die gesetzlichen Ausnahmen. Der Bezug zu einem Handelsgewerbe und die Vermutung nach § 344 werden als beleggebundene Anschlussvoraussetzungen erfasst. Die Fallberichte verorten Befunde wiederverwendeter BGB-Regeln anhand der in der Quellenakte eingebundenen BGB-Fassung. [Quellenakte](../sources/hgb-packages/commercial-self-help-sale.json)

§ 374 hält die Rechte des Verkäufers nach dem BGB neben der handelsrechtlichen Selbsthilfe fest. Die Fälle prüfen die fortbestehenden Ansprüche und die Wirkung eines Verkaufs anhand ihrer eigenen Voraussetzungen. [Quellenakte](../sources/hgb-packages/buyer-default-civil-remedies.json)

§ 375 prüft Bestimmungspflicht und Käuferverzug, den Zugang der Ersatzbestimmung mit angemessener Frist sowie die eigenständigen Voraussetzungen für Schadensersatz und Rücktritt nach dem BGB. Vertragsauslegung, Fristangemessenheit und zusätzliche BGB-Voraussetzungen bleiben fallbezogene Belege. [Quellenakte](../sources/hgb-packages/specification-purchase.json) · [BT-Drs. 14/6040, S. 280](../sources/originals/bt-drs-14-6040/1406040.pdf#page=280)

§ 376 prüft die Folgen eines relativen Fixhandelskaufs. Die Fälle erfassen Rücktritt, die Fortsetzung durch sofortige Anzeige, Schadensersatz anhand des laufenden Preises und die Berücksichtigung eines konkreten Deckungsgeschäfts. Sie prüfen außerdem das Mitbieten nach § 373 Abs. 4 und die Nachricht an den Schuldner. [Quellenakte](../sources/hgb-packages/fixed-commercial-sale.json) · [OLG Bamberg, 3 U 68/20](../sources/originals/olg-bamberg-3-u-68-20/beckrs-2021-3523.pdf)

§ 377 prüft für eine bestimmte Lieferung und einen bestimmten Mangel die zumutbare Untersuchung, die rechtzeitige Mängelanzeige und die Genehmigungsfiktion. Die Fälle unterscheiden offene und verdeckte Mängel, rechtzeitige Absendung und Zugang sowie die Ausnahme für das arglistige Verschweigen des konkreten Mangels. [Quellenakte](../sources/hgb-packages/defect-notice.json) · [BGH, VIII ZR 246/16](../sources/originals/bgh-viii-zr-246-16/KORE300012018.html) · [BGH, VIII ZR 74/12](../sources/originals/bgh-viii-zr-74-12/KORE310182013.html) · [OLG Köln, 3 U 129/19](../sources/originals/olg-koeln-3-u-129-19/3_U_129_19_Beschluss_20200218.html)

§ 379 prüft die einstweilige Aufbewahrung der aus einem anderen Ort übersandten und beanstandeten Ware. Das Paket setzt das Verkaufsverfahren nach § 373 beim Notverkauf mit vertauschten Rollen um und erfasst drohenden Verderb und Gefahr im Verzug. [Quellenakte](../sources/hgb-packages/rejected-goods-care.json) · [BGH, VIII ZR 236/77, Rn. 14–15](https://www.anwalt24.de/urteile/bgh/1978-12-20/viii-zr-236_77)

§ 380 prüft die Abrechnung nach Gewicht und den Abzug der Verpackung. Das Paket erfasst die Wirkung von Vertrag oder Handelsbrauch sowie Tara nach bestimmtem Ansatz, Gutgewicht und Refaktie. [Quellenakte](../sources/hgb-packages/weight-pricing.json)

§ 381 prüft die Erstreckung der Vorschriften des Handelskaufabschnitts auf Wertpapiere und auf die Lieferung herzustellender oder zu erzeugender beweglicher Sachen. Die Fälle prüfen die jeweiligen zusätzlichen Voraussetzungen der betroffenen Handelskaufregeln. [Quellenakte](../sources/hgb-packages/commercial-sale-extensions.json) · [BGH, VII ZR 151/08](../sources/originals/bgh-vii-zr-151-08/decision.pdf)

§§ 378 und 382 sind in der amtlichen Fassung als weggefallen verzeichnet.

## Handelsgeschäfte · Allgemeine Vorschriften

§ 343 bestimmt, wann ein Rechtsgeschäft oder geschäftsähnlicher Vorgang für die einzelne Partei zum Handelsgewerbe gehört. Die Fälle prüfen Kaufmannseigenschaft und Betriebsbezug gesondert und unterscheiden feststehende von offenen Tatsachen. [Quellenakte](../sources/hgb-packages/commercial-transaction.json) · [BGH, IX ZR 144/10, Rn. 21](https://kvasir.legal/dec/bund/KORE303532011#rd_21)

§ 344 prüft die Betriebsvermutung bei Rechtsgeschäften von Kaufleuten und die Zeichnung von Schuldscheinen. Die Fälle prüfen den Urkundeninhalt, die Kenntnis des Gläubigers und den gesonderten Anwendungsbereich des BGB-Verbraucherrechts. [Quellenakte](../sources/hgb-packages/commercial-transaction-presumptions.json) · [BGH, VIII ZR 187/20, Rn. 48](https://kvasir.legal/dec/bund/KORE312742021#rd_48) · [BGH, IX ZR 83/96](https://dejure.org/1997,1210)

§ 345 prüft die Erstreckung der Handelsgeschäftsvorschriften auf beide Teile desselben Rechtsgeschäfts. Die Fälle unterscheiden den allgemeinen Anwendungsbereich von Vorschriften für beiderseitige Handelsgeschäfte oder für die betroffene kaufmännische Partei. [Quellenakte](../sources/hgb-packages/commercial-transaction-effects.json)

§ 346 HGB berücksichtigt nachgewiesenen Handelsbrauch für Handlungen und Unterlassungen unter Kaufleuten. Maßgebliche Verkehrskreise, gefestigte Übung und vorrangige Regeln bleiben gesonderte Eingaben. [Quellenakte](../sources/hgb-packages/trade-usage.json)

§ 347 HGB setzt eine bestehende Sorgfaltspflicht im eigenen Handelsgeschäft voraus. Die gesetzlichen Haftungsmilderungen des BGB und der Maßstab des § 277 BGB bleiben berücksichtigt. [Quellenakte](../sources/hgb-packages/commercial-care-standard.json)

§ 348 HGB sperrt die Herabsetzung nach § 343 BGB bei einem betrieblichen Strafversprechen des Kaufmanns. Ein außerordentliches Missverhältnis kann gesondert nach § 242 BGB geprüft werden. [Quellenakte](../sources/hgb-packages/commercial-penalty-reduction.json)

§ 349 HGB unterscheidet Handelsbürgschaft und kaufmännischen Kreditauftrag. Die Ausnahme nach § 303 Abs. 3 AktG und die allgemeinen Voraussetzungen der Einrede werden unabhängig geprüft. [Quellenakte](../sources/hgb-packages/commercial-guarantee-defence.json)

§ 350 HGB behandelt die gesetzlichen Formausnahmen für Handelsbürgschaft, abstraktes Schuldversprechen und abstraktes Schuldanerkenntnis auf der Seite des Erklärenden. Andere Formvorgaben und das Zustandekommen bleiben eigene Prüfpunkte. [Quellenakte](../sources/hgb-packages/commercial-security-form.json)

§ 352 HGB bestimmt den gesetzlichen Handelszins von fünf Prozent für die erfassten Zinsansprüche. Der Prüflauf unterscheidet gesetzliche Zinsen, Zinsversprechen ohne Zinsfuß und die Zinsvorschriften des HGB. [Quellenakte](../sources/hgb-packages/commercial-interest-rate.json)

§ 353 HGB erfasst den Zinsanspruch ab Fälligkeit zwischen Kaufleuten aus einem beiderseitigen Handelsgeschäft. Zinsen auf Zinsen bleiben für diese Anspruchsgrundlage ausgeschlossen. [Quellenakte](../sources/hgb-packages/interest-from-maturity.json)

§ 354 HGB umfasst Provision und Lagergeld nach dem ortsüblichen Satz und Zinsen auf geschäftsbezogene Verwendungen ab Leistung. [Quellenakte](../sources/hgb-packages/commercial-remuneration.json)

§ 354a HGB prüft die Wirksamkeit der Abtretung trotz Abtretungsverbots, die befreiende Leistung an den bisherigen Gläubiger und die Ausnahme für Kreditinstitute. [Quellenakte](../sources/hgb-packages/commercial-claim-assignment.json)

§ 355 HGB erfasst Kontokorrent, Verzinsung des Saldos, Regelabschluss und Kündigung mit Anspruch auf Zahlung des abschließenden Saldos. [Quellenakte](../sources/hgb-packages/current-account.json)

§ 356 HGB prüft die fortbestehende Befriedigung aus einer Sicherheit oder gegen einen Gesamtschuldner in Höhe der Deckung von Einzelforderung und Guthaben. [Quellenakte](../sources/hgb-packages/current-account-securities.json)

§ 357 HGB prüft, welche nach der Pfändung entstandenen Schuldposten gegenüber dem Pfändungsgläubiger berücksichtigt werden. [Quellenakte](../sources/hgb-packages/current-account-attachment.json)

§ 358 prüft Bewirken und Fordern der Leistung getrennt für die gewöhnliche Geschäftszeit am Leistungsort. Beim einseitigen Handelsgeschäft erstreckt § 345 die Regel auf beide Seiten. Eine einschlägige abweichende Regelung hat Vorrang. [Quellenakte](../sources/hgb-packages/commercial-business-hours.json)

§ 359 prüft bei zweifelhaften saisonalen Leistungsangaben den Handelsgebrauch am Leistungsort und legt eine vereinbarte Acht-Tage-Frist im Zweifel als volle acht Tage aus. Für das rechnerische Fristende übernimmt das Modell die vorgegebene Anfangsgrundlage in die BGB-Fristenberechnung. [Quellenakte](../sources/hgb-packages/commercial-performance-period.json)

§ 360 prüft Gattungsschulden auf der Seite des kaufmännischen Schuldners. Das konkrete Angebot muss zur geschuldeten Gattung gehören und die Kriterien Handelsgut, mittlere Art und mittlere Güte erfüllen. [Quellenakte](../sources/hgb-packages/commercial-generic-quality.json)

§ 361 legt bei verbleibendem Auslegungszweifel Maß, Gewicht, Währung, Zeitrechnung und Entfernungen nach dem Maßstab am Erfüllungsort aus. Die Regel verlangt einen Bezug zur geprüften Dimension und zu genau diesem Ort. [Quellenakte](../sources/hgb-packages/commercial-local-standards.json)

§ 362 trennt die Antwortpflicht aus bestehender Geschäftsverbindung oder vorherigem konkretem Erbieten von der Annahmefiktion bei Schweigen. Der einstweilige Schutz mitgesendeter Waren und die Kostenlast bleiben für geeignete, gedeckte Maßnahmen ohne Nachteil auch bei Ablehnung prüfbar. [Quellenakte](../sources/hgb-packages/commercial-agency-offer.json)

§ 363 HGB ordnet Anweisungen, Verpflichtungsscheine und die ausdrücklich genannten Orderurkunden nach ihrer Übertragbarkeit durch Indossament ein. [Quellenakte](../sources/hgb-packages/commercial-order-instrument.json)

§ 364 HGB behandelt den Übergang der Rechte aus dem Papier, Einwendungen gegenüber dem legitimierten Besitzer und die Leistung gegen Aushändigung der quittierten Urkunde. [Quellenakte](../sources/hgb-packages/order-instrument-effects.json)

§ 365 HGB bindet die einschlägigen Artikel des Wechselgesetzes ein und prüft das Aufgebotsverfahren bei vernichteter oder abhandengekommener Urkunde. [Quellenakte](../sources/hgb-packages/order-instrument-formalities.json)

§ 365a HGB prüft die funktionale Gleichstellung elektronischer Transportversicherungspolicen, die Sicherung von Authentizität und Integrität und die sachlich begrenzte Verordnungsermächtigung. [Quellenakte](../sources/hgb-packages/electronic-transport-policy.json)

§ 366 HGB unterscheidet den guten Glauben an die Verfügungsbefugnis und den guten Glauben an die Befugnis zur Verfügung ohne Vorbehalt eines konkreten Drittrechts. Das Paket prüft außerdem den Gutglaubensschutz für die bezeichneten gesetzlichen Pfandrechte und dessen Grenze bei Gut aus einem anderen Vertrag. Die übrigen Erwerbsvoraussetzungen nach BGB sind gesonderte Eingaben. [Quellenakte](../sources/hgb-packages/commercial-good-faith.json)

§ 367 HGB prüft den Ausschluss guten Glaubens beim Erwerb oder der Verpfändung abhandengekommener Papiere an Bankiers und Geldwechsler. Erfasst sind die Bekanntmachungsfrist bis zum Ende des Folgejahres, der historische Papier-Bundesanzeiger, Gleichstellung durch Blankoindossament, entschuldbare Unkenntnis und die ausgenommenen Papierarten. [Quellenakte](../sources/hgb-packages/lost-bearer-instruments.json)

§ 368 HGB verkürzt die gesetzliche Wartefrist beim Pfandverkauf auf eine Woche. Das Paket unterscheidet beiderseitige Handelsgeschäfte und die Ausnahmen für Frachtführer, Verfrachter und Spediteur. Die Frist wird ab wirksamer Androhung oder bei Untunlichkeit ab Eintritt der Verkaufsberechtigung berechnet. [Quellenakte](../sources/hgb-packages/commercial-pledge-sale-period.json)

§ 369 HGB prüft das kaufmännische Zurückbehaltungsrecht an beweglichen Sachen und Wertpapieren für fällige Forderungen aus beiderseitigen Handelsgeschäften. Erfasst sind fortbestehender Besitz und Verfügung mittels Traditionspapier, rückübertragungspflichtiges Eigentum des Gläubigers, die Wirkung gegenüber Dritten, entgegenstehende Anweisungen oder Pflichten und die Abwendung durch taugliche Sicherheit. [Quellenakte](../sources/hgb-packages/commercial-retention.json)

§ 371 HGB behandelt das Befriedigungsrecht aus dem zurückbehaltenen Gegenstand und den Vorrang gegenüber einem gebundenen Drittrecht. Das Paket prüft die Wartewoche beim Pfandverkauf, den rechtzeitig erlangten vollstreckbaren Titel gegen den maßgeblichen Eigentümer oder Schuldner sowie die örtlichen Gerichtsstände für die Gestattungsklage. [Quellenakte](../sources/hgb-packages/commercial-retention-satisfaction.json)

§ 372 HGB bestimmt für die Befriedigung, wann der Schuldner weiterhin als Eigentümer gilt und wann ein späterer Erwerber ein rechtskräftiges Gestattungsurteil gegen sich gelten lassen muss. Für die Kenntnis des Gläubigers gelten zwei Zeitpunkte, die Befriedigung und der Eintritt der Rechtshängigkeit. [Quellenakte](../sources/hgb-packages/commercial-retention-ownership.json)

## Kommissionsgeschäft

§ 383 prüft Waren- und Wertpapierkommission im eigenen Namen und für fremde Rechnung. Für nicht eingetragene Kleingewerbe prüft das Paket die Sonderverweisung und ihre Ausnahmen. [Quellenakte](../sources/hgb-packages/commission-383.json) · [Lean-Gegenproben](../GermanLegalLean/Verification/HGBCommission383Counterexamples.lean)

§ 384 trennt die Pflichten bei Ausführung und Unterrichtung, die Abrechnung und Herausgabe, sowie die Erfüllungshaftung bei fehlender gleichzeitiger Benennung des Dritten. [Quellenakte](../sources/hgb-packages/commission-384.json) · [Lean-Gegenproben](../GermanLegalLean/Verification/HGBCommission384Counterexamples.lean)

§ 385 prüft Weisungsverletzung, Schadensersatz, Zurückweisung und die erlaubte Abweichung nach § 665 BGB. [Quellenakte](../sources/hgb-packages/commission-385.json) · [Lean-Gegenproben](../GermanLegalLean/Verification/HGBCommission385Counterexamples.lean)

§ 386 berechnet einen Preislimitverstoß bei Kauf oder Verkauf. Anzeige, Zurückweisung, Genehmigungsfiktion, Deckungsangebot und etwaiger Mehrschaden werden gesondert beurteilt. [Quellenakte](../sources/hgb-packages/commission-386.json) · [Lean-Gegenproben](../GermanLegalLean/Verification/HGBCommission386Counterexamples.lean)

§ 387 berechnet bessere Preise nach Kauf- oder Verkaufsrichtung und erfasst auch belegte Vorteile aus anderen Abschlussbedingungen. [Quellenakte](../sources/hgb-packages/commission-387.json) · [Lean-Gegenproben](../GermanLegalLean/Verification/HGBCommission387Counterexamples.lean)

§ 388 prüft die Rechte gegen den Beförderer, Beweissicherung, Nachricht, verursachten Schaden und die Voraussetzungen und Mitteilungen zum Notverkauf nach § 373 HGB. [Quellenakte](../sources/hgb-packages/commission-388.json) · [Lean-Gegenproben](../GermanLegalLean/Verification/HGBCommission388Counterexamples.lean)

§ 389 verweist bei pflichtwidrig ausbleibender Verfügung auf sichere Hinterlegung und Selbsthilfeverkauf nach § 373 HGB. [Quellenakte](../sources/hgb-packages/commission-389.json) · [Lean-Gegenproben](../GermanLegalLean/Verification/HGBCommission389Counterexamples.lean)

§ 390 trennt Verwahrungsschäden und die Entlastung bei kaufmännischer Sorgfalt von der Haftung bei unterlassener angewiesener Versicherung. [Quellenakte](../sources/hgb-packages/commission-390.json) · [Lean-Gegenproben](../GermanLegalLean/Verification/HGBCommission390Counterexamples.lean)

§ 391 prüft beim beiderseitigen Handelsgeschäft Untersuchung, Rüge, Genehmigungsfiktion, Aufbewahrung, Notverkauf und den fortbestehenden Anspruch auf Abtretung. [Quellenakte](../sources/hgb-packages/commission-391.json) · [Lean-Gegenproben](../GermanLegalLean/Verification/HGBCommission391Counterexamples.lean)

§ 392 unterscheidet die Abtretung für die Geltendmachung gegen den Schuldner von der relativen Forderungszuordnung gegenüber Kommissionär und Gläubigern. [Quellenakte](../sources/hgb-packages/commission-392.json) · [Lean-Gegenproben](../GermanLegalLean/Verification/HGBCommission392Counterexamples.lean)

§ 393 unterscheidet Erlaubnis, Ortsgebrauch und eigenes Kreditrisiko. Bei unbefugtem Kreditverkauf berechnet das Paket den maßgeblichen Preis und gegebenenfalls die Differenz nach § 386. [Quellenakte](../sources/hgb-packages/commission-393.json) · [Lean-Gegenproben](../GermanLegalLean/Verification/HGBCommission393Counterexamples.lean)

§ 394 trennt übernommenes oder ortsübliches Delkredere, Fälligkeit, Durchsetzbarkeit und besondere Vergütung. [Quellenakte](../sources/hgb-packages/commission-394.json) · [Lean-Gegenproben](../GermanLegalLean/Verification/HGBCommission394Counterexamples.lean)

§ 395 prüft das Indossament beim übernommenen Wechselankauf auf übliche Form und vorbehaltlose Indossierung. [Quellenakte](../sources/hgb-packages/commission-395.json) · [Lean-Gegenproben](../GermanLegalLean/Verification/HGBCommission395Counterexamples.lean)

§ 396 unterscheidet die regelmäßige Provision und ihre Fortgeltung bei Nichtausführung von Aufwendungsersatz und Nutzungsvergütung für eigene Mittel. [Quellenakte](../sources/hgb-packages/commission-396.json) · [Lean-Gegenproben](../GermanLegalLean/Verification/HGBCommission396Counterexamples.lean)

§ 397 verbindet das Pfandrecht mit der Forderungsart, pfandrechtlicher Zuordnung, Besitz oder dokumentärer Verfügungsbefugnis. [Quellenakte](../sources/hgb-packages/commission-397.json) · [Lean-Gegenproben](../GermanLegalLean/Verification/HGBCommission397Counterexamples.lean)

§ 398 prüft die Befriedigung aus dem Gut im Eigentum des Kommissionärs anhand der für § 397 maßgeblichen Sicherungsvoraussetzungen. [Quellenakte](../sources/hgb-packages/commission-398.json) · [Lean-Gegenproben](../GermanLegalLean/Verification/HGBCommission398Counterexamples.lean)

§ 399 prüft die vorzugsweise Befriedigung aus Forderungen des Ausführungsgeschäfts gegenüber dem Kommittenten und den bezeichneten Gläubigern. [Quellenakte](../sources/hgb-packages/commission-399.json) · [Lean-Gegenproben](../GermanLegalLean/Verification/HGBCommission399Counterexamples.lean)

§ 400 prüft Selbsteintrittsberechtigung, Ausführung durch tatsächliche Leistung, Absendung, Marktpreisnachweis, Schlusskurs, vereinbarten Kurs und amtlichen Preis. [Quellenakte](../sources/hgb-packages/commission-400.json) · [Lean-Gegenproben](../GermanLegalLean/Verification/HGBCommission400Counterexamples.lean)

§ 401 vergleicht den bei kaufmännischer Sorgfalt erzielbaren Preis mit dem abgerechneten Preis. Für ein vorausgegangenes Marktgeschäft prüft das Paket Abschluss und tatsächliche Absendung. [Quellenakte](../sources/hgb-packages/commission-401.json) · [Lean-Gegenproben](../GermanLegalLean/Verification/HGBCommission401Counterexamples.lean)

§ 402 prüft Abweichungen zum Nachteil des Kommittenten für § 400 Abs. 2 bis 5 und § 401. [Quellenakte](../sources/hgb-packages/commission-402.json) · [Lean-Gegenproben](../GermanLegalLean/Verification/HGBCommission402Counterexamples.lean)

§ 403 prüft die gewöhnliche Provision und die bei Kommissionsgeschäften üblichen Kosten jeweils gesondert. [Quellenakte](../sources/hgb-packages/commission-403.json) · [Lean-Gegenproben](../GermanLegalLean/Verification/HGBCommission403Counterexamples.lean)

§ 404 wendet die ausführbaren Regeln der §§ 397 und 398 entsprechend auf den wirksamen Selbsteintritt an. [Quellenakte](../sources/hgb-packages/commission-404.json) · [Lean-Gegenproben](../GermanLegalLean/Verification/HGBCommission404Counterexamples.lean)

§ 405 unterscheidet die schweigende Ausführungsanzeige, eine Klausel zur Erklärung an einem späteren Tag und den rechtzeitig vor der Absendung zugegangenen Widerruf. [Quellenakte](../sources/hgb-packages/commission-405.json) · [Lean-Gegenproben](../GermanLegalLean/Verification/HGBCommission405Counterexamples.lean)

§ 406 prüft die gewerbsmäßige Kommission anderer Geschäfte, die kaufmännische Gelegenheitskommission und die Einordnung der Herstellung nicht vertretbarer beweglicher Sachen aus zu beschaffendem Stoff. [Quellenakte](../sources/hgb-packages/commission-406.json) · [Lean-Gegenproben](../GermanLegalLean/Verification/HGBCommission406Counterexamples.lean)

§ 467 prüft Lagerungs- und Vergütungspflichten, die Einordnung als Lagergeschäft eines Gewerbebetriebs und die ergänzende Anwendung allgemeiner Handelsgeschäftsregeln auf nicht eingetragene Kleingewerbe. Die §§ 348–350 bleiben von dieser besonderen Erweiterung ausgenommen. [BT-Drs. 13/8445, S. 116–117](../sources/originals/bt-drs-13-8445/1308445.pdf#page=116) [Quellenakte](../sources/hgb-packages/storage-contract.json)

§ 468 prüft Gefahrmitteilung, Verpackung, Kennzeichnung und Unterlagen bei gewerblichen und privaten Einlagerern. Die Ersatzprüfung berücksichtigt Kausalität, Mitverursachung des Lagerhalters und die Verschuldensschwelle für Verbraucher. [Quellenakte](../sources/hgb-packages/storage-depositor-duties.json)

§ 469 prüft ausdrückliche Zustimmung, Gleichartigkeit und Güte bei der Vermischung. Der Einlagerungsstand entscheidet über Bruchteilseigentum und die Befugnis zur anteiligen Auslieferung. [Quellenakte](../sources/hgb-packages/storage-pooling.json)

§ 470 prüft die Sicherung von Ansprüchen und Beweisen sowie die unverzügliche Nachricht an den Einlagerer bei erkennbaren Empfangsschäden oder -mängeln. [Quellenakte](../sources/hgb-packages/storage-goods-receipt.json)

§ 471 ordnet den Zugang des Einlagerers, erforderliche Erhaltungsarbeiten, Anzeige und Weisungsanfrage sowie die Maßnahmen bei ausbleibender Weisung. Der Selbsthilfeverkauf berücksichtigt Verhältnismäßigkeit, zulässige Verkaufswege und die richtigen Empfänger. [Quellenakte](../sources/hgb-packages/storage-goods-preservation.json)

§ 472 erfasst die Versicherung auf Verlangen, den davon unabhängigen Verbraucherhinweis und die ausdrückliche Gestattung vor Drittlagerung. [Quellenakte](../sources/hgb-packages/storage-insurance.json)

§ 473 trennt das jederzeitige Herausgabeverlangen von Kündigung und Rücknahme. Bei unbefristeter Lagerung berechnet das Modell die Monatsfrist. Ein wichtiger Grund und der maßgebliche Lagerscheinbesitzer werden gesondert geprüft. [Quellenakte](../sources/hgb-packages/storage-duration.json)

§ 474 erfasst tatsächlich gemachte Aufwendungen für das Lagergut und deren Erforderlichkeit nach den Umständen im Zeitpunkt der Ausgabe. [Quellenakte](../sources/hgb-packages/storage-expenses.json)

§ 475 prüft die Obhut zwischen Übernahme und Auslieferung, Kausalität und Unabwendbarkeit bei kaufmännischer Sorgfalt. Die gestattete Drittlagerung lässt die Verantwortung des ursprünglichen Lagerhalters fortbestehen. [Quellenakte](../sources/hgb-packages/storage-liability.json)

§ 475a wendet § 439 entsprechend auf Lageransprüche an, einschließlich Regel- und Dreijahresfrist, Rückgriff, Textform und Hemmung. Beim Totalverlust hängt der Fristbeginn von der Verlustanzeige an den richtigen Empfänger ab. [Quellenakte](../sources/hgb-packages/storage-limitation.json)

§ 475b erfasst gesicherte Forderungen aus dem Lagervertrag und anderen genannten Verträgen, Versicherungsforderungen und Begleitpapiere, den Schutz nach Indossament und den Fortbestand bei Besitz oder Verfügungsbefugnis. [Quellenakte](../sources/hgb-packages/storage-lien.json)

§ 475c prüft Ausstellung nach Übernahme, Sollangaben, eigenhändige oder reproduzierte Unterschrift sowie die funktionsgleiche authentische und integre elektronische Aufzeichnung und den Umfang der Verordnungsermächtigung. [Quellenakte](../sources/hgb-packages/warehouse-receipt-issue.json)

§ 475d trennt die Vermutungen zu äußerlichen Angaben und geprüften Angaben, den Schutz bei der Begebung oder Übertragung sowie die materielle Berechtigung und formelle Legitimation durch den Lagerschein. [Quellenakte](../sources/hgb-packages/warehouse-receipt-effect.json)

§ 475e prüft das Auslieferungsverlangen, die bescheinigte Rückgabe des Lagerscheins, die unterschriebene Teilabschreibung und den kausalen Schaden des materiell Berechtigten. [Quellenakte](../sources/hgb-packages/warehouse-receipt-delivery.json)

§ 475f unterscheidet Einwendungen gegen dokumentierte Erklärungen, aus dem Lagerscheininhalt und unmittelbar gegen den Berechtigten. Ein bloßer Verweis begründet keinen Lagerscheininhalt. [Quellenakte](../sources/hgb-packages/warehouse-receipt-defenses.json)

§ 475g prüft Begebung und Übertragung als Übergabeersatz und verlangt den Besitz am identischen Lagergut im maßgeblichen Zeitpunkt. [Quellenakte](../sources/hgb-packages/warehouse-receipt-tradition.json)

§ 475h prüft, ob eine mit einem Verbraucher vereinbarte Abweichung von § 475a oder § 475e Abs. 4 zu seinem Nachteil wirkt. [Quellenakte](../sources/hgb-packages/warehouse-consumer-deviations.json)

## Handelsbücher · Vorschriften für alle Kaufleute

§ 238 prüft Buchführung, Überblick für sachverständige Dritte, Nachvollziehbarkeit der Geschäftsvorfälle und wortlautgetreue Wiedergabe abgesandter Handelsbriefe. [Quellenakte](../sources/hgb-packages/books-238.json)

§ 239 prüft Sprache, Eintragungen, Erhalt des ursprünglichen Inhalts und Belegablage oder Datenhaltung. [Quellenakte](../sources/hgb-packages/books-239.json)

§ 122 prüft Auszahlung und Fälligkeit des durch Jahresabschluss ermittelten Gewinnanteils. Das Modell bestimmt den auszahlbaren Betrag nach offenbarem Schaden der Gesellschaft und offenen fälligen Beiträgen. [Quellenakte](../sources/hgb-packages/partnership-profit-payout.json) · [BT-Drs. 19/27635, S. 240](../sources/originals/bt-drs-19-27635/1927635.pdf#page=240)

## Aufrufe

```bash
lake exe hgb-demo --json
python3 scripts/verify_hgb.py --clean --section 010010
python3 scripts/verify_hgb.py --clean --section 010020
python3 scripts/verify_hgb.py --clean --section 010070
python3 scripts/verify_hgb.py --clean --section 010080
python3 scripts/verify_hgb.py --clean --section 020030
python3 scripts/verify_hgb.py --clean --section 040020
python3 scripts/verify_hgb.py --inventory
python3 scripts/verify_hgb.py --compare PFAD-ZUR-HGB-XML
```

Der Prüflauf erstellt Inventur, Abdeckungsbericht, vollständige Fallbelege, Paket- und Gegenprobenaxiome sowie den Fassungsvergleich neu. Die Abschnittsprüfung verlangt Regel- und Nachweisabdeckung für jeden Paragraphen mit Normtext im gewählten Abschnitt. Das Fallarchiv enthält die vollständigen Ableitungen und die verbundenen Quellanker. [Paketbericht](../reports/hgb-pakete.md) · [Paketaxiome](../reports/hgb-pakete-axiome.txt) · [Fallarchiv](../reports/hgb-pakete-faelle.json.gz)
