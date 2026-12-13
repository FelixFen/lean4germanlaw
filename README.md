# GermanLegalLean

GermanLegalLean verbindet jeden der 2.484 Paragraphen mit Quellentext in der gespeicherten BGB-Fassung mit mindestens einer ausführbaren Lean-Regel. Der Paketbericht zeigt, welche Aussagen im Einzelnen modelliert, fallbezogen vorausgesetzt oder offen sind. Die Geschäftsfähigkeitsdemo zu §§ 104–113 BGB einschließlich § 105a zeigt gestützte und verdrängte Rechtsfolgen, bedingte Ergebnisse, widersprüchliche Eingaben und Konfliktzeugen. [Aktueller Arbeitsstand](STATUS.md) · [Aussagen und Fälle](reports/bgb-pakete.md)

**[Auffälligkeiten in Gesetzen und Verordnungen und ihre Folgen](docs/rechtsbefunde.md)**

## HGB-Pilot

Abschnitt **Kaufleute** umfasst §§ 1–3 und §§ 5–7 HGB. § 4 ist im gepinnten Stand als weggefallen verzeichnet. Der Pilot erfasst Kaufmannseigenschaft, Eintragung, Land- und Forstwirtschaft, Berufung auf den Registereintrag, Handelsgesellschaften und öffentlich-rechtliche Beschränkungen. [Quellen und Prüfung](docs/hgb-verifikation.md) · [Inventur und Abschnittsstand](reports/hgb-inventar.md) · [Paketbericht](reports/hgb-pakete.md)

```bash
lake exe hgb-demo --json
python3 scripts/verify_hgb.py --section 010010
python3 scripts/verify_hgb.py --inventory
```

## StGB-Pilot

Normpakete zum Allgemeinen Teil des StGB; der Zweite Abschnitt „Die Tat“ (§§ 13–37) ist vollständig erfasst. Wertungen wie Erforderlichkeit, Vermeidbarkeit oder Freiwilligkeit bleiben festgestellte Fallprämissen; berechenbare Merkmale wie das Alter nach § 19 oder die Einteilung nach § 12 werden ausgerechnet. [Paketbericht](reports/stgb-pakete.md) · [Inventur](reports/stgb-inventar.md) · [Quellenzuordnung](sources/stgb-packages/)

- **§§ 1–4, 8, 9** Gesetzlichkeit, Fassung zur Zeit der Tat, mildestes Gesetz und Zeitgesetze aus synthetischen Fassungsdaten berechnet; Inlandstat, Flaggenprinzip, Tatort und Teilnahmeort
- **§§ 5, 6** Auslandstaten gegen inländische und international geschützte Rechtsgüter (Struktur mit ausgewählten Nummern)
- **§§ 10, 11** Sondervorschriften für Jugendliche, Personen- und Sachbegriffe (Angehöriger, Amtsträger, rechtswidrige Tat, Unternehmen einer Tat, Entgelt, Inhalte)
- **§ 7** Auslandstaten gegen Deutsche und durch Deutsche oder im Inland betroffene, nicht ausgelieferte Ausländer
- **§§ 12, 22–24** Verbrechen und Vergehen aus dem Regelstrafrahmen, Versuch, grober Unverstand, Rücktritt allein und bei mehreren Beteiligten
- **§§ 13, 14, 36, 37** Begehen durch Unterlassen, Handeln für einen anderen, parlamentarische Indemnität und Berichte
- **§§ 15–21** Vorsatz und Fahrlässigkeit, Tatumstands- und Verbotsirrtum, Erfolgsqualifikation, Schuldunfähigkeit (Alter aus Geburts- und Tattag nach § 187 Abs. 2 BGB) und verminderte Schuldfähigkeit
- **§§ 25–31** Täterschaft, Mittäterschaft, Anstiftung, Beihilfe, besondere persönliche Merkmale, eigene Schuld, Versuch der Beteiligung und Rücktritt davon
- **§§ 32–35** Notwehr, Notwehrüberschreitung, rechtfertigender und entschuldigender Notstand einschließlich § 35 Abs. 2
- **§§ 38, 40, 49** gemilderter Strafrahmen konkret berechnet (lebenslang, drei Viertel des Höchstmaßes, abgesenkte Mindeststrafen, Ermessensmilderung)
- **§§ 40, 42, 43, 51** Geldstrafe: Tagessatzgrenzen, Zahlungserleichterung, Anrechnung von Haft (ein Tag je Tagessatz) und Ersatzfreiheitsstrafe (zwei Tagessätze je Tag)
- **§§ 44, 69, 69a** Fahrverbot mit Wirksamkeit und Fristlauf ab Verwahrung, Entziehung der Fahrerlaubnis mit Regelvermutung, Sperre mit Mindestmaß, Verkürzung und Fristende
- **§§ 46a, 47, 59, 60** Schwellen der Strafzumessung: Täter-Opfer-Ausgleich, kurze Freiheitsstrafe, Geldstrafe statt Freiheitsstrafe, Verwarnung mit Strafvorbehalt, Absehen von Strafe
- **§§ 52–55** Tateinheit (schwerstes Gesetz, Sperrwirkung des Mindestmaßes) und Gesamtstrafenrahmen (lebenslang, über der höchsten Einzelstrafe, unter der Summe, Obergrenzen, Tagessatz gleich Tag, nachträgliche Gesamtstrafe)
- **§§ 56, 56a, 57, 57a** Strafaussetzung bis ein und zwei Jahre, Bewährungszeit, Reststrafe nach zwei Dritteln, zur Halbstrafe und nach fünfzehn Jahren bei lebenslanger Strafe
- **§§ 62–64** Anordnung der Unterbringung im psychiatrischen Krankenhaus und in der Entziehungsanstalt mit Verhältnismäßigkeit
- **§§ 73–73c** Einziehung von Taterträgen, Nutzungen und Surrogate, erweiterte Einziehung, Einziehung bei anderen, Wertersatz
- **§§ 67d, 68c** Höchstfrist der Entziehungsanstalt mit Verlängerung, Erledigung nach zehn Jahren Sicherungsverwahrung und sechs oder zehn Jahren psychiatrischer Unterbringung, Dauer der Führungsaufsicht
- **§§ 123, 303, 303c** Hausfriedensbruch (absolutes Antragsdelikt) und Sachbeschädigung mit Veränderung des Erscheinungsbildes und Strafantrag
- **§§ 142, 315c, 316** Unerlaubtes Entfernen vom Unfallort mit tätiger Reue, Gefährdung des Straßenverkehrs, Trunkenheit im Verkehr (subsidiär)
- **§§ 113, 114** Widerstand gegen und tätlicher Angriff auf Vollstreckungsbeamte mit Rechtmäßigkeit, Irrtum und Regelbeispielen
- **§§ 138, 139** Nichtanzeige geplanter Straftaten mit Leichtfertigkeit, Absehen von Strafe und Ausnahmen für Geistliche, Angehörige und Berufsgeheimnisträger
- **§ 145d** Vortäuschen einer Straftat, Täuschung über Beteiligte, Vortäuschen zur Erlangung einer Strafmilderung
- **§§ 153, 154, 156, 161** Falsche uneidliche Aussage, Meineid, falsche Versicherung an Eides statt, Fahrlässigkeit mit Berichtigung
- **§§ 185–187, 194** Beleidigung, üble Nachrede (Wahrheitsbeweis), Verleumdung (Wissen um die Unwahrheit), Strafantrag und Ausnahme bei Verfolgten
- **§§ 202a, 263a, 303a** Ausspähen von Daten, Computerbetrug mit Vorbereitung und tätiger Reue, Datenveränderung
- **§§ 211–213, 216, 222** Tötungsdelikte: Mord, Totschlag mit besonders schwerem und minder schwerem Fall, Tötung auf Verlangen, fahrlässige Tötung; allgemeiner Satz, dass genau ein vorsätzliches Tötungsdelikt greift
- **§§ 223, 224, 226, 229, 230** Körperverletzung: Grundtatbestand, gefährliche und schwere Körperverletzung mit allen Strafrahmen, fahrlässige Körperverletzung, Strafantrag
- **§§ 239–241** Freiheitsberaubung mit Qualifikationen, Nötigung mit Verwerflichkeitsklausel und Regelbeispielen, Bedrohung und Vortäuschen eines Verbrechens
- **§§ 242–244, 248a** Diebstahl als erstes Paket des Besonderen Teils: Grundtatbestand, Regelbeispiele mit Geringwertigkeitsklausel, Qualifikationen mit Strafrahmen, Antragserfordernis
- **§§ 246, 247, 248b** Unterschlagung (subsidiär) und veruntreuende Unterschlagung, Haus- und Familiendiebstahl als absolutes Antragsdelikt, unbefugter Gebrauch eines Fahrzeugs
- **§§ 249–252** Raub, schwerer Raub nach Abs. 1 und 2 mit minder schweren Fällen, Raub mit Todesfolge, räuberischer Diebstahl
- **§§ 257–258a** Begünstigung, Strafvereitelung, Strafvereitelung im Amt mit Deckelung durch die Vortat und Angehörigenprivileg
- **§§ 253, 255, 259** Erpressung mit Verwerflichkeitsklausel und Regelbeispielen, räuberische Erpressung, Hehlerei mit Antragserfordernis
- **§ 261** Geldwäsche mit Tathandlungen, Leichtfertigkeit, Selbstgeldwäsche, Verpflichteten, besonders schweren Fällen, tätiger Reue und Auslandsvortat
- **§ 263** Betrug: Grundtatbestand und Versuch, besonders schwerer Fall mit Geringwertigkeitsklausel, gewerbsmäßiger Bandenbetrug, Antragserfordernis
- **§ 266** Untreue (Missbrauchs- und Treubruchstatbestand), besonders schwere Fälle und Antrag nach §§ 247, 248a
- **§§ 331–335** Vorteilsannahme, Bestechlichkeit, Vorteilsgewährung, Bestechung mit Genehmigung und besonders schweren Fällen
- **§ 265a** Erschleichen von Leistungen mit Subsidiarität, Versuch und Antrag nach §§ 247, 248a
- **§§ 267, 268** Urkundenfälschung und Fälschung technischer Aufzeichnungen mit Versuch, Regelbeispielen und gewerbsmäßiger Bandenbegehung
- **§§ 306–306d** Brandstiftung, schwere und besonders schwere Brandstiftung, Brandstiftung mit Todesfolge, fahrlässige Brandstiftung
- **§ 323a** Vollrausch mit Deckelung durch die Rauschtat und Antragserfordernis
- **§§ 315b, 316a** gefährliche Eingriffe in den Straßenverkehr (Nr. 1–3, Versuch, Qualifikation, Fahrlässigkeit) und räuberischer Angriff auf Kraftfahrer mit Ausnutzen der Verkehrsverhältnisse und Todesfolge
- **§§ 239a, 239b** erpresserischer Menschenraub und Geiselnahme mit stabilisierter Bemächtigungslage, Todesfolge und tätiger Reue
- **§§ 284–287** unerlaubtes Glücksspiel, Beteiligung, Einziehung und unerlaubte Lotterie oder Ausspielung
- **§§ 283–283d** Bankrott (Krise, Bankrotthandlungen, objektive Strafbarkeitsbedingung, Fahrlässigkeit), besonders schwerer Fall, Verletzung der Buchführungspflicht, Gläubiger- und Schuldnerbegünstigung
- **§ 266a** Vorenthalten und Veruntreuen von Arbeitsentgelt (Arbeitnehmer- und Arbeitgeberbeiträge, sonstige Lohnteile, besonders schwerer Fall, Absehen von Strafe)
- **§§ 265, 265b** Versicherungsmissbrauch (subsidiär zu § 263, Versuch) und Kreditbetrug mit tätiger Reue und Begriffsbestimmungen
- **§§ 201–203** Verletzung der Vertraulichkeit des Wortes, des Briefgeheimnisses und von Privatgeheimnissen (Berufsgeheimnisträger, mitwirkende Personen, Qualifikation)
- **§§ 303b, 316b, 317** Computersabotage, Störung öffentlicher Betriebe und von Telekommunikationsanlagen mit Versuch, besonders schweren Fällen und Fahrlässigkeit
- **§§ 324–326** Gewässer-, Boden- und Luftverunreinigung sowie unerlaubter Umgang mit Abfällen (Befugnis, Versuch, Fahrlässigkeit, Minimalklausel)
- **§§ 124–126** schwerer Hausfriedensbruch, Landfriedensbruch mit besonders schweren Fällen und Störung des öffentlichen Friedens durch Androhung von Straftaten
- **§§ 327–330a** unerlaubtes Betreiben von Anlagen, Umgang mit radioaktiven und gefährlichen Stoffen, Gefährdung schutzbedürftiger Gebiete, besonders schwerer Fall und schwere Gefährdung durch Freisetzen von Giften
- **§§ 234–236** Menschenraub, Verschleppung, Entziehung Minderjähriger (mit Antragserfordernis) und Kinderhandel
- **§§ 232–233a** Menschenhandel, Zwangsprostitution, Zwangsarbeit, Ausbeutung der Arbeitskraft und Ausbeutung unter Ausnutzung einer Freiheitsberaubung
- **§§ 288–293** Vereiteln der Zwangsvollstreckung, Pfandkehr, unbefugter Gebrauch von Pfandsachen, Wucher, Jagd- und Fischwilderei
- **§§ 298–301, 304–305a** Submissionsabsprachen, Bestechlichkeit und Bestechung im geschäftlichen Verkehr und im Gesundheitswesen (mit besonders schweren Fällen und Strafantrag), gemeinschädliche Sachbeschädigung, Zerstörung von Bauwerken und wichtigen Arbeitsmitteln
- **§§ 169–173** Personenstandsfälschung, Verletzung der Unterhaltspflicht, Verletzung der Fürsorge- oder Erziehungspflicht, Doppelehe und doppelte Lebenspartnerschaft, Beischlaf zwischen Verwandten
- **§§ 307–314a** Kernenergie- und Sprengstoffexplosion, Missbrauch ionisierender Strahlen, Vorbereitung, Freisetzen ionisierender Strahlen, fehlerhafte Herstellung einer kerntechnischen Anlage, Überschwemmung, gemeingefährliche Vergiftung und tätige Reue
- **§§ 297, 318–322** Gefährdung von Schiffen, Kraft- und Luftfahrzeugen durch Bannware, Beschädigung wichtiger Anlagen, Baugefährdung, tätige Reue, Führungsaufsicht und Einziehung
- **§§ 105–108e** Nötigung von Verfassungsorganen, Wahlbehinderung, Wahlfälschung, Fälschung von Wahlunterlagen, Verletzung des Wahlgeheimnisses, Wählernötigung, Wählertäuschung, Wählerbestechung, Nebenfolgen und Bestechlichkeit und Bestechung von Mandatsträgern
- **§§ 106b, 108f, 109–109k** Störung der Tätigkeit eines Gesetzgebungsorgans, unzulässige Interessenwahrnehmung, Wehrpflichtentziehung, Störpropaganda, Sabotage, Sicherheitsgefährdendes Abbilden und Nachrichtendienste gegen die Bundeswehr, Nebenfolgen und Einziehung
- **§§ 126a–132** Gefährdendes Verbreiten personenbezogener Daten, Betreiben krimineller Handelsplattformen, Bildung bewaffneter Gruppen, kriminelle und terroristische Vereinigungen (auch im Ausland), Volksverhetzung, Anleitung zu Straftaten, Gewaltdarstellung, Amtsanmaßung
- **§§ 132a–145c** Missbrauch von Titeln und Abzeichen, Verwahrungs- und Siegelbruch, Verletzung amtlicher Bekanntmachungen, Belohnung und Billigung von Straftaten, Missbrauch von Notrufen, Verstoß gegen Weisungen der Führungsaufsicht und gegen das Berufsverbot
- **§§ 80a–86a** Aufstacheln zum Verbrechen der Aggression, Hochverrat gegen den Bund und gegen ein Land, Vorbereitung, tätige Reue, Fortführung verbotener Parteien und Vereinigungen, Verbreiten von Propagandamitteln und Verwenden von Kennzeichen verfassungswidriger Organisationen
- **§§ 87–91** Agententätigkeit zu Sabotagezwecken, verfassungsfeindliche Sabotage und Einwirkung, Vorbereitung einer schweren staatsgefährdenden Gewalttat (teilweise), Verunglimpfung von Bundespräsident, Staat und Verfassungsorganen, Anleitung zu staatsgefährdenden Gewalttaten
- **§§ 91a–97b** Anwendungsbereich und Begriffsbestimmungen des Staatsschutzes, Nebenfolgen und Einziehung, Staatsgeheimnis, Landesverrat, Offenbaren und Preisgabe von Staatsgeheimnissen, landesverräterische Ausspähung, Verrat illegaler Geheimnisse
- **§§ 98–104a** landesverräterische und geheimdienstliche Agententätigkeit, friedensgefährdende Beziehungen, landesverräterische Fälschung, Nebenfolgen und Einziehung, Angriff gegen Organe und Vertreter ausländischer Staaten, Verletzung von Flaggen und Hoheitszeichen, Voraussetzungen der Strafverfolgung
- **§§ 155–165** eidesgleiche Bekräftigungen, Aussagenotstand, Berichtigung einer falschen Angabe, versuchte Anstiftung zur Falschaussage, Verleitung zur Falschaussage, internationale Gerichte, falsche Verdächtigung und Bekanntgabe der Verurteilung
- **§§ 201a–206** Verletzung des höchstpersönlichen Lebensbereichs durch Bildaufnahmen, Abfangen von Daten, Vorbereiten des Ausspähens und Abfangens, Datenhehlerei, Verwertung fremder Geheimnisse, Strafantrag, Verletzung des Post- und Fernmeldegeheimnisses
- **§§ 166–168, 218–219b** Beschimpfung von Bekenntnissen, Störung der Religionsausübung und einer Bestattungsfeier, Störung der Totenruhe, Schwangerschaftsabbruch (Straflosigkeit und Rechtfertigung nach § 218a, ärztliche Feststellung und Pflichten, Beratung), Inverkehrbringen von Mitteln zum Abbruch
- **§§ 221–231** Aussetzung, Misshandlung von Schutzbefohlenen, Verstümmelung weiblicher Genitalien, Körperverletzung mit Todesfolge, Einwilligung, Beteiligung an einer Schlägerei
- **§ 323c** Unterlassene Hilfeleistung mit eigener Gefahr und anderen wichtigen Pflichten als Grenzen, Behinderung von Helfern
- **§§ 77, 77b, 77d** Strafantrag: Antragsfrist von drei Monaten mit Verschiebung über Wochenende und Feiertage, gesonderte Fristen, Rücknahme
- **§§ 79–79b** Vollstreckungsverjährung: Fristen nach Strafart und -höhe, lebenslang unverjährbar, zugleich verhängte Strafen, Ruhen und Verlängerung um die Hälfte
- **§§ 78–78c** Verfolgungsverjährung: Frist aus dem Höchstmaß, Beginn mit Beendigung oder späterem Erfolg, Unterbrechung je Beschuldigtem, absolute Grenze und Urteil vor Fristablauf, mit taggenau berechnetem Fristende

```bash
lake exe stgb-demo --json
python3 scripts/verify_stgb.py --clean
python3 scripts/verify_stgb.py --inventory
```

## Ausführen

Vorausgesetzt sind Lean und Lake aus der stabilen Toolchain **Lean 4.19.0**, beispielsweise über Elan mit der Datei `lean-toolchain`. Der formale Kern verwendet Init und Std. Für Quellenprüfung und Markdown-Ausgabe kommt die Python-3-Standardbibliothek hinzu. Nach Einrichtung der Toolchain läuft der Build mit den gespeicherten Quellen offline.

```bash
lake build
bash scripts/check_bgb.sh
lake exe legal-demo
lake exe legal-demo --case 'G+'
lake exe legal-demo --case 'LD?' --json
lake exe legal-demo --packages
lake exe legal-demo --packages --json
lake exe legal-demo --package receipt
lake exe legal-demo --package objects
bash scripts/verify.sh --clean
```

Für einen einzelnen Fall steht `lake exe legal-demo --case FALL-ID --json` zur Verfügung. Ein weiterer synthetischer Fall lässt sich als `LegalCase` in [Cases.lean](GermanLegalLean/Examples/Cases.lean) hinzufügen und über `allCases` in der Demo aufrufen. `LegalCase.assess` ist der Lean-Einstiegspunkt für andere Programme.

Beide Prüfbefehle (`bash scripts/check_bgb.sh` und `bash scripts/verify.sh --clean`) schreiben versionierte Ausgaben in `reports/`. `--clean` führt vor dem Build `lake clean` aus. Nach einem Prüflauf zeigt `git status --short -- reports/`, welche Berichtsdateien sich geändert haben.

## Gesamtes BGB durchlaufen

`bash scripts/check_bgb.sh` extrahiert jeden XML-Normdatensatz aus der per SHA-256 gebundenen Fassung und übergibt die Daten mit `lake exe legal-demo --bgb` an Lean. Der Prüfer kontrolliert unter anderem eindeutige Dokument- und Paragraphenschlüssel, die Buchfolge sowie die Vertretung aller Stammnummern von § 1 bis § 2385 durch Einzelparagraphen oder Sammelmarkierungen. Die Ausgabe enthält Fundstellen, Wortkörper und Fußnoten sowie den Modellierungsstand pro Eintrag. [BGB-Inventur](reports/bgb-inventar.md) · [Vollständiges Inventar als JSON](reports/bgb-inventar.json)

Grundlage ist die nichtamtliche Konsolidierung von Gesetze im Internet mit XML-Stand vom 2. Dezember 2026. Der erneute Direktabruf am 10. Dezember 2026 um 18:07 UTC war bytegleich. Die Inventur prüft die gespeicherte Fassung auf Struktur und Vollständigkeit. Rechtsfolgen leitet die Fallauswertung für den ausgewiesenen formalisierten Umfang ab. Der Wortlaut, das Inkrafttreten einzelner Änderungen und deren zeitliche Anwendbarkeit auf einen Fall sind jeweils gesondert belegt oder offen. [Quellenmanifest](sources/manifest.json) · [Verkündungsnachweise](docs/verkuendungsnachweise.md)

## Normpakete ausführen und erweitern

Die Fallausgabe der Normpakete zeigt pro Regel ihren Gegenstand, die gestützte, widerlegte oder offene Ableitung und die einschlägigen Quellen und Fallfeststellungen. Die Paketprüfung bindet jede verzeichnete Aussage an ihren Quellausschnitt sowie die angegebenen Lean-Regeln und Nachweise. Der Bericht weist den Modellierungsstand je Paragraph und die fachlich erklärten Grenzen aus. [Paketbericht](reports/bgb-pakete.md) · [Axiomprüfung](reports/bgb-pakete-axiome.txt)

Die JSON-Übersicht (Schema 2) führt unter `paragraphCoverage` alle Paragraphen mit Quellentext und unter `packages` die Fallkennungen, Quellen und zugeordneten Theoreme. `fullReportArchive` verweist auf den vollständigen JSON-Bericht im Schema 1 mit Fallprämissen, Ableitungen und Quellausschnitten. Der Befehl `gzip -dc reports/bgb-pakete-faelle.json.gz` gibt den vollständigen Bericht aus. Das Archiv komprimiert jedes Paket einzeln, damit Git gleiche Fallbelege zwischen Versionen wiederverwenden kann. Die Aussage des jeweiligen Lean-Satzes bestimmt den formalen Nachweisumfang. [JSON-Übersicht](reports/bgb-pakete.json) · [Vollständige Fallbelege](reports/bgb-pakete-faelle.json.gz) · [Unabhängige Gegenprüfung](docs/normpakete-gegenpruefung.md)

Die Abdeckungszahl erfasst die verknüpften Regeln. Die Fallzahl erfasst die ausgeführten Fälle. Ob Lean ein konkretes Ergebnis, eine allgemeine Modelleigenschaft oder nur Voraussetzungen des Zweigs geprüft hat, ergibt sich aus dem Satz und seinen Prämissen. Die Verjährungsuhr hat einen allgemeinen Nachweis ihrer Übereinstimmung mit der angegebenen Fristsemantik. Bei der Verarbeitung nach § 950 bleiben die Herstellerzuordnung und das Entstehen einer neuen Sache eigenständige Fallprämissen. [Verjährungsuhr](GermanLegalLean/Statutes/BGB/LimitationSuspension.lean) · [Verarbeitung](GermanLegalLean/Statutes/BGB/AccessionAndProcessing.lean)

Die Demo `lake exe legal-demo --package consumer-loan-prepayment-compensation` berechnet nach § 502 für ein Allgemein-Verbraucherdarlehen bei belegtem Anspruch und bezifferten Grundlagen die Höchstgrenze der Vorfälligkeitsentschädigung in ganzen Eurocent. Lean prüft für jeden positiven Centbetrag, dass er genau dann die modellierte Betragsprüfung besteht, wenn er diese berechnete Grenze einhält. Schaden und hypothetische Sollzinsen werden aus dem Sachverhalt übernommen. [Berechnung und Beweis](GermanLegalLean/Statutes/BGB/ConsumerLoanPrepaymentCompensation.lean) · [Quellenakte](sources/packages/consumer-loan-prepayment-compensation.json)

Der gemeinsame Prüfer bescheinigt Konfliktzeugen und begrenzte Konfliktfreiheit im Geschäftsfähigkeitsmodell. Die spätere Paketdemo gibt einzelne Befunde aus. Für eine paketübergreifende Konfliktprüfung brauchen diese Befunde einen gemeinsamen Typ für Gegenstand, Rechtsfolge, Reichweite und Zeitbezug. [Konfliktsemantik](GermanLegalLean/Analysis/Engine.lean) · [Paketberichtsausgabe](GermanLegalLean/Analysis/PackageReport.lean)

Neue Pakete verwenden die Fall- und Regeltypen in `Package.lean`, registrieren ihre Fälle in `Packages.lean` und ergänzen eine Quellenakte in `sources/packages/`. `bash scripts/verify.sh` führt Paketfälle, Quellenabgleich und Axiomprüfung zusammen mit den bisherigen Regressionen aus. [Pakettypen](GermanLegalLean/Statutes/BGB/Package.lean) · [Paketregister](GermanLegalLean/Statutes/BGB/Packages.lean)

Der Paketaudit kompiliert standardmäßig zwei unabhängige Prüfdateien gleichzeitig. `GLL_AUDIT_JOBS=1 bash scripts/verify.sh` führt ihn seriell aus. Das Axiomprotokoll folgt der Reihenfolge der Prüfdateien.

Das Paketaudit kompiliert mehrere begrenzte Lean-Prüfdateien. Der abschließende Abgleich verlangt sämtliche vorgesehenen Regelprüfungen, Prop-Nachweise und transitiven Axiomabfragen genau einmal in ihrer jeweiligen Prüfkategorie. [Paketprüfung](scripts/verify_packages.py) · [Paketaudit](reports/bgb-pakete-axiome.txt)

Die Quellenakte verortet jede Aussage nach Absatz, Satz und gegebenenfalls Nummer, Buchstabe und Doppelbuchstabe. Für gelesene Anschlussquellen können Pakete das archivierte Original, Abrufdatum, Fassungsstand und die betroffenen Aussagen angeben. Der Prüflauf kontrolliert die angegebenen Archiv- und Abschnittshashes. Eine solche Quelle kann eine externe Prämisse belegen, auch wenn ihre eigenen Regeln noch außerhalb der modellierten Paketsemantik liegen. [Beispiel einer Paketquellenakte](sources/packages/parental-custody.json)

Das Paket zu § 310 bindet die herangezogenen Seiten einer Bundestagsdrucksache als Gesetzgebungsmaterial zur Auslegung ein. Die Paketprüfung kontrolliert den PDF-Hash und die Zuordnung zu den einzelnen Aussagen. Änderungen vom Entwurf zum geprüften Gesetzeswortlaut stehen in der Quellenakte. [Quellenakte zu § 310](sources/packages/standard-terms-scope.json)

`python3 scripts/verify_packages.py compare PFAD-ZUR-BGB-XML` markiert bei geänderten Abschnitten oder Fundstellen die betroffenen Aussagen, Regeln, Theoreme und Fälle zur erneuten Prüfung. Der Vergleich liest die Kandidatendatei und erzeugt einen Bericht. [Quellenwerkzeug](scripts/verify_packages.py)

Der Paketbericht zählt für jede Aussage die direkt zugeordneten ausgeführten Fälle nach Ergebnis. In der JSON-Ausgabe führt `caseEvidenceByStatus` die Fall-IDs für gestützte, widerlegte und offene Befunde. So lässt sich gezielt erkennen, wo ein Gegenfall noch dokumentiert werden muss. [Fallabdeckung](reports/bgb-pakete.md) · [JSON](reports/bgb-pakete.json)

## Nachvollziehen

- [Fälle, Experimente und Fallsuche](reports/demo.md) und [maschinenlesbarer Bericht](reports/demo.json)
- [Quellarchiv und Herkunft](docs/quellen.md) mit [Aussagen- und Regelmanifest](sources/manifest.json)
- [Verkündungsnachweise und Vergleich der BGB-Fassungen 2022 und 2026](docs/fassungsvergleich.md) mit [maschinenlesbarer Differenz](reports/fassungsvergleich.json)
- [Verkündungsoriginale, Fundseiten und Inkrafttreten](docs/verkuendungsnachweise.md)
- [Abdeckungsmatrix](docs/abdeckung.md), [Eingaben, Rechtsumfang und Semantik](docs/modell.md) sowie [unabhängige Fallerwartungen](docs/fallerwartungen.md)
- [Zentrale Fallnachweise](GermanLegalLean/Verification/MVP.lean), [Auswertungsbeweise](GermanLegalLean/Analysis/Engine.lean) und [Axiomprotokoll](reports/axioms.txt)
- [Überprüfter Arbeitsstand](STATUS.md) sowie [begründete Ausbaureihenfolge](docs/ausbau.md)

Das Grundprofil nimmt unter anderem die rechtliche Vorteilhaftigkeit, den Umfang einer Ermächtigung, den Zugang einer Erklärung und das rechtlich bestimmte Fristende als Einzelfallfeststellungen entgegen. Die juristische Bedeutung einer Eingabe lässt sich an den Aussagen-IDs und der Abdeckungsmatrix prüfen. Positive Ergebnisse gelten für den ausgewiesenen Ausschnitt. Die rechtliche Gesamtwirksamkeit, historische Anwendbarkeit und fachjuristische Validierung erfordern eigene Prüfungen.

Das Experiment zu § 110 liefert mit derselben Auswertung für eine fiktive Änderung einen Konflikt, für den gespeicherten Bestand keinen und in der Korrektur einen begründeten Vorrang. Ein künstlicher Profilvergleich variiert die Beurteilung einer Zusatzpflicht. Im Grundprofil wurde für die vollständig enumerierte Liste von 144 Fällen die Abwesenheit des definierten Konflikts durch Lean geprüft.
