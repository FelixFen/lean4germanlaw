# Unabhängig abgeleitete Fallerwartungen

Vorabprüfung vom 9. Dezember 2026. Diese Erwartungen entstanden vor
Einsicht in Regeln, Auswertung und Beweisziele. Die Fundstellen wurden
anhand der tatsächlich gelesenen XML-Lieferung mit `builddate`
`20261202215508` abgeglichen. Der Abruf erfolgte über das
QuantLaw-Archiv in der Revision
`72ad895b8df33128a010d7944a254a636f4a2320`. Die Gesetzesmetadaten
geben als letzte Änderung des BGB „Art. 1 G v. 30.11.2026 I Nr. 361“
an. Die historische Anwendbarkeit einzelner Sätze bleibt
gesondert festzustellen. [Quellenmanifest](../sources/manifest.json) ·
[Abgeglichenes XML](https://raw.githubusercontent.com/QuantLaw/gesetze-im-internet/72ad895b8df33128a010d7944a254a636f4a2320/data/items/bgb/BJNR001950896.xml)

## Lesart und Prüfgrenze

- Die Zeitmarken `t0 < t1 < t2 < t3 < t4` bezeichnen eine bestimmte
  Reihenfolge in synthetischen Fällen. `t1` bezeichnet Abgabe und beim
  Vertrag den vorgegebenen Vertragsschluss. Eine besondere Fristangabe
  bezeichnet die rechtlich bereits bestimmte Fristgrenze. Das vollendete
  Lebensalter ist vorgegeben.
- Im Grundprofil gelten die nachstehenden Beurteilungen als Fallprämissen.
  Begriffe wie lediglich rechtlicher Vorteil, geringwertige Mittel,
  Gefahr, unverzüglich und Umfang der Ermächtigung bleiben eigenständige
  Beurteilungsfragen. Der allgemeine Vorrang wird nur für die konkret
  erfassten Rechtswirkungen beurteilt.
- Benannte Personen handeln im Beispiel in der angegebenen Rolle.
  Vertretungsmacht, Gerichtszuständigkeit, wirksamer Zugang und der
  übrige Vertragsschluss sind, soweit einschlägig, ausdrücklich
  vorgegeben. Ein mit „keine“ bezeichnetes Ereignis ist für den genannten
  Prüfzeitraum ausdrücklich ausgeschlossen. Sonstige verfügbare
  Genehmigung, vollständige Leistung, Ermächtigung oder Rücknahme sind
  für die regulären vollständig beschriebenen Fälle ausgeschlossen,
  soweit sie in der jeweiligen Gruppe zur Frage gehören. Ein Fragezeichen
  hebt diese Vollständigkeitsannahme für das benannte Merkmal auf.
- Die Vertragsbeispiele betrachten das Verpflichtungsgeschäft. Die
  Auswertung erfasst den angegebenen Ausschnitt des
  Geschäftsfähigkeitsrechts. § 105a trägt eine gesonderte Rechtsfrage zum
  Leistungsumfang. Form, Verbote und sonstige Gründe der Wirksamkeit
  bleiben außerhalb der positiven Ergebnisse.

## Geschäftsfähigkeit und Erklärung

| Fall | Sachverhalt und Abweichung | Erwartung im Grundprofil | Fundstelle |
|---|---|---|---|
| A06 | Bei `t1` sechs vollendete Jahre, Erklärung `E` abgegeben | Person geschäftsunfähig und `E` nichtig | § 104 Nr. 1, § 105 Abs. 1 |
| A07 / A17 | Bei `t1` sieben beziehungsweise siebzehn vollendete Jahre. Eine die freie Willensbestimmung ausschließende dauerhafte krankhafte Störung ist verneint. | Beschränkte Geschäftsfähigkeit. Die Wirksamkeit von `E` braucht gesonderte Voraussetzungen. | §§ 2, 104 Nr. 1 und 2, § 106 |
| A18 | Achtzehn vollendete Jahre, § 104 Nr. 2 ausdrücklich verneint | Volljährigkeit. Die Altersbeschränkung des § 106 greift nicht. | §§ 2, 104, 106 |
| A18D / A18U | Bei `t1` volljährig. In A18D ist die freie Willensbestimmung aufgrund einer krankhaften Störung ausgeschlossen und der Zustand seiner Natur nach nicht vorübergehend. In A18U ist nur die Volljährigkeit belegt. | A18D führt zu Geschäftsunfähigkeit und Nichtigkeit von `E`. Bei A18U bleibt § 104 Nr. 2 offen. Eine Diagnose allein würde die fehlenden Feststellungen nicht ersetzen. | § 104 Nr. 2, § 105 Abs. 1 |
| V1 / V2 | `E` bei `t1` in bewusstlosem Zustand beziehungsweise einschlägiger vorübergehender Störung abgegeben, Erholung bei `t2` | `E` bleibt anhand des Zustands bei Abgabe nichtig. Alters- und sonstige dauerhafte Geschäftsfähigkeit können getrennt beurteilt werden. | § 104 Nr. 2, § 105 Abs. 2 |

## Rechtlicher Vorteil, Einwilligung und Genehmigung

Für diese Gruppen ist die erklärende Person bei `t1` 17, der Zustand nach
§ 104 Nr. 2 ist verneint. Die Aussage „genehmigungsabhängig“ bezeichnet
die Vertragslage am angegebenen Bewertungszeitpunkt.

| Fall | Sachverhalt und Abweichung | Erwartung im Grundprofil | Fundstelle |
|---|---|---|---|
| B1 / B2 / B? | Bei `t1` lediglich rechtlicher Vorteil belegt, explizit verneint oder unbekannt. Keine Einwilligung, keine weiteren Ereignisse. | B1 ohne Einwilligungserfordernis. B2 mit Einwilligungserfordernis und genehmigungsabhängigem Vertrag. B? gibt beide bedingten Wege und das fehlende Merkmal aus. | §§ 106–108 Abs. 1 |
| E1 / E0 / E? | Rechtlicher Vorteil verneint. Bei `t0` wirksam erklärte Einwilligung vorhanden, ausdrücklich ausgeschlossen oder unbekannt. | E1 vom Einwilligungserfordernis gedeckt. E0 genehmigungsabhängig. E? hält Erforderlichkeit und tatsächliches Vorliegen auseinander. | § 107, § 108 Abs. 1, § 182 Abs. 1 |
| ER / EB | Einwilligung bei `t0`, ihr wirksamer Widerruf vor `t1` ist belegt. Im Gegenfall ergibt sich aus dem zugrunde liegenden Rechtsverhältnis, dass sie unwiderruflich ist. | ER nach § 183 ohne ursprüngliche Deckung. EB bleibt unter der bestehenden Einwilligung. Eine erst nach `t1` erklärte Rücknahme ändert die Einwilligung bei `t1` nicht. | §§ 107, 108 Abs. 1, § 183 Sätze 1 und 2 |
| G0 / G+ / G− | Bei `t1` erforderliche Einwilligung fehlt. Bei `t2` entweder keine Erklärung, wirksame Genehmigung oder wirksame Verweigerung durch den Vertreter gegenüber der Gegenseite, ohne Aufforderung. | G0 weiterhin genehmigungsabhängig. G+ am späteren Bewertungszeitpunkt durch Genehmigung wirksam, grundsätzlich mit Rechtswirkung ab `t1`. G− ausdrücklich verweigert und damit in dieser Konstellation endgültig unwirksam. | § 108 Abs. 1, §§ 182, 184 Abs. 1 |
| GS | Wie G+, mit einer rechtlich anwendbaren abweichenden Bestimmung zur Rückwirkung | Die Genehmigung bleibt ein Ereignis bei `t2`. Der gesetzliche Ausgangspunkt der Rückwirkung steht unter dem Vorbehalt der vorgegebenen Bestimmung. | § 184 Abs. 1 |
| GX | Wie G+, mit einer vor Genehmigung über den Gegenstand getroffenen geschützten Zwischenverfügung | Rückwirkung lässt die von § 184 Abs. 2 erfasste Zwischenverfügung unberührt. Vornahme durch Genehmigenden, Zwangsvollstreckung, Arrestvollziehung und Insolvenzverwalter sind jeweils eigene gesetzliche Alternativen. | § 184 Abs. 2 |
| F+/F− | Wie G+, aber frühere wirksame Genehmigung beziehungsweise Verweigerung bei `t2` gegenüber dem Minderjährigen. Empfang der Aufforderung der Gegenseite beim Vertreter bei `t3`. | Vor `t3` hat die jeweilige Erklärung Wirkung. Ab `t3` verliert die frühere Erklärung ihre Wirkung. Bei `t3` ohne andere Erklärung und vor Fristablauf ist die Vertragsfrage wieder genehmigungsabhängig. | § 108 Abs. 2 Satz 1, § 182 Abs. 1 |
| FA0 / FA1 | Wirksam empfangene Aufforderung bei `t2`. Vertreter erklärt bei `t3` vor Fristablauf ausschließlich gegenüber dem Minderjährigen beziehungsweise wirksam gegenüber der Gegenseite. | FA0 genügt der Empfängerregel des § 108 Abs. 2 nicht. FA1 kann den Vertrag genehmigen. | § 108 Abs. 2 Sätze 1 und 2 |
| FF / FF? / FG | Wirksamer Empfang bei `t2`, rechtlich bestimmtes Fristende bei `t3`. In FF ist das Ausbleiben einer wirksamen Genehmigung bis zur Grenze belegt. In FF? fehlt gerade diese Feststellung. In FG ist eine wirksame rechtzeitige Genehmigung belegt. | FF ab Fristablauf gesetzliche Verweigerungsfiktion. FF? offene Fristfolge mit genau benannter Beleglücke. FG bleibt genehmigt. Eine erst nach der feststehenden Fristgrenze erklärte Genehmigung genügt § 108 Abs. 2 Satz 2 nicht. | § 108 Abs. 2 Satz 2, Fristprämisse |
| W0 / W1 / W2 | Bei `t2` Übergang des Minderjährigen zur unbeschränkten Geschäftsfähigkeit. Bei `t3` keine Genehmigung, eigene wirksame Genehmigung oder ausschließlich Erklärung des früheren Vertreters. | W0 wechselnde Genehmigungszuständigkeit bei weiterhin genehmigungsabhängigem Vertrag. W1 eigene wirksame Genehmigung. W2 Erklärung des früheren Vertreters genügt für sich nicht. | § 108 Abs. 3, § 184 Abs. 1 |

Die Aufforderungsfälle setzen eine anwendbare Aufforderung voraus. Das
Zusammenspiel einer bereits wirksamen Erklärung an die Gegenseite, eines
zwischenzeitlich ausgeübten Widerrufs oder einer Aufforderung nach dem
Zuständigkeitswechsel ist separat zu beurteilen, falls im Modell
unterstützt. Die ausdrückliche Entkräftungsregel des § 108 Abs. 2 Satz 1
benennt die frühere Erklärung gegenüber dem Minderjährigen.

## Widerruf und Bewirken der Leistung

Die Grundfälle betreffen einen Vertrag eines beschränkt geschäftsfähigen
Minderjährigen, ohne erforderliche Einwilligung. Bei `t1` besteht noch
keine nachträgliche Genehmigung.

| Fall | Sachverhalt und Abweichung | Erwartung im Grundprofil | Fundstelle |
|---|---|---|---|
| R0 / R1 | Bei `t2` ungeheilter Vertrag, Gegenseite kannte bei Abschluss die Minderjährigkeit nicht. Wirksame Erklärung des Widerrufs an den Vertreter beziehungsweise direkt gegenüber dem Minderjährigen. | Befugnis vor Genehmigung. Der Minderjährige ist ein nach § 109 Abs. 1 Satz 2 zulässiger Adressat. Erklärung, Zugang und Befugnis sind eigene Voraussetzungen. | § 109 Abs. 1 Sätze 1 und 2 |
| RK / RB / RF / R? | Bei `t2` weiterhin vor Genehmigung. Minderjährigkeit bei `t1` bekannt. In RK ist eine Behauptung der Einwilligung bei `t1` ausdrücklich ausgeschlossen. In RB und RF ist sie entgegen der Wahrheit erfolgt. Die Gegenseite kennt das Fehlen nur in RF, ihre Unkenntnis in RB ist belegt. In R? ist die Behauptung belegt und die Kenntnis vom Fehlen ungeklärt. | RK und RF ohne Widerrufsrecht. RB mit Widerrufsrecht. R? mit bedingter Befugnis und ausgewiesener fehlender Kenntnisfeststellung. | § 109 Abs. 2 |
| RG / RV | Bei RG wirksame Genehmigung bei `t2`, Widerrufserklärung bei `t3`. Bei RV wirksamer erlaubter Widerruf bei `t2`, Genehmigungsversuch bei `t3`. | RG kein Widerrufsrecht bei `t3`. RV frühere Widerrufswirkung und gesonderte Prüfung, ob eine spätere Erklärung noch etwas genehmigen kann. In der vollständig beschriebenen Modellkonstellation geht der spätere Versuch ins Leere. | § 109 Abs. 1, § 108 Abs. 1 |
| LZ / LF | Bei `t2` gesamte vertragsmäßige Leistung des Minderjährigen bewirkt. Überlassung der Mittel durch den Vertreter genau zum Zweck beziehungsweise zur freien Verfügung. Geschuldete Gegenleistung wurde bisher ausdrücklich nicht erbracht. | Ab `t2` Wirksamkeitsfiktion für den Vertrag mit Wirkung ab `t1` in diesem Modellbereich. Gegenleistung ist kein Merkmal des § 110. | § 110 |
| LR | Bei `t2` ausdrücklich nur erste von mehreren geschuldeten Raten gezahlt. Vorläufig gilt vollständige Leistung bis `t2` als widerlegt. | § 110 trägt bis `t2` keine Wirksamkeitsfiktion. § 108 Abs. 1 trägt im selben Bewertungszeitpunkt weiterhin die vorläufige Genehmigungsabhängigkeit. | §§ 108 Abs. 1, 110 |
| LD+ / LD− / LD? | Bei `t2` vollständig mit zweckgemäß oder frei überlassenen Mitteln eines Dritten geleistet. Zustimmung des Vertreters zur Überlassung belegt, ausgeschlossen oder unbekannt. | LD+ erfüllt den Mittelzweig. LD− bleibt ohne Fiktion. LD? meldet die offene Zustimmung zur Überlassung. | § 110 |
| LU | Zweckgebundene überlassene Mittel werden außerhalb dieses Zwecks eingesetzt, anderweitige Freigabe und Genehmigung ausdrücklich ausgeschlossen. | Die Leistung genügt dem Freigabemerkmal des § 110 im beschriebenen Umfang nicht. | § 110 |

## Einseitige Geschäfte

| Fall | Sachverhalt und Abweichung | Erwartung im Grundprofil | Fundstelle |
|---|---|---|---|
| U0 | Bei `t1` einseitiges Geschäft ohne erforderliche Einwilligung | Unwirksamkeit nach § 111 Satz 1. Spätere Vertretererklärung begründet für diese Erklärung keinen Schwebezustand nach § 108 Abs. 1. | §§ 107, 108 Abs. 1, § 111 Satz 1 |
| U1 | Einwilligung wirksam, schriftliche Vorlage fehlt, beim Empfänger keine Zurückweisung | Fehlende Vorlage allein trägt bei der festgelegten Bewertung keine Unwirksamkeit nach § 111 Satz 2. Die eigene Wirksamkeit der Einwilligung ist von der Vorlage zu unterscheiden. | § 111 Satz 2, § 182 Abs. 2 |
| U2 / U3 / U4 / U? | Wie U1, aber bei `t2` Zurückweisung. U2 nachweislich unverzüglich aus dem Grund der fehlenden Vorlage. In U3 hatte der Vertreter den anderen vor der Zurückweisung wirksam in Kenntnis gesetzt. U4 ausdrücklich verspätet oder auf einem anderen Grund gestützt. U? Unverzüglichkeit unbekannt. | U2 unwirksam im betrachteten Punkt. U3 Zurückweisung ausgeschlossen. U4 keine Unwirksamkeit aus diesem Zurückweisungstatbestand. U? Ausgang bedingt und fehlender Beurteilungspunkt sichtbar. | § 111 Sätze 2 und 3 |
| U182 | Empfängerbedürftiges einseitiges Rechtsgeschäft mit der belegten Einwilligung eines Dritten, von der die Wirksamkeit abhängt. Keine schriftliche Vorlage und einschlägige unverzügliche Zurückweisung. | Die entsprechenden Voraussetzungen von § 111 Sätzen 2 und 3 sind über § 182 Abs. 3 zu prüfen. | § 182 Abs. 3 |

## Erwerb und Arbeitsverhältnis

Die Person ist bei `t1` beschränkt geschäftsfähig und in den
Gegenfällen ohne die jeweilige Ermächtigung auf allgemeine Regeln
angewiesen. Soweit einschlägig, sind Einzelzustimmung und nachträgliche
Genehmigung außerhalb der beschriebenen Ereignisse ausgeschlossen.

| Fall | Sachverhalt und Abweichung | Erwartung im Grundprofil | Fundstelle |
|---|---|---|---|
| X1 / X2 | Vertreter ermächtigt bei `t0` mit Genehmigung des Familiengerichts selbständig ein Erwerbsgeschäft zu betreiben. Geschäft bei `t1` gehört zum Geschäftsbetrieb beziehungsweise ist ein sachfremder Privatkauf. Eine gerichtliche Genehmigung des konkreten erfassten Geschäfts ist für den Vertreter nicht erforderlich. | X1 unbeschränkte Geschäftsfähigkeit für das erfasste Geschäft. X2 fällt nach allgemeinen Regeln zurück. | § 112 Abs. 1 Satz 1 |
| XC / XS / X? | Wie X1, aber Gerichtsgenehmigung der Ermächtigung fehlt (XC), für den Vertreter ist das Geschäft selbst gerichtsgenehmigungsbedürftig (XS) oder dieser konkrete Genehmigungsbedarf ist unbekannt (X?). | XC ohne wirksame Erteilung. XS fällt unter die gesetzliche Ausnahme. X? offene Erstreckung. | § 112 Abs. 1 Sätze 1 und 2 |
| XR / XG | Ermächtigung bei `t0` wirksam. Rücknahme vor Geschäft bei `t1`, gerichtliche Genehmigung der Rücknahme fehlt beziehungsweise liegt vor. | XR weiterhin durch Ermächtigung gedeckt. XG keine fortbestehende Deckung. | § 112 Abs. 2 |
| Y1 / Y2 / Y3 / YP | Vertreter ermächtigt wirksam bei `t0`. Bei `t1` Abschluss oder Aufhebung einer gestatteten Art von Dienst- beziehungsweise Arbeitsverhältnis, Rechtsgeschäft zur Erfüllung einer daraus erwachsenen Verpflichtung oder sachfremder Privatkauf. | Y1, Y2 und Y3 jeweils bereichsbezogene unbeschränkte Geschäftsfähigkeit. YP fällt nach allgemeinen Regeln zurück. | § 113 Abs. 1 Satz 1 |
| YS | Geschäft bei `t1` inhaltlich erfasst, aber Vertrag, für den der Vertreter die Genehmigung des Familiengerichts braucht | Der Vertrag fällt unter die gesetzliche Ausnahme. Der Zusatz ist am Objekttyp Vertrag zu prüfen. | § 113 Abs. 1 Satz 2 |
| YR / YE | Vertreter nimmt Ermächtigung vor `t1` zurück oder schränkt sie für die Art dieses Geschäfts ein. Form und wirksame Erklärung vorausgesetzt. | Die Ermächtigung trägt für die bei `t1` vorgenommenen Geschäfte keine unbeschränkte Geschäftsfähigkeit. § 113 Abs. 2 fordert für diesen Zweig keine Genehmigung des Familiengerichts. Eine wirksame Einschränkung lässt ihren verbleibenden Bereich bestehen. | § 113 Abs. 2 |
| YG0 / YG1 / YG? | Vertreter ist Vormund und verweigert. Minderjähriger stellt Antrag. Interesse des Mündels belegt. Gerichtliche Ersetzung fehlt in YG0, ist wirksam vor `t1` in YG1 oder unbekannt in YG?. | Gerichtliche Ersetzungspflicht in allen Varianten. Eine ersetzende Ermächtigung besteht in YG1, fehlt in YG0 und bleibt in YG? offen. | § 113 Abs. 3 Sätze 1 und 2 |
| YD / YD− | Einzelermächtigung, weiterer Vertrag derselben Art. Fortbestehender Zweifel über Allgemeinheit der Ermächtigung beziehungsweise ausdrücklicher Ausschluss. | YD Zweifelsregel stützt die Erstreckung auf die Eingehung der gleichen Art. YD− bleibt auf die Einzelermächtigung beschränkt. | § 113 Abs. 4 |

## Alltagsgeschäft und Grenzen

| Fall | Sachverhalt und Abweichung | Erwartung im Grundprofil | Fundstelle |
|---|---|---|---|
| T0 / T1 | Volljährig und § 104 Nr. 2 bei `t1` belegt. Als Alltagsgeschäft beschrieben und Geringwertigkeit positiv beurteilt. Gefahr für Person und Vermögen ausdrücklich verneint. Vereinbarte Leistung und Gegenleistung bei `t2` vollständig bewirkt. | Im bei `t1` bewerteten T0 ist die Erklärung nichtig und die beschränkte Leistungsfiktion noch ausgeblieben. Im bei `t2` bewerteten T1 bestehen Erklärungsnichtigkeit nach § 105 Abs. 1 und Wirksamkeitsfiktion in Ansehung von Leistung und Gegenleistung nach § 105a nebeneinander. Ihre Gegenstände beziehungsweise Wirkungsumfänge schließen einen Konflikt aus. | §§ 2, 104 Nr. 2, § 105 Abs. 1, § 105a Satz 1 |
| TP / TV | Wie T1, doch erhebliche Gefahr für Person beziehungsweise für Vermögen allein belegt. | Satz 2 verdrängt die Leistungsfiktion. Die andere Gefahrenart kann jeweils ausdrücklich fehlen. | § 105a Satz 2 |
| TL / TM | Eine erforderliche Leistung bei Bewertungszeitpunkt nicht bewirkt beziehungsweise Geschäftsunfähiger unter sieben statt volljährig. | In beiden Fällen keine Leistungsfiktion aus § 105a bei dieser Belegung. Die Erklärung bleibt im Beispielsachverhalt nichtig. | §§ 2, 104, 105 Abs. 1, § 105a Satz 1 |
| TG / TG? | Alltagsgeschäft mit ausdrücklich verneinter beziehungsweise offen gelassener Geringwertigkeit, sonst wie T1. | TG ohne Leistungsfiktion. TG? bedingt unter Angabe des offenen Geringwertigkeitsmerkmals. Die Nichtigkeit der Erklärung bleibt unabhängig davon herleitbar. | § 105 Abs. 1, § 105a Satz 1 |
| TØ | Wie T1, doch eine Gegenleistung ist ausdrücklich nicht vereinbart. Die vereinbarte Leistung ist bewirkt. | Das dokumentierte Grundprofil liest die Gegenleistungsvoraussetzung als abhängig von einer Vereinbarung. Die Fiktion betrifft hier die Leistung. | § 105a Satz 1, Lesart zu „soweit vereinbart“ |
| T1052 | Wie T1, doch erwachsene Person nur bei der konkreten Abgabe bewusstlos, § 104 Nr. 2 ausdrücklich verneint. | Nichtigkeit der Erklärung aus § 105 Abs. 2. Der Tatbestand „volljähriger Geschäftsunfähiger“ aus § 105a ist in der engen Lesart nicht erfüllt. | § 104 Nr. 2, § 105 Abs. 2, § 105a Satz 1 |
| I | Für dieselbe Erklärung bei `t1` und denselben Beurteilungspunkt sind Belege für erforderliche erteilte Einwilligung und gegen ihr Vorliegen vorhanden. | Eingabeproblem mit Belegzuordnung. Kein Normkonflikt allein aus widersprüchlicher Tatsachengrundlage. | Eingabesemantik, §§ 107–108 |
| M | Die Wirksamkeit der Vertretererklärung hängt von streitiger Vertretungsmacht oder einem mangels Zugangsbelegen offenen Wirksamwerden ab. | Für die abhängige Rechtsfolge äußere Prämisse offen. Fragen jenseits der Geschäftsfähigkeitsregeln wie die Gesamtwirksamkeit wegen Form bleiben gesonderter Prüfbereich. | §§ 130–131 und Vertretungsrecht als Schnittstellen |

## Experimente und Abnahme

1. Basisfall B2 bleibt unter vollständigen, konsistenten Prämissen
   genehmigungsabhängig. Eine ausdrücklich fiktive zusätzliche Regel könne
   im identischen Gegenstand, Umfang, Zeitpunkt und Profil unbedingte
   Wirksamkeit desselben Vertrags herleiten. Erwartet ist ein Konflikt mit
   beiden Einzelableitungen. Eine Korrektur muss ihren Eingriff in die
   fiktive Regel oder ihren begründeten sachlichen Vorrang offenlegen.
2. Derselbe synthetische Sachverhalt mit bewusst ungeklärter rechtlicher
   Vorteilhaftigkeit werde in zwei ausdrücklich künstlichen Profilen
   unterschiedlich beurteilt. Erwartet wird eine Differenz zwischen
   § 107 ohne Einwilligungserfordernis und § 108 mit
   Genehmigungsabhängigkeit, unter getrennter Angabe der Entscheidung über
   den Beurteilungspunkt. Ein rechtswissenschaftlicher Streit ist damit
   nicht belegt.
3. Zeitliche Übergänge müssen als verschiedene Bewertungszeitpunkte
   sichtbar sein. Ein Genehmigungsfall benötigt die spätere Erklärung als
   Ereignis und gegebenenfalls den früheren Beginn ihrer Rechtswirkung.
4. Bei einer Regelausnahme wie § 105a Satz 2 oder § 111 Satz 3 sollen der
   ausgelöste Tatbestand und die verdrängte Folge oder die belegte Sperre
   sichtbar sein. Die Ausnahme begründet keinen Konflikt im jeweils
   einheitlichen Prüfkontext.
5. Für eine Negativfeststellung im endlichen Raum müssen Aufzählung und
   Beweisziel denselben Bereich bezeichnen. Eine Konfliktprüfung muss
   zusätzlich einen zulässigen Positivzeugen liefern können. Offene
   Fallbelege dürfen im endlichen Raum nicht durch bloß fehlende
   Datensätze als verneint gelten.

## Unabhängige Nachprüfung

Ein nach der Implementierung getrennt erstelltes Prüfschema hat die
vorstehenden Erwartungen den Effekten und Verdrängungen der
Gesamtauswertung zugeordnet. Mit Lean 4.19.0 wurden 18 Entscheidungsfälle,
9 Widerrufsfälle, 8 Mittelfälle und 11 Alltagsfälle per Kernel-`decide`
geprüft. In jedem dieser Fälle wurde zusätzlich geprüft, dass die
Grundfassung für die ausgewertete Konstellation kein Konfliktpaar
meldet. Die Prüfsätze waren laut `#print axioms` axiomfrei.

| Prüfpunkt | Beobachtetes Verhalten |
|---|---|
| Wirkung und Ereignis | Bei G+ und LZ liegt der Wirkungsbeginn bei 10 und das Ereignis bei 15. Bei GS liegt beides bei 15. Die Leistungsfiktion in T1 beginnt bei 15, als beide vereinbarten Leistungen bewirkt sind. |
| Aufforderung und Frist | F+ und F− führen auf die Genehmigungsabhängigkeit zurück. FA0 wahrt die Empfängerregel nicht. FF stützt die Verweigerungsfiktion, FF? bleibt mit offener Vollständigkeit der Ereignisliste ohne diese Fiktion. |
| Zwischenverfügungen | GX liefert vier geschützte Verfügungen mit getrennten Modi. |
| Leistungsumfang | T1 liefert die Leistungsfiktion neben der Erklärungsnichtigkeit. TP und TV verdrängen die Fiktion jeweils mit dem Gefahrenzweig. T1052 hat nur die Nichtigkeitsfolge im betreffenden Umfang. |
| Ermächtigungsumfang | Ein isolierter Build und ein separates axiomfreies Lean-Prüfschema bestätigten die 23 X/Y-Fälle bei vorgegebener beschränkter Geschäftsfähigkeit. Der zusätzliche Kontrast mit bejahtem Gerichtsbedarf für ein einseitiges Geschäft bestätigte die unterschiedliche Reichweite der Schrankentatbestände in §§ 112 und 113 Abs. 1 Satz 2. |
| Offene Einwilligungsfrage | Nach Ergänzung der Reichweitenprüfung blieb in X? auch das Einwilligungserfordernis offen. Das zusätzliche Prüftheorem bestätigte, dass der dazugehörige Zweig weder als wirksam ausgegeben noch aufgrund belegter Verneinung geschlossen wird. |
| Vorrang | Getrennte, axiomfreie Lean-Gegenproben bestätigten die Wiedereinsetzung einer allgemeinen Folge nach Verdrängung ihrer Ausnahme, offene Ergebnisse bei einem ungestützten Vorrangzyklus und einen Konflikt bei Weglassen des Vorrangs. |

Die unabhängige Prüfung identifizierte zwei Probleme beim zeitlichen
Bezug in der ersten Fassung. Nach der Korrektur bestätigte Lean den
Gegenfall mit Kenntnissetzung nach Vornahme und vor Zurückweisung
(§ 111 Satz 3 im Grundprofil). Bei § 182 Abs. 3 bestätigte Lean die
Anknüpfung an die Vornahme des ausgewählten einseitigen Geschäfts. Eine
Beanstandung zwischen Einwilligung und Vornahme stützt die entsprechende
Unwirksamkeit nicht. Eine einschlägige Zurückweisung danach wirkt auf
das einseitige Geschäft. Der Zeitpunkt der Zustimmung bleibt als
eigenes Ereignis erhalten.

Die Nachprüfung prüft einen bezeichneten Fallbereich und die
dokumentierten Modellannahmen. Eine Prüfung durch einen fachkundigen
Juristen steht aus.
