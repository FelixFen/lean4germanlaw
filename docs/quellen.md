# Quellen und Fassungen

Der Fassungsvergleich enthält zwei unveränderte BGB-XML-Bestände. Die geprüften Verkündungsoriginale und Textbelege zum Inkrafttreten und Übergangsrecht sind gesondert dokumentiert. [Fassungsvergleich](fassungsvergleich.md) · [Verkündungsnachweise](verkuendungsnachweise.md)

## Verwendeter Normenstand

`bgb-gii-xml-20261202-215508` bezeichnet das gespeicherte BGB-XML mit der GiI-Dokumentkennung `BJNR001950896` und dem Attribut `builddate="20261202215508"`. Das XML liegt unverändert vor. Der Abruf erfolgte am 9. Dezember 2026 um 05:18:06 UTC aus der revisionsgebundenen öffentlichen Archivkopie. Der Archiveintrag `2026-12-09T04:01:18` hat keine ausgewiesene Zeitzone. Der SHA-256-Wert des XML lautet `a23b44376676f54567a3e219d5c188b3fdcb7b5acc1408a43cdfcff4a7fe503c`. [XML-Original](../sources/originals/bgb-gii-xml-20261202-215508/BJNR001950896.xml) · [Manifest](../sources/manifest.json) · [Abruf-URL](https://raw.githubusercontent.com/QuantLaw/gesetze-im-internet/72ad895b8df33128a010d7944a254a636f4a2320/data/items/bgb/BJNR001950896.xml)

Das archivierte staatliche Inhaltsverzeichnis führt für das BGB `http://www.gesetze-im-internet.de/bgb/xml.zip` an. Die dokumentierte Archivroutine lädt das ZIP und entpackt die XML-Datei ohne Textumwandlung. Der direkte HTTPS-Abruf vom 9. Dezember 2026 ergab nach Freigabe des Hosts eine bytegleiche XML-Datei. Das unveränderte ZIP wird als weiterer Quellbeleg geprüft. [GiI-Inhaltsverzeichnis](../sources/originals/bgb-gii-xml-20261202-215508/gii-toc.xml) · [Direktes GiI-ZIP](../sources/originals/gii-bgb-direkt-20261209/gii-bgb.zip) · [Archivroutine als Quellnachweis](../sources/originals/bgb-gii-xml-20261202-215508/archiv-extraktion-quellnachweis.txt)

Ein archivierter Seitenabzug von Gesetze im Internet belegt die Selbsteinordnung des Anbieters „Die im Internet abrufbaren Gesetzestexte sind nicht die amtliche Fassung.“ Der Abzug liegt in einer öffentlichen Revision vom 6. Juni 2021. Seine Angaben zur damaligen Papierverkündung sind historisch. [Archivierter Seitenabzug](../sources/originals/gii-provider-page-archive-2021/startseite.txt) · [GiI-Anbieterhinweise](https://www.gesetze-im-internet.de/hinweise.html)

Der GiI-Anbieterstand für das Gesamtgesetz lautet im gespeicherten XML „zuletzt geändert durch Art. 1 G v. 30.11.2026 I Nr. 361“. Das XML nennt außerdem die Neubekanntmachung vom 2. Januar 2002 und die Fundstellen RGBl. 1896 S. 195 sowie BGBl. I 2002 S. 42, 2909 und 2003 S. 738. Diese Angaben stehen in den Metadaten des ersten `norm`-Elements. Abrufzeit, XML-Erstellungsstand, Ausfertigung, Verkündung und Inkrafttreten werden getrennt geführt. Einzelne Änderungsdaten und Übergangsregeln stehen im Quellenmanifest. Die zeitliche Auswahl eines Normenstands für einen konkreten Sachverhalt bleibt eine Prämisse. [XML-Original](../sources/originals/bgb-gii-xml-20261202-215508/BJNR001950896.xml)

Das archivierte Verkündungsdigitalisat belegt die Einfügung von § 105a am 1. August 2002. Weitere Originale tragen die ausgewiesenen Änderungsbefunde. Das Projekt führt Ausfertigung, Verkündung und Inkrafttreten getrennt. Ergänzende amtliche DIP-Angaben stehen weiterhin im Manifest. [Verkündungsnachweise](verkuendungsnachweise.md) · [BGBl. I 2002 Nr. 53 S. 2850](../sources/originals/bgbl-2002-i-53-s2850/bgbl102s2850.pdf)

## Zuordnung

`sources/manifest.json` enthält Dokumentkennungen, Fundstellen, die Absatz-, Satz- und Nummernangaben sowie gekennzeichnete Quellausschnitte. Zusammengehörige Alternativen innerhalb eines Satzes sind getrennt zugeordnet, etwa Empfänger und Unwirksamwerden früherer Erklärungen in § 108 Abs. 2 Satz 1 oder die Kenntnisbeschränkungen in § 109 Abs. 2. `formalizationLinks` verbindet die Aussage-IDs mit Regeln, Prämissen, Vorrangkanten, Beispielen und einschlägigen Lean-Prüfungen. Satzgrenzen und die Zuordnung zu Einzelaussagen wurden redaktionell geprüft. Die Offline-Prüfung prüft Dateihashes, XML-Stand, Dokumentkennungen, Katalogbezug, Abschnittshashes und das Vorkommen der markierten Zitate im angegebenen Absatz beziehungsweise der angegebenen Nummer. [Manifest](../sources/manifest.json) · [Quellenprüfung](../scripts/fetch_sources.py)

| Fundstellen | Rolle der Quellen im MVP |
|---|---|
| §§ 104 bis 113 einschließlich § 105a | Erfasster Normenblock mit Einzelaussagen |
| § 2 | Volljährigkeit ab vollendetem 18. Lebensjahr |
| §§ 182 bis 184 | Empfänger, Form und Verweisung auf § 111, Einwilligung und ihr Widerruf, Genehmigung und Rückwirkung. § 184 Abs. 2 betrifft geschützte Verfügungen |
| §§ 130 und 131 | Zugang und Wirksamwerden als Schnittstelle. Der gespeicherte Wortlaut des § 130 enthält in Abs. 2 die Regel zur öffentlich beglaubigten Abschrift, in Abs. 3 Tod und spätere Geschäftsunfähigkeit, in Abs. 4 die Behörde |
| §§ 186 bis 188 und § 193 | Gesetzliche Zeitrechnung und möglicher Werktagswechsel bei Fristende. Das vollendete Lebensalter und das rechtlich bestimmte Fristende werden bei externer Zeitberechnung vorgegeben |
| § 121 Abs. 1 Satz 1 | Gesetzliche Umschreibung „ohne schuldhaftes Zögern (unverzüglich)“ im Anfechtungsrecht. Die konkrete Beurteilung zu § 111 bleibt eine Fallprämisse |
| §§ 1626, 1629, 1773, 1789, 1824 | Externe Bestimmung, wer gesetzlich vertreten darf, einschließlich Eltern, Vormund und Vertretungsausschluss |
| §§ 1643 und 1850 bis 1854 | Externe Bestimmung, ob im Elternfall eine Genehmigung des Familiengerichts erforderlich ist |
| §§ 1799 und 1848 bis 1854 | Externe Bestimmung des Genehmigungsbedarfs im Vormundschaftsfall |

§ 186 verweist auf §§ 187 bis 193. §§ 189 bis 192 betreffen besondere Monats- und Jahresangaben, Fristverlängerung, zusammenrechenbare Zeiträume und Monatsangaben. Diese Zweige werden in der Demo mit vorgegebenem Ablauf einer Zweiwochenfrist nicht gesondert beurteilt. Die Erteilung und Wirkung einer familiengerichtlichen Genehmigung in den Bestimmungen zur Vermögenssorge folgen weiteren Regeln in §§ 1644 und 1800 sowie deren Verweisungen auf §§ 1855 bis 1858. Auch Befreiungen nach § 1801 beziehungsweise der Verweisung auf § 1860 können den extern festzustellenden Genehmigungsbedarf beeinflussen. [GiI-XML](../sources/originals/bgb-gii-xml-20261202-215508/BJNR001950896.xml)

Bei der gerichtlichen Ausnahme erfasst § 112 Abs. 1 Satz 2 Rechtsgeschäfte, § 113 Abs. 1 Satz 2 Verträge. Die Zweifelsregel des § 113 Abs. 4 bezieht sich auf das Eingehen von Verhältnissen derselben Art. § 184 Abs. 2 lässt den Schutz bestimmter vor Genehmigung erfolgter Verfügungen bestehen. Diese Unterschiede wirken sich auf den Umfang der geprüften Aussage aus. [GiI-XML](../sources/originals/bgb-gii-xml-20261202-215508/BJNR001950896.xml)

In § 108 Abs. 2 gelten der besondere Empfänger für Genehmigung und Verweigerung, das Unwirksamwerden einer früheren Erklärung gegenüber dem Minderjährigen und die Frist ab dem Empfang der Aufforderung. Die allgemeine Empfängerregel des § 182 Abs. 1 gilt für beide Teile. § 183 behandelt den Widerruf der Einwilligung, § 109 den Widerruf des anderen Teils beim Vertrag. § 110 verlangt die vertragsmäßige Leistung des Minderjährigen. § 105a bezieht auch die Gegenleistung ein, soweit sie vereinbart ist. [GiI-XML](../sources/originals/bgb-gii-xml-20261202-215508/BJNR001950896.xml)

## Offline-Prüfung und spätere Aufnahme

Normpakete können amtliche Bundesgesetzblatt-Belege unter `promulgationSources` führen. Der Gesamtlauf prüft PDF- und Texthashes, Ausfertigungs- und Verkündungsdatum auf der ersten Seite, Fundstellenseiten und die Zuordnung der Textausschnitte zu den einzelnen BGB-Aussagen. Ausfertigung, Verkündung und zeitliche Zuordnung sind gesonderte Angaben. Mit `python3 scripts/verify_packages.py verify-promulgation-extracts` lässt sich der gespeicherte Text zusätzlich mit `pdftotext` aus dem Original reproduzieren. [Paketprüfer](../scripts/verify_packages.py)

Ein Normpaket kann amtlich im Bundesgesetzblatt veröffentlichte Entscheidungsformeln unter `decisionReferences` einzelnen Aussagen zuordnen. Die Prüfung verfolgt jeden Verweis bis zur archivierten PDF-Seite und kontrolliert die Hashes, Gericht, Aktenzeichen, Entscheidungsdatum, Veröffentlichungsdatum und die zitierten Textstellen. Der Paketbericht gibt auch die dokumentierte zeitliche Wirkung des Tenors aus. Die Gründe für eine Entscheidung können durch eine eigene Quelle ergänzt werden. [Quellenmanifest](../sources/manifest.json) · [Paketprüfer](../scripts/verify_packages.py)

```bash
python3 scripts/fetch_sources.py verify
python3 scripts/fetch_sources.py verify --demo reports/demo.json
python3 scripts/fetch_sources.py verify --reextract-pdf
python3 scripts/fetch_sources.py compare-versions
python3 scripts/fetch_sources.py compare /pfad/zur/BJNR001950896.xml
python3 scripts/fetch_sources.py capture /pfad/zu/neuen-fassungen
```

`verify` verwendet die gepinnten Dateien des Projekts. `compare` gibt JSON für die im Manifest bezeichneten Paragraphen aus. Ein geänderter Text, eine geänderte Fußnote oder ein fehlender Paragraph führt für die betroffenen Fundstellen zu `review_required`. Der Vergleich markiert vorsorglich sämtliche zugeordneten Aussagen eines geänderten Paragraphen und nennt die verknüpften Regeln, Beispiele und Beweise. `capture` benötigt Netzwerkzugriff auf GiI und schreibt ZIP, unveränderte XML-Datei, URL, Abrufzeit, Prüfsummen und Änderungsbericht in ein neues Fassungsverzeichnis. Der nächste Bearbeitungsschritt ist die fachliche Prüfung der markierten Regeln und ihrer ausgelegten Bedeutung vor Auswahl des neuen Normenstands. [Quellenwerkzeug](../scripts/fetch_sources.py)

Die Offline-Prüfung der ersten Etappe hat mit Python 3.12.14 sieben Archivdateien, 36 erfasste BGB-Paragraphen und 66 markierte Quellausschnitte bestätigt. Die Zusatzprüfung `--demo` hat die referenzierte Quellenfassung, den Regelkatalog und 100 zugeordnete Beispielfälle gegen die Lean-JSON-Ausgabe abgeglichen. Der Selbstvergleich meldete keine Abweichungen. In einer temporären Kopie markierte eine fiktive Wortlautänderung in § 105a sämtliche drei zugeordneten Aussagen. Ein Aufruf mit lokaler ZIP-Testantwort bestätigte die Bytegleichheit beider Archivdateien und den Fehler bei versuchter zweiter Anlage desselben Fassungsverzeichnisses. Der damalige Live-Aufruf von `capture` endete an der Proxy-Verbindung mit HTTP 403. Nach der Freigabe war der direkte GiI-Abruf erfolgreich. [Quellenwerkzeug](../scripts/fetch_sources.py)
