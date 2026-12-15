# Modellierungsstand der DSGVO-Normpakete

Die Quellenprüfung bindet jede Paketaussage an `dsgvo-oj-l119-fmx4-20160504` (ABl. L 119 vom 4.5.2016, S. 1, ber. ABl. L 314 vom 22.11.2016, S. 72) und an ihren Textausschnitt in der archivierten FMX4-Datei (Publications Office, Cellar DOC_2 zu JOL_2016_119_R_0001.DEU.fmx4). Absatz, Nummer und Buchstabe bezeichnen die Fundstelle im Artikel.
[Quellenmanifest](../sources/dsgvo-manifest.json) · [Maschinenlesbarer Bericht](dsgvo-pakete.json) · [Vollständige Fallbelege als JSON-Archiv](dsgvo-pakete-faelle.json.gz)

Die Normpakete enthalten 108 modellierte Aussagen. Der Prämissenstatus ist 26 Aussagen zugeordnet. Offen sind 0. Die JSON-Verknüpfungen zu auditierten Theoremen beziehen sich auf die dem Fall zugeordneten Aussagen.

| Paket | Artikel | Modelliert | Prämisse | Offen |
|---|---|---:|---:|---:|
| consent-special-categories | Art. 7 | 6 | 1 | 0 |
| consent-special-categories | Art. 9 | 12 | 2 | 0 |

### Modellgrenzen consent-special-categories

- Nachweisbarkeit, Abgrenzbarkeit, Freiwilligkeit, Einfachheit des Widerrufs und die Voraussetzungen der Ausnahmen sind Evidence-Eingaben; ihre Prüfung im Einzelfall ist nicht modelliert.
- Das Zeitmodell vergleicht nur Tick-Zeitpunkte von Erteilung, Widerruf und Verarbeitung; Löschung, Speicherung nach Widerruf, Informationspflichten und die Erforderlichkeit der Verarbeitung für den Vertrag sind nicht modelliert.
- Die tatbestandlichen Voraussetzungen innerhalb des Art. 9 Abs. 2 lit. a-j (insbesondere Erforderlichkeit, Garantien und Rechtsgrundlagen des Unions- oder Mitgliedstaatenrechts) sind nicht geprüft; modelliert sind nur die Ausnahmestruktur, die Hebungsbedingung in lit. a und das Berufsgeheimnis nach Abs. 3 als Eingaben.
- Art. 7 Abs. 2 Satz 2, Art. 9 Abs. 2 Einleitung und Art. 9 Abs. 4 sind nur Prämissen; mitgliedstaatliches Zusatzrecht und die §§ 22 ff. BDSG sind nicht Teil des Pakets.
- Die Definitionen des Art. 4 DSGVO (u. a. Einwilligung Nr. 11 und besondere Kategorien Nr. 13-15) sowie Folgen für Verantwortliche und Auftragsverarbeiter sind nicht modelliert.
| definitions | Art. 4 | 8 | 0 | 0 |

### Modellgrenzen definitions

- Identifizierbarkeit, Gesundheitsbezug, Zuordenbarkeit ohne Zusatzinformationen, gesonderte Aufbewahrung und technische und organisatorische Maßnahmen sind Evidence-Eingaben; eine eigenständige Bewertung der Identifizierbarkeit nach den Umständen des Einzelfalls ist nicht modelliert.
- Die Vorgangs- und Folgenlisten sind geschlossene String-Listen der in Art. 4 Nr. 2 und Nr. 12 aufgezählten Vorgänge und Folgen; Synonyme und nicht aufgeführte Formen werden nicht erkannt.
- Nicht modelliert sind die übrigen Begriffsbestimmungen des Art. 4 (Nr. 3, 4, 6, 9, 10, 13, 14, 16 bis 26), gemeinsame Verantwortlichkeit und Auftragsverarbeitung im Detail (Art. 26, 28), Einwilligungsvoraussetzungen und Widerruf (Art. 7) sowie Meldungen bei Verletzungen des Schutzes personenbezogener Daten (Art. 33, 34).
- Die Berichtigung ABl. L 314 vom 22.11.2016, S. 72, ist nicht Teil der archivierten FMX4-Manifestation und wird in diesem Paket nicht berücksichtigt.
| erasure-objection | Art. 17 | 10 | 4 | 0 |
| erasure-objection | Art. 21 | 6 | 0 | 0 |

### Modellgrenzen erasure-objection

- Ob ein Löschgrund vorliegt (Nicht-mehr-Notwendigkeit, Unrechtmäßigkeit, fehlende anderweitige Rechtsgrundlage), ob Gründe aus der besonderen Situation vorliegen und ob zwingende Gründe überwiegen, sind Evidence-Eingaben; eine eigenständige Bewertung dieser offenen Tatbestandsmerkmale ist nicht modelliert.
- Die Bool-Eingaben basisIsEOrF, directMarketingPurpose und scientificResearchPurpose sind grobe Klassifikationen; Profiling nach Art. 21 Abs. 1 und 2, die Ausübung über automatisierte Verfahren nach Art. 21 Abs. 5 und die Detailvoraussetzungen der Art. 8 und 9 sind nicht modelliert.
- Zu Art. 17 Abs. 2 werden Angemessenheit, verfügbare Technologie und Implementierungskosten nicht bewertet; der Branch setzt nur öffentlich gemachte Daten und eine geschuldete Löschung voraus und modelliert keine Auswahl der zu informierenden Verantwortlichen.
- Nicht modelliert sind die Einschränkung der Verarbeitung (Art. 18), Mitteilungspflichten (Art. 19), Berichtigung (Art. 16), konkrete Fristen für ‚unverzüglich‘, Rechtsbehelfe und die Durchsetzung gegenüber Verantwortlichen.
- Die Berichtigung ABl. L 314 vom 22.11.2016, S. 72, ist nicht Teil der archivierten FMX4-Manifestation und wird in diesem Paket nicht berücksichtigt.
| information-access | Art. 12 | 7 | 1 | 0 |
| information-access | Art. 13 | 7 | 0 | 0 |
| information-access | Art. 14 | 3 | 1 | 0 |
| information-access | Art. 15 | 8 | 2 | 0 |

### Modellgrenzen information-access

- Fristmodell als explizite Vereinfachung, kein Kalenderrecht: ein Monat wird als 30 Ticks (Nat) gerechnet, eine Verlängerung um zwei Monate als höchstens weitere 60 Ticks bis insgesamt 90 Ticks; konkrete Kalenderdaten, Wochenenden, Feiertage, Monatsenden und die Berechnung des Fristbeginns werden nicht modelliert.
- Alle Evidence- und Bool-Felder sind festgestellte Eingaben: Komplexität oder Vielzahl der Anträge, offenkundig unbegründeter oder exzessiver Charakter, die Erteilung einzelner Kataloginformationen und die einschlägigen Verarbeitungsgrundlagen werden als Prämissen des Falls eingegeben und inhaltlich nicht geprüft.
- Nicht als Guards modelliert sind unter anderem Art. 12 Abs. 2 und Abs. 6 bis 8, Art. 13 Abs. 1 lit. b, e und f, Abs. 2 lit. a, e und f sowie Abs. 3 und 4, Art. 14 Abs. 1 lit. a bis c, e und f, Abs. 2 lit. a bis e und g, Abs. 3 lit. b und c, Abs. 4 und Abs. 5 lit. b bis d sowie Art. 15 Abs. 2, Abs. 3 Satz 1 und 3 und Abs. 4.
- Die Aussagen zu Art. 12 Abs. 5 Satz 1 (Unentgeltlichkeit), Art. 14 Abs. 5 lit. a (bereits verfügbare Informationen), Art. 15 Abs. 1 lit. h (automatisierte Entscheidungsfindung) und Art. 15 Abs. 3 Satz 2 (Entgelt für weitere Kopien) sind nur Prämissen ohne eigenen Guard; insbesondere steuert Art. 14 Abs. 5 lit. a den Notice14-Guard nicht als Ausnahme.
- Die Berichtigung ABl. L 314 vom 22.11.2016, S. 72 ist nicht Teil der archivierten FMX4-Manifestation dieses Normenstands und wird daher nicht modelliert.
| principles-lawfulness | Art. 5 | 7 | 0 | 0 |
| principles-lawfulness | Art. 6 | 9 | 9 | 0 |

### Modellgrenzen principles-lawfulness

- Alle Tatbestandsmerkmale sind Evidence-Eingaben; die Wirksamkeit einer Einwilligung (Art. 7), besondere Kategorien (Art. 9), Informationspflichten und Betroffenenrechte sowie konkrete technische und organisatorische Maßnahmen (Art. 24, 25, 32) sind nicht modelliert.
- Art. 6 Abs. 2 (Öffnungsklausel) und Art. 6 Abs. 3 (Rechtsgrundlage aus Unionsrecht oder mitgliedstaatlichem Recht) sind nur als Prämissen inventarisiert; Kapitel IX und die Rechtsgrundlagen im Einzelnen sind nicht modelliert.
- Die Kompatibilitätsprüfung nach Art. 6 Abs. 4 ist wegen des Wortlauts unter anderem nicht abschließend; Gewichtung der Faktoren, Schwelle der Vereinbarkeit und die Voraussetzungen des Eingangstatbestands (Einwilligung oder Rechtsvorschrift mit Art. 23-Abs. 1-Zielen) sind nicht hergeleitet.
- Die Ausnahmen für Archiv-, Forschungs- und Statistikzwecke in Art. 5 Abs. 1 lit. b und e unter Art. 89 Abs. 1 sind nicht modelliert; die Verantwortlicheneigenschaft nach Art. 4 Nr. 7 ist Eingabe.
- Die Berichtigung ABl. L 314 vom 22.11.2016, S. 72 ist nicht Teil der archivierten FMX4-Manifestation und daher nicht modelliert.
| security-breach-dpia | Art. 25 | 3 | 1 | 0 |
| security-breach-dpia | Art. 32 | 6 | 0 | 0 |
| security-breach-dpia | Art. 33 | 6 | 3 | 0 |
| security-breach-dpia | Art. 34 | 4 | 0 | 0 |
| security-breach-dpia | Art. 35 | 6 | 2 | 0 |

### Modellgrenzen security-breach-dpia

- Risikoeinschätzungen, TOMs, Datenschutzvoreinstellungen und DPIA-Trigger sind als Evidence eingegebene Feststellungen; ob sie im Einzelfall zutreffen und ob Maßnahmen angemessen sind, wird nicht bewertet.
- Art. 25 Abs. 3, Art. 33 Abs. 3 lit. b und d, Art. 33 Abs. 5 und Art. 35 Abs. 7 lit. a und d sind nur Prämissen und nicht als Regeln modelliert; die Inhalte nach Art. 33 Abs. 3 lit. a und c sind nur als bereitgestellte Beschreibungen modelliert.
- Die 72-Stunden-Frist wird in abstrakten Tick-Einheiten ab Kenntnis gerechnet; Zeiträume, die einzelfallbezogene Unverzüglichkeit und die Schwellen für Risiko, hohes Risiko und unverhältnismäßigen Aufwand sind nicht operationalisiert.
- Nicht inventarisiert sind u. a. Art. 32 Abs. 2 und 3, Art. 33 Abs. 4, Art. 34 Abs. 2 und 4 sowie Art. 35 Abs. 2, Abs. 4 bis 6 und Abs. 8 bis 11; Verweisnormen wie Art. 40, 42 und 51 werden nicht modelliert.
- Die Ausnahme in Art. 32 Abs. 4 für gesetzlich verpflichtete Personen und die öffentliche Bekanntmachung nach Art. 34 Abs. 3 lit. c sind nicht als eigene Guards modelliert.
