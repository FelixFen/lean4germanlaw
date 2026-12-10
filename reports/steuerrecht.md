# Steuerrecht in Lean

| Gesetz | Paragraphennummern | Mit Regeltext | Statusvermerke | Ausführbare Zweige | Getestete Eingaben |
| --- | ---: | ---: | ---: | ---: | ---: |
| EStG | 248 | 221 | 27 | 5796 | 72371 |
| AO | 504 | 494 | 10 | 3298 | 24653 |
| UStG | 88 | 83 | 5 | 1978 | 49831 |

Lean hat 50 benannte Beweise auf ihren Typ und ihre transitiven Axiomabhängigkeiten geprüft. Die Zählung löst Sammelvermerke in einzelne Nummern auf.

Jeder Zweig gibt an, welche Tatsachen eine bestimmte Rechtsfolge stützen. Ein widerlegter Zweig lässt andere Rechtsgrundlagen und Alternativen offen. Die Eingabetests prüfen die Fälle aus dem Erwartungskatalog und Kombinationen von wahren, falschen und fehlenden Tatsachen sowie Werte an den numerischen Grenzen.

[Quellenmanifest](../sources/tax/manifest.json) · [Vollständiges Inventar](steuerrecht-inventar.json) · [Fachliche Gegenproben](../sources/tax/paragraph-cases.json)

## Abdeckung nach Absätzen

Die Tabelle zählt nummerierte Absätze und die unnummerierten Normkörper als jeweils eine Einheit. Eine Fundstelle belegt den angegebenen Entscheidungszweig. Derselbe Absatz kann weitere Tatbestände, Ausnahmen und Verweisungen enthalten.

| Gesetz | Einheiten mit Regeltext | Mit zugeordnetem Zweig | Ohne zugeordneten Zweig | Weggefallene Absätze innerhalb aktiver Paragraphen |
| --- | ---: | ---: | ---: | ---: |
| EStG | 991 | 991 | 0 | 41 |
| AO | 1425 | 1425 | 0 | 4 |
| UStG | 446 | 446 | 0 | 7 |

Das JSON-Inventar führt für jeden Absatz die zugehörigen Regelnummern auf. `python3 scripts/tax_provisions.py ustg 19 --absatz 3` zeigt den Wortlaut mit Gliederung und den zugeordneten Bedingungen und Rechtsfolgen.

### Fundstellen innerhalb der Absätze

| Gesetz | Textpassagen | Mit eindeutigem Direktzitat | Aktive Listenelemente | Davon mit Regelbeleg | Passagen mit ausdrücklicher Ausnahmesprache | Davon mit Direktzitat |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| EStG | 5843 | 5121 | 1503 | 1503 | 625 | 625 |
| AO | 2741 | 2536 | 1179 | 1179 | 388 | 388 |
| UStG | 1259 | 1183 | 735 | 735 | 194 | 194 |

Eine Passage ist ein Textstück des XML mit derselben Satzmarke und Gliederung, beispielsweise ein Buchstabe oder eine Tabellenzelle. Ein Direktzitat verknüpft einen Ausschnitt eindeutig mit einer ausführbaren Regel. Eine Regel kann mehrere Voraussetzungen zusammen behandeln. Ein aktives Listenelement zählt einzeln, auch bei wiederholter Nummerierung. Sein Regelbeleg kann in einem untergeordneten Buchstaben stehen. Der Suchfilter für Ausnahmesprache erfasst unter anderem „es sei denn“ und „gilt nicht“. Sonderfälle können auch ohne solche Wörter formuliert sein. Aus diesen Zahlen lässt sich keine vollständige semantische Abdeckung ableiten.

## EStG

[estg.tsv](../sources/tax/rules/estg.tsv) · [estg-tabellen.tsv](../sources/tax/rules/estg-tabellen.tsv) · [estg-anwendung.tsv](../sources/tax/rules/estg-anwendung.tsv) · [estg-kindergeld-zulagen.tsv](../sources/tax/rules/estg-kindergeld-zulagen.tsv) · [estg-26-61.tsv](../sources/tax/rules/estg-26-61.tsv) · [estg-anlagen.tsv](../sources/tax/rules/estg-anlagen.tsv) · [estg-44b-50j.tsv](../sources/tax/rules/estg-44b-50j.tsv) · [estg-51.tsv](../sources/tax/rules/estg-51.tsv)

Zusätzliche vertiefte Paketfälle mit Quellen, Voraussetzungen und Beweisen. [Quellenakte](../sources/tax/estg.json)

| Fall | Sachverhalt | Gestützt | Widerlegt | Offen |
| --- | --- | ---: | ---: | ---: |
| `estg-wohnsitz` | Eine natürliche Person hat einen Wohnsitz im Inland. | 1 | 0 | 0 |
| `estg-aufenthalt` | Nur der gewöhnliche Aufenthalt liegt im Inland. | 1 | 0 | 0 |
| `estg-ausland` | Beide Inlandsmerkmale sind widerlegt. Geprüft wird § 1 Abs. 1 Satz 1. | 0 | 1 | 0 |
| `estg-aufenthalt-offen` | Ein Wohnsitz fehlt. Der gewöhnliche Aufenthalt ist ungeklärt. | 0 | 0 | 1 |
| `estg-koerperschaft` | Eine Körperschaft ist keine natürliche Person. | 0 | 1 | 0 |
| `estg-ao-ab-beginn` | Eine natürliche Person arbeitet sechs Monate und einen Tag an wechselnden Orten in Deutschland. Geprüft wird rückblickend der erste Tag des Inlandsaufenthalts. | 1 | 0 | 0 |
| `estg-ao-wohnung-offen` | Eine natürliche Person hat am Stichtag eine Wohnung in Bonn inne. Ihre weitere Nutzung ist offen. Der spätere Dienstaufenthalt beginnt erst nach dem Stichtag. | 0 | 0 | 1 |
| `estg-landwirtschaft` | Landwirtschaftliche Einkünfte während unbeschränkter Steuerpflicht. | 2 | 0 | 0 |
| `estg-gewerbe` | Inländische gewerbliche Einkünfte während beschränkter Steuerpflicht. | 2 | 0 | 0 |
| `estg-selbstaendig` | Ausländische Einkünfte aus selbständiger Arbeit während beschränkter Steuerpflicht. | 1 | 1 | 0 |
| `estg-arbeitslohn` | Arbeitslohn während beschränkter Steuerpflicht. Die Inlandszuordnung ist offen. | 1 | 0 | 1 |
| `estg-kapital` | Kapitalerträge während unbeschränkter Steuerpflicht. Der Kostenabzug richtet sich gesondert nach § 2 Abs. 2 Satz 2. | 2 | 0 | 0 |
| `estg-vermietung` | Eine Vermieterin erzielt während unbeschränkter Steuerpflicht ausländische Mieteinkünfte. | 2 | 0 | 0 |
| `estg-sonstige` | Während unbeschränkter Steuerpflicht werden Einkünfte im Sinne des § 22 erzielt. | 2 | 0 | 0 |
| `estg-sonstige-offen` | Ein Zufluss ist belegt. Seine Zuordnung zu § 22 ist offen. | 0 | 0 | 2 |

## AO

[ao-001-180.tsv](../sources/tax/rules/ao-001-180.tsv) · [ao-181-260.tsv](../sources/tax/rules/ao-181-260.tsv) · [ao-261-415.tsv](../sources/tax/rules/ao-261-415.tsv) · [ao-mustersatzung.tsv](../sources/tax/rules/ao-mustersatzung.tsv) · [ao-weitere-1-180.tsv](../sources/tax/rules/ao-weitere-1-180.tsv) · [ao-weitere-181-415.tsv](../sources/tax/rules/ao-weitere-181-415.tsv)

Zusätzliche vertiefte Paketfälle mit Quellen, Voraussetzungen und Beweisen. [Quellenakte](../sources/tax/ao.json)

| Fall | Sachverhalt | Gestützt | Widerlegt | Offen |
| --- | --- | ---: | ---: | ---: |
| `ao-wohnung` | Innegehabte Wohnung, auf Dauer zur eigenen Nutzung beibehalten. | 1 | 0 | 0 |
| `ao-keine-wohnung` | Die Person hat an diesem Ort keine Wohnung inne. | 0 | 1 | 0 |
| `ao-wohnung-offen` | Bei innegehabter Wohnung ist die weitere Nutzung ungeklärt. | 0 | 0 | 1 |
| `ao-sechs-monate` | Dienstaufenthalt von genau sechs Monaten. | 0 | 3 | 0 |
| `ao-kurz-unterbrochen` | Sechs Monate und ein Tag mit nur kurzfristiger Unterbrechung. | 1 | 2 | 0 |
| `ao-getrennte-aufenthalte` | Zwei getrennte Dienstaufenthalte, nur die Gesamtspanne überschreitet sechs Monate. | 0 | 3 | 0 |
| `ao-besuch-ein-jahr` | Genau ein Jahr zu Besuch. Die Umstände belegen eigenständig einen gewöhnlichen Aufenthalt. | 2 | 1 | 0 |
| `ao-besuch-ueber-ein-jahr` | Privatbesuch von einem Jahr und einem Tag. | 1 | 2 | 0 |
| `ao-zweck-offen` | Nach gut sechs Monaten bleibt der ausschließliche private Zweck offen. | 0 | 1 | 2 |
| `ao-ausland` | Siebenmonatiger dienstlicher Aufenthalt außerhalb des Geltungsbereichs. | 0 | 3 | 0 |
| `ao-dauer-offen` | Die Umstände belegen einen gewöhnlichen Aufenthalt, die Dauer steht noch nicht fest. | 1 | 1 | 1 |

## UStG

[ustg.tsv](../sources/tax/rules/ustg.tsv) · [ustg-einzelfaelle.tsv](../sources/tax/rules/ustg-einzelfaelle.tsv) · [ustg-1-14c.tsv](../sources/tax/rules/ustg-1-14c.tsv)

Zusätzliche vertiefte Paketfälle mit Quellen, Voraussetzungen und Beweisen. [Quellenakte](../sources/tax/ustg.json)

| Fall | Sachverhalt | Gestützt | Widerlegt | Offen |
| --- | --- | ---: | ---: | ---: |
| `ustg-verkauf` | Ein Händler verkauft und übergibt eine Ware im Inland gegen Entgelt. | 4 | 1 | 0 |
| `ustg-beratung` | Eine selbstständige Beraterin berät nachhaltig gegen Honorar zum Selbstkostenpreis. | 4 | 1 | 0 |
| `ustg-privatverkauf` | Eine Einzelhändlerin verkauft ihr privates Fahrrad außerhalb ihres Unternehmens. | 3 | 2 | 0 |
| `ustg-weisungsgebunden` | Ein weisungsgebundener Arbeitnehmer erbringt eine Arbeitsleistung. | 1 | 4 | 0 |
| `ustg-leistungsort-offen` | Bei einer Beratung ist der steuerrechtliche Leistungsort ungeklärt. | 3 | 1 | 1 |
| `ustg-einordnung-offen` | Eine Leistung steht fest. Ob Verfügungsmacht verschafft wurde, ist streitig. | 3 | 0 | 2 |
| `ustg-anordnung` | Der Händler überträgt die Ware gegen Entgelt aufgrund behördlicher Anordnung. | 4 | 1 | 0 |
| `ustg-ausfuehrungsfiktion` | Die Ausführung gilt im Sachverhalt kraft besonderer gesetzlicher Vorschrift als erfolgt. | 4 | 1 | 0 |
