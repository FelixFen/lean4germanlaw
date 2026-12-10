# Steuerrecht in Lean

| Gesetz | Paragraphennummern | Mit Regeltext | Statusvermerke | Ausführbare Zweige | Getestete Eingaben |
| --- | ---: | ---: | ---: | ---: | ---: |
| EStG | 248 | 221 | 27 | 235 | 3153 |
| AO | 504 | 494 | 10 | 533 | 6144 |
| UStG | 88 | 83 | 5 | 106 | 3643 |

Lean hat 46 benannte Beweise auf ihren Typ und ihre transitiven Axiomabhängigkeiten geprüft. Die Zählung löst Sammelvermerke in einzelne Nummern auf.

Jeder Zweig gibt an, welche Tatsachen eine bestimmte Rechtsfolge stützen. Ein widerlegter Zweig lässt andere Rechtsgrundlagen und Alternativen offen. Die Eingabetests prüfen die Fälle aus dem Erwartungskatalog und Kombinationen von wahren, falschen und fehlenden Tatsachen sowie Werte an den numerischen Grenzen.

[Quellenmanifest](../sources/tax/manifest.json) · [Vollständiges Inventar](steuerrecht-inventar.json) · [Fachliche Gegenproben](../sources/tax/paragraph-cases.json)

## EStG

[estg.tsv](../sources/tax/rules/estg.tsv)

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

[ao-001-180.tsv](../sources/tax/rules/ao-001-180.tsv) · [ao-181-260.tsv](../sources/tax/rules/ao-181-260.tsv) · [ao-261-415.tsv](../sources/tax/rules/ao-261-415.tsv)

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

[ustg.tsv](../sources/tax/rules/ustg.tsv)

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
