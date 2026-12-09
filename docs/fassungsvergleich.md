# BGB-Fassungsvergleich und Verkündungsnachweise

## Zwei reale Fassungen

Der Vergleich erfasst die 36 BGB-Paragraphen der Quelleninventur. An den beiden archivierten Fassungsständen stimmen die 11 Vorschriften des Geschäftsfähigkeitsblocks einschließlich § 105a und die 37 zugeordneten Quellausschnitte überein. Unter den Anschlussnormen weichen 14 Paragraphen ab. Die Prüfung umfasst Text, Überschriften, Fußnoten und XML-Struktur, soweit sie diese Inhalte trägt. [Vergleichsbericht als JSON](../reports/fassungsvergleich.json) · [Manifest](../sources/manifest.json)

| Fassung | GiI-Erstellungsstand | Zeitpunkt der Archivsichtung laut Archivlog | Abruf in diesem Projekt |
|---|---|---|---|
| `bgb-gii-xml-20221220-213010` | `20221220213010` | 21. Dezember 2022, 04:00:59 | 9. Dezember 2026, 06:09:36 UTC |
| `bgb-gii-xml-20261202-215508` | `20261202215508` | 9. Dezember 2026, 04:01:18 | 9. Dezember 2026, 05:18:06 UTC |

Die Zeitangaben des Archivlogs haben keine ausgewiesene Zeitzone. Die XML-Dokumente sind unverändert und per SHA-256 gebunden. Der ältere Stand enthält mehrere Statusangaben zu Änderungen. Das Manifest enthält diese Angaben vollständig. Die zeitliche Anwendbarkeit eines einzelnen Paragraphen ergibt sich aus dem Gesetz und gegebenenfalls seinem Übergangsrecht. [XML 2022](../sources/originals/bgb-gii-xml-20221220-213010/BJNR001950896.xml) · [Archivlog 2022](../sources/originals/bgb-gii-xml-20221220-213010/archiv-log.md) · [XML 2026](../sources/originals/bgb-gii-xml-20261202-215508/BJNR001950896.xml)

### Auswirkungen auf die Formalisierung

| Betroffene Vorschrift | Befund im Vergleich | Bedeutung für den MVP |
|---|---|---|
| § 130 | Neuer Abs. 2 zur öffentlich beglaubigten Abschrift einer notariell beurkundeten oder öffentlich beglaubigten Willenserklärung. Die bisherigen Absätze 2 und 3 sind jetzt Absätze 3 und 4. | Der Zugangsbeleg bleibt im MVP extern. Historische Nachweise müssen die Fassung und Absatznummer nennen. Aus dem älteren Text allein lässt sich der Fall einer beglaubigten Abschrift nicht abschließend beurteilen. |
| §§ 1629, 1773, 1789, 1824 | Vertreterrollen, Bestellung und Ausschlüsse haben teilweise andere Inhalte und Fundstellen. § 1789 etwa betraf im älteren Stand die Bestellung des Vormunds. | Externe Beurteilung der Vertreterbefugnis mit den zeitlich einschlägigen Normen. Historische Verweise auf dieselbe Paragraphennummer können einen anderen Tatbestand bezeichnen. |
| §§ 1643 und 1799 | Die Elternregel verweist in der jüngeren Fassung auf §§ 1850–1854. § 1799 wechselt von den Aufgaben des Gegenvormunds zur Genehmigung von Rechtsgeschäften des Vormunds. | In den §§ 112–113 hängt die konkrete Ausnahme vom gerichtlich genehmigungsbedürftigen Geschäft ab. Fälle wie X? und XS machen den Belegbedarf sichtbar. |
| §§ 1848–1854 | Neu belegte Genehmigungstatbestände etwa für Geldanlage, Grundstücke, Erbrecht und laufende Leistungen. §§ 1849 und 1850 waren im älteren XML gemeinsam als weggefallen verzeichnet. | Die im jüngeren Stand verknüpften Genehmigungstatbestände erfordern eine eigene zeitliche Prüfung. |

`compare-versions` zeigt die Änderung vom älteren zum jüngeren Stand und listet bei jeder Änderung die verknüpften Aussagen, Regeln, Fälle und Theoreme auf. Indirekte Abhängigkeiten über die Schnittstellen zur Vertretung und zur gerichtlichen Genehmigung erscheinen unter `viaInterfaceStatements`. Die Verknüpfungen markieren fachlichen Prüfbedarf. Die Lean-Demo bindet die explizit ausgewählte Fassung von 2026 und bewertet Anschlussfragen als Eingabeprämissen. [Quellenwerkzeug](../scripts/fetch_sources.py) · [Fall X? und XS](../reports/demo.md) · [Schnittstellen](abdeckung.md)

## Verkündung, Inkrafttreten und Übergangsrecht

Die überprüften Verkündungsoriginale verbinden die Textbefunde mit konkreten Änderungsartikeln. Für § 105a sind Einfügung und Inkrafttreten am 1. August 2002 belegt. Art. 50 Nr. 4 FGG-RG belegt die Änderung der Gerichtsbezeichnungen in §§ 112–113 zum 1. September 2009. Die Änderung von § 130 Abs. 2–4 wurde am 29. Dezember 2025 wirksam. Die Vor- und Nachgeschichte der Vormundschaftsreform ist durch die verkündeten Änderungen und Art. 229 § 54 EGBGB belegt. [Verkündungsnachweise](verkuendungsnachweise.md)

## Wiederholen

```bash
python3 scripts/fetch_sources.py verify --demo reports/demo.json
python3 scripts/fetch_sources.py compare-versions
python3 scripts/fetch_sources.py compare-versions \
  bgb-gii-xml-20221220-213010 bgb-gii-xml-20261202-215508
```

Beide Vergleichsaufrufe geben dieselbe JSON-Ausgabe aus. Das Werkzeug prüft die gespeicherten Prüfsummen und Fassungsdaten der ausgewählten Originaldateien vor dem Vergleich. `bash scripts/verify.sh` erzeugt den Bericht zusammen mit den bisherigen Lean-Ausgaben erneut. [JSON-Bericht](../reports/fassungsvergleich.json)

## Direktabruf

Nach Freigabe der deutschen Quellenhosts wurden das gepinnte BGB-XML direkt abgeglichen und die einschlägigen Bundesgesetzblatt-Ausgaben unverändert archiviert. Die Prüfschritte, PDF-Fundseiten und Grenzen der historischen Quellenabdeckung stehen im Belegbericht. [Verkündungsnachweise](verkuendungsnachweise.md)
