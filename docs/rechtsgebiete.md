# Ausbau nach Rechtsgebieten

Diese Übersicht ordnet 130 Einträge zwölf Arbeitsgebieten zu. Sie ergänzt die [Ausbaureihenfolge](ausbau.md) um konkrete Einstiegspunkte. In den Issues stehen die vollständigen Bezeichnungen, Anschlussfragen und Vorschläge für ein erstes Normpaket.

## Arbeitsgebiete

| Rechtsgebiet | Rechtsakte | Planung |
| --- | --- | --- |
| Grundlagen | BGB, EGBGB, AGG | [#16](https://github.com/lukaskawerau/lean4germanlaw/issues/16) · AGG-Pilot (6 Pakete) |
| Handels- und Gesellschaftsrecht | HGB, GmbHG, AktG, GenG, PartGG, UmwG, MitbestG, DrittelbG, SEAG, SEBG, PublG, WG, ScheckG | [#17](https://github.com/lukaskawerau/lean4germanlaw/issues/17) · GmbHG-Pilot (7 Pakete) |
| Schuldrecht, Vertragsrecht und Verbraucherschutz | VVG, ProdHaftG, HaftPflG, UKlaG, VDuG, VSBG, FernUSG, WBVG, RDG, StVG, AMG, UmweltHG | [#18](https://github.com/lukaskawerau/lean4germanlaw/issues/18) · ProdHaftG-Pilot (5 Pakete) |
| Sachenrecht und Immobilienrecht | WEG, GBO, ErbbauRG, ZVG, SachenRBerG, SchuldRAnpG, SchRG, LuftFzgG, WoFlV, BetrKV, HeizkostenV | [#19](https://github.com/lukaskawerau/lean4germanlaw/issues/19) · WEG-Pilot (6 Pakete) |
| Familien- und Erbrecht | LPartG, VersAusglG, GewSchG, AdVermiG, AdWirkG, SBGG, PStG, IntFamRVG, AUG, IntErbRVG | [#20](https://github.com/lukaskawerau/lean4germanlaw/issues/20) · GewSchG-Pilot (6 Pakete) |
| Arbeitsrecht | KSchG, TzBfG, BUrlG, EFZG, MiLoG, ArbZG, ArbSchG, BetrVG, TVG, AÜG, MuSchG, BEEG, BBiG, NachwG, JArbSchG, EntgTranspG, BetrAVG, PflegeZG, FPfZG, AEntG | [#21](https://github.com/lukaskawerau/lean4germanlaw/issues/21) · KSchG-Pilot (6 Pakete) |
| Geistiges Eigentum und Wettbewerbsrecht | UrhG, UrhDaG, PatG, GebrMG, MarkenG, DesignG, GeschGehG, UWG, GWB, ArbNErfG, SortSchG, KunstUrhG, HalblSchG | [#22](https://github.com/lukaskawerau/lean4germanlaw/issues/22) · UWG-Pilot (7 Pakete) |
| Bank- und Kapitalmarktrecht | KWG, WpHG, WpPG, KAGB, ZAG, VermAnlG, SchVG, DepotG, PfandBG, eWpG | [#23](https://github.com/lukaskawerau/lean4germanlaw/issues/23) · ZAG-Pilot (6 Pakete) |
| Insolvenz- und Restrukturierungsrecht | InsO, StaRUG, AnfG, InsVV | [#24](https://github.com/lukaskawerau/lean4germanlaw/issues/24) · InsO-Pilot (6 Pakete) |
| Zivilprozess- und Verfahrensrecht | ZPO, GVG, FamFG, ArbGG, GKG, GNotKG, RVG, BeurkG, BNotO, BRAO, BerHG, MediationsG, JVEG | [#25](https://github.com/lukaskawerau/lean4germanlaw/issues/25) · ZPO-Pilot (8 Pakete) |
| Europäisches und internationales Privatrecht | Rom-I-VO, Rom-II-VO, Rom-III-VO, Brüssel-Ia-VO, Brüssel-IIb-VO, EuErbVO, EuInsVO, EuGüVO, EuPartVO, CISG, DSGVO, Data Act | [#26](https://github.com/lukaskawerau/lean4germanlaw/issues/26) · DSGVO-Pilot (6 Pakete) |
| Weitere rechtsgebietsübergreifende Gesetze | GG, BDSG, DDG, TDDDG, EnWG, TKG, BauGB, SGB IX, SGB IV | [#27](https://github.com/lukaskawerau/lean4germanlaw/issues/27) · BDSG-Pilot (6 Pakete) |

## Beiträge abstimmen

1. Im zugehörigen Issue den konkreten Paragraphen oder Abschnitt, die Rechtsfrage und die benötigten Anschlussnormen nennen. Vor dem Start offene PRs zum selben Umfang prüfen.
2. Die maßgebliche Fassung und Fundstelle dokumentieren. Deutsche Bundesnormen, EU-Rechtsakte und völkerrechtliche Übereinkommen über ihre jeweiligen Fundstellen verknüpfen. [Gesetze im Internet](https://www.gesetze-im-internet.de/aktuell.html) · [EUR-Lex](https://eur-lex.europa.eu/homepage.html?locale=de) · [UNCITRAL zum CISG](https://uncitral.un.org/en/texts/salegoods/conventions/sale_of_goods/cisg)
3. Das Normpaket mit ausführbaren Regeln, Fallbefunden, unabhängigen Gegenproben und Axiomprüfung zur Prüfung vorlegen. Annahmen und offene Rechtsfragen in der Quellenakte dokumentieren. [Quellen](quellen.md) · [Gegenprüfung](normpakete-gegenpruefung.md)
4. Den fachlichen PR im Planungsissue verlinken. Der bestätigte Modellierungsstand ist in den Paket- und Abdeckungsberichten nachzusehen. [Arbeitsstand](../STATUS.md) · [Abdeckung](abdeckung.md)

## Laufende Arbeiten

- Der [HGB-PR zu Kaufleuten](https://github.com/lukaskawerau/lean4germanlaw/pull/3) und der [Normenexplorer](https://github.com/lukaskawerau/lean4germanlaw/pull/10) sind Anschlüsse für das Handelsrecht.
- Der [Vorschlag zum Verweisgraphen](https://github.com/lukaskawerau/lean4germanlaw/issues/11) und der [PR zur Kartografie des Bundesrechts](https://github.com/lukaskawerau/lean4germanlaw/pull/14) können die Auswahl und Prüfung von Quellen unterstützen.
