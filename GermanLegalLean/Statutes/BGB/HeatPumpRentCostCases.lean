import GermanLegalLean.Statutes.BGB.HeatPumpRentCosts

namespace GermanLegalLean.BGB.HeatPumpRentCostCases

open HeatPumpRentCosts
open ModernisationRentIncrease (cents)
open ModernisationRentIncrease.Examples (point tick scope scopeAt works project lease)
open Std.Internal (mkRat)

private def pump : Review :=
  ⟨scope,works,"Mietshaus Terassengasse 7","Wärmepumpe WP66",.occurred (point 2027 7 5),.yes,.yes,.ordinary559,.yes⟩
private def special : Review := {pump with route := .special559e}
private def building : BuildingFile :=
  ⟨pump.building,.found 1996,.no,.no,.no,.found (mkRat 551 10),.yes,.yes⟩
private def post1996 : BuildingFile := {building with year := .found 1997}
private def technical : TechnicalProof := {
  project
  device := pump.device
  professional := "Fachbetrieb Werk H"
  documentedFor := lease.key.tenant
  assessment := .occurred (point 2027 6 27)
  commissioning := .occurred (point 2027 7 15)
  proofPresented := .occurred (point 2027 8 5)
  procedure := .vdi4650Sheet1CorrectionAugust2024 .yes
  ratio := .found (mkRat 5 2)
  byCompetentContractor := .yes
  notFromOperatingValues := .yes
  legallyProvidedForThisRent := .yes }
private def submitted : ProofFile := ⟨[technical],.yes⟩
private def absent : ProofFile := ⟨[],.yes⟩
private def costs : AllocatedCosts := ⟨project,pump.device,.found 900001,.yes⟩
private def openIssue (g : Guard) : Bool := !(g.established || g.established false)
private def reformDay : Review := {
  pump with
  context := scopeAt (point 2026 7 29)
  works.measure.ref.assessedAt := tick (point 2026 7 2)
  works.completion := .occurred (point 2026 7 22)
  installation := .occurred (point 2026 7 20) }

set_option maxHeartbeats 33000000
set_option maxRecDepth 15000

theorem a_ratio_of_two_and_a_half_proved_for_this_pump_retains_the_full_apartment_cost :
    (technical.qualifies pump).established ∧
    (pump.fullCostBasis building submitted costs).2 = some (cents 900001) ∧
    (pump.halfCostBasis building submitted costs).1.established false ∧
    (special.fullCostBasis building submitted costs).2 = some (cents 900001) ∧
    ({technical with ratio := .found (mkRat 249 100)}.qualifies pump).established false ∧
    ({technical with device := "Andere Anlage"}.qualifies pump).established false := by decide

theorem the_proof_exemptions_each_affect_the_basis_with_its_own_threshold_and_building :
    (post1996.younger pump).established ∧ (building.younger pump).established false ∧
    ({building with builtUnder1994Standard := .yes}.insulatedAtConstruction pump).established ∧
    ({building with heatDemandBelowOrAt1994StandardProvedByOwner := .yes}.ownsHeatDemandProof pump).established ∧
    ({building with renovatedAndCompliesWithSection38 := .yes}.refurbished pump).established ∧
    ({building with flowTemperatureC := .found (mkRat 55 1)}.lowTemperature pump).established ∧
    ({building with flowTemperatureC := .found (mkRat 55001 1000)}.lowTemperature pump).established false ∧
    (building.lowTemperature pump).established false ∧
    openIssue ({post1996 with building := "Nicht das erfasste Gebäude"}.exempts pump) ∧
    openIssue ({post1996 with year := .found 2031}.younger pump) ∧
    (pump.fullCostBasis post1996 absent costs).2 = some (cents 900001) := by decide

theorem source_method_and_time_of_technical_proof_are_distinct_requirements :
    let sharedButLater := {technical with
      assessment := .occurred (point 2027 7 15)
      assessmentEarlierIfSharedTime := .no
      postCommissioningTimingLegallyAccepted := .yes}
    ({technical with byCompetentContractor := .no}.qualifies pump).established false ∧
    ({technical with notFromOperatingValues := .no}.qualifies pump).established false ∧
    ({technical with procedure := .comparable "Dokumentiertes vergleichbares Verfahren F3" .yes}.qualifies pump).established ∧
    ({technical with procedure := .other}.qualifies pump).established false ∧
    openIssue ({technical with assessment := .occurred (point 2027 7 15)}.qualifies pump) ∧
    ({technical with assessment := .occurred (point 2027 7 15),assessmentEarlierIfSharedTime := .yes}.qualifies pump).established ∧
    (sharedButLater.qualifies pump).established ∧
    openIssue ({technical with commissioning := .occurred (point 2027 7 2)}.qualifies pump) ∧
    ({technical with assessment := .occurred (point 2027 7 20),postCommissioningTimingLegallyAccepted := .yes}.qualifies pump).established := by decide

theorem absent_proof_without_exception_halves_only_the_apportioned_apartment_cost :
    (pump.halfCostBasis building absent costs).2 = some (mkRat 900001 2) ∧
    (special.halfCostBasis building absent costs).2 = some (mkRat 900001 2) ∧
    openIssue (pump.halfCostBasis building {} costs).1 ∧
    (pump.fullCostBasis building absent costs).1.established false ∧
    (pump.halfCostBasis post1996 absent costs).1.established false ∧
    (pump.halfCostBasis building absent {costs with device := "Fremde Anlage"}).1.established false := by decide

theorem the_2026_provision_starts_at_the_promulgated_date_for_a_case_assigned_to_it :
    (reformDay.scope fullSource).established ∧
    ({reformDay with context := scopeAt (point 2026 7 28)}.scope fullSource).established false ∧
    openIssue ({reformDay with assessmentUnderPinnedRule := .unknown}.scope fullSource) := by decide

private def prefixId := "heat-pump-rent-costs-"
private def finding (r : Review) (id source outcome : String) (guard : Guard) : Branch String :=
  ⟨prefixId ++ id,[source],r.works.project.lease.subject ++ " · " ++ r.device,outcome,guard,none⟩

private def hearing (id description : String) (r : Review := pump) (b : BuildingFile := building)
    (p : ProofFile := absent) (c : AllocatedCosts := costs) : PackageCase :=
  let (full,fullAmount) := r.fullCostBasis b p c
  let (half,halfAmount) := r.halfCostBasis b p c
  ⟨prefixId ++ id,description,[
    finding r "technical" fullSource "Der nachgewiesene Leistungswert dieser Anlage erreicht die gesetzliche Jahresarbeitszahl." (p.supplies r),
    finding r "exemption" exemptionSource "Eine der für das konkret geprüfte Gebäude vorgesehenen Nachweisausnahmen liegt vor." (b.exempts r),
    finding r "building-year" yearSource "Das konkret geprüfte Gebäude wurde nach 1996 errichtet." (b.younger r),
    finding r "construction-standard" constructionSource "Die konkret geprüfte Errichtung erfüllt die einschlägige Wärmeschutzverordnung."
      (b.insulatedAtConstruction r),
    finding r "heat-demand-proof" heatDemandSource "Für genau dieses Gebäude hat der Eigentümer den geforderten Jahres-Heizwärmebedarf nachgewiesen."
      (b.ownsHeatDemandProof r),
    finding r "refurbished" refurbishmentSource "Nach der konkret belegten Sanierung erfüllt das Gebäude die Anforderungen des § 38 GModG." (b.refurbished r),
    finding r "flow" temperatureSource "Das Gebäude kann lokal mit höchstens 55 Grad Celsius Vorlauftemperatur beheizt werden." (b.lowTemperature r),
    finding r "contractor" professionalSource "Der tatsächlich vorgelegte Nachweis für diese Anlage stammt vom erforderlichen Fachunternehmer."
      (p.assess (·.professionalProof r)),
    finding r "in-scope-study" methodSource "Für die zugeordnete Ermittlung sind zulässiges Verfahren und zeitliche Voraussetzungen belegt."
      (p.assess (·.designStudy r)),
    finding r "full-basis" fullSource
      (fullAmount.elim "Die Voraussetzung für die volle Kostenbasis ist für diese Anlage und Wohnung zu prüfen."
        (fun n => s!"Die Basis nach § 559f für genau diese Wohnung beträgt vor den weiteren Berechnungsschritten {n} Cent.")) full,
    finding r "half-basis" halfSource
      (halfAmount.elim "Die Voraussetzung für die halbierte Kostenbasis ist für diese Anlage und Wohnung zu prüfen."
        (fun n => s!"Die hälftige Kostenbasis nach § 559f für diese Wohnung beträgt {n} Cent.")) half
  ],r.context.atTime.tick?,[],[]⟩

def package : Package := ⟨"heat-pump-rent-costs","Nachweis und Kostenbasis für Wärmepumpen nach § 559f BGB",[
  hearing "at-threshold" "Der fachlich zugeordnete und rechtzeitig ermittelte Nachweis ergibt die Jahresarbeitszahl 2,5." (p := submitted),
  hearing "below-threshold" "Der fachlich zugeordnete Nachweis ergibt nur 2,49."
    (p := ⟨[{technical with ratio := .found (mkRat 249 100)}],.yes⟩),
  hearing "after-1996" "Das tatsächlich ausgeführte Baujahr 1997 ist für das zugehörige Mietgebäude belegt." (b := post1996),
  hearing "at-1996" "Das tatsächlich ausgeführte Baujahr 1996 ist belegt. Die übrigen Ausnahmen sind ausdrücklich ausgeschlossen.",
  hearing "old-construction-standard" "Die Errichtung nach der damaligen Wärmeschutzverordnung ist für dieses Gebäude festgestellt."
    (b := {building with builtUnder1994Standard := .yes}),
  hearing "owners-demand-proof" "Der Gebäudeeigentümer hat den erforderlichen Jahres-Heizwärmebedarf nach der damals maßgeblichen Fassung nachgewiesen."
    (b := {building with heatDemandBelowOrAt1994StandardProvedByOwner := .yes}),
  hearing "refurbished" "Die tatsächlich durchgeführte Sanierung erfüllt für dieses Gebäude § 38 des Gebäudemodernisierungsgesetzes."
    (b := {building with renovatedAndCompliesWithSection38 := .yes}),
  hearing "flow-boundary" "Bei der lokalen Norm-Außentemperatur reichen für dieses Gebäude genau 55 Grad Celsius Vorlauf."
    (b := {building with flowTemperatureC := .found (mkRat 55 1)}),
  hearing "impossible-building-year" "Die Fallakte führt ein künftiges Jahr als Jahr der bereits erfolgten Errichtung des Gebäudes."
    (b := {building with year := .found 2031}),
  hearing "unknown-proof-file" "Es ist offen, ob dem Mieter weitere geeignete technische Nachweise vorliegen." (p := {}),
  hearing "measured-operation" "Die Feststellung beruht ausdrücklich auf Betriebswerten dieser Anlage."
    (p := ⟨[{technical with notFromOperatingValues := .no}],.yes⟩),
  hearing "unsigned-contractor" "Das Dokument wurde für diese Anlage vorgelegt. Es stammt nach den ausdrücklichen Feststellungen nicht von einem Fachunternehmer."
    (p := ⟨[{technical with byCompetentContractor := .no}],.yes⟩),
  hearing "unknown-shared-time-order" "Inbetriebnahme und technische Ermittlung sind auf dieselbe Zeitmarke datiert. Die Reihenfolge ist offen."
    (p := ⟨[{technical with assessment := .occurred (point 2027 7 15)}],.yes⟩),
  hearing "commissioning-before-installation" "Das Protokoll datiert die Inbetriebnahme derselben Wärmepumpe vor ihrem belegten Einbau."
    (p := ⟨[{technical with commissioning := .occurred (point 2027 7 2)}],.yes⟩),
  hearing "later-study-exception" "Eine nicht auf Betriebswerten beruhende Ermittlung nach der Inbetriebnahme ist im konkreten Fall rechtlich als Ausnahme belegt."
    (p := ⟨[{technical with assessment := .occurred (point 2027 7 20),postCommissioningTimingLegallyAccepted := .yes}],.yes⟩),
  hearing "no-proof-special-route" "Der Weg nach § 559e ist für den Fall gesondert eingeordnet. Keine der Ausnahmen und kein gültiger Nachweis ist belegt." special,
  hearing "applies-from-july-29" "Bewertung zum 29. Juli 2026. Die Anwendbarkeit der Neuregelung auf den konkret bezeichneten Fall ist belegt."
    reformDay,
  hearing "day-before-reform" "Bewertung vor Wirksamkeit des § 559f. Die Prüfung der einschlägigen früheren Regel ist eine andere Fassungsfrage."
    {reformDay with context := scopeAt (point 2026 7 28)},
  hearing "foreign-apartment-costs" "Der erfasste Betrag betrifft eine abweichende Anlage. Für diese Anlage fehlt die bezifferte Zuordnung."
    (c := {costs with device := "Andere Anlage"})
]⟩

end GermanLegalLean.BGB.HeatPumpRentCostCases
