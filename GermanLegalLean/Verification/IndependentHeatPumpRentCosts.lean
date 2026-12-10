import GermanLegalLean.Statutes.BGB.HeatPumpRentCosts

namespace GermanLegalLean.BGB.IndependentHeatPumpRentCosts

open HeatPumpRentCosts
open ModernisationRentIncrease (cents)
open ModernisationRentIncrease.Examples (point tick scope scopeAt works project lease)
open Std.Internal (mkRat)

set_option maxRecDepth 17000
set_option maxHeartbeats 39000000

private def installation : Review := ⟨scope,works,"Haus Birnbaumring 44","WR 8294",
  .occurred (point 2027 7 8),.yes,.yes,.ordinary559,.yes⟩
private def special : Review := {installation with route := .special559e,works.ordinaryRouteAvailableForThisRent := .no}
private def older : BuildingFile := ⟨installation.building,.found 1996,.no,.no,.no,.found (mkRat 551 10),.yes,.yes⟩
private def proof : TechnicalProof := {
    project
    device := installation.device
    professional := "Heizungsfachbau Weber"
    documentedFor := lease.key.tenant
    assessment := .occurred (point 2027 7 6)
    commissioning := .occurred (point 2027 7 11)
    proofPresented := .occurred (point 2027 8 3)
    procedure := .vdi4650Sheet1CorrectionAugust2024 .yes
    ratio := .found (mkRat 5 2)
    byCompetentContractor := .yes
    notFromOperatingValues := .yes
    legallyProvidedForThisRent := .yes}
private def only (item : TechnicalProof) : ProofFile := ⟨[item],.yes⟩
private def certified : ProofFile := only proof
private def completeWithout : ProofFile := ⟨[],.yes⟩
private def partialDossier : ProofFile := ⟨[],.unknown⟩
private def costs : AllocatedCosts := ⟨project,installation.device,.found 100001,.yes⟩
private def boundary : Review := {installation with
  context := scopeAt (point 2026 7 29)
  works.measure.ref.assessedAt := tick (point 2026 7 1)
  works.completion := .occurred (point 2026 7 26)
  installation := .occurred (point 2026 7 20)}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

theorem the_exact_ratio_is_not_rounded_up_and_both_established_rent_routes_are_independent :
    let almost : TechnicalProof := {proof with ratio := .found (mkRat 249999 100000)}
    let unknownSpecial : Review := {special with correspondingRentRouteOtherwiseApplies := .unknown}
    (proof.qualifies installation).established ∧
    (almost.qualifies installation).established false ∧
    (installation.fullCostBasis older (only almost) costs).1.established false ∧
    (installation.fullCostBasis older certified costs).2 = some (cents 100001) ∧
    (special.fullCostBasis older certified costs).2 = some (cents 100001) ∧
    openGuard (unknownSpecial.fullCostBasis older certified costs).1 ∧
    ({proof with device := "Andere Anlage desselben Vermieters"}.qualifies installation).established false := by decide

theorem the_five_statutory_building_paths_cover_both_alternatives_under_the_old_ordinance :
    let checkCase (building : BuildingFile) : Bool :=
      (building.exempts installation).established &&
      ((installation.fullCostBasis building completeWithout costs).2 == some (cents 100001)) &&
      (installation.halfCostBasis building completeWithout costs).1.established false
    (older.exempts installation).established false ∧
    checkCase {older with year := .found 1997} ∧
    checkCase {older with builtUnder1994Standard := .yes} ∧
    checkCase {older with heatDemandBelowOrAt1994StandardProvedByOwner := .yes} ∧
    checkCase {older with renovatedAndCompliesWithSection38 := .yes} ∧
    checkCase {older with flowTemperatureC := .found (mkRat 55 1)} ∧
    ({older with flowTemperatureC := .found (mkRat 55 1),measuredAtLocalNormOutsideTemperature := .no}.exempts installation).established false ∧
    openGuard ({older with building := "Fremdes Gebäude",year := .found 2027}.exempts installation) := by decide

theorem professional_study_and_delivery_remain_different_events_with_different_requirements :
    let delay : TechnicalProof := {proof with
      assessment := .occurred (point 2027 7 16)
      postCommissioningTimingLegallyAccepted := .yes}
    let sameMark : TechnicalProof := {proof with assessment := proof.commissioning}
    (proof.qualifies installation).established ∧
    ({proof with byCompetentContractor := .no}.qualifies installation).established false ∧
    ({proof with procedure := .comparable "Unabhängiges vergleichbares Verfahren S58" .yes}.qualifies installation).established ∧
    ({proof with proofPresented := .occurred (point 2027 7 1)}.qualifies installation).established false ∧
    (delay.qualifies installation).established ∧
    ({delay with notFromOperatingValues := .no}.qualifies installation).established false ∧
    openGuard (sameMark.qualifies installation) := by decide

theorem the_half_cost_base_is_rational_and_needs_a_closed_negative_finding_on_the_applicable_paths :
    let buildingIncomplete : BuildingFile := {older with renovatedAndCompliesWithSection38 := .unknown}
    let lowRatio : TechnicalProof := {proof with ratio := .found (mkRat 249999 100000)}
    let proofIncomplete : ProofFile := ⟨[lowRatio],.unknown⟩
    (installation.halfCostBasis older completeWithout costs).2 = some (mkRat 100001 2) ∧
    (special.halfCostBasis older completeWithout costs).2 = some (mkRat 100001 2) ∧
    (installation.halfCostBasis older (only lowRatio) costs).1.established ∧
    openGuard (installation.halfCostBasis older proofIncomplete costs).1 ∧
    openGuard (installation.halfCostBasis older partialDossier costs).1 ∧
    openGuard (installation.halfCostBasis buildingIncomplete completeWithout costs).1 ∧
    (installation.halfCostBasis older completeWithout {costs with device := "Fremde Ausgaben"}).1.established false := by decide

theorem effective_date_is_distinct_from_promulgation_and_from_the_concrete_earlier_installation :
    (boundary.scope fullSource).established ∧
    ({boundary with context := scopeAt (point 2026 7 28)}.scope fullSource).established false ∧
    ({boundary with context := scopeAt (point 2026 7 23)}.scope fullSource).established false ∧
    openGuard ({boundary with assessmentUnderPinnedRule := .unknown}.scope fullSource) ∧
    ({boundary with assessmentUnderPinnedRule := .no}.scope fullSource).established false := by decide

#print axioms the_exact_ratio_is_not_rounded_up_and_both_established_rent_routes_are_independent
#print axioms the_five_statutory_building_paths_cover_both_alternatives_under_the_old_ordinance
#print axioms professional_study_and_delivery_remain_different_events_with_different_requirements
#print axioms the_half_cost_base_is_rational_and_needs_a_closed_negative_finding_on_the_applicable_paths
#print axioms effective_date_is_distinct_from_promulgation_and_from_the_concrete_earlier_installation


theorem an_erection_year_in_the_future_is_disputed_and_does_not_support_either_cost_basis :
    let future : BuildingFile := {older with year := .found 2031}
    let eligible : BuildingFile := {older with year := .found 1997}
    openGuard (future.younger installation) ∧
    ((future.younger installation).gaps.any (·.evidence == .disputed)) ∧
    openGuard (installation.fullCostBasis future completeWithout costs).1 ∧
    openGuard (installation.halfCostBasis future completeWithout costs).1 ∧
    (installation.fullCostBasis eligible completeWithout costs).2 = some (cents 100001) := by decide

theorem impossible_or_unordered_commissioning_does_not_magically_make_the_same_pumps_study_eligible :
    let premature : TechnicalProof := {proof with
      commissioning := .occurred (point 2027 7 2)
      postCommissioningTimingLegallyAccepted := .yes}
    let shared : TechnicalProof := {proof with commissioning := installation.installation}
    let thenCommissioned : TechnicalProof := {shared with installationBeforeCommissioningIfSharedTime := .yes}
    (proof.qualifies installation).established ∧
    openGuard (premature.qualifies installation) ∧
    ((premature.qualifies installation).gaps.any (·.evidence == .disputed)) ∧
    openGuard (installation.fullCostBasis older (only premature) costs).1 ∧
    openGuard (installation.halfCostBasis older (only premature) costs).1 ∧
    openGuard (shared.qualifies installation) ∧
    (thenCommissioned.qualifies installation).established := by decide

theorem legally_accepted_later_assessment_at_one_mark_preserves_full_costs_without_operating_statistics :
    let beforeOperation : TechnicalProof := {proof with
      assessment := proof.commissioning
      assessmentEarlierIfSharedTime := .yes}
    let assessedLater : TechnicalProof := {beforeOperation with
      assessmentEarlierIfSharedTime := .no
      postCommissioningTimingLegallyAccepted := .yes}
    let refused := {assessedLater with postCommissioningTimingLegallyAccepted := .no}
    let operating := {assessedLater with notFromOperatingValues := .no}
    (beforeOperation.qualifies installation).established ∧
    (assessedLater.qualifies installation).established ∧
    (installation.fullCostBasis older (only assessedLater) costs).2 = some (cents 100001) ∧
    (installation.halfCostBasis older (only assessedLater) costs).1.established false ∧
    (refused.qualifies installation).established false ∧
    (operating.qualifies installation).established false := by decide

theorem exact_flow_at_the_local_norm_requires_that_this_building_can_actually_be_heated :
    let justEnough : BuildingFile := {older with flowTemperatureC := .found (mkRat 55 1)}
    let outside : BuildingFile := {justEnough with flowTemperatureC := .found (mkRat 55001 1000)}
    let confirm : BuildingFile := {justEnough with canHeatBuildingAtThisFlow := .unknown}
    let contradicted : BuildingFile := {justEnough with canHeatBuildingAtThisFlow := .no}
    (justEnough.lowTemperature installation).established ∧
    (outside.lowTemperature installation).established false ∧
    openGuard (confirm.lowTemperature installation) ∧
    (contradicted.lowTemperature installation).established false ∧
    (installation.fullCostBasis justEnough completeWithout costs).2 = some (cents 100001) ∧
    (installation.halfCostBasis outside completeWithout costs).2 = some (mkRat 100001 2) := by decide

#print axioms an_erection_year_in_the_future_is_disputed_and_does_not_support_either_cost_basis
#print axioms impossible_or_unordered_commissioning_does_not_magically_make_the_same_pumps_study_eligible
#print axioms legally_accepted_later_assessment_at_one_mark_preserves_full_costs_without_operating_statistics
#print axioms exact_flow_at_the_local_norm_requires_that_this_building_can_actually_be_heated

end GermanLegalLean.BGB.IndependentHeatPumpRentCosts
