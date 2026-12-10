import GermanLegalLean.Statutes.BGB.SimplifiedModernisationRent

namespace GermanLegalLean.Verification.IndependentSimplifiedModernisationRent

open GermanLegalLean.BGB

open SimplifiedModernisationRent
open SubsidisedHeatingRent (GasCostAllocation FundingFacts)
open ModernisationRentIncrease (Works CostLedger FundingLedger FundingPosition EarlierIncrease CapLedger cents)
open ModernisationRentIncrease.Examples (point tick date lease key scope scopeAt works project regular baseIncrease durable)
open ResidentialRentAgreements (ProtectedRentClause)
open Std.Internal (mkRat)

set_option maxRecDepth 19000
set_option maxHeartbeats 62000000

private def heat : Works := {works with measure.heating := .installed .yes,inThisBuildingForCommissioningHeating := .yes}
private def increase := {baseIncrease with id := "Heizungsmodernisierung K53",monthlyCents := .found 1500}
private def raw : CostLedger :=
  ⟨project,.found 800000,.yes,[⟨key.thing,800000,.determined 0 .yes .yes⟩],.yes,.yes⟩
private def gas : GasCostAllocation := ⟨project,.found 200000,.found 15000,.yes,.yes⟩
private def noGas : GasCostAllocation := ⟨project,.found 0,.unknown,.yes,.unknown⟩
private def receivedGrant : FundingPosition := ⟨project,"Erfolgte Landesförderung C67",.forApartment key.thing .yes,
  .coversCost .grantFromPublicBudget 260000 .yes⟩
private def grants : FundingFacts := ⟨project,.yes,.yes,.yes⟩
private def funding : FundingLedger := ⟨project,[receivedGrant],.yes⟩
private def caps : CapLedger := {
  regular.caps with
    demand := increase.id
    areaHundredthsOfSquareMetre := .found 8000
    formerMonthlyCents := .found 55200
    earlier := []}
private def hardship : ModernisationRentIncrease.HardshipLedger := {regular.hardship with
  demand := increase.id
  dossier.review.measure := heat.measure}
private def heating : SubsidisedHeatingRent.Review :=
  ⟨heat,increase,grants,⟨raw,noGas,.absent .yes⟩,funding,caps,hardship,.onlySpecial .yes,.yes⟩

open ModernisationRentDeclaration (PreviousAnnouncement)

private def budgets : FiveYearBudget :=
  ⟨key,baseIncrease.id,point 2027 8 7,date 2022 8 7,.yes,[],.yes⟩
private def properCosts : CostLedger :=
  ⟨project,.found 1200000,.yes,[⟨key.thing,1200000,.determined 90000 .yes .yes⟩],.yes,.yes⟩
private def conventional := {regular with costs := properCosts, funding := ⟨project,[],.yes⟩}
private def simple : Review := ⟨conventional,.ordinary,budgets,.found 1000000,.yes,.yes,.yes⟩
private def prior : EarlierCosts :=
  ⟨key,"Verbindliche Erhöhung aus dem Vordach",.subsidised559e,.occurred (point 2025 1 3),.found 400000,.yes,.yes⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputedGuard (g : Guard) : Bool := openGuard g && g.gaps.any (·.evidence == Evidence.disputed)

theorem expenses_for_one_dwelling_apply_the_ten_thousand_ceiling_before_the_actual_flat_deduction :
    (simple.costRoom scope).1.established ∧ (simple.costRoom scope).2 = some 1000000 ∧
    (simple.baseAfterMaintenance scope).2 = some (cents 700000) ∧ simple.annualQuote scope = some (cents 56000) ∧
    ({simple with claimedGrossCents := .found 1000001}.costRoom scope).1.established false ∧
    (simple.hardshipDisplaced scope).established := by decide

theorem the_previous_effective_increase_deducts_historical_claimed_costs_from_the_new_eligibility :
    let later := {simple with budget.prior := [prior],claimedGrossCents := .found 600000}
    let merelyClaimed := {later with budget.prior := [{prior with actualIncreaseAt := .absent,legallyIncreasedThisRent := .no}]}
    let elapsed := {later with budget.prior := [{prior with actualIncreaseAt := .occurred (point 2021 6 12)}]}
    let foreign := {later with budget.prior := [{prior with lease.thing := "Nicht dieselbe Mietwohnung E92"}]}
    (later.costRoom scope).1.established ∧ (later.costRoom scope).2 = some 600000 ∧
    later.annualQuote scope = some (cents 33600) ∧
    ({later with claimedGrossCents := .found 600001}.costRoom scope).1.established false ∧
    (merelyClaimed.costRoom scope).2 = some 1000000 ∧
    (elapsed.costRoom scope).2 = some 1000000 ∧ (foreign.costRoom scope).2 = some 1000000 := by decide

theorem known_overruns_are_decisive_and_identical_historical_records_count_once :
    let expensesKnown := {prior with previouslyClaimedModernisationCents := .found 450000}
    let unfinished := {simple with budget.prior := [expensesKnown],budget.allPotentiallyRelevantIncreasesRecorded := .unknown,claimedGrossCents := .found 600000}
    let duplicate := {simple with budget.prior := [prior,prior],claimedGrossCents := .found 600000}
    (unfinished.costRoom scope).1.established false ∧ (unfinished.costRoom scope).2 = none ∧
    (duplicate.costRoom scope).1.established ∧ (duplicate.costRoom scope).2 = some 600000 := by decide

private def heatInput : Review := ⟨heating.declarationInputs,.correspondingHeating heating (.flatThirty .yes),
  {budgets with currentDemand := increase.id},.found 800000,.yes,.yes,.yes⟩

theorem the_heating_overlap_carries_hardship_with_two_explicit_cost_models :
    (heatInput.hardshipApplies scope).established ∧
    (heatInput.hardshipDisplaced scope).established false ∧
    heatInput.annualQuote scope = some (cents 30000) ∧
    ({heatInput with route := .correspondingHeating heating (.retain559eDeduction .yes)}.annualQuote scope) = some (cents 42000) ∧
    ({heatInput with route := .correspondingHeating heating .openInterpretation}.annualQuote scope) = none := by decide

private def buildingWithoutExemption : HeatPumpRentCosts.BuildingFile :=
  ⟨"Wohngebäude R4",.found 1996,.no,.no,.no,.found (mkRat 60 1),.yes,.yes⟩
private def concretePump : HeatPumpRentCosts.Review :=
  ⟨scope,heat,buildingWithoutExemption.building,"Wärmepumpe K53",.occurred (point 2027 7 11),.yes,.yes,.special559e,.yes⟩
private def pumpAllocation : HeatPumpRentCosts.AllocatedCosts :=
  ⟨project,concretePump.device,.found 800000,.yes⟩
private def noQualifyingProof : SubsidisedHeatingRent.PumpBasis :=
  .considered concretePump buildingWithoutExemption ⟨[],.yes⟩ pumpAllocation .yes
private def qualifiedPumpReview : SubsidisedHeatingRent.Review := {heating with costs.pumpShare := noQualifyingProof}
private def uncertainInterest : FundingPosition :=
  ⟨project,"Staatliches Darlehen, jährliche Zinsermäßigung noch offen",.forApartment key.thing .yes,
    .subsidisedInterest ⟨.publicBudget,200000,100,400,point 2027 7 11,.yes,.unknown,.unknown⟩⟩

theorem the_heating_comparison_respects_pump_limits_and_preserves_proven_grant_when_interest_is_open :
    let q := {heatInput with route := .correspondingHeating qualifiedPumpReview (.flatThirty .yes)}
    (q.baseAfterMaintenance scope).2 = some (cents 280000) ∧ q.annualQuote scope = some (cents 2000) ∧
    ({q with route := .correspondingHeating qualifiedPumpReview (.retain559eDeduction .yes)}.annualQuote scope) = some (cents 8000) ∧
    ({q with route := .correspondingHeating {qualifiedPumpReview with costs.pumpShare := .unknown} (.flatThirty .yes)}.annualQuote scope) = none ∧
    ({q with route := .correspondingHeating {qualifiedPumpReview with funding.components := [receivedGrant,uncertainInterest]} (.flatThirty .yes)}.annualQuote scope) = some (cents 2000) := by decide

private def actualSimplifiedPlan := {simple with base.hardship.dossier.review.increaseRoute := .simplified559c}
private def updateIntendedOriginal : Review :=
  {actualSimplifiedPlan with base.hardship.dossier.announcement :=
    match actualSimplifiedPlan.base.hardship.dossier.announcement with
    | .recorded a => .recorded {a with original.increaseRoute := .simplified559c,notice.content.simplifiedProcedureDisclosed := .yes}
    | state => state}

theorem a_later_plan_does_not_cure_a_missing_original_announcement :
    (actualSimplifiedPlan.noticeComplies ⟨.yes⟩ scope).established false ∧
    (updateIntendedOriginal.noticeComplies ⟨.yes⟩ scope).established := by decide

private def earlier : PreviousSimplifiedDemand :=
  ⟨key,"Zugang der vereinfachten Forderung D14",.occurred (point 2023 1 3),.yes⟩
private def newDemand : NewDemand :=
  ⟨project,"Andere Modernisierungsforderung nach der Vereinfachung",.ordinary559,.occurred (point 2027 8 3)⟩
private def noException : BarRecord := ⟨earlier,none,none,.yes⟩
private def bar : BarFile := ⟨key,[noException],.yes⟩
private def permittedNew : MandatoryException := ⟨earlier.id,project,.yes,.no,.no⟩
private def firstLawfulResolution : OwnersException :=
  ⟨earlier.id,project,"Gebundener Eigentümerbeschluss zur genau bezeichneten Modernisierung",.occurred (point 2025 1 4),.yes⟩

theorem the_five_year_bar_runs_from_receipt_and_preserves_only_the_two_qualified_exceptions :
    (bar.blocks newDemand scope).established ∧
    (bar.blocks {newDemand with route := .subsidised559e} scope).established ∧
    (bar.blocks {newDemand with route := .simplified559c} scope).established false ∧
    (bar.blocks {newDemand with asserted := .occurred (point 2028 1 4)} scope).established false ∧
    ({noException with mandated := some permittedNew}.blocks newDemand scope).established false ∧
    ({noException with mandated := some {permittedNew with landlordOughtToHaveKnownAtEarlierDemand := .yes}}.blocks newDemand scope).established ∧
    ({noException with owners := some firstLawfulResolution}.blocks newDemand scope).established false ∧
    ({noException with owners := some {firstLawfulResolution with adopted := .occurred (point 2025 1 2)}}.blocks newDemand scope).established := by decide

private def sameOldDemandDifferentTime :=
  {noException with previous.access := .occurred (point 2021 1 3)}

theorem disputed_dates_stay_open_while_an_independent_prior_demand_can_bar :
    (sameOldDemandDifferentTime.blocks newDemand scope).established false ∧
    disputedGuard ({bar with entries := [noException,sameOldDemandDifferentTime]}.blocks newDemand scope) ∧
    ({bar with entries := [noException,noException]}.blocks newDemand scope).established ∧
    ({bar with entries := [noException,sameOldDemandDifferentTime,
          {noException with previous.id := "Unstreitig weitere vorherige Forderung I2"}]}.blocks newDemand scope).established := by decide

#print axioms expenses_for_one_dwelling_apply_the_ten_thousand_ceiling_before_the_actual_flat_deduction
#print axioms the_previous_effective_increase_deducts_historical_claimed_costs_from_the_new_eligibility
#print axioms known_overruns_are_decisive_and_identical_historical_records_count_once
#print axioms the_heating_overlap_carries_hardship_with_two_explicit_cost_models
#print axioms the_heating_comparison_respects_pump_limits_and_preserves_proven_grant_when_interest_is_open
#print axioms a_later_plan_does_not_cure_a_missing_original_announcement
#print axioms the_five_year_bar_runs_from_receipt_and_preserves_only_the_two_qualified_exceptions
#print axioms disputed_dates_stay_open_while_an_independent_prior_demand_can_bar

end GermanLegalLean.Verification.IndependentSimplifiedModernisationRent
