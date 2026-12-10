import GermanLegalLean.Statutes.BGB.SubsidisedHeatingRent

namespace GermanLegalLean.BGB.IndependentSubsidisedHeatingRent

open SubsidisedHeatingRent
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
private def heating : Review :=
  ⟨heat,increase,grants,⟨raw,noGas,.absent .yes⟩,funding,caps,hardship,.onlySpecial .yes,.yes⟩
private def gasCase : Review := {heating with costs.gasShare := gas}
private def fallback : ModernisationRentIncrease.Review := ⟨heat,increase,raw,⟨project,[],.yes⟩,caps,hardship⟩
private def allSupportExcluded : Review := {heating with grants := ⟨project,.yes,.no,.no⟩,funding := ⟨project,[],.yes⟩}
private def fundContradiction : Review := {heating with grants.publicSupportActuallyOccurred := .no}
private def otherProject := {project with works := "Dämmung der Gartenfront S47"}
private def otherWorks : Works := {works with measure.ref.project := otherProject}
private def otherIncrease := {increase with project := otherProject,id := "Erhöhung der Dämmkosten A43",monthlyCents := .found 6000}
private def otherCosts : CostLedger := ⟨otherProject,.found 2500000,.yes,[⟨key.thing,2500000,.determined 0 .yes .yes⟩],.yes,.yes⟩
private def oldIncrease : EarlierIncrease :=
  ⟨key,"Mietchronik Z4","Vorangegangene energetische Modernisierung M10",increase.rentComponent,.found (date 2024 3 1),
    .found 10000,.counted (.found 0),.yes⟩
private def pastHeat : EarlierIncrease :=
  ⟨key,"Mietchronik Z5","Heizung vor der Instandsetzung N3",increase.rentComponent,.found (date 2025 8 1),
    .found 2500,.counted (.found 2500),.yes⟩
private def oldOutsideWindow : EarlierIncrease :=
  ⟨key,"Frühere Vergangenheit Q42","Lange zurückliegende Erhöhung W47",increase.rentComponent,.found (date 2020 3 1),
    .unknown,.counted .unknown,.unknown⟩
private def ordinary : ModernisationRentIncrease.Review := ⟨otherWorks,otherIncrease,otherCosts,⟨otherProject,[],.yes⟩,
  {caps with project := otherProject,demand := otherIncrease.id,earlier := [oldIncrease]},
  {hardship with project := otherProject,demand := otherIncrease.id,dossier.review.measure := otherWorks.measure}⟩
private def companionContradiction : Review := {heating with companion := .accompanied ⟨ordinary,.yes⟩}
private def paired : Review := {companionContradiction with caps.earlier := [oldIncrease]}
private def seven : Review := {
    paired with
    caps.formerMonthlyCents := .found 56000
    companion := .accompanied ⟨{ordinary with caps.formerMonthlyCents := .found 56000},.yes⟩}
private def lower : Review := {
    paired with
    caps.formerMonthlyCents := .found 55999
    companion := .accompanied ⟨{ordinary with caps.formerMonthlyCents := .found 55999},.yes⟩}
private def unjust : ProtectedRentClause := ⟨⟨key,"Verzicht auf Heizungsgrenze vor Installation K63",
  key.landlord,key.tenant,increase.rentComponent,.occurred (point 2027 2 23),.yes⟩,.yes⟩
private def planned : Review := {heating with works.completion := .absent}
private def submittedDate := point 2027 8 7
private def accessDate := point 2027 8 18
private def declaration : SpecialDeclaration := ⟨
  ⟨project,increase.id,key.landlord,key.tenant,.occurred submittedDate,.occurred accessDate,
    some (.assessed ⟨increase.id,key.tenant,⟨tick submittedDate,tick accessDate,.yes,.yes⟩,.yes⟩),
    durable,.yes,.yes,.specificToTheWorks⟩,⟨.yes⟩,.yes⟩
private def method : ModernisationDutyPresumptions.WorkMethod :=
  ⟨project,"Stellfläche für Altmaterial blockiert den notwendigen Hauseingang",.occurred (point 2027 6 14),.yes,.yes,.yes⟩
private def dutyContext : ModernisationDutyPresumptions.Review := ⟨scope,hardship.dossier.review,.yes⟩
private def noPumpProof : HeatPumpRentCosts.BuildingFile :=
  ⟨"Wohngebäude R4",.found 1996,.no,.no,.no,.found (mkRat 60 1),.yes,.yes⟩
private def pumpReview : HeatPumpRentCosts.Review := ⟨scope,heat,noPumpProof.building,"Pumpe A900",
  .occurred (point 2027 7 11),.yes,.yes,.special559e,.yes⟩
private def pumpCosts : HeatPumpRentCosts.AllocatedCosts := ⟨project,pumpReview.device,.found 800000,.yes⟩
private def pumpHalf : Review := {heating with
  costs.pumpShare := .considered pumpReview noPumpProof ⟨[],.yes⟩ pumpCosts .yes}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

theorem the_funder_the_proven_eight_thousand_euro_base_and_the_two_percentages_match :
    (heating.usesSpecialRoute scope).established ∧
    (heating.costs.eligibleAmount heat scope).2 = some (cents 680000) ∧
    (heating.maximumAnnual scope).2 = some (cents 42000) ∧
    (gasCase.costs.eligibleAmount heat scope).2 = some (cents 695000) ∧
    (gasCase.maximumAnnual scope).2 = some (cents 43500) ∧
    openGuard ({gasCase with costs.gasShare.allocationLegallyEstablished := .unknown}.maximumAnnual scope).1 ∧
    openGuard ({gasCase with costs.gasShare.necessaryMaintenanceInSection43ShareCents := .unknown}.maximumAnnual scope).1 ∧
    ({heating with grants.eligibleInPrincipleForPublicBudgetSubsidy := .no}.usesSpecialRoute scope).established false ∧
    openGuard ({heating with grants.actuallyObtainedQualifyingFunding := .unknown}.usesSpecialRoute scope) := by decide

theorem a_known_absence_of_qualifying_promotion_enters_the_ordinary_route_on_its_own_conditions :
    (allSupportExcluded.ordinaryWithoutGrant scope fallback).established ∧
    (allSupportExcluded.usesSpecialRoute scope).established false ∧
    (heating.ordinaryWithoutGrant scope fallback).established false ∧
    openGuard ({allSupportExcluded with grants.publicSupportActuallyOccurred := .unknown}.ordinaryWithoutGrant scope fallback) ∧
    ({allSupportExcluded with grants.eligibleInPrincipleForPublicBudgetSubsidy := .no}.ordinaryWithoutGrant scope fallback).established false ∧
    ({allSupportExcluded with works.ordinaryRouteAvailableForThisRent := .no}.ordinaryWithoutGrant scope
      {fallback with works.ordinaryRouteAvailableForThisRent := .no}).established false := by decide

theorem the_exact_combined_cap_and_actual_heating_history_are_from_the_identified_rent :
    let withPriorHeating : Review := {heating with caps.earlier := [pastHeat,oldOutsideWindow]}
    let foreignHistory : Review := {heating with caps.earlier := [{pastHeat with component := "Fremde Mietkomponente"}]}
    (heating.maximumMonthly scope).2 = some (cents 3500) ∧
    (withPriorHeating.maximumMonthly scope).2 = some (cents 1500) ∧
    (withPriorHeating.amountPermitted scope).established ∧
    ({withPriorHeating with increase.monthlyCents := .found 1501}.amountPermitted scope).established false ∧
    openGuard (foreignHistory.maximumMonthly scope).1 ∧
    (lower.maximumMonthly scope).2 = some 0 ∧
    (seven.maximumMonthly scope).2 = some (cents 3500) ∧
    openGuard ({seven with companion := .unknown}.maximumMonthly scope).1 := by decide

theorem the_separate_heat_pump_cost_adjustment_is_applied_to_the_same_measure_before_the_rate :
    (pumpHalf.costs.eligibleAmount heat scope).2 = some (cents 340000) ∧
    (pumpHalf.maximumAnnual scope).2 = some (cents 8000) ∧
    (pumpHalf.maximumMonthly scope).2 = some (mkRat 2000 3) ∧
    (pumpHalf.amountPermitted scope).established false ∧
    openGuard ({pumpHalf with costs.pumpShare := .considered pumpReview noPumpProof {} pumpCosts .yes}.maximumAnnual scope).1 ∧
    ({pumpHalf with costs.pumpShare := .considered {pumpReview with route := .ordinary559} noPumpProof ⟨[],.yes⟩ pumpCosts .yes}.maximumAnnual scope).1.established false := by decide

theorem access_and_a_modernisation_presumption_have_independent_corresponding_application :
    let extension : Review := {heating with
      increase.effectiveDay := date 2028 5 1
      caps.effectiveDay := date 2028 5 1
      hardship.dossier.announcement := .confirmedAbsent}
    let qualified := planned.conductFinding scope dutyContext (.method method) (.absent .yes)
    let openFile := planned.conductFinding scope dutyContext (.method method) .unknown
    let foreign := planned.conductFinding scope {dutyContext with project.measure.ref.project := otherProject} (.method method) (.absent .yes)
    declaration.commencement heating scope = some (date 2027 11 1) ∧
    (declaration.owed heating scope).established ∧
    declaration.commencement extension scope = some (date 2028 5 1) ∧
    (declaration.owed extension scope).established ∧
    openGuard ({declaration with filing.access := none}.owed heating scope) ∧
    qualified.presumption.established ∧ openGuard openFile.presumption ∧
    foreign.presumption.established false := by decide

#print axioms the_funder_the_proven_eight_thousand_euro_base_and_the_two_percentages_match
#print axioms a_known_absence_of_qualifying_promotion_enters_the_ordinary_route_on_its_own_conditions
#print axioms the_exact_combined_cap_and_actual_heating_history_are_from_the_identified_rent
#print axioms the_separate_heat_pump_cost_adjustment_is_applied_to_the_same_measure_before_the_rate
#print axioms access_and_a_modernisation_presumption_have_independent_corresponding_application


theorem the_two_complete_chronologies_have_to_agree_before_the_increases_share_their_cap :
    let differentFormer : Review := {paired with caps.formerMonthlyCents := .found 56000}
    let reordered : Review := {paired with caps.earlier := [oldOutsideWindow,oldIncrease]}
    (ordinary.permits scope).established ∧
    (paired.maximumMonthly scope).2 = some 0 ∧
    (paired.amountPermitted scope).established false ∧
    (reordered.maximumMonthly scope).2 = some 0 ∧
    openGuard (companionContradiction.maximumMonthly scope).1 ∧
    ((companionContradiction.maximumMonthly scope).1.gaps.any (·.evidence == .disputed)) ∧
    openGuard (companionContradiction.amountPermitted scope) ∧
    openGuard (differentFormer.maximumMonthly scope).1 ∧
    ((differentFormer.maximumMonthly scope).1.gaps.any (·.evidence == .disputed)) := by decide

theorem a_prospective_adverse_agreement_can_be_invalid_even_before_the_works_have_finished :
    (unjust.ineffectiveUnder scope protectedSource).established ∧
    (heating.adverseInvalid scope unjust).established ∧
    (planned.adverseInvalid scope unjust).established ∧
    (planned.adverseInvalid scope {unjust with harmsTenantByDepartingFromThisProvision := .no}).established false ∧
    ({planned with works.measure.heating := .neither}.adverseInvalid scope unjust).established false := by decide

theorem the_first_special_cap_does_not_use_the_old_monthly_rent_required_by_the_combined_cap :
    let oldRentOpen : Review := {heating with caps.formerMonthlyCents := .unknown}
    let oldRentOpenWithPrior : Review := {oldRentOpen with caps.earlier := [pastHeat]}
    let coupled : Review := {paired with caps.formerMonthlyCents := .unknown}
    (heating.maximumMonthly scope).2 = some (cents 3500) ∧
    (oldRentOpen.maximumMonthly scope).2 = some (cents 3500) ∧
    (oldRentOpenWithPrior.maximumMonthly scope).2 = some (cents 1500) ∧
    openGuard (coupled.maximumMonthly scope).1 := by decide

theorem a_verified_public_grant_is_disputed_when_the_same_application_asserts_no_public_funding :
    let privateOnly : Review := {fundContradiction with
      funding.components := [{receivedGrant with kind := .coversCost .thirdForTenant 260000 .yes}]}
    openGuard (fundContradiction.usesSpecialRoute scope) ∧
    ((fundContradiction.usesSpecialRoute scope).gaps.any (·.evidence == .disputed)) ∧
    (fundContradiction.maximumAnnual scope).2 = none ∧
    openGuard (fundContradiction.ordinaryWithoutGrant scope fallback) ∧
    (allSupportExcluded.ordinaryWithoutGrant scope fallback).established ∧
    (privateOnly.usesSpecialRoute scope).established := by decide

#print axioms the_two_complete_chronologies_have_to_agree_before_the_increases_share_their_cap
#print axioms a_prospective_adverse_agreement_can_be_invalid_even_before_the_works_have_finished
#print axioms the_first_special_cap_does_not_use_the_old_monthly_rent_required_by_the_combined_cap
#print axioms a_verified_public_grant_is_disputed_when_the_same_application_asserts_no_public_funding


theorem the_ordinary_fallback_also_validates_the_funding_shown_by_its_own_exact_cost_allocation :
    let alternateWithSupport : ModernisationRentIncrease.Review := {fallback with funding := funding}
    let privateFunding : FundingLedger := {funding with
      components := [{receivedGrant with kind := .coversCost .thirdForTenant 260000 .yes}]}
    let privateReview : Review := {fundContradiction with funding := privateFunding}
    let ordinaryPrivate : ModernisationRentIncrease.Review := {fallback with funding := privateFunding}
    (alternateWithSupport.funding.adjustments alternateWithSupport.works alternateWithSupport.costs) =
      some (cents 260000,0) ∧
    (alternateWithSupport.permits scope).established ∧
    (allSupportExcluded.ordinaryWithoutGrant scope fallback).established ∧
    openGuard (allSupportExcluded.ordinaryWithoutGrant scope alternateWithSupport) ∧
    ((allSupportExcluded.ordinaryWithoutGrant scope alternateWithSupport).gaps.any (·.evidence == .disputed)) ∧
    (privateReview.ordinaryWithoutGrant scope ordinaryPrivate).established := by decide

#print axioms the_ordinary_fallback_also_validates_the_funding_shown_by_its_own_exact_cost_allocation

theorem mixed_heat_pump_and_section_43_costs_must_fit_the_same_gross_amount :
    let distinct : PumpBasis := .considered pumpReview noPumpProof ⟨[],.yes⟩ pumpCosts .yes
    let unresolved : PumpBasis := .considered pumpReview noPumpProof ⟨[],.yes⟩ pumpCosts .unknown
    let exact := distinct.adjustedGross heat scope 1000000 200000
    let overlapping := distinct.adjustedGross heat scope 1000000 200001
    let unverified := unresolved.adjustedGross heat scope 1000000 200000
    exact.1.established ∧ exact.2 = some (cents 600000) ∧
    overlapping.1.established false ∧ overlapping.2 = none ∧
    openGuard unverified.1 ∧ unverified.2 = none := by decide

#print axioms mixed_heat_pump_and_section_43_costs_must_fit_the_same_gross_amount

end GermanLegalLean.BGB.IndependentSubsidisedHeatingRent
