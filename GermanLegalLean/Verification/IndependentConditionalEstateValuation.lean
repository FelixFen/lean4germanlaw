import GermanLegalLean.Statutes.BGB.CompulsoryShareFarmValuation
import GermanLegalLean.Statutes.BGB.CompulsoryShareConditionalValuation

namespace GermanLegalLean.Verification.IndependentConditionalEstateValuation

open GermanLegalLean GermanLegalLean.BGB
open CompulsoryShareBasics (EligibleClaimant LiableHeir ClaimKey QuotaBasis Valuation estateKey)
open CompulsoryShareAssessment (EstateInventory ValuedPosition)
open CompulsoryShareFarmValuation
open CompulsoryShareConditionalValuation
open EstatePartition.Instructions (FarmTakeover)
open PerformanceBreach (Occurrence)
open Std.Internal (mkRat)

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def seen (id : String) (atTime : Tick) : Occurrence := ⟨id,atTime,.yes⟩
private def probate : IntestateSuccession.Context := ⟨"Pflichtteilsverfahren D455","Landgut und bedingte Nachlasspositionen",
  "Tatsächlich verstorbene Person P455","Konkret bezeichneter Nachlass D455",180,620,.yes,.yes,.no⟩
private def living (id : String) : IntestateSuccession.Person := ⟨id,{atFall := .living}⟩
private def creditor : EligibleClaimant := ⟨probate,living "Genaue Pflichtteilsberechtigte D460",.descendant 1 .yes,.no,.no,.no⟩
private def acquirer : EligibleClaimant := {creditor with beneficiary := living "Übernehmendes Kind D461"}
private def successor : LiableHeir := ⟨estateKey probate,acquirer.beneficiary.id,.yes⟩
private def quota : QuotaBasis := .reviewed ⟨creditor.key,mkRat 1 2,.yes⟩
private def farm : FarmKey := ⟨estateKey probate,"Landgut D464",acquirer.beneficiary.id⟩
private def estimated : FarmAppraisal := ⟨farm,180,"EUR",some 17000,215000,some 370000,.yes,.yes⟩
private def dad : EstateInterimAdministration.Estate := ⟨probate.id,probate.description,probate.decedent,probate.estate,
  probate.fallAt,probate.asOf,.yes,.yes⟩
private def participant (id : String) (initial : Evidence) (begin : Tick) : EstateCommunity.Member :=
  ⟨id,initial,begin,620,.yes,.no,some ⟨1,2⟩,.yes⟩
private def together (p : EstateCommunity.Member) : EstatePartition.Matter := ⟨⟨dad,
  [p,participant creditor.beneficiary.id .yes 180,participant "Weitere ursprüngliche Miterbin D466" .yes 180],
  .yes,.yes,.undividedThrough 620 .yes⟩,.asset farm.farm,acquirer.beneficiary.id,.yes,.yes⟩
private def takeover (p : EstateCommunity.Member) : FarmTakeover := ⟨together p,farm.farm,farm.inheritor,
  .yes,.yes,.genuineDoubt,some 17000,.yes,some 215000,.yes⟩
private def onTime := takeover (participant acquirer.beneficiary.id .yes 180)
private def laterMember := takeover (participant acquirer.beneficiary.id .no 360)
private def acquired : CompulsoryShareFarmValuation.Case := ⟨creditor,farm,acquirer,estimated,
  seen "Tatsächlich ausgeübte rechtliche Übernahme D467" 285,.yes,.yes,.yes,.multiplePresumption onTime⟩
private def exactPrice (cents : Nat) : CompulsoryShareFarmValuation.Case :=
  {acquired with basis := .multipleExpress (.different "Formgerechte Anordnung im konkreten Testament D468" cents .yes) .yes}
private def valueForInventory : ValuedPosition := ⟨estateKey probate,farm.farm,180,"EUR",370000,.yes,.estimated .yes .yes⟩

private def observation : ValuedPosition := ⟨estateKey probate,"Für die Bedingung beurteilte Position D470",180,"EUR",16000,.yes,.estimated .yes .yes⟩
private def observedRight : Position := ⟨creditor,observation,.right,"Konkret belegte Bedingung D471",.suspensive,.yes⟩
private def observedDebt : Position := {observedRight with direction := .liability}
private def endingRight : Position := {observedRight with kind := .resolutive}
private def endingDebt : Position := {observedDebt with kind := .resolutive}
private def occurrence : Change := ⟨creditor.key,observation.position,observedRight.legalBasis,
  seen "Rechtlich festgestellter Eintritt der konkreten Bedingung D473" 300,.conditionOccurs .yes⟩
private def account (currency : String) (amount : Nat) : ValuedPosition :=
  ⟨estateKey probate,"Unstreitiges Nachlassguthaben D474",180,currency,amount,.yes,.appraised .yes⟩
private def baseInventory (currency : String) (entry : Nat) : EstateInventory := ⟨creditor,currency,
  [⟨account currency 80000,.otherwiseEstablished .no⟩,⟨{observation with currency := currency,amount := entry},.otherwiseEstablished .no⟩],[],.yes⟩
private def previous : EstateInventory := baseInventory "EUR" 0
private def authority : AdministrationReview := ⟨creditor.key,observation.position,successor,.yes,.yes⟩

set_option maxRecDepth 26000
set_option maxHeartbeats 92000000

theorem the_same_lawfully_taken_farm_and_an_inclusive_prices_range_are_needed :
    onTime.inDoubt.established ∧ acquired.value = some 215000 ∧
    (acquired.forAssessment valueForInventory).map ValuedPosition.amount = some 215000 ∧
    (acquired.forAssessment {valueForInventory with forFallAt := 181}).isNone ∧
    ( {acquired with exactlyThisFarmAcquiredFromEstate := .no}.value) = none ∧
    ( {acquired with acquisition := seen "Behauptete Übernahme vor dem Erbfall" 177}.value) = none ∧
    ( {acquired with acquirer.relation := .other}.value) = none ∧
    (exactPrice 215000).value = some 215000 ∧ (exactPrice 370000).value = some 370000 ∧
    (exactPrice 214999).value = none ∧ (exactPrice 370001).value = none ∧
    unresolved ({exactPrice 300000 with appraisal.qualifiedAppraisedThreshold := .unknown}.usesSpecifiedMultipleHeirPrice) :=
  by decide +kernel

theorem a_later_coheir_status_cannot_support_an_acquisition_against_confirmed_earlier_nonmembership :
    let contradictory := {acquired with basis := .multiplePresumption laterMember}
    (laterMember.matter.community.memberAt farm.inheritor acquired.acquisition.atTime [jointSource]).established false ∧
    laterMember.inDoubt.established ∧ !contradictory.usesOrdinaryFarmValue.established ∧
    contradictory.value = none ∧ disputed contradictory.usesOrdinaryFarmValue := by decide +kernel

theorem the_sole_heir_needs_their_own_applicable_value_instruction :
    let lone := {acquired with
      positionAsCoheirAtTaking := .no
      basis := .soleHeir (.different "Ausdrückliche Anordnung des Pflichtteilswerts D475" 330000 .yes) .yes}
    lone.value = some 330000 ∧
    ( {lone with basis := .soleHeir (.different "Andere Anordnung D476" 390000 .yes) .yes}.value) = none ∧
    unresolved ({lone with basis := .soleHeir .unknown .yes}.usesSoleValuation) ∧
    disputed ({lone with positionAsCoheirAtTaking := .yes}.usesSoleValuation) := by decide +kernel

theorem legal_changes_use_the_right_directions_and_a_proved_initial_inventory :
    observedRight.initial = some 0 ∧ observedDebt.initial = some 0 ∧
    endingRight.initial = some 16000 ∧ endingDebt.initial = some 16000 ∧
    occurrence.delta observedRight = some 16000 ∧ occurrence.delta observedDebt = some (-16000) ∧
    occurrence.delta endingRight = some (-16000) ∧ occurrence.delta endingDebt = some 16000 ∧
    occurrence.effectOnCompulsoryValue observedRight previous quota = some (mkRat 4000 1) ∧
    occurrence.effectOnCompulsoryValue observedRight (baseInventory "EUR" 16000) quota = none ∧
    ({occurrence with occurrence.atTime := 180}.current observedRight) = none ∧
    disputed ({occurrence with occurrence.atTime := 175}.bound observedRight) ∧
    ({occurrence with position := "Unbeteiligte Nachlassposition"}.delta observedRight) = none := by decide +kernel

theorem the_same_book_entry_in_another_currency_cannot_receive_an_unconverted_change :
    let foreign := baseInventory "CHF" 0
    foreign.complete.established ∧ foreign.currency ≠ observedRight.valuation.currency ∧
    occurrence.delta observedRight = some 16000 ∧
    occurrence.effectOnCompulsoryValue observedRight foreign quota = none := by decide +kernel

theorem the_prior_negative_finding_does_not_conflict_with_an_initially_conditional_right :
    let preliminary := {occurrence with
      occurrence := seen "Frühere sachbezogene Prüfung ohne Bedingungseintritt D481" 162
      result := .conditionOccurs .no}
    !preliminary.conflictsWithInitial observedRight ∧
    preliminary.delta observedRight = none ∧
    (observedRight.findings (some preliminary) none).any (fun f =>
      f.id == "2313-suspensively-conditioned-position-is-not-counted-in-the-initial-valuation" && f.guard.established) := by decide +kernel

theorem an_unresolved_estimate_does_not_block_initial_legal_inclusion_of_a_resolutive_right :
    let pendingValuation := {endingRight with valuation.method := .estimated .yes .unknown}
    pendingValuation.bound.established ∧ pendingValuation.initial = none ∧
    (pendingValuation.findings none none).any (fun f =>
      f.id == "2313-resolutively-conditioned-position-is-included-as-if-unconditional" && f.guard.established) ∧
    (pendingValuation.findings none none).any (fun f =>
      f.id == "2313-amount-of-the-initially-included-position-is-established" && unresolved f.guard) := by decide +kernel

theorem the_administration_step_attaches_to_the_specific_insecure_or_uncertain_right :
    let unassessed := {observedRight with kind := .uncertainRight}
    let risky := {observedRight with kind := .insecureRight}
    let debt := {observedDebt with kind := .doubtfulLiability}
    (authority.bound unassessed .uncertainRight establishSource).established ∧
    (authority.bound risky .insecureRight pursueSource).established ∧
    (authority.bound debt .insecureRight pursueSource).established false ∧
    ( {authority with theConcreteStepCorrespondsToProperAdministration := .no}.bound risky .insecureRight pursueSource).established false :=
  by decide +kernel

#print axioms the_same_lawfully_taken_farm_and_an_inclusive_prices_range_are_needed
#print axioms a_later_coheir_status_cannot_support_an_acquisition_against_confirmed_earlier_nonmembership
#print axioms the_sole_heir_needs_their_own_applicable_value_instruction
#print axioms legal_changes_use_the_right_directions_and_a_proved_initial_inventory
#print axioms the_same_book_entry_in_another_currency_cannot_receive_an_unconverted_change
#print axioms the_prior_negative_finding_does_not_conflict_with_an_initially_conditional_right
#print axioms an_unresolved_estimate_does_not_block_initial_legal_inclusion_of_a_resolutive_right
#print axioms the_administration_step_attaches_to_the_specific_insecure_or_uncertain_right

end GermanLegalLean.Verification.IndependentConditionalEstateValuation
