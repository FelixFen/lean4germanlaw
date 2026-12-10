import GermanLegalLean.Statutes.BGB.WorkCompletionAndSecurity

namespace GermanLegalLean.BGB.IndependentWorkCompletionAndSecurity

open Std.Time
open AvoidanceGrounds (Moment)
open WorkAcceptance (Scope)
open WorkContracts (Review WorkRef)
open WorkRemuneration (Fee)
open WorkRiskAndEnding (AllocableWorkFailure DispatchRisk LossReview PriorWorkCosts)
open WorkCompletionAndSecurity
open WorkContracts.Examples (day)

def whenDay (d : Day.Ordinal) : Moment := day 2029 10 d
def contract : WorkRef := ⟨"Vollendungsfall N14", "Unternehmer R", "Besteller L", "Erfolg des Werkvorhabens F14"⟩
def review : Review := ⟨contract,whenDay 25,.occurred (whenDay 2),.yes,.yes,.yes⟩
def scope : Scope := ⟨review,.whole,.unknown⟩
def ended : CompletionInLieu := ⟨"Vollendung E7",⟨scope.key,.occurred (whenDay 12),.yes⟩,.yes,.yes⟩
def price : Fee := ⟨scope.key,"Werklohn E14",.yes,.unknown,.yes,.found 240000⟩
def unpaid : InterestAtCompletion := ⟨scope.key,price.id,.yes,.no⟩
def damage (d : Day.Ordinal) : LossReview :=
  ⟨scope.key,.occurred (whenDay d),.yes,.found none,.found none,.found none⟩
def materialFailure (d : Day.Ordinal) : AllocableWorkFailure :=
  ⟨damage d,.deteriorated,"Bruch des geprüften, vom Besteller gestellten Teils",.yes,.yes,.no⟩
def shipped : DispatchRisk :=
  ⟨scope.key,"Versendung W5",.occurred (whenDay 8),"Werkstatt","Nachbarort","Frachtführer K",
    .freightCarrier,.yes,.yes,.yes⟩

def construction := WorkDefectLimitation.Examples.building
def constructionScope : Scope := ⟨construction.review,.whole,.unknown⟩
def endOfConstruction : CompletionInLieu :=
  ⟨"Vollendung Bau Z8",⟨constructionScope.key,.occurred (day 2029 9 5),.yes⟩,.yes,.yes⟩
def constructionClocks (c : CompletionInLieu) : Option (PlainDate × PlainDate) := do
  let event ← c.forLimitation constructionScope
  let usual := {construction.clock with beginning := event}
  let concealed := {usual with contractorFraudulentlyConcealedThisDefect := .yes}
  let normalLast ← usual.lastDay construction.defect construction.review
  let concealedLast ← concealed.lastDay construction.defect construction.review
  return (normalLast,concealedLast)

def yardRef : WorkRef := ⟨"Werftvertrag A77","Werftinhaber R","Bootseigner L","Werftarbeiten am Schiff A9"⟩
def yardScope : Scope := {scope with context.ref := yardRef}
def invoice : WorkClaim := ⟨yardScope.key,"Werftlohn MM",.yes⟩
def yard : ShipyardFacts :=
  ⟨yardScope.key,"Schiff A9",yardRef.contractor,"Werft MW5",.yes,.yes,.repair .yes,.unknown⟩
def limitCosts : PriorWorkCosts := ⟨yardScope.key,.found 805500,.found 94080,.yes⟩
def lienCandidate : LienFacts :=
  ⟨invoice,yard.vesselId,yardRef.contractor,.occurred (whenDay 1),.occurred (whenDay 7),.yes,.yes,.yes,.yes,.forRepair .yes⟩
def separateObject : LienFacts := {lienCandidate with physicalThing := "Selbständige Taucherpumpe P90"}

def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 8192
set_option maxHeartbeats 22000000

theorem completion_is_the_specific_five_year_clock_and_floor_when_the_defect_was_concealed :
    constructionClocks endOfConstruction = some ((day 2034 9 5).day,(day 2034 9 5).day) ∧
    constructionClocks {endOfConstruction with acceptanceExcludedByNature := .no} = none ∧
    constructionClocks {endOfConstruction with completion.key.contract.id := "Fremdes Bauwerk"} = none ∧
    constructionClocks {endOfConstruction with completion.occurred := .unknown} = none := by decide

theorem maturity_and_interest_use_completion_and_their_own_facts :
    (ended.forRemuneration price scope).guard.established ∧
    (ended.forRemuneration price scope).payableBy.map (·.day) = some (whenDay 12).day ∧
    (ended.forInterest unpaid price scope).established ∧
    (ended.forInterest {unpaid with deferred := .yes} price scope).established false ∧
    openIssue (ended.forInterest {unpaid with stillUnpaid := .unknown} price scope) ∧
    ({ended with acceptanceExcludedByNature := .no}.forRemuneration price scope).guard.established false ∧
    ({ended with completion.occurred := .occurred (whenDay 29)}.forRemuneration price scope).guard.established false := by decide

theorem the_same_loss_switches_the_ordinary_risk_at_completion_and_shipping_remains_independent :
    (ended.contractorRisk (damage 10) scope).established ∧
    (ended.forFailure (materialFailure 10) scope).established ∧
    (ended.exposureBeforeLoss (damage 14) scope).established ∧
    (ended.contractorRisk (damage 14) scope).established false ∧
    (ended.forFailure (materialFailure 14) scope).established false ∧
    openIssue (ended.forFailure (materialFailure 12) scope) ∧
    (ended.contractorRisk {damage 10 with dispatch := .found (some shipped)} scope).established false ∧
    (ended.forFailure {materialFailure 10 with contractorResponsibleCauseContributed := .yes} scope).established false := by decide

theorem a_rejected_or_future_completion_record_does_not_establish_absence :
    let rejected := {ended with legallyCompleteForThisQuestion := .no}
    let future := {ended with completion.occurred := .occurred (whenDay 29)}
    let explicitAbsence := {ended with
      completion.occurred := .absent
      completion.workActuallyFinished := .no
      legallyCompleteForThisQuestion := .no}
    let contradicted := {explicitAbsence with completion.workActuallyFinished := .yes}
    openIssue (contradicted.forFailure (materialFailure 14) scope) ∧
    (contradicted.beforeLoss (damage 14) scope).gaps.any (fun premise => premise.evidence == .disputed) ∧
    openIssue (rejected.beforeLoss (damage 14) scope) ∧
    openIssue (rejected.contractorRisk (damage 14) scope) ∧
    openIssue (rejected.forFailure (materialFailure 14) scope) ∧
    openIssue (future.beforeLoss (damage 14) scope) ∧
    openIssue (future.forFailure (materialFailure 14) scope) ∧
    (explicitAbsence.beforeLoss (damage 14) scope).established false ∧
    (explicitAbsence.contractorRisk (damage 14) scope).established ∧
    (explicitAbsence.forFailure (materialFailure 14) scope).established := by decide

theorem lien_formation_checks_title_possession_claim_and_distinct_legal_object :
    (lienCandidate.arises yardScope (.inapplicable .yes)).established ∧
    (lienCandidate.arises {yardScope with context.asOf := whenDay 8} (.inapplicable .yes)).established ∧
    ({lienCandidate with customerOwnsThingAtCreation := .no}.arises yardScope (.inapplicable .yes)).established false ∧
    openIssue ({lienCandidate with legallyHoldsThingAtCreation := .unknown}.arises yardScope (.inapplicable .yes)) ∧
    ({lienCandidate with legallyHoldsThingAtCreation := .no}.arises yardScope (.inapplicable .yes)).established false ∧
    ({lienCandidate with claim.owedByThisCustomerUnderWorkContract := .no}.arises yardScope (.inapplicable .yes)).established false ∧
    ({lienCandidate with tookPossession := .occurred (whenDay 11)}.arises yardScope (.inapplicable .yes)).established false ∧
    ({lienCandidate with route := .other}.arises yardScope (.inapplicable .yes)).established false := by decide

theorem shipyard_exclusion_is_proven_without_knowing_the_mortgage_amount_and_uses_object_identity :
    (yard.excludesLien yardScope).established ∧
    (lienCandidate.shipyardException yardScope (.documented yard)).established ∧
    (lienCandidate.arises yardScope (.documented yard)).established false ∧
    openIssue (yard.fullCoverage yardScope invoice) ∧ openIssue (yard.toDate yardScope invoice) ∧
    yard.partialCoverage yardScope invoice limitCosts = none ∧
    openIssue (separateObject.arises yardScope (.documented yard)) ∧
    (separateObject.arises yardScope (.inapplicable .yes)).established := by decide

theorem unfinished_shipyard_security_is_past_work_plus_distinct_expenditure :
    let partialYard := {yard with wholeWorkComplete := .no}
    (partialYard.demand yardScope invoice).established ∧
    (partialYard.fullCoverage yardScope invoice).established false ∧
    partialYard.partialCoverage yardScope invoice limitCosts = some 899580 ∧
    partialYard.partialCoverage yardScope invoice {limitCosts with bothCalculatedWithoutOverlap := .no} = none ∧
    partialYard.partialCoverage yardScope invoice {limitCosts with key.contract.id := "Fremder Auftrag"} = none ∧
    (yard.fullCoverage yardScope {invoice with owedByThisCustomerUnderWorkContract := .no}).established false := by decide

#print axioms completion_is_the_specific_five_year_clock_and_floor_when_the_defect_was_concealed
#print axioms maturity_and_interest_use_completion_and_their_own_facts
#print axioms the_same_loss_switches_the_ordinary_risk_at_completion_and_shipping_remains_independent
#print axioms a_rejected_or_future_completion_record_does_not_establish_absence
#print axioms lien_formation_checks_title_possession_claim_and_distinct_legal_object
#print axioms shipyard_exclusion_is_proven_without_knowing_the_mortgage_amount_and_uses_object_identity
#print axioms unfinished_shipyard_security_is_past_work_plus_distinct_expenditure

end GermanLegalLean.BGB.IndependentWorkCompletionAndSecurity
