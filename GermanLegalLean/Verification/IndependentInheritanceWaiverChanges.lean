import GermanLegalLean.Statutes.BGB.InheritanceWaiverChangesAndGrants
import GermanLegalLean.Verification.IndependentInheritanceWaiverEffects

namespace GermanLegalLean.Verification.IndependentInheritanceWaiverChanges

open GermanLegalLean.BGB

open InheritanceWaiverChangesAndGrants
open InheritanceWaiverFormation (Case Key Agreement Interest NotarialContract)
open GermanLegalLean.Verification.IndependentInheritanceWaiverFormation (context other ev capacity normalized baseline normal formFor reviewed)
open GermanLegalLean.Verification.IndependentInheritanceWaiverEffects (actual release actualChild)
open PerformanceBreach (Occurrence)

set_option maxRecDepth 23000
set_option maxHeartbeats 92000000

def posed (key : Key) (death : Option Occurrence := context.knownOpening) : Agreement :=
  let base := normalized key 48 31
  let leftTime := key.conclusion - 23
  let rightTime := key.conclusion - 7
  {base with
    review.knownOpening := death
    testator.declaration.event := ev (key.contractId ++ " erste Erklärung") leftTime
    testator.declaration.capacity := capacity context.testator leftTime 48
    testator.principal := capacity context.testator leftTime 48
    counterparty.event := ev (key.contractId ++ " zweite Erklärung") rightTime
    counterparty.capacity := capacity other rightTime 31}

def reviewedOwn (a : Agreement) : InheritanceWaiverFormation.Review :=
  let form := {formFor a with
    recordedFirstDeclaration := a.testator.declaration.event.name
    recordedSecondDeclaration := a.counterparty.event.name}
  ⟨a,.notarial form,some ⟨a.key,.descendant 1 .yes⟩⟩
def rescindingKey (time : Tick := 310) : Key :=
  {baseline with kind := .cancel, contractId := "Aufhebungsurkunde B82", act := "Vertrag aus B82 geschlossen", conclusion := time}
def cancellationAt (time : Tick := 310) (death : Option Occurrence := context.knownOpening) : Cancellation :=
  let c := reviewedOwn (posed (rescindingKey time) death)
  ⟨normal,c,normal.contract.key,c.contract.key,.entireOriginalAgreement⟩
def withdrawal := cancellationAt 310 context.knownOpening

theorem a_valid_cancellation_targets_only_that_contract_and_preserves_remainder_or_reported_dispute :
    let wrong := {withdrawal with citedOriginal.contractId := "Ein vorheriger fremder Verzicht"}
    let partly := {withdrawal with extent := .distinctPart "Genau abgrenzbarer Vertragsteil K8" .yes}
    let priorOpen := {actual with opening.materiallyContinuedToTheOpening := .unknown}
    let oldOnly := {withdrawal with rescinding.form := .documentaryWithoutNotarialAct}
    withdrawal.effective.established && wrong.effective.established false && oldOnly.effective.established false &&
    (withdrawal.updateOpening priorOpen).any (·.materiallyContinuedToTheOpening == .no) &&
    (withdrawal.updateOpening actual).any (·.materiallyContinuedToTheOpening == .disputed) &&
    (partly.updateOpening priorOpen).any (·.materiallyContinuedToTheOpening == .unknown) := by
  decide +kernel

theorem a_placeholder_death_on_the_second_contract_does_not_override_the_original_certified_death :
    let idle := {ev "Ungeprüfter vermeintlicher späterer Tod" 619 with established := .unknown}
    let late := cancellationAt 611 (some idle)
    let noSecond := cancellationAt 611 none
    late.original.contract.review.knownOpening.any (·.atTime == 600) && late.effective.established false &&
    noSecond.effective.established false && (late.forOpening actual).established false := by
  decide +kernel

def will : TestamentaryDesignations.Will :=
  ⟨⟨context.id,"Einzelner zugewendeter Erwerb vor Verzicht",context.asOf,.yes⟩,"Testament T19",context.testator,.at 70⟩
def heirGrant : TestamentaryBenefit := ⟨will,ev "Errichtung T19" 70,"Erbeinsetzung K4",other,.heirAppointment,.yes⟩
def legacyGrant : TestamentaryBenefit := ⟨will,ev "Errichtung T19" 70,"Vermächtnis K6",other,.legacy,.yes⟩
def gift (interest : Interest) : InheritanceWaiverFormation.Review :=
  reviewedOwn (posed {baseline with interest := interest, contractId := "Zuwendungsverzicht Z9", act := "Vertrag aus Z9 geschlossen"})
def heirWaiver : GiftWaiver := ⟨gift (.heirByWill will.id heirGrant.clause),.testamentary heirGrant⟩
def legacyWaiver : GiftWaiver := ⟨gift (.legateeByWill will.id legacyGrant.clause),.testamentary legacyGrant⟩

def inherited (p : String := "Vertragspartner R5") : ContractualBenefit :=
  let pronounced := ev "Erbvertrag R8 tatsächlich geschlossen" 65
  let first : InheritanceContractFormation.Party :=
    ⟨context.testator,.testator,.personally context.testator .yes,.yes,capacity context.testator 65 48,.yes,none⟩
  let second : InheritanceContractFormation.Party := ⟨p,.counterpartyOnly,.personally p .yes,.yes,capacity p 65 38,.yes,none⟩
  let doc : InheritanceContractFormation.Contract := ⟨"Erbvertrag R8",context.id,first,second,pronounced,context.asOf,.yes,.yes⟩
  let clause : InheritanceContractDispositions.Disposition := ⟨doc.id,"Drittzuwendung S15",.first,context.testator,.legacy,.contractual .yes,.yes⟩
  ⟨.legallyAssessed doc .yes,clause,other,.yes⟩
def thirdGift := inherited "Vertragspartner R5"
def thirdWaiver : GiftWaiver :=
  ⟨gift (.benefitForThirdPartyOfInheritanceContract thirdGift.contract.document.id thirdGift.clause.clause),.contractual thirdGift⟩

theorem section_2352_distinguishes_the_document_and_role_of_each_benefit_from_a_statutory_waiver :
    let wrongClause := {heirWaiver with original := .testamentary {heirGrant with clause := "Fremde Einsetzung K9"}}
    let futureWill := {heirGrant with will.executed := .at 175, executed.atTime := 175}
    let tooSoon := {heirWaiver with original := .testamentary futureWill}
    let ownParty := {thirdWaiver with original := .contractual (inherited other)}
    heirWaiver.effective.established && legacyWaiver.effective.established && thirdWaiver.effective.established &&
    (thirdWaiver.waiver.ordinaryWaiver .statutoryInheritance).established false && wrongClause.effective.established false &&
    tooSoon.effective.established false && ownParty.effective.established false := by
  decide +kernel

theorem section_2349_correspondence_uses_this_exact_derived_gift_and_respects_independent_appointments :
    let o := release legacyWaiver.waiver
    let descendant := actualChild o
    let s : Successor := ⟨o,descendant,legacyWaiver.waiver.contract.interest,descendant.claimedScope,.derivativeFromWaivingParty .yes⟩
    let independent := {s with basis := .independentDisposition}
    let excludedByTerm := {s with descendant.terms := .expresslyExcludes}
    let falseScope := {s with sourceInterest := heirWaiver.waiver.contract.interest}
    (s.extends legacyWaiver).established && (independent.extends legacyWaiver).established false &&
    (excludedByTerm.extends legacyWaiver).established false && (falseScope.extends legacyWaiver).established false := by
  decide +kernel

#print axioms a_valid_cancellation_targets_only_that_contract_and_preserves_remainder_or_reported_dispute
#print axioms a_placeholder_death_on_the_second_contract_does_not_override_the_original_certified_death
#print axioms section_2352_distinguishes_the_document_and_role_of_each_benefit_from_a_statutory_waiver
#print axioms section_2349_correspondence_uses_this_exact_derived_gift_and_respects_independent_appointments

end GermanLegalLean.Verification.IndependentInheritanceWaiverChanges
