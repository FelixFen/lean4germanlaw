import GermanLegalLean.Verification.IndependentInheritanceWaiverCourt
import GermanLegalLean.Verification.IndependentInheritanceWaiverFormation

namespace GermanLegalLean.Verification.IndependentInheritanceWaiverChronology

open GermanLegalLean.BGB

open InheritanceWaiverFormation
open GermanLegalLean.Verification.IndependentInheritanceWaiverFormation (context normal other)
open GermanLegalLean.Verification.IndependentInheritanceWaiverCourt (court guardian role approved deal decision event assembled classified afterConclusion)

set_option maxRecDepth 23000
set_option maxHeartbeats 92000000

def responseRequested (requestAt cutoff : Tick) : AdultCareApprovalProcedure.ApprovalDemand :=
  ⟨deal.reference,event "Konkrete Aufforderung zur Mitteilung Q51" other guardian deal.transaction.id requestAt,
    role requestAt,.yes,some cutoff,.yes⟩

theorem the_1856_period_requires_an_effective_request_after_the_complete_contract :
    let prematurelyRequested := responseRequested 123 205
    let properlyRequested := responseRequested 152 216
    let hEarly := {afterConclusion with demand := .documented prematurelyRequested .yes}
    let hProper := {afterConclusion with demand := .documented properlyRequested .yes}
    let early := assembled (classified normal.contract.document) hEarly
    let proper := assembled (classified normal.contract.document) hProper
    prematurelyRequested.received.event.time == some 123 && properlyRequested.received.event.time == some 152 &&
    normal.contract.concluding.atTime == 132 && (prematurelyRequested.receivedFor deal).established &&
    (early.ordinaryWaiver .statutoryInheritance).established && (proper.ordinaryWaiver .statutoryInheritance).established false := by
  decide +kernel

theorem final_prior_consent_between_offer_and_contract_remains_prior_consent :
    let court := decision 108 112 117
    let h := approved court 150
    let scope := classified normal.contract.document
    let forLater := assembled scope h
    let forPrior := {forLater with contract.testator.declaration.appearance := .represented (.caretaker guardian scope (.previous h))}
    court.effectiveAt == some 117 && h.deal.actAt == 100 && forPrior.contract.concluding.atTime == 132 &&
    h.needsLaterApproval.established && (forPrior.ordinaryWaiver .statutoryInheritance).established &&
    (forLater.ordinaryWaiver .statutoryInheritance).established false := by
  decide +kernel

def ownApproval (termination : Tick) : AdultCareApprovalProcedure.ContractHistory :=
  let ended : AdultCareApprovalProcedure.EndOfGuardianship := ⟨deal.reference,
    event "Belegtes Ende der einschlägigen Betreuung E20" court guardian deal.transaction.id termination,court,.yes⟩
  let acted : AdultCareApprovalProcedure.PersonalApproval := ⟨deal.reference,
    event "Tatsächliche wirksame Genehmigung der wieder selbst handelnden betroffenen Person" context.testator other deal.transaction.id 151,.yes⟩
  {afterConclusion with
    court := .absentAfterReview
    delivery := .absentAfterReview
    ended := .documented ended .yes
    personal := .documented acted .yes}

theorem the_end_of_care_may_precede_acceptance_when_the_guardian_already_acted_and_the_person_validly_approves_the_contract :
    let earlier := ownApproval 116
    let later := ownApproval 140
    let scope := classified normal.contract.document
    let beforeAcceptance := assembled scope earlier
    let afterAcceptance := assembled scope later
    earlier.personallyApprovedOnTime.established && (beforeAcceptance.ordinaryWaiver .statutoryInheritance).established &&
    (afterAcceptance.ordinaryWaiver .statutoryInheritance).established := by
  decide +kernel

#print axioms the_1856_period_requires_an_effective_request_after_the_complete_contract
#print axioms final_prior_consent_between_offer_and_contract_remains_prior_consent
#print axioms the_end_of_care_may_precede_acceptance_when_the_guardian_already_acted_and_the_person_validly_approves_the_contract

end GermanLegalLean.Verification.IndependentInheritanceWaiverChronology
