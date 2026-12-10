import GermanLegalLean.Statutes.BGB.PartnershipSubsequentLiabilityCases

namespace GermanLegalLean.Verification.IndependentPartnershipAcknowledgementScope

open GermanLegalLean.BGB

open BGB.PartnershipSubsequentLiability
open BGB.PartnershipSubsequentLiabilityCases (amountReview partialAck)
open BGB.PartnershipMembershipTerminationCases.Fixtures (event matter)

set_option maxRecDepth 19000
set_option maxHeartbeats 2300000

private def target : Assessment := amountReview "Anerkannter Teilabschnitt A" 350
private def completePositive : Preservation := {partialAck with extent := .entire}
private def denialAtTarget : Preservation :=
  {partialAck with extent := target.requestedExtent, correctEffectAgainstThisPersonForThisClaimAndExtent := .no}
private def deniedOccurrence : Preservation := {denialAtTarget with act.established := .no}

private def disputedGuard (g : Guard) : Bool := g.premises.any (fun p => p.evidence == Evidence.disputed)
private def unresolved (g : Guard) : Bool := !g.established && !g.established false

theorem positive_whole_scope_contradicts_denial_of_the_exact_constituent_claim :
    let a := {target with preservation := [completePositive,denialAtTarget]}
    let b := {a with requestedExtent := .entire}
    unresolved (a.continues matter) = true ∧ disputedGuard (a.continues matter) = true ∧
    unresolved (b.continues matter) = true ∧ disputedGuard (b.continues matter) = true := by decide +kernel

theorem contradictory_occurrence_evidence_is_independent_of_the_amount_scope :
    let unknownAct := {deniedOccurrence with extent := .amountPart "Andere Teilposition desselben Anspruchs" ⟨600,"EUR"⟩}
    let a := {target with preservation := [completePositive,unknownAct]}
    unresolved (a.continues matter) = true ∧ disputedGuard (a.continues matter) = true := by decide +kernel

theorem denying_the_larger_amount_can_leave_a_smaller_acknowledgement_intact :
    let higher := {denialAtTarget with extent := .amountPart "Anerkannter Teilabschnitt A" ⟨500,"EUR"⟩}
    let a := {target with preservation := [partialAck,higher]}
    (a.continues matter).established = true ∧ disputedGuard (a.continues matter) = false := by decide +kernel

theorem separate_effective_judgment_can_preserve_a_claim_despite_a_disputed_acknowledgement :
    let title := {partialAck with act := event "Späteres wirksames rechtskräftiges Urteil über den Teilanspruch" 575,kind := .finalJudgment}
    let a := {target with preservation := [completePositive,denialAtTarget,title]}
    (a.continues matter).established = true ∧ disputedGuard (a.continues matter) = true := by decide +kernel

#print axioms positive_whole_scope_contradicts_denial_of_the_exact_constituent_claim
#print axioms contradictory_occurrence_evidence_is_independent_of_the_amount_scope
#print axioms denying_the_larger_amount_can_leave_a_smaller_acknowledgement_intact
#print axioms separate_effective_judgment_can_preserve_a_claim_despite_a_disputed_acknowledgement

end GermanLegalLean.Verification.IndependentPartnershipAcknowledgementScope
