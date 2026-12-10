import GermanLegalLean.Statutes.BGB.InspectionPresentation

namespace GermanLegalLean.Verification.IndependentInspection

open GermanLegalLean.BGB

open InspectionRights InspectionPresentation

private def key : InspectionKey := ⟨"Historische Pressform W28","Lidia Berner","Roger Cordes","Prüfung einer vertraglichen Fehlerbehebung"⟩
private def scope : InspectionScope := ⟨key,60,.yes,.yes⟩
private def claim : ClaimInRespectOfThing := ⟨key,"Anspruch auf Ersatz wegen Rissbildung am Original"⟩
private def thing : ThingReview := ⟨scope,.yes,[.toVerifyClaim claim .yes .yes],.yes⟩
private def demand : PresentationRequest := ⟨.thing thing,⟨"Zugegangene Vorlegungsaufforderung R9",52,.yes⟩,.yes⟩
private def repeatDemand : PresentationRequest := {demand with request := ⟨"Eigenständige zweite Vorlegungsaufforderung R10",55,.yes⟩}
private def origin : Location := ⟨key,"Werkhalle Süd",60,.yes⟩
private def ownerChange : ChangeOfLocation := ⟨demand.key,⟨"Ortsbegehren des Besitzers",53,.yes⟩,key.possessor,"Museumslager Nord",.yes⟩
private def callerChange : ChangeOfLocation := ⟨demand.key,⟨"Ortsbegehren der Antragstellerin",54,.yes⟩,key.applicant,"Prüflabor Ost",.yes⟩
private def place : PlaceReview := ⟨origin,[ownerChange,callerChange],.yes⟩
private def documentKey : InspectionKey := {key with subject := "Protokoll D18"}
private def document : DocumentReview := ⟨{scope with key := documentKey},.yes,.yes,[],.yes⟩
private def fromInterest : DocumentGround := .preparedInApplicantsInterest documentKey .yes
private def fromRelation : DocumentGround := .recordsLegalRelationship documentKey "Franka Pahl" "Abwicklung Eigentumsvorbehalt V16" .yes
private def fromDirectTalks : DocumentGround := .containsNegotiations documentKey "Vertragsgespräche R22" (.direct "Ulrich Bartz") .yes
private def fromSharedBroker : DocumentGround := .containsNegotiations documentKey "Vertragsgespräche R22"
  (.withCommonIntermediary "Ulrich Bartz" "Ulrich Bartz" "Helene Montag" .yes) .yes
private def notSharedBroker : DocumentGround := .containsNegotiations documentKey "Vertragsgespräche R22"
  (.withCommonIntermediary "Ulrich Bartz" "Ulrich Bartz" "Helene Montag" .no) .yes
private def requirements : CostAndSecurityReview := ⟨demand.key,.found 2000,
  .credited key.applicant key.possessor ⟨"Konkreter Vorschuss C18 zur ersten Aufforderung R9",58,.yes⟩ 2000 .yes .unknown,
  .provided key.possessor ⟨"Vollwirksame Sicherheit S17 für diese Gefahr",59,.yes⟩ .yes .unknown⟩
private def knownNeither : CostAndSecurityReview := {requirements with advance := .unknown,security := .unknown}
private def onlyLaterOne : CostAndSecurityReview := {requirements with
  advance := .credited key.applicant key.possessor ⟨"Später Einzelvorschuss C32",72,.yes⟩ 2000 .yes .unknown}
private def onlyLaterSecurity : CostAndSecurityReview := {requirements with
  security := .provided key.possessor ⟨"Später Einzelsicherungsakt S52",74,.yes⟩ .yes .unknown}
private def openIssue (g : Guard) : Bool := !g.established && !g.established false

theorem physical_inspection_requires_the_actual_possessor_and_an_interest_linked_to_the_claim :
    (thing.mayRequireInspection 60).established ∧
    ({thing with grounds := [.existingClaim claim .yes .yes]}.mayRequireInspection 60).established ∧
    ({thing with scope.exactObjectIsInTheNamedPersonsPossession := .no}.mayRequireInspection 60).established false ∧
    ({thing with grounds := [.toVerifyClaim claim .yes .no]}.mayRequireInspection 60).established false ∧
    openIssue ({thing with grounds := [.toVerifyClaim {claim with key.possessor := "Andere Besitzerin"} .yes .yes]}.mayRequireInspection 60) ∧
    openIssue (thing.mayRequireInspection 61) ∧
    openIssue ({thing with grounds := [.existingClaim claim .no .yes],otherGroundsFullyExamined := .unknown}.mayRequireInspection 60) ∧
    ({thing with grounds := [.existingClaim claim .no .yes,.toVerifyClaim {claim with claim := "Gewährleistung auf anderer Grundlage"} .yes .yes]}.mayRequireInspection 60).established ∧
    ({thing with grounds := [.existingClaim claim .no .yes]}.mayRequireInspection 60).established false := by decide

theorem the_three_document_grounds_and_both_negotiation_patterns_are_independent :
    ({document with grounds := [fromInterest]}.mayRequireAccess 60).established ∧
    ({document with grounds := [fromRelation]}.mayRequireAccess 60).established ∧
    ({document with grounds := [fromDirectTalks]}.mayRequireAccess 60).established ∧
    ({document with grounds := [fromSharedBroker]}.mayRequireAccess 60).established ∧
    ({document with grounds := [notSharedBroker]}.mayRequireAccess 60).established false ∧
    ({document with grounds := [fromInterest],applicantHasLegalInterestInInspection := .no}.mayRequireAccess 60).established false ∧
    openIssue ({document with grounds := [notSharedBroker],completeDocumentBasisExamined := .unknown}.mayRequireAccess 60) := by decide

theorem either_party_can_seek_a_different_place_without_shifting_the_requesters_burden :
    ({place with requests := []}.findings demand 60).any (fun b => b.supported && b.outcome == origin.place) ∧
    (ownerChange.applies demand origin 60).established ∧
    (callerChange.applies demand origin 60).established ∧
    !({place with requests := [ownerChange]}.findings demand 60).any (fun b => b.supported && b.outcome == origin.place) ∧
    place.unresolvedPlaces demand 60 ∧
    ({ownerChange with party := "Nicht beteiligte dritte Person"}.applies demand origin 60).established false ∧
    ({ownerChange with goodCauseForThisDifferentPlace := .no}.applies demand origin 60).established false ∧
    (demand.bearsCostsAndRisk 60).established ∧
    demand.access.key.applicant = key.applicant := by decide

theorem refusal_is_distinct_from_the_inspection_right_and_needs_the_pertinent_advance_and_risk :
    (requirements.possessorMayRefuse demand 60).established false ∧
    ({requirements with advance := .unpaid .yes}.possessorMayRefuse demand 60).established ∧
    ({requirements with security := .missing .yes}.possessorMayRefuse demand 60).established ∧
    (requirements.advanced demand 60).established ∧
    ({requirements with costsToAdvance := .found 0,advance := .unknown,security := .notRequired .yes}.possessorMayRefuse demand 60).established false ∧
    openIssue (knownNeither.possessorMayRefuse demand 60) ∧
    openIssue ({requirements with key.inspection.subject := "Fremder Gegenstand"}.possessorMayRefuse demand 60) ∧
    (demand.access.established 60).established := by decide

theorem past_refusal_does_not_follow_from_the_future_candidate_without_a_complete_record :
    openIssue (onlyLaterOne.possessorMayRefuse demand 60) ∧
    openIssue (onlyLaterSecurity.possessorMayRefuse demand 60) ∧
    ({requirements with advance := .credited key.applicant key.possessor ⟨"Später gebucht und übriger Verlauf geprüft",72,.yes⟩ 2000 .yes .yes}.possessorMayRefuse demand 60).established ∧
    ({requirements with security := .provided key.possessor ⟨"Später gestellt und fehlende vorherige Sicherung geprüft",74,.yes⟩ .yes .yes}.possessorMayRefuse demand 60).established := by decide

theorem the_same_advance_must_not_be_reused_for_a_separate_unlinked_demand :
    demand.request.name ≠ repeatDemand.request.name ∧
    (requirements.possessorMayRefuse demand 60).established false ∧
    openIssue (requirements.possessorMayRefuse repeatDemand 60) ∧
    openIssue (ownerChange.applies repeatDemand origin 60) := by decide

#print axioms physical_inspection_requires_the_actual_possessor_and_an_interest_linked_to_the_claim
#print axioms the_three_document_grounds_and_both_negotiation_patterns_are_independent
#print axioms either_party_can_seek_a_different_place_without_shifting_the_requesters_burden
#print axioms refusal_is_distinct_from_the_inspection_right_and_needs_the_pertinent_advance_and_risk
#print axioms past_refusal_does_not_follow_from_the_future_candidate_without_a_complete_record
#print axioms the_same_advance_must_not_be_reused_for_a_separate_unlinked_demand

end GermanLegalLean.Verification.IndependentInspection
