import GermanLegalLean.Statutes.BGB.CompulsoryShareClaimSuccession
import GermanLegalLean.Verification.IndependentCompulsoryShareEqualization
import GermanLegalLean.Verification.IndependentCompulsoryClaimFixtures

namespace GermanLegalLean.IndependentCompulsoryShare2317

open GermanLegalLean GermanLegalLean.BGB
open CompulsoryShareBasics (ExclusionByDisposition LiableHeir)
open CompulsoryShareClaimSuccession
open GermanLegalLean.IndependentCompulsoryShare2316 (claimant event review remainingHeir)
open GermanLegalLean.Independent2316Fixtures (first second fallAt asOf gifts)
open GermanLegalLean.Independent2317Fixtures (assigned)
open Std.Internal (mkRat)

private def unrelated (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def servedOn : LiableHeir := ⟨(claimant).key.estate,second,.yes⟩
private def disinherited : ExclusionByDisposition := ⟨(claimant).key,"Testament S15","Ausschluss durch Anordnung S16",.yes⟩
private def isExcluded : Entitlement := .excluded disinherited

private def ordinaryClaim : Claim :=
  ⟨claimant,servedOn,⟨"Pflichtteilsforderung F74",isExcluded.origin.getD "",second,first⟩,
    event "Erbfall des zuerst Verstorbenen H82" fallAt,isExcluded⟩
private def directHeir := "Spätere Erbin L23"
private def creditorDeath := event "Eigenständiger späterer Erbfall H83" 410

private def later : InheritedClaim :=
  ⟨(claimant).key,ordinaryClaim.identity,
    ⟨"Zweite Nachlassakte L24","Nachlass der später verstorbenen Pflichtteilsberechtigten",
     first,"Späterer Nachlass L24",directHeir,410,asOf,.yes,.yes⟩,
   creditorDeath,directHeir,.directlyDevolved directHeir .yes,.whole,.yes,.yes⟩

private def assignment : AssignmentReview :=
  let part : ClaimReleaseAndAssignment.PartRef := ⟨ordinaryClaim.identity,.whole⟩
  ⟨(claimant).key,{assigned with
    claim.portion := part
    agreement.left := first
    agreement.target := part
    creditor.target := part
    creditor.party := first
    life := .existing ordinaryClaim.opening .yes
    content := assigned.content.map (fun compare => {compare with target := part, originalCreditor := first})
    attachment := assigned.attachment.map (fun attaches => {attaches with target := part})}⟩

private def inheritanceId := "2317-actual-later-succession-vests-this-claim-in-the-identified-heir"
private def assignmentId := "2317-actual-valid-assignment-vests-this-compulsory-share-claim-in-the-assignee"
private def emergenceId := "2317-the-particular-compulsory-share-claim-originates-at-the-opening-of-inheritance"

set_option maxRecDepth 46000
set_option maxHeartbeats 120000000

theorem an_effective_compulsory_claim_arises_on_the_first_death_when_its_own_legal_basis_is_proved :
    ordinaryClaim.arises.established ∧
    ordinaryClaim.findings.any (fun f => f.id == emergenceId && f.guard.established && f.eventAt == some fallAt) ∧
    ordinaryClaim.assignable.established ∧ ordinaryClaim.inheritable.established ∧
    ({ordinaryClaim with identity.legalOrigin := "Andere testamentarische Klausel S17"}.arises).established false ∧
    ({ordinaryClaim with opening.atTime := 243}.arises).established false ∧
    unrelated ({ordinaryClaim with basis := .unknown}.arises) ∧
    ({ordinaryClaim with basis := .excluded {disinherited with
        effectiveExclusionFromSuccessionForThisPerson := .no}}.arises).established false := by decide +kernel

theorem actual_inheritance_of_the_claim_needs_the_later_death_and_that_extent_in_the_later_estate :
    (later.conveys ordinaryClaim).established ∧
    (ordinaryClaim.findings (some later)).any (fun f =>
      f.id == inheritanceId && f.guard.established && f.eventAt == some 410) ∧
    unrelated ({later with rightBelongedToDeceasedAtLaterDeath := .unknown}.conveys ordinaryClaim) ∧
    ({later with laterEstate.decedent := "Andere verstorbene Person"}.conveys ordinaryClaim).established false ∧
    ({later with right.id := "Andere Forderung F75"}.conveys ordinaryClaim).established false ∧
    disputed ({later with laterDeath.name := ordinaryClaim.opening.name}.conveys ordinaryClaim) := by decide +kernel

theorem a_concrete_legal_assignment_remains_separate_from_the_statutory_power_to_assign :
    (assignment.conveys ordinaryClaim).established ∧
    (ordinaryClaim.findings none (some assignment)).any (fun f =>
      f.id == assignmentId && f.guard.established && f.eventAt == some 351) ∧
    ordinaryClaim.assignable.established ∧
    unrelated ({assignment with assignment.attachment := none}.conveys ordinaryClaim) ∧
    ({assignment with assignment.claim.portion.claim.id := "Forderung eines anderen Modells"}.conveys ordinaryClaim).established false ∧
    disputed ({assignment with assignment.agreement.concluded.name := ordinaryClaim.opening.name}.conveys ordinaryClaim) := by decide +kernel

theorem two_different_positive_times_for_one_claim_creation_flag_the_disputed_assignment :
    let differentlyDated : AssignmentReview := {assignment with
      assignment.life := .existing {ordinaryClaim.opening with atTime := 201} .yes}
    differentlyDated.assignment.effective.established ∧
    !(differentlyDated.conveys ordinaryClaim).established ∧
    disputed (differentlyDated.conveys ordinaryClaim) := by decide +kernel

theorem the_integrated_case_flags_the_same_event_identity_for_an_assignment_and_a_later_death :
    let conflicting := {later with laterDeath.name := assignment.assignment.agreement.concluded.name}
    let rows := ordinaryClaim.findings (some conflicting) (some assignment)
    conflicting.laterDeath.atTime ≠ assignment.assignment.agreement.concluded.atTime ∧
    rows.any (fun f => f.id == assignmentId && !f.guard.established && disputed f.guard) ∧
    rows.any (fun f => f.id == inheritanceId && !f.guard.established && disputed f.guard) ∧
    rows.any (fun f => f.id == emergenceId && f.guard.established) := by decide +kernel

theorem an_equalized_supplement_is_a_real_distinct_claim_basis_if_its_positive_surplus_is_proved :
    let b : Entitlement := .equalizedSupplement (review) (remainingHeir)
    let c : Claim := {ordinaryClaim with basis := b, identity.legalOrigin := b.origin.getD ""}
    c.arises.established ∧
    (c.findings).any (fun f => f.id == emergenceId && f.guard.established && f.eventAt == some fallAt) ∧
    (assignment.conveys c).established false := by decide +kernel

theorem the_credit_adjusted_value_deficit_controls_the_follow_on_claim_basis :
    let calculation := review (.gifts (gifts first 300000))
    let credited := IndependentCompulsoryShare2316.credit
    let before := {remainingHeir claimant 150000 with credits := .soleOverlap credited .yes}
    let confirmed := {remainingHeir claimant 50000 with credits := .soleOverlap credited .yes}
    let absent := Entitlement.equalizedSupplement calculation before
    let positive := Entitlement.equalizedSupplement calculation confirmed
    ({ordinaryClaim with basis := absent, identity.legalOrigin := absent.origin.getD ""}.arises).established false ∧
    ({ordinaryClaim with basis := positive, identity.legalOrigin := positive.origin.getD ""}.arises).established := by decide +kernel

theorem special_protection_of_the_enforcement_route_leaves_an_independent_assignment_question :
    let section852Changed := assignment.assignment.attachment.map (fun (p : ClaimReleaseAndAssignment.AttachmentFinding) =>
      {p with mayBeAttachedInThisExtent := .no})
    let file := {assignment with assignment.attachment := section852Changed}
    ordinaryClaim.assignable.established ∧
    unrelated (file.conveys ordinaryClaim) := by decide +kernel

#print axioms special_protection_of_the_enforcement_route_leaves_an_independent_assignment_question
#print axioms the_credit_adjusted_value_deficit_controls_the_follow_on_claim_basis
#print axioms an_effective_compulsory_claim_arises_on_the_first_death_when_its_own_legal_basis_is_proved
#print axioms actual_inheritance_of_the_claim_needs_the_later_death_and_that_extent_in_the_later_estate
#print axioms a_concrete_legal_assignment_remains_separate_from_the_statutory_power_to_assign
#print axioms two_different_positive_times_for_one_claim_creation_flag_the_disputed_assignment
#print axioms the_integrated_case_flags_the_same_event_identity_for_an_assignment_and_a_later_death
#print axioms an_equalized_supplement_is_a_real_distinct_claim_basis_if_its_positive_surplus_is_proved

end GermanLegalLean.IndependentCompulsoryShare2317
