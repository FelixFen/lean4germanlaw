import GermanLegalLean.Statutes.BGB.CompulsoryShareDeferment

namespace GermanLegalLean.Verification.IndependentCompulsoryShareDeferment

open GermanLegalLean.BGB

open Std.Internal (Rat)
open CompulsoryShareBasics (EligibleClaimant LiableHeir ExclusionByDisposition estateKey)
open CompulsoryShareBasics.Examples (living)
open ClaimReleaseAndAssignment (ClaimRef)
open CompulsoryShareTestamentaryBurden (Account Appraisal Load)
open CompulsoryShareDeferment

set_option maxRecDepth 23000
set_option maxHeartbeats 68000000

def context : IntestateSuccession.Context :=
  ⟨"Estate D78", "Independent estate-related hardship", "Nora", "Nora estate", 80, 500, .yes, .yes, .no⟩

def beneficiary : EligibleClaimant :=
  ⟨context, living "Lev", .descendant 1 .yes, .no, .no, .no⟩

def heir : LiableHeir := ⟨estateKey context, "Bea", .yes⟩
def account : Account := ⟨estateKey context, "Debt valuation D4", 200, "EUR"⟩
def claim : ClaimRef := ⟨"Concrete compulsory share H15", "§ 2303 · Will E72 · Disposition J6",
  heir.person, beneficiary.beneficiary.id⟩
def disposition : ExclusionByDisposition := ⟨beneficiary.key, "Will E72", "Disposition J6", .yes⟩
def legalRight : CompulsoryShareClaimSuccession.Claim :=
  ⟨beneficiary, heir, claim, ⟨"Actual death N3", 80, .yes⟩, .excluded disposition⟩
def load : Load := ⟨legalRight, account, ⟨account, claim.id, claim.originalCreditor, 300, .yes⟩, .yes,
  .fromOrdinaryCompulsoryEntitlement⟩

def correspondingScope : Scope := ⟨claim, account⟩

def debtPortion : Portion := ⟨correspondingScope, "Partial stay claim B25", 120, .yes⟩

def hardship : Balance :=
  ⟨correspondingScope, heir.person, beneficiary.beneficiary.id, 300,
   .familyHome "Dwelling H5" .yes .yes .yes, .yes, .yes⟩

def probateCourt := "Justice G20 probate court"
def civilCourt := "Justice G20 civil division"

def forum : Forum := ⟨correspondingScope, probateCourt, .yes, .yes⟩

def applied : Motion :=
  ⟨debtPortion, heir.person, "Probate application K23", probateCourt,
   ⟨"Receipt of application A25", 241, .yes⟩, .yes⟩

def noPending : Litigation := .noRelevantLitigation (correspondingScope) applied.filed.name .yes

def pending : Litigation :=
  .pending (correspondingScope) "Civil case P61" civilCourt ⟨"Action pending Q95", 180, .yes⟩
   applied.filed.name .yes

def decided : Order :=
  ⟨debtPortion, .granted, applied, ⟨"Issued partial order J7", 271, .yes⟩, .yes, .yes⟩

def security : SecurityMotion :=
  ⟨{applied with
      applicant := beneficiary.beneficiary.id,
      filed := ⟨"Security request T6", 280, .yes⟩},
    decided.decided.name, .yes, .followingOrder⟩

def changed : ChangedCircumstances :=
  ⟨{applied with filed := ⟨"Renewed application J82", 347, .yes⟩}, decided.decided.name,
   ⟨"Finality notice U2", 304, .yes⟩, ⟨"Changed estate asset status A7", 322, .yes⟩,
   .yes, .yes, .yes⟩

def model : Review := ⟨load, hardship, forum, noPending, some applied,
  some decided, some security, some changed⟩

def supported (r : Review) (id : String) : Bool :=
  r.findings.any (fun branch => branch.id == id && branch.supported)

def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
def unsettled (g : Guard) : Bool := !g.established && !g.established false

theorem statutory_claim_for_deferral_requires_causal_estate_hardship_and_the_creditors_interests :
    (hardship.rightToRequest load).established &&
    ({hardship with hardship := .familyLivelihood "Business equipment" .yes .yes .yes}.rightToRequest load).established &&
    ({hardship with hardship := .familyHome "Private non-estate asset" .no .yes .yes}.rightToRequest load).established false &&
    ({hardship with amountImmediatelyOwedInFull := 120}.rightToRequest load).established false &&
    unsettled ({hardship with interestsAppropriatelyConsidered := .unknown}.rightToRequest load) &&
    ({hardship with immediateFullPerformanceResultsInUndueHardship := .no}.rightToRequest load).established false :=
  by decide +kernel

theorem procedural_right_actual_partial_deferral_and_demand_for_security_are_independently_identified :
    supported model "2331a-heir-may-demand-deferment-for-undue-hardship" &&
    supported model "2331a-deferment-motion-placed-in-the-legally-assigned-procedure" &&
    supported model "2331a-actually-deferred-portion-bears-interest" &&
    !supported {model with ruling := none} "2331a-actually-deferred-portion-bears-interest" &&
    supported model "2331a-security-possible-on-the-bound-motion" &&
    !supported {model with security := none} "2331a-security-possible-on-the-bound-motion" &&
    supported model "2331a-final-order-may-be-reopened-on-material-change" &&
    !supported {model with modification := some {changed with change.atTime := 269}}
      "2331a-final-order-may-be-reopened-on-material-change" :=
  by decide +kernel

theorem pending_civil_claim_requires_application_in_that_exact_proceeding :
    let contested := {forum with claimUndisputedInThisScope := .no}
    let inCourt := {applied with court := civilCourt, procedure := "Civil case P61"}
    (contested.competence load).established false &&
    (contested.validApplication inCourt pending load).established &&
    (contested.validApplication applied pending load).established false &&
    !(contested.validApplication applied noPending load).established := by decide +kernel

theorem interest_requires_an_actual_effective_deferral :
    let uncertain := {decided with remainsEffectiveForThisPortion := .disputed}
    let powerless := {decided with remainsEffectiveForThisPortion := .no}
    (uncertain.grantedFor forum noPending load).established &&
    !(uncertain.stayed forum noPending load).established &&
    (powerless.stayed forum noPending load).established false &&
    !supported {model with ruling := some uncertain} "2331a-actually-deferred-portion-bears-interest" &&
    !supported {model with ruling := some powerless} "2331a-actually-deferred-portion-bears-interest" :=
  by decide +kernel

theorem contradictory_times_for_one_filing_dispute_the_combined_findings :
    let otherDate := {applied with filed.atTime := 250}
    let contradictory := {model with request := some otherDate}
    otherDate.filed.name == decided.onMotion.filed.name &&
    otherDate.filed.atTime != decided.onMotion.filed.atTime &&
    !supported contradictory "2331a-deferment-motion-placed-in-the-legally-assigned-procedure" &&
    !supported contradictory "2331a-actually-deferred-portion-bears-interest" &&
    contradictory.findings.any (fun branch => disputed branch.guard) :=
  by decide +kernel

theorem a_combined_contingent_application_cannot_reuse_one_filing_id_at_two_verified_times :
    let otherTime := {security with
      request.filed := ⟨applied.filed.name, 244, .yes⟩,
      timing := .contingentOnGrant applied.filed.name .yes}
    otherTime.request.filed.name == applied.filed.name &&
    otherTime.request.filed.atTime != applied.filed.atTime &&
    disputed (otherTime.available decided forum noPending load) &&
    !(otherTime.available decided forum noPending load).established :=
  by decide +kernel

theorem the_active_civil_case_displaces_probate_competence_for_the_same_current_case :
    let filedInCivilCase := {applied with court := civilCourt, procedure := "Civil case P61"}
    let simultaneous := {model with litigation := pending, request := some filedInCivilCase, ruling := none}
    (forum.validApplication filedInCivilCase pending load).established &&
    (forum.validApplication applied pending load).established false &&
    supported simultaneous "2331a-deferment-motion-placed-in-the-legally-assigned-procedure" &&
    !supported simultaneous "2331a-named-probate-court-has-competence-in-undisputed-case" :=
  by decide +kernel


theorem formerly_effective_stay_supports_its_own_past_interest_after_expiry :
    let expired := {decided with remainsEffectiveForThisPortion := .no}
    let defined : PastStay := ⟨expired.decided.name, debtPortion, 275, 420, .yes⟩
    let historical := {model with ruling := some expired}
    (defined.historicalInterest expired forum noPending load).established &&
    (historical.findings (some defined)).any (fun b =>
      b.id == "2331a-historical-deferral-period-bears-interest" && b.supported) &&
    !supported historical "2331a-actually-deferred-portion-bears-interest" &&
    !({defined with began := 249}.historicalInterest expired forum noPending load).established &&
    !({defined with legallyEffectiveDuringThisPeriod := .unknown}.historicalInterest expired forum noPending load).established :=
  by decide +kernel

theorem one_actual_combined_application_can_include_a_contingent_security_request :
    let together := {security with
      request.filed := applied.filed,
      timing := .contingentOnGrant applied.filed.name .yes}
    (together.available decided forum noPending load).established := by decide +kernel

theorem a_civil_action_beginning_after_the_account_date_does_not_rewrite_the_earlier_probate_route :
    let laterStarted := Litigation.pending correspondingScope "Civil case P61" civilCourt
      ⟨"Civil case later pending", 230, .yes⟩ applied.filed.name .yes
    let laterMotion := {applied with court := civilCourt, procedure := "Civil case P61"}
    let reused := {model with litigation := laterStarted, request := some laterMotion, ruling := none}
    (forum.validApplication laterMotion laterStarted load).established &&
    supported reused "2331a-named-probate-court-has-competence-in-undisputed-case" &&
    supported reused "2331a-deferment-motion-placed-in-the-legally-assigned-procedure" :=
  by decide +kernel


theorem smaller_other_parts_remain_open_until_the_full_claim_is_the_subject_of_the_motion :
    let differentlyNamed := {debtPortion with label := "Separate second slice only", amount := 70}
    let alone := {decided with portion := differentlyNamed}
    let allDebt := {applied with portion.label := "Full claim", portion.amount := 300}
    let partOfFull := {alone with onMotion := allDebt}
    unsettled (alone.grantedFor forum noPending load) &&
    !supported {model with ruling := some alone} "2331a-actually-deferred-portion-bears-interest" &&
    (partOfFull.grantedFor forum noPending load).established &&
    supported {model with request := some allDebt, ruling := some partOfFull}
      "2331a-actually-deferred-portion-bears-interest" :=
  by decide +kernel

#print axioms statutory_claim_for_deferral_requires_causal_estate_hardship_and_the_creditors_interests
#print axioms procedural_right_actual_partial_deferral_and_demand_for_security_are_independently_identified
#print axioms pending_civil_claim_requires_application_in_that_exact_proceeding
#print axioms interest_requires_an_actual_effective_deferral
#print axioms contradictory_times_for_one_filing_dispute_the_combined_findings
#print axioms a_combined_contingent_application_cannot_reuse_one_filing_id_at_two_verified_times
#print axioms the_active_civil_case_displaces_probate_competence_for_the_same_current_case


#print axioms formerly_effective_stay_supports_its_own_past_interest_after_expiry
#print axioms one_actual_combined_application_can_include_a_contingent_security_request
#print axioms a_civil_action_beginning_after_the_account_date_does_not_rewrite_the_earlier_probate_route


#print axioms smaller_other_parts_remain_open_until_the_full_claim_is_the_subject_of_the_motion

end GermanLegalLean.Verification.IndependentCompulsoryShareDeferment
