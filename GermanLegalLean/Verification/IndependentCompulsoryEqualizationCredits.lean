import GermanLegalLean.Verification.IndependentCompulsoryShareEqualization

namespace GermanLegalLean.Independent2316CreditCompleteness

open GermanLegalLean GermanLegalLean.BGB
open IndependentCompulsoryShare2316
open Independent2316Fixtures
open Std.Internal (mkRat)

private def otherGiftId := "Eigenständige nicht in der Ausgleichung erfasste Geldzuwendung D25"

private def separate : CompulsoryShareCredit.Review :=
  {credit claimant 500000 with transfer.gift := otherGiftId,appraisal.gift := otherGiftId}

set_option maxRecDepth 32000
set_option maxHeartbeats 90000000

theorem another_effective_credit_for_the_same_claim_exposes_a_contradictory_complete_no_credit_record :
    let r := review
    let s := remainingHeir
    separate.valuation.established ∧
    (r.overlap separate).established false ∧
    (s.settledCredits r (some separate)).gaps.any (·.evidence == .disputed) ∧
    (s.additional r coheir (some separate)).isNone ∧
    (r.findings none (some s) (some coheir) none (some separate)).any (fun f =>
      f.id == surplusBranch && !f.guard.established && f.guard.gaps.any (·.evidence == .disputed)) := by decide +kernel

theorem a_credit_for_another_compulsory_claim_does_not_affect_the_verified_surplus :
    let other := {credit (claimant second) 500000 with transfer.gift := otherGiftId,appraisal.gift := otherGiftId}
    other.valuation.established ∧
    (remainingHeir.settledCredits review (some other)).established ∧
    remainingHeir.additional review coheir (some other) = some (mkRat 100000 1) := by decide +kernel

theorem a_second_effective_credit_leaves_the_one_already_used_in_the_same_claim_insufficient :
    let r := review (.gifts (gifts first 300000))
    let s := {remainingHeir claimant 50000 with credits := .soleOverlap credit .yes}
    (r.overlap credit).established ∧
    (r.overlap separate).established false ∧
    s.additional r coheir = some (mkRat 50000 1) ∧
    (s.settledCredits r (some separate)).gaps.any (·.evidence == .disputed) ∧
    (s.additional r coheir (some separate)).isNone := by decide +kernel

#print axioms a_credit_for_another_compulsory_claim_does_not_affect_the_verified_surplus
#print axioms a_second_effective_credit_leaves_the_one_already_used_in_the_same_claim_insufficient

#print axioms another_effective_credit_for_the_same_claim_exposes_a_contradictory_complete_no_credit_record

end GermanLegalLean.Independent2316CreditCompleteness
