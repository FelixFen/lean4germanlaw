import GermanLegalLean.Verification.IndependentCompulsoryShareEqualization

namespace GermanLegalLean.Independent2316DescendantGroup

open GermanLegalLean GermanLegalLean.BGB
open IndependentCompulsoryShare2316
open Independent2316Fixtures
open Std.Internal (Rat mkRat)

private def spouseId := "Neben dem Abkömmlingskreis erbberechtigte Eheperson L33"

private def spouse : IntestateSuccession.Spouse :=
  ⟨spouseId,.yes,.no,.no,.no,.no,.no,.no,.finalSpouseShare (mkRat 1 2),.unknown⟩

private def reviewedFamily : IntestateSuccession.Facts := {
  family [first,second] with
  family.people := [person first,person second,person spouseId]
  spouse := some spouse }

private def calculations : CompulsoryShareAssessment.CalculationInventory :=
  ⟨claimant,[admitted first,admitted second,admitted spouseId],.yes,reviewedFamily⟩

private def qualifiedReview : CompulsoryShareEqualization.Review :=
  {review (.gifts (gifts second 500000 (participants [first,second] 4))) with participants := calculations}

set_option maxRecDepth 39000
set_option maxHeartbeats 90000000

theorem an_inheriting_spouse_limits_the_net_pool_without_joining_equalization_among_descendants :
    let proportion := qualifiedReview.plan.pool.totalShare
    let incorrect := {qualifiedReview with plan := .gifts (gifts second 500000 (participants [first,second,spouseId] 4))}
    calculations.certified.established ∧
    calculations.participants.contains spouseId ∧
    mkRat (Int.ofNat proportion.numerator) proportion.denominator = mkRat 1 2 ∧
    qualifiedReview.grossCompulsoryShare = some (mkRat 287500 1) ∧
    incorrect.grossCompulsoryShare.isNone := by decide +kernel

#print axioms an_inheriting_spouse_limits_the_net_pool_without_joining_equalization_among_descendants

end GermanLegalLean.Independent2316DescendantGroup
