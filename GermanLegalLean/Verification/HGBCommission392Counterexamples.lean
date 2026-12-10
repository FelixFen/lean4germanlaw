import GermanLegalLean.Statutes.HGB.Commission392Cases

namespace GermanLegalLean.HGB.Verification

open Commission392 Commission392.Examples

private def similarButDifferent : Claim := { claim with claimId := "Rechnung 5" }
private def disputedOrigin : Claim := { claim with aroseFromExecution := .disputed }

theorem commission_392_internal_protection_does_not_assign_a_claim :
    (similarButDifferent.allocatedToPrincipal .agentCreditor).established ∧
    (similarButDifferent.assertableAgainstDebtor assigned).established false ∧
    (similarButDifferent.allocatedToPrincipal .executionDebtor).established false := by decide

theorem commission_392_unproved_origin_leaves_creditor_allocation_unresolved :
    !((disputedOrigin.allocatedToPrincipal .agentCreditor).established ||
      (disputedOrigin.allocatedToPrincipal .agentCreditor).established false) ∧
    (claim.allocatedToPrincipal .agentCreditor).established := by decide

#print axioms commission_392_internal_protection_does_not_assign_a_claim
#print axioms commission_392_unproved_origin_leaves_creditor_allocation_unresolved

end GermanLegalLean.HGB.Verification
