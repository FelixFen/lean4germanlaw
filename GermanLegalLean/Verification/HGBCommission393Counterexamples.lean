import GermanLegalLean.Statutes.HGB.Commission393Cases

namespace GermanLegalLean.HGB.Verification

open Commission393 Commission393.Examples

private def otherMinimum : Credit := { prohibited with effectiveMinimum := .fixed 11500 }
private def uncertainDirection : Credit := { customary with contraryPrincipalDirection := .disputed }
private def consentToAdvance : Credit := { advance with principalConsent := .yes }

theorem commission_393_unclear_prohibition_does_not_make_custom_a_proven_permission :
    !(uncertainDirection.customPermits.established || uncertainDirection.customPermits.established false) ∧
    !(uncertainDirection.immediatePayment.established || uncertainDirection.immediatePayment.established false) ∧
    consentToAdvance.agentBearsRisk.established false := by decide

theorem commission_393_cash_price_does_not_move_with_a_higher_instruction :
    otherMinimum.purchasePriceCents = some 10000 ∧ otherMinimum.differenceCents = some 1500 ∧
    prohibited.purchasePriceCents = some 10000 ∧ prohibited.differenceCents = some 1000 := by decide

#print axioms commission_393_unclear_prohibition_does_not_make_custom_a_proven_permission
#print axioms commission_393_cash_price_does_not_move_with_a_higher_instruction

end GermanLegalLean.HGB.Verification
