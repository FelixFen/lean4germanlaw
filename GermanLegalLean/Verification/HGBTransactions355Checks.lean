import GermanLegalLean.Statutes.HGB.CurrentAccountCases

namespace GermanLegalLean.HGB.Verification

open CurrentAccount.Examples

set_option maxHeartbeats 600000

theorem section_355_net_interest_and_payment_can_belong_to_the_nonmerchant :
    let creditorBalance := { balance with claimant := account.counterparty, surplusMinor := some (300 + 50) }
    ({ closing with balance := creditorBalance }).interestBaseMinor = some 350 ∧
    (termination.paymentAfterTermination creditorBalance .yes).established := by
  decide

theorem section_355_an_annual_default_does_not_create_an_unrendered_balance :
    let unresolvedClosing := { closing with closed := .absent }
    (account.annualClosing .no).established ∧
    unresolvedClosing.surplusInterest.established false ∧ unresolvedClosing.interestBaseMinor = none := by
  decide

#print axioms section_355_net_interest_and_payment_can_belong_to_the_nonmerchant
#print axioms section_355_an_annual_default_does_not_create_an_unrendered_balance

end GermanLegalLean.HGB.Verification
