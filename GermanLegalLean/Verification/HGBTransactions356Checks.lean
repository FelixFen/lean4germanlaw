import GermanLegalLean.Statutes.HGB.CurrentAccountSecuritiesCases

namespace GermanLegalLean.HGB.Verification

open CurrentAccountSecurities.Examples

set_option maxHeartbeats 600000

theorem section_356_finding_a_balance_for_another_person_does_not_preserve_this_security :
    let oppositeBalance := { base.closing.balance with claimant := base.closing.account.counterparty }
    let differentCreditor := { base with closing := { base.closing with balance := oppositeBalance } }
    differentCreditor.securityLimitMinor = none ∧ differentCreditor.jointDebtorLimitMinor = none := by
  decide

theorem section_356_a_small_security_cap_does_not_alter_joint_debtor_liability :
    ({ base with coveredMinor := some 1 }).securityLimitMinor = some 1 ∧
    ({ base with coveredMinor := some 1 }).jointDebtorLimitMinor = some 12000 := by decide

#print axioms section_356_finding_a_balance_for_another_person_does_not_preserve_this_security
#print axioms section_356_a_small_security_cap_does_not_alter_joint_debtor_liability

end GermanLegalLean.HGB.Verification
