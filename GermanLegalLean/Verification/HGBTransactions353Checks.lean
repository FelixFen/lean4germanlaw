import GermanLegalLean.Statutes.HGB.InterestFromMaturityCases

namespace GermanLegalLean.HGB.Verification

open InterestFromMaturity.Examples

set_option maxHeartbeats 600000

theorem section_353_even_a_merchant_can_transact_privately :
    ({ base with debtor := { base.debtor with relatesToOperation := .no } }).interestFromMaturity.established false := by decide

theorem section_353_maturity_cannot_predate_the_transaction :
    let prematureClaim := { base with maturity := .occurred ⟨date("2026-03-09"),86399⟩ }
    prematureClaim.interestFromMaturity.established false ∧ prematureClaim.accrualStart.isNone := by
  decide

#print axioms section_353_even_a_merchant_can_transact_privately
#print axioms section_353_maturity_cannot_predate_the_transaction

end GermanLegalLean.HGB.Verification
