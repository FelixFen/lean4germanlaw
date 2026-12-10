import GermanLegalLean.Statutes.HGB.EmployeeCompensationOffsetCases

namespace GermanLegalLean.HGB.Verification

open EmployeeCompensationOffset.Examples

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem hgb74c_credit_cannot_exceed_income_or_compensation :
    ({ atLimit with compensation := 200, earnings := [current 1 .labourIncome] }).creditTwentieths false 0 = 20 ∧
    ({ atLimit with earnings := [current 1000 .labourIncome] }).creditTwentieths false 0 = 1000 := by decide

theorem hgb74c_relocation_fraction_is_exact :
    ({ relocated with comparableBenefits := 101, earnings := [current 77 .labourIncome] }).creditTwentieths true 0 = 15 := by decide

#print axioms hgb74c_credit_cannot_exceed_income_or_compensation
#print axioms hgb74c_relocation_fraction_is_exact

end GermanLegalLean.HGB.Verification
