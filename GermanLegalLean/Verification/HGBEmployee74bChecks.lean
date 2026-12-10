import GermanLegalLean.Statutes.HGB.EmployeeCompensationBasisCases

namespace GermanLegalLean.HGB.Verification

open EmployeeCompensationBasis.Examples

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem hgb74b_uneven_month_has_exact_fractional_average :
    ({ short with history := ⟨[⟨99,0,500⟩],some ⟨⟨1,0,500⟩,1,2⟩,.yes⟩, claimedVariableMonthly := ⟨200,3⟩ }).shorterAverage.established := by decide

theorem hgb74b_first_excluded_month_changes_neither_basis_nor_entitlement :
    ({ long with lastFixedMonthly := 0, claimedTotalMonthly := ⟨100,1⟩ }).basisWithoutExpenses.established := by decide

#print axioms hgb74b_uneven_month_has_exact_fractional_average
#print axioms hgb74b_first_excluded_month_changes_neither_basis_nor_entitlement

end GermanLegalLean.HGB.Verification
