import GermanLegalLean.Statutes.HGB.EmployeeCovenantMandatoryTermsCases

namespace GermanLegalLean.HGB.Verification

open EmployeeCovenantMandatoryTerms EmployeeCovenantMandatoryTerms.Examples

set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem employee_75d_equal_nominal_terms_do_not_eliminate_evasion :
    offset.cannotInvokeDeparture.established false ∧ offset.cannotInvoke.established := by decide

#print axioms employee_75d_equal_nominal_terms_do_not_eliminate_evasion

theorem employee_75d_favourable_terms_and_foreign_law :
    favorable.cannotInvoke.established false ∧ foreignProvision.cannotInvoke.established false := by decide

#print axioms employee_75d_favourable_terms_and_foreign_law

end GermanLegalLean.HGB.Verification
