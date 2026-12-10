import GermanLegalLean.Statutes.HGB.EmployeeNoncompeteLimitsCases

namespace GermanLegalLean.HGB.Verification

open EmployeeNoncompeteLimits.Examples

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem hgb74a_additional_promise_is_not_substitution :
    ({ covered with promisor := "Dritter", takesEmployeesPlace := .no }).substitutePromisor.established false := by decide

theorem hgb74a_subject_hardship_independent_of_place :
    ({ covered with unfairSubjectGivenCompensation := .yes }).employerCanRestrictActivity.established false := by decide

#print axioms hgb74a_additional_promise_is_not_substitution
#print axioms hgb74a_subject_hardship_independent_of_place

end GermanLegalLean.HGB.Verification
