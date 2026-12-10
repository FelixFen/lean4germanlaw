import GermanLegalLean.Statutes.HGB.EmployeeNoncompeteCases

namespace GermanLegalLean.HGB.Verification

open EmployeeNoncompete.Examples

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem hgb74_compensation_surplus_does_not_carry_to_next_year :
    ({ complete with periods := [⟨80000,79999⟩,⟨80000,39999⟩] }).satisfiesMinimum.established false := by decide

theorem hgb74_delivery_to_someone_else_preserves_employee_election :
    ({ complete with instrumentDeliveredTo := "Dritter" }).employeeMayElectPerformance.established := by decide

#print axioms hgb74_compensation_surplus_does_not_carry_to_next_year
#print axioms hgb74_delivery_to_someone_else_preserves_employee_election

end GermanLegalLean.HGB.Verification
