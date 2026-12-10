import GermanLegalLean.Statutes.HGB.EmployeeCovenantPenaltyCases

namespace GermanLegalLean.HGB.Verification

open EmployeeCovenantPenalty EmployeeCovenantPenalty.Examples

set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem employee_75c_paid_penalty_and_unrelated_duty_block_reduction :
    paid.reductionAvailable.established false ∧ differentDuty.penaltyInstead.established false := by decide

#print axioms employee_75c_paid_penalty_and_unrelated_duty_block_reduction

theorem employee_75c_special_exclusion_without_election :
    historic.specialBasis.established ∧ historic.performanceExcludedByElection.established false := by decide

#print axioms employee_75c_special_exclusion_without_election

end GermanLegalLean.HGB.Verification
