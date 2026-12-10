import GermanLegalLean.Statutes.HGB.EmployeeCovenantWaiverCases

namespace GermanLegalLean.HGB.Verification

open EmployeeCovenantWaiver EmployeeCovenantWaiver.Examples

set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem employee_75a_late_written_waiver_does_not_release_compensation :
    afterEnd.releasedFromCompensation.established false ∧ differentEmployee.waiverEffective.established false := by decide

#print axioms employee_75a_late_written_waiver_does_not_release_compensation

theorem employee_75a_leap_year_and_anniversary_have_distinct_end_results :
    leapWaiver.releasedFromCompensation.established ∧ anniversary.releasedFromCompensation.established false := by decide

#print axioms employee_75a_leap_year_and_anniversary_have_distinct_end_results

end GermanLegalLean.HGB.Verification
