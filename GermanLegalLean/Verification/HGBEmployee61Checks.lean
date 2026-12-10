import GermanLegalLean.Statutes.HGB.EmployeeCompetitionRemediesCases

namespace GermanLegalLean.HGB.Verification.Employee61

open EmployeeCompetitionRemedies.Examples

theorem salary_is_not_the_proceeds_of_an_individual_deal :
    wages.competition.breaches.established ∧ wages.handOver.established false ∧ wages.assign.established false := by decide

set_option maxRecDepth 8192 in
theorem unresolved_calendar_does_not_establish_prescription :
    !(calendarOpen.longExpired.established || calendarOpen.longExpired.established false) := by decide

#print axioms salary_is_not_the_proceeds_of_an_individual_deal
#print axioms unresolved_calendar_does_not_establish_prescription

end GermanLegalLean.HGB.Verification.Employee61
