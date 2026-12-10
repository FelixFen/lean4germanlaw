import GermanLegalLean.Statutes.HGB.EmployeeCompetitionCases

namespace GermanLegalLean.HGB.Verification.Employee60

open EmployeeCompetition.Examples

theorem changing_sector_changes_the_result :
    own.breaches.established ∧ ({ own with sameTrade := .no }).breaches.established false := by decide

theorem later_knowledge_does_not_create_deemed_consent_at_hiring :
    existing.deemedConsent.established ∧ ({ existing with principalKnewAtHiring := .no }).deemedConsent.established false := by decide

#print axioms changing_sector_changes_the_result
#print axioms later_knowledge_does_not_create_deemed_consent_at_hiring

end GermanLegalLean.HGB.Verification.Employee60
