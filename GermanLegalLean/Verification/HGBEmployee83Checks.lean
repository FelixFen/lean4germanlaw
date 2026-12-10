import GermanLegalLean.Statutes.HGB.NoncommercialEmployeeCases

namespace GermanLegalLean.HGB.Verification
open NoncommercialEmployee.Examples

theorem employee83_noncommercial_worker_can_fall_under_gewo_covenant_referral :
    covenant.employmentLawContinues.established ∧ covenant.gewoCovenantReferral.established ∧
    outsideGewO.employmentLawContinues.established ∧ outsideGewO.gewoCovenantReferral.established false := by decide

theorem employee83_employment_status_and_work_character_are_separate :
    contractor.otherServices.established ∧ contractor.employmentLawContinues.established false ∧
    accounts.otherServices.established false ∧ accounts.gewoCovenantReferral.established ∧
    noCommercialOperation.employmentLawContinues.established false ∧ noCommercialOperation.gewoCovenantReferral.established := by decide

#print axioms employee83_noncommercial_worker_can_fall_under_gewo_covenant_referral
#print axioms employee83_employment_status_and_work_character_are_separate

end GermanLegalLean.HGB.Verification
