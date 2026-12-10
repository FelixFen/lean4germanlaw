import GermanLegalLean.Statutes.HGB.CommercialEmployeeTermsCases

namespace GermanLegalLean.HGB.Verification
open CommercialEmployeeTerms.Examples

theorem employee59_wrong_period_changes_salary_claim_even_with_proven_custom :
    (otherPeriod.customGoverns .remuneration).established ∧ (otherPeriod.termApplies .remuneration).established false := by decide

theorem employee59_salary_agreement_leaves_other_service_terms_to_local_custom :
    (agreedSalary.customGoverns .remuneration).established false ∧ (agreedSalary.customGoverns .serviceType).established := by decide

#print axioms employee59_wrong_period_changes_salary_claim_even_with_proven_custom
#print axioms employee59_salary_agreement_leaves_other_service_terms_to_local_custom

end GermanLegalLean.HGB.Verification
