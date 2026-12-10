import GermanLegalLean.Statutes.HGB.EmployeeSalaryDateCases

namespace GermanLegalLean.HGB.Verification.Employee64

open EmployeeSalaryDate.Examples

set_option maxRecDepth 8192 in
theorem disputed_previous_payment_day_is_irrelevant_after_statutory_maturity :
    !(termUnknown.due.established || termUnknown.due.established false) ∧
    ({ termUnknown with assessmentDay := feb.assessmentDay } : EmployeeSalaryDate.Review).due.established := by decide

theorem absence_of_an_entitlement_excludes_both_rules :
    noSalary.due.established false ∧ noSalary.invalidLaterAgreement.established false := by decide

#print axioms disputed_previous_payment_day_is_irrelevant_after_statutory_maturity
#print axioms absence_of_an_entitlement_excludes_both_rules

end GermanLegalLean.HGB.Verification.Employee64
