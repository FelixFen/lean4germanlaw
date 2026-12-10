import GermanLegalLean.Statutes.HGB.EmployeeProtectionCases

namespace GermanLegalLean.HGB.Verification.Employee62

open EmployeeProtection.Examples

theorem religion_duty_is_mandatory_without_being_an_injury_duty :
    religion.advanceWaiverIneffective.established ∧ religion.injuryRules.established false := by decide

theorem unsettled_household_leaves_consequential_rules_open :
    !(uncertain.injuryRules.established || uncertain.injuryRules.established false) ∧
    !(uncertain.advanceWaiverIneffective.established || uncertain.advanceWaiverIneffective.established false) := by decide

#print axioms religion_duty_is_mandatory_without_being_an_injury_duty
#print axioms unsettled_household_leaves_consequential_rules_open

end GermanLegalLean.HGB.Verification.Employee62
