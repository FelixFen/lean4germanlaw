import GermanLegalLean.Statutes.HGB.Commission388Cases

namespace GermanLegalLean.HGB.Verification

open Commission388 Commission388.Examples

theorem commission388_visible_damage_is_not_part_of_the_later_emergency_test :
    hiddenDamage.preservedProof.established false ∧ ({ urgent with delivery := hiddenDamage } : EmergencySale).allowed.established := by decide

theorem commission388_later_depreciation_does_not_per_se_dispense_with_warning :
    depreciating.allowed.established ∧ noWarning.allowed.established false ∧ urgent.allowed.established := by decide

#print axioms commission388_visible_damage_is_not_part_of_the_later_emergency_test
#print axioms commission388_later_depreciation_does_not_per_se_dispense_with_warning

end GermanLegalLean.HGB.Verification
