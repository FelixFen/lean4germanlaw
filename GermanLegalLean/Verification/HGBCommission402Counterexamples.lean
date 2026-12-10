import GermanLegalLean.Statutes.HGB.Commission402Cases

namespace GermanLegalLean.HGB.Verification

open Commission402.Examples

theorem section_402_late_market_protection_and_self_entry_authority_differ :
    closingPrice.prohibitedDeviation.established ∧ excludesSelfEntry.prohibitedDeviation.established false := by decide

theorem section_402_unsettled_target_is_not_a_validity_determination :
    !(uncertainTarget.prohibitedDeviation.established || uncertainTarget.prohibitedDeviation.established false) := by decide

#print axioms section_402_late_market_protection_and_self_entry_authority_differ
#print axioms section_402_unsettled_target_is_not_a_validity_determination

end GermanLegalLean.HGB.Verification
