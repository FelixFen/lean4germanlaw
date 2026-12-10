import GermanLegalLean.Statutes.HGB.WarehouseConsumerDeviationsCases

namespace GermanLegalLean.HGB.Verification

open WarehouseConsumerDeviations WarehouseConsumerDeviations.Examples

theorem section_475h_both_defined_protections_are_preserved :
    shorten.prohibitedDeviation.established ∧ excludesCompensation.prohibitedDeviation.established ∧
    ( { excludesCompensation with impact := .reducedCompensation 100_000 100_000 } ).prohibitedDeviation.established false ∧
    otherRule.prohibitedDeviation.established false := by decide

theorem section_475h_business_use_and_open_purpose_have_different_results :
    businessUse.prohibitedDeviation.established false ∧
    !(purposeOpen.prohibitedDeviation.established || purposeOpen.prohibitedDeviation.established false) := by decide

#print axioms section_475h_both_defined_protections_are_preserved
#print axioms section_475h_business_use_and_open_purpose_have_different_results

end GermanLegalLean.HGB.Verification
