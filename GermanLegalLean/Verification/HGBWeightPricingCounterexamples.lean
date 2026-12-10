import GermanLegalLean.Statutes.HGB.WeightPricingCases

namespace GermanLegalLean.HGB.Verification

open WeightPricing.Examples

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem section_three_eighty_usage_cannot_override_a_valid_term_or_settle_disputed_terms :
    usageFixed.fixedOrProportionalTare.established ∧ contractualGross.fixedOrProportionalTare.established false ∧
    !(disputedContract.fixedOrProportionalTare.established || disputedContract.fixedOrProportionalTare.established false) := by decide

theorem section_three_eighty_neither_fraction_nor_actual_tare_can_create_negative_weight :
    (byProportion.billableWeight ⟨15075,2⟩).established ∧ (byProportion.billableWeight ⟨15075,0⟩).established false ∧
    (({byProportion with tare := ⟨.known (.proportional ⟨5,4⟩),.absent⟩}).billableWeight ⟨0,1⟩).established false ∧
    (excessiveWeight.billableWeight ⟨0,1⟩).established false := by decide

theorem section_three_eighty_default_weight_does_not_by_itself_grant_any_extra_adjustment :
    (regular.billableWeight expectedNet).established ∧ (regular.buyerWeightAllowance 30).established false ∧
    (regular.compensation 120).established false ∧ (fixedCompensation.compensation 120).established ∧
    (fixedCompensation.buyerWeightAllowance 30).established false := by decide

#print axioms section_three_eighty_usage_cannot_override_a_valid_term_or_settle_disputed_terms
#print axioms section_three_eighty_neither_fraction_nor_actual_tare_can_create_negative_weight
#print axioms section_three_eighty_default_weight_does_not_by_itself_grant_any_extra_adjustment

end GermanLegalLean.HGB.Verification
