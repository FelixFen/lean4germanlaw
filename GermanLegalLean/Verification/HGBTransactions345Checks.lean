import GermanLegalLean.Statutes.HGB.CommercialTransactionEffectsCases

namespace GermanLegalLean.HGB.Verification

open CommercialTransactionEffects.Examples

set_option maxHeartbeats 600000

theorem section_three_hundred_forty_five_general_scope_reaches_nonmerchant :
    (unilateral.ruleApplies .extendsToBoth .second).established ∧
    (inverse.ruleApplies .extendsToBoth .first).established := by decide

theorem section_three_hundred_forty_five_bilateral_rule_keeps_its_own_requirement :
    (unilateral.ruleApplies .extendsToBoth .first).established ∧
    (unilateral.ruleApplies .bilateralCommercial .first).established false ∧
    (bilateral.ruleApplies .bilateralCommercial .first).established := by decide

#print axioms section_three_hundred_forty_five_general_scope_reaches_nonmerchant
#print axioms section_three_hundred_forty_five_bilateral_rule_keeps_its_own_requirement

end GermanLegalLean.HGB.Verification
