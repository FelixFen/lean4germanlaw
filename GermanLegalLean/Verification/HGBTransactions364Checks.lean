import GermanLegalLean.Statutes.HGB.OrderInstrumentEffectsCases

namespace GermanLegalLean.HGB.Verification

open OrderInstrumentEffects.Examples

theorem section_three_hundred_sixty_four_personal_objections_follow_the_holder :
    (review.objectionAllowedAgainstLegitimatedHolder .personalAgainstPriorHolder).established false ∧
    (review.objectionAllowedAgainstLegitimatedHolder .againstHolderDirectly).established := by decide

theorem section_three_hundred_sixty_four_endorsement_does_not_substitute_for_surrender :
    ({ review with surrendered := .no }.rightsPass).established ∧
    ({ review with surrendered := .no }.performanceDemandable).established false := by decide

#print axioms section_three_hundred_sixty_four_personal_objections_follow_the_holder
#print axioms section_three_hundred_sixty_four_endorsement_does_not_substitute_for_surrender

end GermanLegalLean.HGB.Verification
