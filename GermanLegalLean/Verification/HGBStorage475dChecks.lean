import GermanLegalLean.Statutes.HGB.WarehouseReceiptEffectCases

namespace GermanLegalLean.HGB.Verification

open WarehouseReceiptEffect WarehouseReceiptEffect.Examples

theorem section_475d_formal_endorsement_does_not_settle_actual_title :
    chainGap.byOrder.established false ∧ orderChain.byOrder.established ∧
    refutedClaim.holder.presumedEntitled.established ∧ refutedClaim.mayAssert.established false := by decide

theorem section_475d_protection_presupposes_presumption_even_for_good_faith :
    ({ successor with content := unchecked }).protectsSuccessor.established false ∧
    ({ successor with content := verifiedWeight }).protectsSuccessor.established ∧
    ({ successor with content := checkDisputed }).protectsSuccessor.established false = false := by decide

#print axioms section_475d_formal_endorsement_does_not_settle_actual_title
#print axioms section_475d_protection_presupposes_presumption_even_for_good_faith

end GermanLegalLean.HGB.Verification
