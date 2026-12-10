import GermanLegalLean.Statutes.HGB.SpecificationPurchaseCases

namespace GermanLegalLean.HGB.Verification

open SpecificationPurchase.Examples

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem section_three_seventy_five_sellers_substitution_does_not_replace_bgb_remedy_requirements :
    review.maySubstitute.established ∧ (review.mayWithdraw noCure .yes).established false ∧
    (review.mayClaimDamages noCure .yes .yes).established false := by decide

theorem section_three_seventy_five_original_delay_does_not_make_sellers_selection_final :
    review.maySubstitute.established ∧ (substitute.noticeValid timelyBuyer).established ∧
    (substitute.sellerSpecificationControls timelyBuyer).established false ∧
    (substitute.sellerSpecificationControls lateBuyer).established := by decide

theorem section_three_seventy_five_missing_joint_notice_prevents_binding_replacement :
    (substitute.sellerSpecificationControls review).established ∧
    (separateDeadline.sellerSpecificationControls review).established false ∧
    (wrongRecipient.sellerSpecificationControls review).established false := by decide

#print axioms section_three_seventy_five_sellers_substitution_does_not_replace_bgb_remedy_requirements
#print axioms section_three_seventy_five_original_delay_does_not_make_sellers_selection_final
#print axioms section_three_seventy_five_missing_joint_notice_prevents_binding_replacement

end GermanLegalLean.HGB.Verification
