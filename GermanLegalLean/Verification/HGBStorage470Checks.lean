import GermanLegalLean.Statutes.HGB.StorageGoodsReceiptCases

namespace GermanLegalLean.HGB.Verification

open StorageGoodsReceipt
open StorageGoodsReceipt.Examples

theorem preserving_claims_does_not_replace_prompt_notice_to_the_depositor :
    (preservation.complies regular).established ∧
    (lateNotice.complies regular).established false ∧
    (thirdPartyNotice.complies regular).established false := by decide

theorem latent_damage_does_not_trigger_the_special_duties_on_receipt :
    (preservation.complies regular).established ∧
    (preservation.complies hiddenDamage).established false ∧
    (notice.complies hiddenDamage).established false ∧
    !((notice.complies apparentOpen).established || (notice.complies apparentOpen).established false) := by decide

#print axioms preserving_claims_does_not_replace_prompt_notice_to_the_depositor
#print axioms latent_damage_does_not_trigger_the_special_duties_on_receipt

end GermanLegalLean.HGB.Verification
