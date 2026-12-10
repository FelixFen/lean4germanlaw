import GermanLegalLean.Statutes.HGB.SelfHelpSaleCases

namespace GermanLegalLean.HGB.Verification

open SelfHelpSale.Examples

set_option maxHeartbeats 600000

theorem section_three_seventy_three_deposit_and_sale_require_default_at_the_event :
    warehouse.atBuyersRiskAndExpense.established ∧
    storeWithoutDefault.atBuyersRiskAndExpense.established false ∧
    defaultMissing.publicAuctionPermitted.established false ∧
    !(defaultOpen.publicAuctionPermitted.established || defaultOpen.publicAuctionPermitted.established false) := by decide

theorem section_three_seventy_three_warning_exception_does_not_remove_other_notice_duties :
    urgent.publicAuctionPermitted.established ∧ urgent.auctionInformationRequired.established ∧
    warningImpractical.completionInformationRequired.established := by decide

theorem section_three_seventy_three_notice_damage_does_not_negate_sale_authority :
    damage.publicAuctionPermitted.established ∧ damage.damagesFromNoticeOmission.established ∧
    noAccess.damagesFromNoticeOmission.established ∧ postExcused.damagesFromNoticeOmission.established false := by decide

#print axioms section_three_seventy_three_deposit_and_sale_require_default_at_the_event
#print axioms section_three_seventy_three_warning_exception_does_not_remove_other_notice_duties
#print axioms section_three_seventy_three_notice_damage_does_not_negate_sale_authority

end GermanLegalLean.HGB.Verification
