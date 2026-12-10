import GermanLegalLean.Statutes.HGB.BuyerDefaultCivilRemediesCases

namespace GermanLegalLean.HGB.Verification

open BuyerDefaultCivilRemedies Examples

set_option maxHeartbeats 600000

theorem section_three_seventy_four_keeps_the_necessary_expense_despite_a_failed_hgb_route :
    hgbProposalWithoutWarning.publicAuctionPermitted.established false ∧
    (review.preserves (.extraExpense expenses)).established ∧
    (review.preserves (.extraExpense { expenses with cents := 0 })).established false := by decide

theorem section_three_seventy_four_does_not_replace_independent_requirements_for_civil_sale :
    (review.preserves (.selfHelpSale (.auction civilAuction))).established ∧
    (review.preserves (.selfHelpSale (.auction auctionMissingPublication))).established false ∧
    (review.preserves (.selfHelpSale (.directSale civilFreeSaleCanDeposit))).established false := by decide

theorem section_three_seventy_four_cannot_transfer_civil_power_between_transactions :
    (review.preserves (.other other)).established ∧
    (review.preserves (.other { other with performance := otherObligation })).established false ∧
    !(openDefault.preserves (.other other)).established ∧
    !(openDefault.preserves (.other other)).established false := by decide

#print axioms section_three_seventy_four_keeps_the_necessary_expense_despite_a_failed_hgb_route
#print axioms section_three_seventy_four_does_not_replace_independent_requirements_for_civil_sale
#print axioms section_three_seventy_four_cannot_transfer_civil_power_between_transactions

end GermanLegalLean.HGB.Verification
