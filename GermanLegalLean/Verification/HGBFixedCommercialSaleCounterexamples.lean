import GermanLegalLean.Statutes.HGB.FixedCommercialSaleCases

namespace GermanLegalLean.HGB.Verification

open FixedCommercialSale
open FixedCommercialSale.Examples

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem section_three_seventy_six_missed_term_can_allow_withdrawal_without_damages :
    (review.mayWithdraw noDefault).established ∧
    (review.mayDemandDamages noDefault).established false ∧
    (review.maintainsPerformance defaultStatus insist .no).established false := by decide

theorem section_three_seventy_six_wrong_market_quote_does_not_exclude_a_proper_cover :
    review.abstractPriceDifference defaultStatus demand wrongPlace = none ∧
    cover.marketCoverDifference review .market defaultStatus demand = some 2800 ∧
    coverLate.marketCoverDifference review .market defaultStatus demand = none ∧
    (coverLate.notificationDuty review).established := by decide

theorem section_three_seventy_six_auction_purchase_does_not_trigger_bidding_cross_reference :
    (auctionBuy.marketCoverBasis review .market defaultStatus demand).established ∧
    (auctionBuy.originalPartiesMayBid review).established false ∧
    (auctionSell.marketCoverBasis buyerOwes .market defaultStatus sellerDemand).established ∧
    (auctionSell.originalPartiesMayBid buyerOwes).established ∧
    (auctionBuy.noticeDamages review noticeMissing .no .yes .no).established false := by decide

#print axioms section_three_seventy_six_missed_term_can_allow_withdrawal_without_damages
#print axioms section_three_seventy_six_wrong_market_quote_does_not_exclude_a_proper_cover
#print axioms section_three_seventy_six_auction_purchase_does_not_trigger_bidding_cross_reference

end GermanLegalLean.HGB.Verification
