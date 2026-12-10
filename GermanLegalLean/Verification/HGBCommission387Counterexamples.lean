import GermanLegalLean.Statutes.HGB.Commission387Cases

namespace GermanLegalLean.HGB.Verification

open Commission387 Commission387.Examples

theorem commission387_better_payment_terms_can_benefit_without_better_price :
    nonpriceBenefit.principalEntitledToBenefit.established ∧ nonpriceBenefit.priceFavourable.established false := by decide

theorem commission387_same_numeric_difference_reverses_for_purchase :
    review.priceFavourable.established ∧ dearerPurchase.priceFavourable.established false := by decide

#print axioms commission387_better_payment_terms_can_benefit_without_better_price
#print axioms commission387_same_numeric_difference_reverses_for_purchase

end GermanLegalLean.HGB.Verification
