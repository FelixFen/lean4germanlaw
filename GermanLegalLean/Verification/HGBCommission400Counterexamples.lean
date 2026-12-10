import GermanLegalLean.Statutes.HGB.Commission400Cases

namespace GermanLegalLean.HGB.Verification

open Commission400 Commission400.Examples

theorem section_400_price_improvement_reverses_for_purchase_and_sale :
    let favorablePurchase := { purchase with chargedPrice := 900 }
    let unfavorableSale := { sale with chargedPrice := 900 }
    let unfavorablePurchase := { purchase with chargedPrice := 1200 }
    favorablePurchase.provesMarketPrice.established ∧ unfavorableSale.provesMarketPrice.established false ∧
    unfavorablePurchase.compliesWithClosingPrice.established false ∧
    unfavorablePurchase.compliesWithOfficialPrice.established false := by decide

theorem section_400_matching_quote_without_dispatch_evidence_does_not_set_time :
    let purchaseUnknown := { purchase with dispatchRelease := .disputed }
    let wrongCourse := { sale with courseInstruction := .specified .opening (some closingQuote) .no }
    purchaseUnknown.executionTick? = none ∧ wrongCourse.compliesWithSpecifiedCourse.established false := by decide

#print axioms section_400_price_improvement_reverses_for_purchase_and_sale
#print axioms section_400_matching_quote_without_dispatch_evidence_does_not_set_time

end GermanLegalLean.HGB.Verification
