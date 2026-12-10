import GermanLegalLean.Statutes.HGB.EmployeeCommissionCases

namespace GermanLegalLean.HGB.Verification
open EmployeeCommission EmployeeCommission.Examples

theorem employee65_unlisted_rules_stay_outside_even_when_commission_was_agreed :
    let a := { base with basis := .concludedTransactions }
    a.qualifies.established ∧ (a.refers .assignedTerritory).established false ∧
    (a.refers .collectionCommission).established false ∧ (a.refers .accounting).established := by decide

theorem employee65_earlier_qualified_offer_resolves_unsettled_post_contract_timing :
    let afterOffer := { timingOpen with coveredOfferReceivedBeforeEnd := .yes }
    !(timingOpen.qualifiesAfter.established || timingOpen.qualifiesAfter.established false) ∧
    afterOffer.qualifiesAfter.established ∧ afterOffer.qualifiesDuring.established false := by decide

#print axioms employee65_unlisted_rules_stay_outside_even_when_commission_was_agreed
#print axioms employee65_earlier_qualified_offer_resolves_unsettled_post_contract_timing

end GermanLegalLean.HGB.Verification
