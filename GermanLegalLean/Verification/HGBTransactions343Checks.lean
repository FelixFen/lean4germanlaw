import GermanLegalLean.Statutes.HGB.CommercialTransactionCases

namespace GermanLegalLean.HGB.Verification

open CommercialTransaction.Examples

set_option maxHeartbeats 600000

theorem section_three_hundred_forty_three_status_is_party_specific :
    (deal.isCommercialFor merchant).established ∧ (deal.isCommercialFor customer).established false ∧
    (deal.isCommercialFor privateMerchant).established false := by decide

theorem section_three_hundred_forty_three_known_business_status_does_not_settle_scope :
    !((deal.isCommercialFor unclearRelationship).established || (deal.isCommercialFor unclearRelationship).established false) := by decide

#print axioms section_three_hundred_forty_three_status_is_party_specific
#print axioms section_three_hundred_forty_three_known_business_status_does_not_settle_scope

end GermanLegalLean.HGB.Verification
