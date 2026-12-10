import GermanLegalLean.Statutes.HGB.StoragePoolingCases

namespace GermanLegalLean.HGB.Verification

open StoragePooling
open StoragePooling.Examples

theorem qualified_pooling_has_distinct_ownership_and_delivery_inquiries :
    (regular.coowner first.owner).established ∧ (regular.coowner first.depositor).established false ∧
    handover.mayDeliverWithoutAdditionalConsent.established ∧
    wrongRecipient.mayDeliverWithoutAdditionalConsent.established false := by decide

theorem common_grade_and_explicit_consent_must_coincide :
    regular.mayMix.established ∧
    differentGrade.mayMix.established false ∧ tacit.mayMix.established false ∧
    !(disputedConsent.mayMix.established || disputedConsent.mayMix.established false) := by decide

#print axioms qualified_pooling_has_distinct_ownership_and_delivery_inquiries
#print axioms common_grade_and_explicit_consent_must_coincide

end GermanLegalLean.HGB.Verification
