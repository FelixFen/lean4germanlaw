import GermanLegalLean.Statutes.HGB.WarehouseReceiptDeliveryCases

namespace GermanLegalLean.HGB.Verification

open WarehouseReceiptDelivery WarehouseReceiptDelivery.Examples

theorem section_475e_no_genuineness_duty_does_not_authorise_knowing_delivery :
    knownNonowner.noAuthenticityCheckObligation.established ∧ knownNonowner.mayDemand.established ∧
    (surrender.permitsFullDelivery knownNonowner).established false := by decide

theorem section_475e_signature_and_damage_require_separate_review :
    (unsigned.recorded partialRequest).established ∧ (unsigned.keeperSigned partialRequest).established false ∧
    ({ partialLoss with causedDamageCents := some 0 }).keeperLiable.established false ∧ partialLoss.keeperLiable.established := by decide

#print axioms section_475e_no_genuineness_duty_does_not_authorise_knowing_delivery
#print axioms section_475e_signature_and_damage_require_separate_review

end GermanLegalLean.HGB.Verification
