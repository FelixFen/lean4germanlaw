import GermanLegalLean.Statutes.HGB.StorageInsuranceCases

namespace GermanLegalLean.HGB.Verification.Storage472

open StorageInsurance.Examples

set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem warehouse_consent_is_distinct_from_insurance_request :
    noRequest.informationDuty.established ∧ noRequest.mayPlaceWithThirdParty.established ∧
    noRequest.insuranceDuty.established false := by decide

theorem later_express_permission_does_not_authorize_earlier_placement :
    agreed.mayPlaceWithThirdParty.established ∧
    permissionAfterPlacement.mayPlaceWithThirdParty.established false := by decide

#print axioms warehouse_consent_is_distinct_from_insurance_request
#print axioms later_express_permission_does_not_authorize_earlier_placement

end GermanLegalLean.HGB.Verification.Storage472
