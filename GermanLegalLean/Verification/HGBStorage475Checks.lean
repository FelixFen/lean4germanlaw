import GermanLegalLean.Statutes.HGB.StorageLiabilityCases

namespace GermanLegalLean.HGB.Verification.Storage475

open StorageLiability.Examples

set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem liability_does_not_extend_beyond_warehouse_custody :
    inCustody.liable.established ∧ beforeAcceptance.liable.established false ∧
    afterDelivery.liable.established false := by decide

theorem keeper_still_liable_after_authorized_placement_with_third_party :
    authorized.liableDuringAuthorizedThirdPartyStorage.established ∧
    unauthorized.liable.established ∧ unavoidableExternal.liable.established false := by decide

#print axioms liability_does_not_extend_beyond_warehouse_custody
#print axioms keeper_still_liable_after_authorized_placement_with_third_party

end GermanLegalLean.HGB.Verification.Storage475
