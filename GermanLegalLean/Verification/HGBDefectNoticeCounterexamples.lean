import GermanLegalLean.Statutes.HGB.DefectNoticeCases

namespace GermanLegalLean.HGB.Verification.DefectNotice

open DefectNotice.Examples

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem section_377_timely_dispatch_and_foreseeable_delay_do_not_equate_to_loss :
    prompt.rightsPreservedByDispatch.established ∧ lost.rightsPreservedByDispatch.established false ∧
    !(pending.apparentDefectDeemedApproved.established || pending.apparentDefectDeemedApproved.established false) := by decide

theorem section_377_latent_defect_requires_discovery_before_deemed_approval :
    latentUndiscovered.latentDefectDeemedApproved.established false ∧
    latent.latentDefectDeemedApproved.established ∧ latentPreserved.latentDefectDeemedApproved.established false := by decide

theorem section_377_seller_cannot_use_approval_to_protect_specific_fraud :
    fraud.fraudBarsReliance.established ∧ fraud.apparentDefectDeemedApproved.established false ∧
    otherFraud.apparentDefectDeemedApproved.established := by decide

theorem section_377_one_commercial_party_does_not_trigger_inspection :
    (commercialBuyerOnly.handelskauf "§ 345 HGB").established ∧ unilateral.inspectionRequired.established false := by decide

#print axioms section_377_timely_dispatch_and_foreseeable_delay_do_not_equate_to_loss
#print axioms section_377_latent_defect_requires_discovery_before_deemed_approval
#print axioms section_377_seller_cannot_use_approval_to_protect_specific_fraud
#print axioms section_377_one_commercial_party_does_not_trigger_inspection

end GermanLegalLean.HGB.Verification.DefectNotice
