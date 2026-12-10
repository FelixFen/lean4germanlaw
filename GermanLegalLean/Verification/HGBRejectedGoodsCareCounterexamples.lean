import GermanLegalLean.Statutes.HGB.RejectedGoodsCareCases

namespace GermanLegalLean.HGB.Verification

open RejectedGoodsCare.Examples

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem section_three_seventy_nine_unjustified_refusal_does_not_remove_temporary_care :
    unjustifiedRefusal.safekeepingDuty.established ∧ justifiedRefusal.safekeepingDuty.established false ∧
    ({unjustifiedRefusal with sellerHadReasonableOpportunity := .yes}).safekeepingDuty.established false := by decide

theorem section_three_seventy_nine_impracticable_warning_does_not_authorise_nonurgent_sale :
    ({saleCanWait with procedure := {saleCanWait.procedure with threatImpracticable := .yes}}).procedure.permitted.established ∧
    (({saleCanWait with procedure := {saleCanWait.procedure with threatImpracticable := .yes}}).permitted
      review).established false := by decide

theorem section_three_seventy_nine_urgency_excuses_warning_but_not_invariably_completion_notice :
    emergency.procedure.mayOmitThreat.established ∧
    (completedNoticeMissing.completionInformationRequired review).established ∧
    (completedNoticeMissing.damagesFromNoticeOmission review).established ∧
    (completedNoticeExcused.damagesFromNoticeOmission review).established false := by decide

#print axioms section_three_seventy_nine_unjustified_refusal_does_not_remove_temporary_care
#print axioms section_three_seventy_nine_impracticable_warning_does_not_authorise_nonurgent_sale
#print axioms section_three_seventy_nine_urgency_excuses_warning_but_not_invariably_completion_notice

end GermanLegalLean.HGB.Verification
