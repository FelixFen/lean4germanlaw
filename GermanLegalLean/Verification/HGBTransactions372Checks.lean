import GermanLegalLean.Statutes.HGB.CommercialRetentionOwnershipCases

namespace GermanLegalLean.HGB.Verification

open CommercialRetentionOwnership
open CommercialRetentionOwnership.Examples

set_option maxHeartbeats 900000

theorem section_372_knowledge_at_satisfaction_does_not_change_its_absence_at_lis_pendens :
    knowsAtSatisfaction.debtorDeemedOwnerForSatisfaction.established false ∧
    (bindingJudgment knowsAtSatisfaction.retention acquisition finalJudgment .no).established := by decide

theorem section_372_finality_before_judgment_cannot_bind_an_acquirer :
    (bindingJudgment retained acquisition
      { finalJudgment with becameFinal := .occurred ⟨date("2026-03-31"),0⟩ } .no).established false ∧
    (bindingJudgment retained acquisition finalJudgment .no).established := by decide

theorem section_372_original_possession_cannot_be_substituted_by_evidence_of_a_later_sale :
    (bindingJudgment { retained with possessionObtained := .absent } acquisition finalJudgment .no).established false ∧
    !((bindingJudgment { retained with possessionObtained := .unknown } acquisition finalJudgment .no).established ||
      (bindingJudgment { retained with possessionObtained := .unknown } acquisition finalJudgment .no).established false) := by decide

#print axioms section_372_knowledge_at_satisfaction_does_not_change_its_absence_at_lis_pendens
#print axioms section_372_finality_before_judgment_cannot_bind_an_acquirer
#print axioms section_372_original_possession_cannot_be_substituted_by_evidence_of_a_later_sale

end GermanLegalLean.HGB.Verification
