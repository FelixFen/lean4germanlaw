import GermanLegalLean.Statutes.HGB.CommercialPenaltyReductionCases

namespace GermanLegalLean.HGB.Verification

open CommercialPenaltyReduction.Examples

set_option maxHeartbeats 600000

theorem section_348_commercial_character_cannot_turn_another_claim_into_a_penalty :
    ({ extraordinary with isContractualPenalty := .no } :
      CommercialPenaltyReduction.Review).reductionExcluded.established false ∧
    ({ extraordinary with isContractualPenalty := .no } :
      CommercialPenaltyReduction.Review).furtherControlUnderGoodFaith.established false := by decide

theorem section_348_extraordinary_control_needs_no_application_for_ordinary_reduction :
    ({ extraordinary with applicationForReduction := .no } :
      CommercialPenaltyReduction.Review).furtherControlUnderGoodFaith.established ∧
    ({ extraordinary with applicationForReduction := .no } :
      CommercialPenaltyReduction.Review).reductionUnderBgb343.established false := by decide

#print axioms section_348_commercial_character_cannot_turn_another_claim_into_a_penalty
#print axioms section_348_extraordinary_control_needs_no_application_for_ordinary_reduction

end GermanLegalLean.HGB.Verification
