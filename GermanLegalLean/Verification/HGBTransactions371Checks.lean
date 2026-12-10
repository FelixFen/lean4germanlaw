import GermanLegalLean.Statutes.HGB.CommercialRetentionSatisfactionCases

namespace GermanLegalLean.HGB.Verification

open CommercialRetentionSatisfaction.Examples

set_option maxHeartbeats 1100000

theorem section_371_expiry_of_the_week_cannot_replace_the_title :
    titleMissing.weekElapsed.established ∧ titleMissing.titleConditionMet.established false ∧
    titleMissing.saleUnlawfulWithoutTitle.established := by decide

theorem section_371_a_title_for_another_asset_does_not_entitle_sale_of_this_asset :
    ({ base with title := .identified { goodTitle with item := "Maschine 99" } } :
      CommercialRetentionSatisfaction.Review).titleConditionMet.established false ∧
    ({ base with title := .identified { goodTitle with item := "Maschine 99" } } :
      CommercialRetentionSatisfaction.Review).saleUnlawfulWithoutTitle.established := by decide

theorem section_371_branch_location_is_irrelevant_to_an_action_on_a_different_subject :
    (base.permittedVenue branchVenue).established ∧
    (base.permittedVenue { branchVenue with actionForPermissionToSatisfy := .no }).established false := by decide

#print axioms section_371_expiry_of_the_week_cannot_replace_the_title
#print axioms section_371_a_title_for_another_asset_does_not_entitle_sale_of_this_asset
#print axioms section_371_branch_location_is_irrelevant_to_an_action_on_a_different_subject

end GermanLegalLean.HGB.Verification
