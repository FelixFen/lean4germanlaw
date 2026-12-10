import GermanLegalLean.Statutes.HGB.CommercialRetentionCases

namespace GermanLegalLean.HGB.Verification

open CommercialRetention.Examples

set_option maxHeartbeats 900000

theorem section_369_a_document_does_not_replace_a_qualifying_original_receipt :
    billOfLading.retainsViaDocument.established ∧
    ({ billOfLading with possessionObtained := .absent } :
      CommercialRetention.Review).retainsViaDocument.established false := by decide

theorem section_369_a_surety_cannot_revive_a_right_excluded_by_an_instruction :
    ({ surety with conflictingTimelyInstruction := .yes } :
      CommercialRetention.Review).mayExercise.established false ∧
    ({ surety with conflictingTimelyInstruction := .yes } :
      CommercialRetention.Review).conflictDefeatsRetention.established := by decide

theorem section_369_defences_against_the_debtor_do_not_make_the_debtor_a_third_party :
    (base.effectiveAgainstThird { boundThird with party := base.debtor.id }).established false ∧
    (base.effectiveAgainstThird boundThird).established := by decide

#print axioms section_369_a_document_does_not_replace_a_qualifying_original_receipt
#print axioms section_369_a_surety_cannot_revive_a_right_excluded_by_an_instruction
#print axioms section_369_defences_against_the_debtor_do_not_make_the_debtor_a_third_party

end GermanLegalLean.HGB.Verification
