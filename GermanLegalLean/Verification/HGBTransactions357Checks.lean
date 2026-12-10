import GermanLegalLean.Statutes.HGB.CurrentAccountAttachmentCases

namespace GermanLegalLean.HGB.Verification

open CurrentAccountAttachment.Examples

set_option maxHeartbeats 600000

theorem section_357_a_known_prior_right_suffices_with_a_disputed_duty :
    let disputedDuty := { priorRight with basedOnEarlierThirdPartyDuty := .disputed }
    disputedDuty.notNewDespiteTiming.established ∧ disputedDuty.excludedAgainstCreditor.established false := by
  decide

theorem section_357_the_transaction_served_as_basis_for_the_specific_debit :
    let debitPredatesDeal := { base with transaction := .occurred ⟨date("2026-08-02"),43202⟩ }
    debitPredatesDeal.excludedAgainstCreditor.established false := by
  decide

#print axioms section_357_a_known_prior_right_suffices_with_a_disputed_duty
#print axioms section_357_the_transaction_served_as_basis_for_the_specific_debit

end GermanLegalLean.HGB.Verification
