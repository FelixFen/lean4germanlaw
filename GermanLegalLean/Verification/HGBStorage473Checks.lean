import GermanLegalLean.Statutes.HGB.StorageDurationCases

namespace GermanLegalLean.HGB.Verification.Storage473

open StorageDuration.Examples

set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem early_retrieval_does_not_terminate_unlimited_storage :
    earlyDepositorEnds.depositorMayDemand.established ∧ earlyDepositorEnds.depositorTermination.established false ∧
    urgentTermination.depositorTermination.established := by decide

theorem keeper_cannot_recall_to_a_previous_receipt_holder :
    correctRecipient.ordinaryRecall.established ∧ missingRecipient.ordinaryRecall.established false := by decide

#print axioms early_retrieval_does_not_terminate_unlimited_storage
#print axioms keeper_cannot_recall_to_a_previous_receipt_holder

end GermanLegalLean.HGB.Verification.Storage473
