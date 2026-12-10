import GermanLegalLean.Statutes.HGB.CommercialRemunerationCases

namespace GermanLegalLean.HGB.Verification

open CommercialRemuneration.Examples

set_option maxHeartbeats 600000

theorem section_354_storage_status_does_not_determine_the_commission :
    let disputedStorage := { base with storage := .disputed }
    disputedStorage.commission.established ∧
    !(disputedStorage.storageFee.established || disputedStorage.storageFee.established false) := by
  decide

theorem section_354_an_outlay_is_reviewed_independently_of_service_remuneration :
    let outlayOnly := { base with service := .absent, advanceKind := .expenditure }
    outlayOnly.commission.established false ∧ outlayOnly.interestFromPerformance.established ∧
    ({ outlayOnly with interestOtherwiseAgreed := .yes }).interestFromPerformance.established false := by
  decide

#print axioms section_354_storage_status_does_not_determine_the_commission
#print axioms section_354_an_outlay_is_reviewed_independently_of_service_remuneration

end GermanLegalLean.HGB.Verification
