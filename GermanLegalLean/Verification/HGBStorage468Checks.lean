import GermanLegalLean.Statutes.HGB.StorageDepositorDutiesCases

namespace GermanLegalLean.HGB.Verification

open StorageDepositorDuties
open StorageDepositorDuties.Examples

theorem oral_hazard_notice_turns_on_the_role_at_contract_formation :
    privateDepositor.properConsumerNotice.established ∧ noTextForm.properDetailedNotice.established false ∧
    !(consumerStatusOpen.properDetailedNotice.established ||
      consumerStatusOpen.properDetailedNotice.established false) := by decide

theorem consumer_fault_is_required_even_when_warehouse_duty_was_discharged :
    generalWarningOmitted.consumerWasAdvised.established ∧ consumerNoFault.consumerLiability.established false ∧
    consumerFault.consumerLiability.established := by decide

theorem causal_packaging_loss_and_the_warehouses_contribution_are_independent :
    contributed.recoverable.established ∧
    contributed.recoverableFractionOfCent = some (90000000,10000) ∧
    onlyWarehouse.recoverable.established false ∧ consumerNoPackingDuty.recoverable.established false := by decide

#print axioms oral_hazard_notice_turns_on_the_role_at_contract_formation
#print axioms consumer_fault_is_required_even_when_warehouse_duty_was_discharged
#print axioms causal_packaging_loss_and_the_warehouses_contribution_are_independent

end GermanLegalLean.HGB.Verification
