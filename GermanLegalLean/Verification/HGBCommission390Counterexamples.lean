import GermanLegalLean.Statutes.HGB.Commission390Cases

namespace GermanLegalLean.HGB.Verification

open Commission390 Commission390.Examples

private def anotherInsurance : InsuranceOmission := { omitted with goods := "anderes Gut" }
private def contestedCause : CustodyDamage := { lost with unavoidableWithOrdinaryCare := .disputed }

theorem commission_390_unresolved_entitlement_and_unavoidable_loss_differ :
    !(contestedCause.liability.established || contestedCause.liability.established false) ∧
    unavoidable.liability.established false ∧ lost.liability.established := by decide

theorem commission_390_insurance_instruction_does_not_transfer_to_another_lot :
    anotherInsurance.liabilityGround.established false ∧ omitted.liabilityGround.established ∧
    noInstruction.liabilityGround.established false := by decide

#print axioms commission_390_unresolved_entitlement_and_unavoidable_loss_differ
#print axioms commission_390_insurance_instruction_does_not_transfer_to_another_lot

end GermanLegalLean.HGB.Verification
