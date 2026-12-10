import GermanLegalLean.Statutes.HGB.Commission395Cases

namespace GermanLegalLean.HGB.Verification

open Commission395 Commission395.Examples

theorem section_395_reservation_cannot_be_cured_by_custom_or_another_bill :
    let bothDefects := { proper with customaryManner := .no, reservation := .yes }
    let notBill := { proper with isBillOfExchange := .no }
    bothDefects.endorsesInCustomaryManner.established false ∧
    bothDefects.endorsesWithoutReservation.established false ∧
    notBill.endorsesWithoutReservation.established false := by decide

theorem section_395_later_endorsement_changes_result_at_actual_cutoff :
    let later := { laterEndorsement.contract with assessment := { purchase.assessment with asOf := ⟨date("2026-12-11"),0⟩ } }
    let atEndorsement := { laterEndorsement with contract := later }
    laterEndorsement.endorsesWithoutReservation.established false ∧
    atEndorsement.endorsesWithoutReservation.established := by decide

#print axioms section_395_reservation_cannot_be_cured_by_custom_or_another_bill
#print axioms section_395_later_endorsement_changes_result_at_actual_cutoff

end GermanLegalLean.HGB.Verification
