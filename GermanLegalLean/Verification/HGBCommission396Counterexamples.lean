import GermanLegalLean.Statutes.HGB.Commission396Cases

namespace GermanLegalLean.HGB.Verification

open Commission396 Commission396.Examples

theorem section_396_risk_and_custom_do_not_carry_to_a_different_commission :
    let bothGrounds := { principalRisk with customaryLocalDeliveryCommission := .yes }
    let foreign := { bothGrounds with executionContractId := "Kommission X" }
    bothGrounds.commissionFromPrincipalRisk.established ∧ bothGrounds.deliveryCommission.established ∧
    foreign.commissionFromPrincipalRisk.established false ∧ foreign.deliveryCommission.established false := by decide

theorem section_396_successful_performance_does_not_make_an_unused_facility_reimbursable :
    let unused := { warehouse with usedForBusiness := .no }
    let rented := { warehouse with facility := .thirdPartyFacility }
    executed.ordinaryCommission.established ∧ (unused.reimbursable executed).established false ∧
    (rented.reimbursable executed).established false := by decide

#print axioms section_396_risk_and_custom_do_not_carry_to_a_different_commission
#print axioms section_396_successful_performance_does_not_make_an_unused_facility_reimbursable

end GermanLegalLean.HGB.Verification
