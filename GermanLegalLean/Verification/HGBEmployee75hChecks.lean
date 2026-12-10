import GermanLegalLean.Statutes.HGB.EmployeeContractRatificationCases

namespace GermanLegalLean.HGB.Verification

open EmployeeContractRatification EmployeeContractRatification.Examples

set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem employee_75h_refusal_requires_receipt_by_this_third_party :
    timely.timelyRefusal.established ∧ incompleteRefusal.timelyRefusal.established false ∧
    incompleteRefusal.deemedApproval.established ∧ unrelatedNotice.deemedApproval.established false := by decide

#print axioms employee_75h_refusal_requires_receipt_by_this_third_party

theorem employee_75h_late_receipt_depends_on_the_appropriate_period :
    delayed.deemedApproval.established ∧ longer.timelyRefusal.established ∧ longer.deemedApproval.established false := by decide

#print axioms employee_75h_late_receipt_depends_on_the_appropriate_period

end GermanLegalLean.HGB.Verification
