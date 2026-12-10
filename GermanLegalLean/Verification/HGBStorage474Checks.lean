import GermanLegalLean.Statutes.HGB.StorageExpensesCases

namespace GermanLegalLean.HGB.Verification.Storage474

open StorageExpenses.Examples

set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem necessary_but_unmade_expense_yields_no_reimbursement :
    (paid.reimbursable storage).established ∧ (estimate.reimbursable storage).established false ∧
    (luxury.amount storage).value?.isNone := by decide

theorem reasonableness_dispute_keeps_amount_open :
    (contested.amount storage).value?.isNone ∧
    !((contested.reimbursable storage).established || (contested.reimbursable storage).established false) := by decide

#print axioms necessary_but_unmade_expense_yields_no_reimbursement
#print axioms reasonableness_dispute_keeps_amount_open

end GermanLegalLean.HGB.Verification.Storage474
