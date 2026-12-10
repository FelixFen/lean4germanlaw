import GermanLegalLean.Statutes.HGB.StorageLimitationCases

namespace GermanLegalLean.HGB.Verification.Storage475a

open StorageLimitation.Examples

set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem no_total_loss_clock_on_notice_to_previous_depositor :
    totalWithReceipt.expired.established ∧ depositorInsteadOfHolder.expired.established false ∧
    unnotified.expired.established false := by decide

theorem qualified_fault_survives_the_expiry_of_the_ordinary_year :
    timeElapsed.expired.established ∧ qualified.expired.established false ∧
    qualified.periodMonths.value? = some 36 := by decide

#print axioms no_total_loss_clock_on_notice_to_previous_depositor
#print axioms qualified_fault_survives_the_expiry_of_the_ordinary_year

end GermanLegalLean.HGB.Verification.Storage475a
