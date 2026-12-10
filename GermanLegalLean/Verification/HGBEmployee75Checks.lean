import GermanLegalLean.Statutes.HGB.EmployeeNoncompeteTerminationCases

namespace GermanLegalLean.HGB.Verification

open EmployeeNoncompeteTermination.Examples

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem hgb75_reversing_the_notice_addressee_disables_lossagung :
    ({ employerExit with election := resignation false }).employerRelease.established false ∧ ({ employeeExit with election := resignation true }).employeeRelease.established false := by decide

theorem hgb75_full_offer_covers_duration_and_uses_section74b_for_matching_basis :
    ({ full with offer := { fullTerms with wholeDuration := .no } }).releaseAfterDismissal.established ∧
    ({ full with basis := { full.basis with claimedTotalMonthly := ⟨999,1⟩ } }).paymentCalculatedUnder74b.established false := by decide

#print axioms hgb75_reversing_the_notice_addressee_disables_lossagung
#print axioms hgb75_full_offer_covers_duration_and_uses_section74b_for_matching_basis

end GermanLegalLean.HGB.Verification
