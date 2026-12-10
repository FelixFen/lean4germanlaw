import GermanLegalLean.Statutes.HGB.Commission386Cases

namespace GermanLegalLean.HGB.Verification

open Commission386 Commission386.Examples

theorem commission386_full_cover_is_not_an_absolute_damages_defence :
    offeredCover.rejected.established false ∧ offeredCover.excessDamagesPreserved.established ∧ exactLoss.excessDamagesPreserved.established false := by decide

theorem commission386_silence_without_execution_notice_does_not_approve :
    noRejection.deemedApproved.established ∧ absentNotice.deemedApproved.established false ∧ waiting.deemedApproved.established false := by decide

#print axioms commission386_full_cover_is_not_an_absolute_damages_defence
#print axioms commission386_silence_without_execution_notice_does_not_approve

end GermanLegalLean.HGB.Verification
