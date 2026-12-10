import GermanLegalLean.Statutes.HGB.Commission384Cases

namespace GermanLegalLean.HGB.Verification

open Commission384 Commission384.Examples

theorem commission384_late_but_complete_notification_separates_duties :
    (lateName.prompt execution).established false ∧ (execution.liableForPerformance lateName .yes).established false := by decide

theorem commission384_same_name_in_other_notice_does_not_establish_disclosure :
    (execution.liableForPerformance unrelated .yes).established ∧ (execution.liableForPerformance notice .yes).established false := by decide

#print axioms commission384_late_but_complete_notification_separates_duties
#print axioms commission384_same_name_in_other_notice_does_not_establish_disclosure

end GermanLegalLean.HGB.Verification
