import GermanLegalLean.Statutes.HGB.CommercialPerformancePeriodCases

namespace GermanLegalLean.HGB.Verification

open CommercialPerformancePeriod.Examples

set_option maxHeartbeats 600000

theorem section_359_usage_cannot_create_an_inverted_date_range :
    let inverted := { springUsage with earliest := date("2026-05-16") }
    (spring.localUsageGoverns "Berlin" inverted).established false := by decide

theorem section_359_the_default_period_preserves_leap_day_and_requires_an_interpretive_doubt :
    (eightDays.rawLastDay (date("2028-02-25")) .event == some (date("2028-03-04"))) ∧
    (clearDayCount.rawLastDay (date("2028-02-25")) .event == none) := by decide

#print axioms section_359_usage_cannot_create_an_inverted_date_range
#print axioms section_359_the_default_period_preserves_leap_day_and_requires_an_interpretive_doubt

end GermanLegalLean.HGB.Verification
