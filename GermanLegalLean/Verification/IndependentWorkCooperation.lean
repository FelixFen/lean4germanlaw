import GermanLegalLean.Statutes.BGB.WorkCooperation

namespace GermanLegalLean.BGB.IndependentWorkCooperation

open WorkContracts (WorkRef Review)
open WorkCooperation CreditorDefault Std.Time
open AvoidanceGrounds (Moment Observation)
open PerformanceBreach (Record)

private def moment (n : Day.Ordinal) : Moment := ⟨PlainDate.ofYearMonthDayClip 2030 4 n,28000⟩
private def tick (n : Day.Ordinal) : Tick := (moment n).tick?.getD 0
private def work : WorkRef := ⟨"WK-01","Torbau Felix","Rita Karam","Einbau eines zweiteiligen Tores"⟩
private def review : Review := ⟨work,moment 25,.occurred (moment 3),.yes,.yes,.yes⟩
private def performance : CreditorDefault.Performance := ⟨work.id,"Einbau",work.work,work.contractor,work.customer⟩
private def action : String := "Vereinbarte Zufahrt zum Tor freigeben"
private def filed (n : Day.Ordinal) (id : String) : Record PerformanceEvent :=
  ⟨some ⟨performance,⟨id,tick n,.yes⟩,.yes⟩,.yes⟩
private def absent : Record PerformanceEvent := ⟨none,.yes⟩
private def base : Facts := {
  key := performance,time := tick 9,asOf := tick 24,obligationExamined := .yes,
  ability := some ⟨performance,tick 9,.yes⟩,acceptance := .notAccepted,
  actualOffer := absent,verbalOffer := absent,priorRefusal := absent,
  cooperation := {action,actionNeededForThisPerformance := .yes,timing := .fixedByCalendar (tick 9),performed := absent,invoked := absent},
  announced := absent,ended := absent }
private def omission : ReviewOfOmission := ⟨work,performance.item,action,base,.yes⟩
private def costs : AmountReview := ⟨⟨work,action,moment 9,moment 15,.yes⟩,.found 150000,.found 78000,
  .found 11000,.found 9000,.yes,.yes⟩

set_option maxHeartbeats 6000000
set_option maxRecDepth 7000

theorem required_action_and_readiness_at_entry_are_separate_from_the_continued_default :
    (omission.causedDefault review).established &&
    ({omission with default.ability := some ⟨performance,tick 9,.no⟩}.causedDefault review).established false &&
    ({omission with default.cooperation.actionNeededForThisPerformance := .no}.causedDefault review).established false &&
    ({omission with default.cooperation.performed := filed 8 "Zufahrt freigegeben"}.causedDefault review).established false &&
    ({omission with default.ended := filed 13 "Werk angenommen"}.causedDefault review).established &&
    costs.netCents {omission with default.ended := filed 13 "Werk angenommen"} review == none := by decide

theorem compensation_requires_the_exact_action_interim_amount_and_both_distinct_deductions :
    costs.interval.seconds? == some (6 * 86400) && costs.netCents omission review == some 58000 &&
    ({costs with interval.requiredAction := "Anderes Tor öffnen"}.netCents omission review) == none &&
    ({costs with alternateEarnableCents := .unknown}.netCents omission review) == none &&
    ({costs with offsetsAttributedWithoutOverlap := .disputed}.netCents omission review) == none &&
    ({costs with savedExpensesCents := .found 100000}.netCents omission review) == some 0 := by decide

-- § 642 Abs. 2 bezeichnet Dauer, Vergütung und beide Abzugsposten, aber keine
-- ausdrückliche Grenze anhand der Vergütung für das Werk. Der Zeitraumwert ist eine
-- geprüfte Rechtsprämisse, keine automatische Fortschreibung des Preises.
theorem above_price_period_value_needs_its_own_assessment :
    let assessed := {costs with valueForPeriodCents := .found 186100}
    let unassessed := {assessed with allocatedByDurationAndFee := .unknown}
    let priceUnresolved := {assessed with agreedFeeCents := .unknown}
    (assessed.basis omission review).established ∧ assessed.netCents omission review = some 166100 ∧
    !(unassessed.basis omission review).established ∧ !(unassessed.basis omission review).established false ∧
    unassessed.netCents omission review = none ∧ priceUnresolved.netCents omission review = none := by decide

#print axioms required_action_and_readiness_at_entry_are_separate_from_the_continued_default
#print axioms compensation_requires_the_exact_action_interim_amount_and_both_distinct_deductions
#print axioms above_price_period_value_needs_its_own_assessment

end GermanLegalLean.BGB.IndependentWorkCooperation
