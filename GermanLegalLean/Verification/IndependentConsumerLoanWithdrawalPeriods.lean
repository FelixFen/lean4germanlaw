import GermanLegalLean.Statutes.BGB.ConsumerLoanWithdrawalPeriods

namespace GermanLegalLean.Verification.IndependentConsumerLoanWithdrawalPeriods

open GermanLegalLean GermanLegalLean.BGB
open ConsumerLoanWithdrawalPeriods
open AvoidanceGrounds (Moment)
open LoanObligations (LoanRef)
open Std.Time

set_option maxRecDepth 18000
set_option maxHeartbeats 30000000

private def day (year : Int) (month : Month.Ordinal) (day : Day.Ordinal) (second : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month day,second⟩

private def tick (d : Moment) : Tick := d.tick?.getD 0
private def closing := day 2035 1 22
private def first := day 2035 1 27
private def supplementation := day 2035 1 31
private def revision := day 2035 2 5
private def r : LoanRef := ⟨"Darlehen FL25","Bank Damm","Lene Bach"⟩
private def mortgage : LoanRef := ⟨"Darlehen FL25-G","Bank Damm","Lene Bach"⟩

private def scope (reference : LoanRef) (family : Family) (closed : Moment := closing) :
    ConsumerLoanWithdrawalPeriods.Context :=
  let terms : ConsumerLoanScope.Context :=
    ⟨reference,closed,day 2037 4 3,.concluded,.given .yes,.given .yes,.yes,.yes,.yes⟩
  let ordinary : ConsumerLoanScope.Facts := ⟨terms,.yes,.absent .yes,.absent .yes,.absent .yes,
    .absent .yes,.absent .yes,.absent .yes,⟨none,.yes⟩,.absent .yes⟩
  let classified := match family with
    | .general => ordinary
    | .immovable => {ordinary with security := .recorded ⟨reference,"Grundschuld FL25-G",.groundLien,.yes⟩}
  ⟨⟨classified,.absent .yes,.absent .yes,.absent .yes⟩,family,.yes⟩

private def delivered (reference : LoanRef) (id : String) (stamp : Moment) : LoanCommunication :=
  ⟨reference,id,reference.lender,reference.borrower,.occurred stamp,.yes⟩

private def document (reference : LoanRef) (stamp : Moment) : InitialDocument :=
  ⟨delivered reference "FL25 Erstkopie" stamp,"Darlehensdokument FL25-U",.copyOfContract,.yes,.yes,.yes,.yes⟩

private def informed (stamp : Moment) : AdviceForGeneralLimit :=
  ⟨delivered r "FL25 Widerrufsinformation" stamp,.yes,.yes⟩

private def clear : Clock := {
  context := scope r .general, initial := .recorded (document r first),
  revision := .noneRequired .yes, generalAdvice := .recorded (informed first),
  normalPurpose := .other, extinctionPurpose := .other }

private def copyOf (stamp : Moment) (id : String) : RevisedFinding :=
  ⟨delivered r id stamp,"Darlehensdokument FL25-U",.yes⟩

private def repaired : Clock := {clear with
  initial := .recorded {document r first with allLegallyRequiredGeneralInformationContained := .no},
  correction := .external ⟨delivered r "FL25 Korrektur" supplementation,"Darlehensdokument FL25-U",.yes⟩}

private def lenderDocument : Clock := {
  context := scope mortgage .immovable, initial := .recorded (document mortgage (day 2035 2 2)),
  normalPurpose := .other, extinctionPurpose := .other }

private def beginAt (w : Clock) : Option Tick := w.periodStart.2.bind (fun p => p.1.tick?)
private def openIssue (g : Guard) : Bool := !(g.established || g.established false)
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

theorem valid_contract_instrument_controls_start_and_an_earlier_copy_waits_for_conclusion :
    beginAt clear = some (tick first) ∧
    clear.calendarEnd.2 = some (tick (day 2035 2 10 86399)) ∧
    beginAt {clear with initial := .recorded (document r (day 2035 1 12))} = some (tick closing) ∧
    beginAt {clear with context := scope r .general (day 2026 11 19)} = none ∧
    openIssue ({clear with initial := .recorded (document mortgage first)}.initialTime).1 := by decide +kernel

theorem only_the_legally_delivered_correction_for_the_relevant_information_starts_the_month :
    beginAt repaired = some (tick supplementation) ∧
    repaired.calendarEnd.2 = some (tick (day 2035 2 28 86399)) ∧
    beginAt {repaired with correction := .external ⟨delivered r "FL25 Korrektur" supplementation,"Andere Akte",.yes⟩} = none ∧
    beginAt {lenderDocument with initial := .recorded {document mortgage (day 2035 2 2) with
      allLegallyRequiredGeneralInformationContained := .no}} = some (tick (day 2035 2 2)) ∧
    beginAt {lenderDocument with initial := .recorded {document mortgage (day 2035 2 2) with
      mortgageWithdrawalInformationContained := .no},correction := .absent} = none := by decide +kernel

theorem the_two_absolute_limits_use_distinct_anchors_and_late_advice_keeps_an_open_profile :
    clear.absoluteLast.2 = some (tick (day 2036 2 5 86399)) ∧
    lenderDocument.absoluteLast.2 = some (tick (day 2036 2 16 86399)) ∧
    openIssue ({clear with generalAdvice := .unknown}.absoluteLast).1 ∧
    openIssue ({clear with generalAdvice := .recorded (informed (day 2036 3 1 200))}.absoluteLast).1 ∧
    ({clear with
      generalAdvice := .recorded (informed (day 2036 3 1 200)),
      afterOrdinaryCap := .effectiveFromLaterInformation}.absoluteLast).2 = some (tick (day 2036 3 1 199)) :=
  by decide +kernel

theorem the_revised_copy_delays_the_regular_term_only_when_actually_received :
    let copies := {repaired with revision := .external .yes (.recorded (copyOf revision "Geänderte Abschrift FL25"))}
    beginAt copies = some (tick revision) ∧
    copies.calendarEnd.2 = some (tick (day 2035 3 5 86399)) ∧
    copies.absoluteLast.2 = clear.absoluteLast.2 ∧
    beginAt {copies with revision := .external .yes (.absent .yes)} = none := by decide +kernel

theorem competing_dates_for_the_same_proved_correcting_message_keep_the_month_open :
    let bad := {repaired with revision := .external .yes (.recorded (copyOf revision "FL25 Korrektur"))}
    (bad.correctionTime).1.established ∧ (bad.revisedTime).1.established ∧
    beginAt bad = none ∧ openIssue bad.periodStart.1 ∧ disputed bad.periodStart.1 := by decide +kernel

theorem contradictory_dates_for_the_same_received_original_and_advice_keep_the_cap_open :
    let bad := {clear with
      generalAdvice := .recorded ⟨delivered r "FL25 Erstkopie" (day 2035 1 29),.yes,.yes⟩}
    bad.initialTime.1.established ∧ beginAt bad = some (tick first) ∧ bad.absoluteLast.2 = none ∧
    openIssue bad.absoluteLast.1 ∧ disputed bad.absoluteLast.1 := by decide +kernel

private def tender : LoanCommunication := ⟨r,"FL25 Widerruf",r.borrower,r.lender,.unknown,.unknown⟩
private def content : Form.DeclarationFacts := {
  declarationOnMedium := .yes, personallyAddressed := .yes,
  sufficientlyAccessibleRetention := .yes, unchangedReproduction := .yes }
private def submitted : MediumUse :=
  ⟨tender,.occurred (day 2035 2 3),.other "Archiviertes Nachrichtenfach FL25" content,.no,.yes,.yes⟩

theorem the_other_durable_medium_preserves_only_the_specific_medium_issue :
    let fleeting := {submitted with used := .other "Flüchtiges Onlinefenster" {content with unchangedReproduction := .no}}
    (submitted.primary clear.context).established false ∧
    (submitted.otherDurableNoInvalidityForThatReason clear.context).established ∧
    ({submitted with designatedInThisContract := .yes}.primary clear.context).established ∧
    (fleeting.otherDurableNoInvalidityForThatReason clear.context).established false :=
  by decide +kernel

#print axioms the_other_durable_medium_preserves_only_the_specific_medium_issue
#print axioms valid_contract_instrument_controls_start_and_an_earlier_copy_waits_for_conclusion
#print axioms only_the_legally_delivered_correction_for_the_relevant_information_starts_the_month
#print axioms the_two_absolute_limits_use_distinct_anchors_and_late_advice_keeps_an_open_profile
#print axioms the_revised_copy_delays_the_regular_term_only_when_actually_received
#print axioms competing_dates_for_the_same_proved_correcting_message_keep_the_month_open
#print axioms contradictory_dates_for_the_same_received_original_and_advice_keep_the_cap_open

end GermanLegalLean.Verification.IndependentConsumerLoanWithdrawalPeriods
