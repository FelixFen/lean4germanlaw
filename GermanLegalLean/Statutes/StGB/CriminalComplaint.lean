import GermanLegalLean.Statutes.BGB.Deadlines

namespace GermanLegalLean.StGB.CriminalComplaint

open BGB (Branch Package PackageCase)
open BGB.Deadlines (Date Holidays HolidayFact periodEnd firstWorkday dateText)

abbrev injuredSource := "stgb.77.1.injured-person-may-file"
abbrev severalSource := "stgb.77.4.each-entitled-person-independently"
abbrev periodSource := "stgb.77b.1.1.three-month-period"
abbrev weekendSource := "stgb.77b.1.2.weekend-or-holiday-extends-to-next-working-day"
abbrev knowledgeSource := "stgb.77b.2.1.period-starts-after-day-of-knowledge"
abbrev separateSource := "stgb.77b.3.separate-periods"
abbrev withdrawalSource := "stgb.77d.1.1.complaint-may-be-withdrawn"
abbrev withdrawalTimeSource := "stgb.77d.1.2.withdrawal-until-final-judgment"
abbrev noRefilingSource := "stgb.77d.1.3.withdrawn-complaint-cannot-be-refiled"

def onOrBefore (a b : Date) : Bool := compare a b != .gt

/-- Letzter Tag der Antragsfrist: drei Monate nach dem Tag der Kenntnis, verlängert auf den nächsten Werktag. -/
def deadline (holidays : Holidays) (place : String) (knowledge : Date) : Option Date :=
  match periodEnd knowledge .event (.months 3) with
  | .ok raw => match (firstWorkday holidays place raw.lastDay 7).final with
    | .ok day => some day
    | .error _ => none
  | .error _ => none

structure Complaint where
  person : String
  entitled : Evidence := .unknown
  knowledge : Option Date := none
  filed : Option Date := none
  withdrawn : Option Date := none
  refiledAfterWithdrawal : Bool := false
  deriving Repr

structure Proceedings where
  offence : String
  place : String
  holidays : Holidays := []
  finalJudgment : Option Date := none
  complaints : List Complaint
  deriving Repr

def Proceedings.deadlineFor (p : Proceedings) (c : Complaint) : Option Date :=
  c.knowledge.bind (deadline p.holidays p.place)

def Proceedings.timely (p : Proceedings) (c : Complaint) : Guard :=
  match c.filed, p.deadlineFor c with
  | some f, some d => .check s!"{c.person} stellt den Antrag bis zum Fristende am {dateText d}" (onOrBefore f d)
  | none, _ => .check s!"{c.person} hat einen Antrag gestellt" false
  | some _, none => .fact s!"Fristende für {c.person} (Kenntnistag oder Feiertagslage)" .unknown [periodSource]

def Proceedings.withdrawalEffective (p : Proceedings) (c : Complaint) : Bool :=
  match c.withdrawn with
  | some w => match p.finalJudgment with
    | some j => onOrBefore w j
    | none => true
  | none => false

def Proceedings.effective (p : Proceedings) (c : Complaint) : Guard := .all [
  .fact s!"{c.person} ist als Verletzter antragsberechtigt" c.entitled [injuredSource],
  p.timely c,
  .check s!"{c.person} hat den Antrag nicht wirksam zurückgenommen" !(p.withdrawalEffective c)]

def Proceedings.prosecutable (p : Proceedings) : Guard := .all [
  .check "Die Tat ist bezeichnet" !p.offence.isEmpty,
  .any (p.complaints.map p.effective)]

def Proceedings.findings (p : Proceedings) : List (Branch String) :=
  [⟨"stgb-77-prosecutable", [injuredSource, severalSource, periodSource, weekendSource, knowledgeSource, separateSource,
      withdrawalSource, withdrawalTimeSource, noRefilingSource], p.offence,
     "Die nur auf Antrag verfolgbare Tat kann verfolgt werden", p.prosecutable, none⟩]

namespace Examples

private def day (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Date :=
  Std.Time.PlainDate.ofYearMonthDayClip y m d

def berlin : Holidays := [
  ⟨day 2026 4 3, "Berlin", .yes⟩, ⟨day 2026 4 6, "Berlin", .yes⟩, ⟨day 2026 4 7, "Berlin", .no⟩,
  ⟨day 2026 3 10, "Berlin", .no⟩, ⟨day 2026 6 10, "Berlin", .no⟩, ⟨day 2026 6 11, "Berlin", .no⟩, ⟨day 2026 6 22, "Berlin", .no⟩]

def victim : Complaint := ⟨"Opfer Lea", .yes, some (day 2026 3 10), some (day 2026 6 10), none, false⟩

def insult : Proceedings := ⟨"Beleidigung", "Berlin", berlin, none, [victim]⟩

def lateVictim : Complaint := { victim with filed := some (day 2026 6 11) }
def coVictim : Complaint := ⟨"Mitverletzter Jan", .yes, some (day 2026 3 20), some (day 2026 6 11), none, false⟩
def late : Proceedings := { insult with complaints := [lateVictim] }
def twoVictims : Proceedings := { insult with complaints := [lateVictim, coVictim] }
def withdrawnAgain : Proceedings :=
  { insult with complaints := [{ victim with withdrawn := some (day 2026 9 1), refiledAfterWithdrawal := true }] }
def withdrawnTooLate : Proceedings :=
  { insult with finalJudgment := some (day 2026 8 1), complaints := [{ victim with withdrawn := some (day 2026 9 1) }] }
def easter : Proceedings :=
  { insult with complaints := [{ victim with knowledge := some (day 2026 1 3), filed := some (day 2026 4 7) }] }
def notInjured : Proceedings := { insult with complaints := [{ victim with person := "Nachbar Bert", entitled := .no }] }
def holidayOpen : Proceedings := { insult with holidays := [] }

theorem three_months_end_on_the_same_calendar_day :
    deadline berlin "Berlin" (day 2026 3 10) = some (day 2026 6 10) := by decide +kernel

theorem weekend_and_easter_holidays_extend_the_period :
    deadline berlin "Berlin" (day 2026 1 3) = some (day 2026 4 7) := by decide +kernel

theorem timely_complaint_allows_prosecution_late_complaint_does_not :
    insult.prosecutable.established ∧ late.prosecutable.established false := by decide +kernel

theorem each_entitled_person_has_a_separate_period :
    twoVictims.prosecutable.established := by decide +kernel

theorem withdrawal_until_final_judgment_is_final :
    withdrawnAgain.prosecutable.established false ∧ withdrawnTooLate.prosecutable.established := by decide +kernel

theorem unknown_holiday_leaves_the_period_open :
    !holidayOpen.prosecutable.established ∧ !holidayOpen.prosecutable.established false := by decide +kernel

theorem only_the_injured_may_file :
    notInjured.prosecutable.established false := by decide +kernel

private def demo (id description : String) (p : Proceedings) : PackageCase :=
  ⟨"stgb-" ++ id, description, p.findings, none, [],
    ["Kenntnis von Tat und Täter, Antragsberechtigung und Feiertagslage am Ort sind festgestellt. Übergang nach § 77 Abs. 2, Vertretung nach Abs. 3 und Ruhen nach § 77b Abs. 5 sind nicht modelliert."]⟩

def cases : List PackageCase := [
  demo "77b-timely" "Kenntnis am 10. März 2026, Antrag am 10. Juni 2026." insult,
  demo "77b-late" "Der Antrag geht einen Tag nach Fristende ein." late,
  demo "77b-easter" "Kenntnis am 3. Januar; das Fristende fällt auf Karfreitag, die Frist endet am Dienstag nach Ostern." easter,
  demo "77b-3-second-victim" "Die erste Verletzte ist zu spät, der zweite Verletzte stellt rechtzeitig Antrag." twoVictims,
  demo "77d-withdrawn" "Die Verletzte nimmt den Antrag zurück und stellt ihn später erneut." withdrawnAgain,
  demo "77d-after-judgment" "Die Rücknahme wird erst nach rechtskräftigem Abschluss erklärt." withdrawnTooLate,
  demo "77-not-injured" "Ein Unbeteiligter stellt den Antrag." notInjured,
  demo "77b-holiday-open" "Die Feiertagslage am Fristende ist nicht festgestellt." holidayOpen
]

end Examples

def package : Package := ⟨"criminal-complaint","Strafantrag, Antragsfrist und Rücknahme nach §§ 77, 77b, 77d StGB",Examples.cases⟩

end GermanLegalLean.StGB.CriminalComplaint
