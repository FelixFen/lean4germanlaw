import GermanLegalLean.Statutes.BGB.Package
import Std.Time.Date.PlainDate

namespace GermanLegalLean.StGB.Limitation

open BGB (Branch Package PackageCase)
open Std.Time (PlainDate)

abbrev effectSource := "stgb.78.1.1.limitation-excludes-punishment-and-measures"
abbrev murderSource := "stgb.78.2.1.murder-does-not-become-time-barred"
abbrev thirtySource := "stgb.78.3.1.1.thirty-years-for-life-imprisonment"
abbrev twentySource := "stgb.78.3.1.2.twenty-years-above-ten-years"
abbrev tenSource := "stgb.78.3.1.3.ten-years-above-five-years"
abbrev fiveSource := "stgb.78.3.1.4.five-years-above-one-year"
abbrev threeSource := "stgb.78.3.1.5.three-years-otherwise"
abbrev regularRangeSource := "stgb.78.4.1.regular-penalty-range-decides"
abbrev startSource := "stgb.78a.1.limitation-starts-when-act-ends"
abbrev laterResultSource := "stgb.78a.2.later-result-postpones-start"
abbrev judgmentSource := "stgb.78b.3.1.first-instance-judgment-suspends-expiry"
abbrev restartSource := "stgb.78c.3.1.limitation-restarts-after-interruption"
abbrev absoluteSource := "stgb.78c.3.2.absolute-limit-twice-the-period"
abbrev personalSource := "stgb.78c.4.1.interruption-only-against-its-addressee"

/-- Strafdrohung des verwirklichten Tatbestands im Regelstrafrahmen (§ 78 Abs. 4). -/
structure Threat where
  life : Bool := false
  maximumMonths : Nat
  murder : Bool := false
  specialCaseMaximumMonths : Option Nat := none
  deriving Repr

def Threat.years (t : Threat) : Nat :=
  if t.life then 30
  else if t.maximumMonths > 120 then 20
  else if t.maximumMonths > 60 then 10
  else if t.maximumMonths > 12 then 5
  else 3

def Threat.source (t : Threat) : String :=
  if t.life then thirtySource
  else if t.maximumMonths > 120 then twentySource
  else if t.maximumMonths > 60 then tenSource
  else if t.maximumMonths > 12 then fiveSource
  else threeSource

def onOrBefore (a b : PlainDate) : Bool := compare a b != .gt

def later (a b : PlainDate) : PlainDate := if onOrBefore a b then b else a

def earlier (a b : PlainDate) : PlainDate := if onOrBefore a b then a else b

/-- Letzter Tag einer in Jahren bemessenen Frist, die an `start` beginnt. -/
def lastDay (start : PlainDate) (years : Nat) : PlainDate :=
  (start.addYearsClip (Int.ofNat years)).subDays 1

structure Interruption where
  addressee : String
  day : PlainDate
  deriving Repr

structure Case where
  accused : String
  offence : String
  threat : Threat
  ended : PlainDate
  result : Option PlainDate := none
  interruptions : List Interruption := []
  firstInstanceJudgment : Option PlainDate := none
  asOf : PlainDate
  deriving Repr

def Case.start (c : Case) : PlainDate :=
  match c.result with
  | some r => later c.ended r
  | none => c.ended

/-- Unterbrechungen gegen den Beschuldigten, in zeitlicher Reihenfolge erwartet. -/
def Case.ownInterruptions (c : Case) : List PlainDate :=
  (c.interruptions.filter (·.addressee == c.accused)).map (·.day)

/-- Kette der Neubeginne: eine Unterbrechung wirkt nur, solange die Frist noch läuft. -/
def chain (years : Nat) (deadline : PlainDate) : List PlainDate → PlainDate
  | [] => deadline
  | d :: rest => if onOrBefore d deadline then chain years (later deadline (lastDay d years)) rest
                 else deadline

def Case.absoluteLimit (c : Case) : PlainDate := lastDay c.start (2 * c.threat.years)

def Case.expiry (c : Case) : PlainDate :=
  earlier (chain c.threat.years (lastDay c.start c.threat.years) c.ownInterruptions) c.absoluteLimit

def Case.judgmentInTime (c : Case) : Bool :=
  match c.firstInstanceJudgment with
  | some j => onOrBefore j c.expiry
  | none => false

def Case.timeBarred (c : Case) : Guard := .all [
  .check "Beschuldigter und Tat sind bezeichnet" (!c.accused.isEmpty && !c.offence.isEmpty),
  .check "Die Tat ist kein Mord nach § 211" !c.threat.murder,
  .check "Vor Fristablauf ist kein Urteil des ersten Rechtszuges ergangen" !c.judgmentInTime,
  .check "Der Stichtag liegt nach dem letzten Tag der Verjährungsfrist" (!onOrBefore c.asOf c.expiry)]

def dayText (d : PlainDate) : String :=
  let pad (v : Int) := (if v < 10 then "0" else "") ++ toString v
  s!"{d.year}-{pad d.month.val}-{pad d.day.val}"

def Case.findings (c : Case) : List (Branch String) :=
  [⟨"stgb-78-period", [c.threat.source, regularRangeSource], c.offence,
     s!"Die Verjährungsfrist beträgt {c.threat.years} Jahre",
     .check "Die Tat ist kein Mord nach § 211" !c.threat.murder, none⟩,
   ⟨"stgb-78a-78c-expiry", [startSource, laterResultSource, restartSource, absoluteSource, personalSource], c.offence,
     s!"Die Verfolgungsverjährung beginnt am {dayText c.start} und endet mit Ablauf des {dayText c.expiry}",
     .check "Die Tat ist kein Mord nach § 211" !c.threat.murder, none⟩,
   ⟨"stgb-78-time-barred", [effectSource, murderSource, judgmentSource], c.accused ++ " · " ++ c.offence,
     "Die Verjährung schließt die Ahndung der Tat und die Anordnung von Maßnahmen aus", c.timeBarred, none⟩]

namespace Examples

private def day (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : PlainDate :=
  PlainDate.ofYearMonthDayClip y m d

/-- Diebstahl: Höchstmaß fünf Jahre, besonders schwerer Fall bis zehn Jahre. -/
def theftThreat : Threat := ⟨false, 60, false, some 120⟩

def theft : Case :=
  ⟨"Ali Berg", "Diebstahl", theftThreat, day 2020 3 10, none, [], none, day 2025 3 10⟩

def theftInterrupted : Case :=
  { theft with interruptions := [⟨"Ali Berg", day 2024 1 15⟩] }

def murder : Case :=
  { theft with offence := "Mord", threat := ⟨true, 0, true, none⟩, asOf := day 2070 1 1 }

def poisoning : Case :=
  { theft with offence := "Körperverletzung mit späterem Erfolg", result := some (day 2021 8 1) }

theorem periods_follow_the_maximum_penalty :
    ({ life := true, maximumMonths := 0 } : Threat).years = 30 ∧
    ({ maximumMonths := 180 } : Threat).years = 20 ∧
    ({ maximumMonths := 120 } : Threat).years = 10 ∧
    ({ maximumMonths := 60 } : Threat).years = 5 ∧
    ({ maximumMonths := 13 } : Threat).years = 5 ∧
    ({ maximumMonths := 12 } : Threat).years = 3 := by decide +kernel

theorem special_case_ranges_do_not_change_the_period (t : Threat) (m : Option Nat) :
    ({ t with specialCaseMaximumMonths := m } : Threat).years = t.years := rfl

theorem five_years_run_to_the_day_before_the_anniversary :
    theft.expiry = day 2025 3 9 ∧ theft.timeBarred.established ∧
    ({ theft with asOf := day 2025 3 9 } : Case).timeBarred.established false := by decide +kernel

theorem interruption_restarts_but_not_after_expiry_and_not_beyond_twice_the_period :
    theftInterrupted.expiry = day 2029 1 14 ∧
    ({ theftInterrupted with interruptions := [⟨"Ali Berg", day 2024 1 15⟩, ⟨"Ali Berg", day 2028 6 1⟩] } : Case).expiry =
      day 2030 3 9 ∧
    ({ theft with interruptions := [⟨"Ali Berg", day 2025 4 1⟩] } : Case).expiry = day 2025 3 9 := by decide +kernel

theorem interruption_against_another_person_has_no_effect :
    ({ theft with interruptions := [⟨"Mitbeschuldigte Ute", day 2024 1 15⟩] } : Case).expiry = theft.expiry := by decide +kernel

theorem later_result_postpones_the_start :
    poisoning.start = day 2021 8 1 ∧ poisoning.expiry = day 2026 7 31 := by decide +kernel

theorem murder_never_becomes_time_barred :
    murder.timeBarred.established false := by decide +kernel

theorem first_instance_judgment_before_expiry_prevents_expiry :
    ({ theft with firstInstanceJudgment := some (day 2025 3 1) } : Case).timeBarred.established false ∧
    ({ theft with firstInstanceJudgment := some (day 2025 4 1) } : Case).timeBarred.established := by decide +kernel

private def demo (id description : String) (c : Case) : PackageCase :=
  ⟨"stgb-" ++ id, description, c.findings, none, [],
    ["Fristberechnung: Beginn am Tag der Beendigung oder des späteren Erfolgs, Ende mit Ablauf des Vortags des Jahrestags. Ruhen nach § 78b Abs. 1, 2, 4–6 ist nicht berücksichtigt."]⟩

def cases : List PackageCase := [
  demo "78-theft-barred" "Ein Diebstahl vom 10. März 2020 wird am 10. März 2025 erstmals verfolgt." theft,
  demo "78-theft-last-day" "Die Verfolgung beginnt am 9. März 2025." { theft with asOf := day 2025 3 9 },
  demo "78c-interrupted" "Die erste Vernehmung im Januar 2024 unterbricht die Verjährung; geprüft wird im März 2029."
    { theftInterrupted with asOf := day 2029 3 1 },
  demo "78c-absolute" "Eine Anklage 2028 würde die Frist bis 2033 verlängern, die absolute Grenze endet aber im März 2030."
    { theftInterrupted with interruptions := theftInterrupted.interruptions ++ [⟨"Ali Berg", day 2028 6 1⟩],
                            asOf := day 2030 3 10 },
  demo "78c-4-other-accused" "Nur die Mitbeschuldigte wurde vernommen."
    { theft with interruptions := [⟨"Mitbeschuldigte Ute", day 2024 1 15⟩] },
  demo "78a-later-result" "Der zum Tatbestand gehörende Erfolg tritt erst über ein Jahr nach der Handlung ein."
    { poisoning with asOf := day 2026 6 1 },
  demo "78-3-1-robbery-death" "Raub mit Todesfolge ist mit lebenslanger Freiheitsstrafe bedroht."
    { theft with offence := "Raub mit Todesfolge", threat := ⟨true, 0, false, none⟩ },
  demo "78-3-2-manslaughter" "Totschlag ist im Höchstmaß mit fünfzehn Jahren bedroht."
    { theft with offence := "Totschlag", threat := ⟨false, 180, false, none⟩ },
  demo "78-3-3-dangerous-assault" "Gefährliche Körperverletzung ist im Höchstmaß mit zehn Jahren bedroht."
    { theft with offence := "Gefährliche Körperverletzung", threat := ⟨false, 120, false, none⟩ },
  demo "78-3-5-trespass" "Hausfriedensbruch ist im Höchstmaß mit einem Jahr bedroht."
    { theft with offence := "Hausfriedensbruch", threat := ⟨false, 12, false, none⟩ },
  demo "78-2-murder" "Ein Mord wird nach fünfzig Jahren verfolgt." murder,
  demo "78b-3-judgment" "Vor Fristablauf ist ein erstinstanzliches Urteil ergangen."
    { theft with firstInstanceJudgment := some (day 2025 3 1) }
]

end Examples

def package : Package := ⟨"limitation","Verfolgungsverjährung nach §§ 78–78c StGB",Examples.cases⟩

end GermanLegalLean.StGB.Limitation
