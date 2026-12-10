import GermanLegalLean.Statutes.StGB.Limitation

namespace GermanLegalLean.StGB.MeasureDuration

open BGB (Branch Package PackageCase)
open Std.Time (PlainDate)
open Limitation (dayText)

abbrev addictionMaxSource := "stgb.67d.1.1.addiction-treatment-at-most-two-years"
abbrev addictionStartSource := "stgb.67d.1.2.period-runs-from-start"
abbrev addictionExtensionSource := "stgb.67d.1.3.extension-by-prison-term"
abbrev tenYearsSource := "stgb.67d.3.1.preventive-detention-ends-after-ten-years"
abbrev releaseSource := "stgb.67d.4.1.release-when-maximum-expires"
abbrev sixYearsSource := "stgb.67d.6.2.psychiatric-six-years-regularly-disproportionate"
abbrev psychiatricTenSource := "stgb.67d.6.3.psychiatric-ten-years"
abbrev supervisionSource := "stgb.68c.1.1.supervision-two-to-five-years"
abbrev unlimitedSource := "stgb.68c.2.1.unlimited-supervision"
abbrev notCountedSource := "stgb.68c.4.2.time-not-counted"

def lastDayAfter (start : PlainDate) (months : Nat) : PlainDate :=
  (start.addMonthsClip (.ofNat months)).subDays 1

inductive Kind where
  | addiction | preventiveDetention | psychiatric
  deriving BEq, DecidableEq, Repr

structure Detention where
  person : String
  kind : Kind
  start : PlainDate
  servedMonths : Nat
  prisonMonths : Nat := 0
  executedBeforePrison : Bool := false
  /-- Zeit des Maßregelvollzugs, die auf die Strafe angerechnet wird (vgl. § 67 Abs. 4). -/
  creditedMonths : Nat := 0
  seriousDanger : Evidence := .unknown
  deriving Repr

/-- Höchstfrist der Entziehungsanstalt in Monaten: zwei Jahre, bei Vorwegvollzug verlängert um die Freiheitsstrafe, soweit angerechnet wird. -/
def Detention.maximumMonths (d : Detention) : Nat :=
  24 + (if d.executedBeforePrison then min d.prisonMonths d.creditedMonths else 0)

def Detention.maximumEnd (d : Detention) : PlainDate := lastDayAfter d.start d.maximumMonths

def Detention.released (d : Detention) : Guard := .all [
  .check "Unterbringung in einer Entziehungsanstalt" (d.kind == .addiction),
  .check "Die Höchstfrist ist abgelaufen" (d.servedMonths ≥ d.maximumMonths)]

def Detention.ended (d : Detention) : Guard :=
  match d.kind with
  | .addiction => .check "Für die Entziehungsanstalt gilt die Höchstfrist" false
  | .preventiveDetention => .all [
      .check "Zehn Jahre Sicherungsverwahrung sind vollzogen" (d.servedMonths ≥ 120),
      .deny (.fact "Es besteht die Gefahr erheblicher Straftaten mit schwerer Schädigung der Opfer" d.seriousDanger [tenYearsSource])]
  | .psychiatric => .all [
      .check "Sechs Jahre Unterbringung im psychiatrischen Krankenhaus sind vollzogen" (d.servedMonths ≥ 72),
      .deny (.fact "Es besteht die Gefahr erheblicher Taten mit schwerer Schädigung der Opfer"
        d.seriousDanger [if d.servedMonths ≥ 120 then psychiatricTenSource else sixYearsSource])]

def Detention.findings (d : Detention) : List (Branch String) :=
  [⟨"stgb-67d-1-maximum", [addictionMaxSource, addictionStartSource, addictionExtensionSource], d.person,
     s!"Die Höchstfrist der Unterbringung endet mit Ablauf des {dayText d.maximumEnd}",
     .check "Unterbringung in einer Entziehungsanstalt" (d.kind == .addiction), none⟩,
   ⟨"stgb-67d-4-release", [releaseSource, addictionMaxSource], d.person,
     "Der Untergebrachte wird entlassen; Führungsaufsicht tritt ein", d.released, none⟩,
   ⟨"stgb-67d-3-6-ended", [tenYearsSource, sixYearsSource, psychiatricTenSource], d.person,
     "Die Maßregel ist für erledigt zu erklären", d.ended, none⟩]

structure Supervision where
  person : String
  years : Nat
  start : PlainDate
  unlimited : Bool := false
  unlimitedGrounds : Evidence := .no
  excludedDays : Nat := 0
  deriving Repr

def Supervision.lastDay (s : Supervision) : PlainDate :=
  (lastDayAfter s.start (12 * s.years)).addDays (.ofNat s.excludedDays)

def Supervision.valid (s : Supervision) : Guard :=
  if s.unlimited then .fact "Die Voraussetzungen unbefristeter Führungsaufsicht liegen vor" s.unlimitedGrounds [unlimitedSource]
  else .check s!"Die Dauer von {s.years} Jahren liegt zwischen zwei und fünf Jahren" (2 ≤ s.years && s.years ≤ 5)

def Supervision.findings (s : Supervision) : List (Branch String) :=
  [⟨"stgb-68c-duration", [supervisionSource, unlimitedSource, notCountedSource], s.person,
     if s.unlimited then "Unbefristete Führungsaufsicht"
     else s!"Die Führungsaufsicht endet mit Ablauf des {dayText s.lastDay}", s.valid, none⟩]

namespace Examples

private def day (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : PlainDate :=
  PlainDate.ofYearMonthDayClip y m d

def addict : Detention := ⟨"Rolf Hein", .addiction, day 2025 2 1, 10, 30, false, 0, .unknown⟩

theorem addiction_treatment_ends_after_two_years :
    addict.maximumEnd = day 2027 1 31 ∧ addict.released.established false ∧
    ({ addict with servedMonths := 24 } : Detention).released.established := by decide +kernel

theorem prior_execution_extends_by_the_credited_prison_term :
    ({ addict with executedBeforePrison := true, creditedMonths := 20 } : Detention).maximumMonths = 44 ∧
    ({ addict with executedBeforePrison := true, creditedMonths := 20 } : Detention).maximumEnd = day 2028 9 30 ∧
    ({ addict with creditedMonths := 20 } : Detention).maximumMonths = 24 := by decide +kernel

def detainee : Detention := ⟨"Karl Mohr", .preventiveDetention, day 2010 1 1, 120, 0, false, 0, .no⟩

theorem preventive_detention_ends_after_ten_years_without_serious_danger :
    detainee.ended.established ∧
    ({ detainee with seriousDanger := .yes } : Detention).ended.established false ∧
    ({ detainee with servedMonths := 119 } : Detention).ended.established false := by decide

theorem psychiatric_detention_six_years_regularly_disproportionate :
    ({ detainee with kind := .psychiatric, servedMonths := 72 } : Detention).ended.established ∧
    ({ detainee with kind := .psychiatric, servedMonths := 71 } : Detention).ended.established false := by decide

def supervised : Supervision := ⟨"Rolf Hein", 3, day 2027 2 1, false, .no, 0⟩

theorem supervision_two_to_five_years_and_time_on_the_run_not_counted :
    supervised.lastDay = day 2030 1 31 ∧
    ({ supervised with excludedDays := 30 } : Supervision).lastDay = day 2030 3 2 ∧
    ({ supervised with years := 6 } : Supervision).valid.established false ∧
    ({ supervised with unlimited := true, unlimitedGrounds := .yes } : Supervision).valid.established := by decide +kernel

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"stgb-" ++ id, description, findings, none, [],
    ["Beginn und vollzogene Dauer der Unterbringung, Anrechnung und Gefahrprognose sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "67d-1-addiction" "Entziehungsanstalt seit 1. Februar 2025, zehn Monate vollzogen." addict.findings,
  demo "67d-4-release" "Zwei Jahre Entziehungsanstalt sind vollzogen." (Detention.findings { addict with servedMonths := 24 }),
  demo "67d-1-extension" "Vorwegvollzug neben 30 Monaten Freiheitsstrafe, 20 Monate werden angerechnet."
    (Detention.findings { addict with executedBeforePrison := true, creditedMonths := 20 }),
  demo "67d-3-ten-years" "Zehn Jahre Sicherungsverwahrung, keine Gefahr schwerer Taten." detainee.findings,
  demo "67d-3-danger" "Zehn Jahre Sicherungsverwahrung, Gefahr schwerer Taten besteht."
    (Detention.findings { detainee with seriousDanger := .yes }),
  demo "67d-6-six-years" "Sechs Jahre psychiatrisches Krankenhaus, keine Gefahr schwerer Taten."
    (Detention.findings { detainee with kind := .psychiatric, servedMonths := 72 }),
  demo "67d-6-ten-years" "Zehn Jahre psychiatrisches Krankenhaus, keine Gefahr schwerer Taten."
    (Detention.findings { detainee with kind := .psychiatric, servedMonths := 120 }),
  demo "68c-three-years" "Drei Jahre Führungsaufsicht ab 1. Februar 2027." supervised.findings,
  demo "68c-4-fugitive" "Die verurteilte Person war 30 Tage flüchtig." (Supervision.findings { supervised with excludedDays := 30 }),
  demo "68c-too-long" "Sechs Jahre befristete Führungsaufsicht." (Supervision.findings { supervised with years := 6 }),
  demo "68c-2-unlimited" "Unbefristete Führungsaufsicht nach verweigerter Einwilligung."
    (Supervision.findings { supervised with unlimited := true, unlimitedGrounds := .yes })
]

end Examples

def package : Package := ⟨"measure-duration","Dauer freiheitsentziehender Maßregeln und der Führungsaufsicht nach §§ 67d, 68c StGB",Examples.cases⟩

end GermanLegalLean.StGB.MeasureDuration
