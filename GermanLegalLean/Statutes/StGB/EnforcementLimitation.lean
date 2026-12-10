import GermanLegalLean.Statutes.StGB.Limitation

namespace GermanLegalLean.StGB.EnforcementLimitation

open BGB (Branch Package PackageCase)
open Std.Time (PlainDate)
open Limitation (onOrBefore later dayText)

abbrev effectSource := "stgb.79.1.no-enforcement-after-limitation"
abbrev lifeSource := "stgb.79.2.life-imprisonment-never-time-barred"
abbrev twentyFiveSource := "stgb.79.3.1.twenty-five-years-above-ten-years"
abbrev twentySource := "stgb.79.3.2.twenty-years-above-five-years"
abbrev tenSource := "stgb.79.3.3.ten-years-above-one-year"
abbrev fiveSource := "stgb.79.3.4.five-years-up-to-one-year-or-fine-above-thirty-rates"
abbrev threeSource := "stgb.79.3.5.three-years-fine-up-to-thirty-rates"
abbrev jointSource := "stgb.79.5.1.joint-penalties-not-earlier-than-each-other"
abbrev startSource := "stgb.79.6.limitation-starts-with-finality"
abbrev suspensionSource := "stgb.79a.limitation-suspended"
abbrev extensionSource := "stgb.79b.extension-by-half-once"

inductive Penalty where
  | life
  | prison (months : Nat)
  | fine (rates : Nat)
  deriving BEq, DecidableEq, Repr

/-- Verjährungsfrist in Jahren nach § 79 Abs. 3; `none` bei lebenslanger Freiheitsstrafe (Abs. 2). -/
def Penalty.years : Penalty → Option Nat
  | .life => none
  | .prison m => some (if m > 120 then 25 else if m > 60 then 20 else if m > 12 then 10 else 5)
  | .fine n => some (if n > 30 then 5 else 3)

def Penalty.source : Penalty → String
  | .life => lifeSource
  | .prison m => if m > 120 then twentyFiveSource else if m > 60 then twentySource else if m > 12 then tenSource else fiveSource
  | .fine n => if n > 30 then fiveSource else threeSource

/-- Letzter Tag der Frist: ab Rechtskraft, verlängert um die Hälfte (§ 79b) und um Tage des Ruhens (§ 79a). -/
def Penalty.lastDay (p : Penalty) (finality : PlainDate) (extended : Bool) (suspendedDays : Nat) : Option PlainDate :=
  p.years.map fun y =>
    let months := y * 12 + (if extended then y * 6 else 0)
    ((finality.addMonthsClip (.ofNat months)).subDays 1).addDays (.ofNat suspendedDays)

/-- Gemeinsames Fristende mehrerer zugleich verhängter Strafen: keine verjährt früher als die andere (§ 79 Abs. 5). -/
def jointLastDay (ps : List Penalty) (finality : PlainDate) (extended : Bool) (suspendedDays : Nat) : Option PlainDate :=
  ps.foldl (fun acc p => match acc, p.lastDay finality extended suspendedDays with
    | some a, some b => some (later a b)
    | _, _ => none) (some finality)

structure Judgment where
  person : String
  penalties : List Penalty
  finality : PlainDate
  suspendedDays : Nat := 0
  extensionApplied : Bool := false
  unreachableAbroad : Evidence := .unknown
  asOf : PlainDate
  deriving Repr

def Judgment.extended (j : Judgment) : Bool := j.extensionApplied && j.unreachableAbroad == .yes

def Judgment.lastDay (j : Judgment) : Option PlainDate :=
  if j.penalties.isEmpty then none else jointLastDay j.penalties j.finality j.extended j.suspendedDays

def Judgment.extensionValid (j : Judgment) : Guard :=
  if j.extensionApplied then .fact "Der Verurteilte hält sich in einem Gebiet ohne erreichbare Auslieferung auf" j.unreachableAbroad [extensionSource]
  else .check "Keine Verlängerung beantragt" true

def Judgment.barred (j : Judgment) : Guard := .all [
  .check "Eine rechtskräftige Strafe ist verhängt" !j.penalties.isEmpty,
  j.extensionValid,
  match j.lastDay with
  | some d => .check s!"Der Stichtag liegt nach dem letzten Tag der Frist ({dayText d})" (!onOrBefore j.asOf d)
  | none => .check "Die Vollstreckung verjährt nicht (lebenslange Freiheitsstrafe)" false]

def Judgment.findings (j : Judgment) : List (Branch String) :=
  let sources := j.penalties.map Penalty.source ++ [effectSource, jointSource, startSource, suspensionSource, extensionSource]
  [⟨"stgb-79-barred", sources, j.person, "Die Strafe darf nicht mehr vollstreckt werden", j.barred, none⟩,
   ⟨"stgb-79-period", j.penalties.map Penalty.source ++ [startSource, jointSource, suspensionSource, extensionSource], j.person,
     match j.lastDay with
     | some d => s!"Die Vollstreckungsverjährung endet mit Ablauf des {dayText d}"
     | none => "Kein Fristende",
     .check "Ein Fristende besteht" j.lastDay.isSome, none⟩,
   ⟨"stgb-79-2-never", [lifeSource], j.person, "Die Vollstreckung verjährt nicht",
     .check "Lebenslange Freiheitsstrafe ist verhängt" (j.penalties.contains .life), none⟩]

namespace Examples

private def day (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : PlainDate :=
  PlainDate.ofYearMonthDayClip y m d

def fineCase : Judgment := ⟨"Gina Wahl", [.fine 20], day 2020 5 4, 0, false, .unknown, day 2023 5 4⟩
def prisonCase : Judgment := ⟨"Rolf Hein", [.prison 24], day 2015 1 15, 0, false, .unknown, day 2025 1 15⟩

theorem periods_follow_the_brackets_of_section_79_paragraph_3 :
    (Penalty.prison 132).years = some 25 ∧ (Penalty.prison 120).years = some 20 ∧
    (Penalty.prison 60).years = some 10 ∧ (Penalty.prison 12).years = some 5 ∧
    (Penalty.fine 31).years = some 5 ∧ (Penalty.fine 30).years = some 3 ∧ Penalty.life.years = none := by decide

theorem fine_of_twenty_rates_is_barred_after_three_years :
    fineCase.lastDay = some (day 2023 5 3) ∧ fineCase.barred.established := by decide +kernel

theorem two_years_prison_runs_ten_years :
    prisonCase.lastDay = some (day 2025 1 14) ∧ prisonCase.barred.established ∧
    ({ prisonCase with asOf := day 2025 1 14 } : Judgment).barred.established false := by decide +kernel

theorem life_imprisonment_is_never_barred :
    ({ prisonCase with penalties := [.life], asOf := day 2090 1 1 } : Judgment).barred.established false := by decide +kernel

theorem joint_fine_runs_as_long_as_the_prison_sentence :
    ({ fineCase with penalties := [.prison 6, .fine 20] } : Judgment).lastDay = some (day 2025 5 3) := by decide +kernel

theorem suspension_and_extension_postpone_the_end :
    ({ prisonCase with suspendedDays := 30 } : Judgment).lastDay = some (day 2025 2 13) ∧
    ({ prisonCase with extensionApplied := true, unreachableAbroad := .yes } : Judgment).lastDay = some (day 2030 1 14) ∧
    ({ prisonCase with extensionApplied := true, unreachableAbroad := .no } : Judgment).barred.established false := by decide +kernel

private def demo (id description : String) (j : Judgment) : PackageCase :=
  ⟨"stgb-" ++ id, description, j.findings, none, [],
    ["Rechtskraft und Strafe sind festgestellt; Ruhenstage nach § 79a werden als Zahl eingegeben."]⟩

def cases : List PackageCase := [
  demo "79-3-5-fine" "Geldstrafe von 20 Tagessätzen, rechtskräftig am 4. Mai 2020, Stichtag 4. Mai 2023." fineCase,
  demo "79-3-3-prison" "Zwei Jahre Freiheitsstrafe, rechtskräftig am 15. Januar 2015, Stichtag 15. Januar 2025." prisonCase,
  demo "79-last-day" "Am letzten Tag der Frist darf noch vollstreckt werden." { prisonCase with asOf := day 2025 1 14 },
  demo "79-2-life" "Lebenslange Freiheitsstrafe." { prisonCase with penalties := [.life], asOf := day 2090 1 1 },
  demo "79-5-joint" "Sechs Monate Freiheitsstrafe und 20 Tagessätze zugleich, Stichtag 4. Mai 2024."
    { fineCase with penalties := [.prison 6, .fine 20], asOf := day 2024 5 4 },
  demo "79a-suspended" "Die Vollstreckung war 30 Tage aufgeschoben." { prisonCase with suspendedDays := 30 },
  demo "79b-extended" "Die Frist wurde verlängert; der Verurteilte ist nicht auslieferbar."
    { prisonCase with extensionApplied := true, unreachableAbroad := .yes },
  demo "79b-not-abroad" "Die Verlängerung stützt sich auf einen Aufenthalt, der die Auslieferung nicht hindert."
    { prisonCase with extensionApplied := true, unreachableAbroad := .no },
  demo "79-3-1-long-prison" "Zwölf Jahre Freiheitsstrafe." { prisonCase with penalties := [.prison 144] },
  demo "79-3-2-prison" "Acht Jahre Freiheitsstrafe." { prisonCase with penalties := [.prison 96] },
  demo "79-3-4-fine" "Geldstrafe von 90 Tagessätzen." { fineCase with penalties := [.fine 90] }
]

end Examples

def package : Package := ⟨"enforcement-limitation","Vollstreckungsverjährung nach §§ 79–79b StGB",Examples.cases⟩

end GermanLegalLean.StGB.EnforcementLimitation
