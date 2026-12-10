import GermanLegalLean.Statutes.StGB.Limitation

namespace GermanLegalLean.StGB.DrivingBan

open BGB (Branch Package PackageCase)
open Std.Time (PlainDate)
open Limitation (onOrBefore later earlier dayText)

abbrev banSource := "stgb.44.1.1.driving-ban-one-to-six-months"
abbrev effectiveSource := "stgb.44.2.1.ban-effective-on-deposit-at-latest-one-month"
abbrev countingSource := "stgb.44.3.1.period-counts-from-deposit"
abbrev withdrawalSource := "stgb.69.1.1.withdrawal-if-unsuitable"
abbrev catalogueSource := "stgb.69.2.regularly-unsuitable"
abbrev barSource := "stgb.69a.1.1.bar-six-months-to-five-years"
abbrev lifetimeSource := "stgb.69a.1.2.lifetime-bar"
abbrev repeatSource := "stgb.69a.3.one-year-minimum-after-earlier-bar"
abbrev provisionalSource := "stgb.69a.4.1.provisional-withdrawal-shortens-minimum"
abbrev floorSource := "stgb.69a.4.2.at-least-three-months"
abbrev barStartSource := "stgb.69a.5.1.bar-starts-with-finality"
abbrev earlyLiftSource := "stgb.69a.7.2.early-lifting-after-three-months"

def addMonths (d : PlainDate) (m : Nat) : PlainDate := d.addMonthsClip (.ofNat m)
def lastDayAfter (start : PlainDate) (months : Nat) : PlainDate := (addMonths start months).subDays 1

/-! ## § 44 Fahrverbot -/

structure Ban where
  person : String
  months : Nat
  finality : PlainDate
  deposit : Option PlainDate := none
  deriving Repr

/-- Wirksamkeit: Verwahrung des Führerscheins nach Rechtskraft, spätestens einen Monat nach Rechtskraft. -/
def Ban.effective (b : Ban) : PlainDate :=
  let latest := addMonths b.finality 1
  match b.deposit with
  | some d => earlier (later d b.finality) latest
  | none => latest

/-- Die Verbotsfrist läuft ab Verwahrung des Führerscheins, sonst ab Wirksamkeit. -/
def Ban.periodStart (b : Ban) : PlainDate :=
  match b.deposit with
  | some d => later d b.finality
  | none => b.effective

def Ban.lastDay (b : Ban) : PlainDate := lastDayAfter b.periodStart b.months

def Ban.valid (b : Ban) : Guard := .all [
  .check "Der Verurteilte ist bezeichnet" !b.person.isEmpty,
  .check "Das Fahrverbot dauert einen bis sechs Monate" (1 ≤ b.months && b.months ≤ 6)]

def Ban.findings (b : Ban) : List (Branch String) :=
  [⟨"stgb-44-ban", [banSource, effectiveSource, countingSource], b.person,
     s!"Das Fahrverbot wird am {dayText b.effective} wirksam und endet mit Ablauf des {dayText b.lastDay}", b.valid, none⟩]

/-! ## §§ 69, 69a Entziehung der Fahrerlaubnis und Sperre -/

structure Withdrawal where
  person : String
  drivingRelated : Evidence := .unknown
  convictedOrIncapable : Evidence := .unknown
  catalogueOffence : Bool := false
  rebutted : Evidence := .no
  unsuitable : Evidence := .unknown
  barMonths : Nat := 12
  lifetime : Bool := false
  maximumInsufficient : Evidence := .no
  earlierBarWithinThreeYears : Bool := false
  provisionalMonths : Nat := 0
  finality : PlainDate
  deriving Repr

def Withdrawal.unsuitableGuard (w : Withdrawal) : Guard :=
  if w.catalogueOffence then
    .deny (.fact "Die Regelvermutung der Ungeeignetheit ist widerlegt" w.rebutted [catalogueSource])
  else .fact "Aus der Tat ergibt sich die Ungeeignetheit zum Führen von Kraftfahrzeugen" w.unsuitable [withdrawalSource]

def Withdrawal.withdraws (w : Withdrawal) : Guard := .all [
  .fact "Die Tat ist bei oder im Zusammenhang mit dem Führen eines Kraftfahrzeugs begangen" w.drivingRelated [withdrawalSource],
  .fact "Der Täter wird verurteilt oder nur wegen Schuldunfähigkeit nicht verurteilt" w.convictedOrIncapable [withdrawalSource],
  w.unsuitableGuard]

/-- Mindestmaß der Sperre in Monaten nach § 69a Abs. 1, 3 und 4. -/
def Withdrawal.minimumMonths (w : Withdrawal) : Nat :=
  max 3 ((if w.earlierBarWithinThreeYears then 12 else 6) - w.provisionalMonths)

def Withdrawal.barValid (w : Withdrawal) : Guard :=
  if w.lifetime then
    .fact "Die Höchstfrist reicht zur Gefahrenabwehr voraussichtlich nicht aus" w.maximumInsufficient [lifetimeSource]
  else .check s!"Die Sperre von {w.barMonths} Monaten liegt zwischen {w.minimumMonths} Monaten und fünf Jahren"
    (w.minimumMonths ≤ w.barMonths && w.barMonths ≤ 60)

def Withdrawal.earliestLifting (w : Withdrawal) : Nat := if w.earlierBarWithinThreeYears then 12 else 3

def Withdrawal.barText (w : Withdrawal) : String :=
  if w.lifetime then "Sperre für immer"
  else s!"Sperre bis zum Ablauf des {dayText (lastDayAfter w.finality w.barMonths)}, vorzeitige Aufhebung frühestens nach {w.earliestLifting} Monaten"

def Withdrawal.findings (w : Withdrawal) : List (Branch String) :=
  [⟨"stgb-69-withdrawal", [withdrawalSource, catalogueSource], w.person,
     "Das Gericht entzieht die Fahrerlaubnis", w.withdraws, none⟩,
   ⟨"stgb-69a-bar", [barSource, lifetimeSource, repeatSource, provisionalSource, floorSource, barStartSource, earlyLiftSource],
     w.person, w.barText, .all [w.withdraws, w.barValid], none⟩]

namespace Examples

private def day (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : PlainDate :=
  PlainDate.ofYearMonthDayClip y m d

def speeder : Ban := ⟨"Gina Wahl", 2, day 2026 3 1, some (day 2026 3 10)⟩

theorem ban_counts_from_deposit :
    speeder.effective = day 2026 3 10 ∧ speeder.lastDay = day 2026 5 9 := by decide +kernel

theorem ban_takes_effect_one_month_after_finality_at_the_latest :
    ({ speeder with deposit := none } : Ban).effective = day 2026 4 1 ∧
    ({ speeder with deposit := some (day 2026 5 1) } : Ban).effective = day 2026 4 1 ∧
    ({ speeder with deposit := some (day 2026 5 1) } : Ban).lastDay = day 2026 6 30 := by decide +kernel

theorem licence_already_in_custody_counts_from_finality :
    ({ speeder with deposit := some (day 2026 1 15) } : Ban).lastDay = day 2026 4 30 := by decide +kernel

theorem ban_limited_to_six_months :
    ({ speeder with months := 7 } : Ban).valid.established false ∧ speeder.valid.established := by decide

def drunk : Withdrawal :=
  { person := "Karl Mohr", drivingRelated := .yes, convictedOrIncapable := .yes, catalogueOffence := true,
    barMonths := 9, finality := day 2026 3 1 }

theorem drunk_driving_regularly_leads_to_withdrawal :
    drunk.withdraws.established ∧
    ({ drunk with rebutted := .yes } : Withdrawal).withdraws.established false ∧
    ({ drunk with catalogueOffence := false } : Withdrawal).withdraws.established = false := by decide

theorem minimum_bar_six_or_twelve_months_shortened_but_not_below_three :
    drunk.minimumMonths = 6 ∧
    ({ drunk with earlierBarWithinThreeYears := true } : Withdrawal).minimumMonths = 12 ∧
    ({ drunk with provisionalMonths := 4 } : Withdrawal).minimumMonths = 3 ∧
    ({ drunk with earlierBarWithinThreeYears := true, provisionalMonths := 5 } : Withdrawal).minimumMonths = 7 := by decide

theorem bar_must_respect_the_minimum_and_five_years :
    (Withdrawal.barValid drunk).established ∧
    ({ drunk with earlierBarWithinThreeYears := true } : Withdrawal).barValid.established false ∧
    ({ drunk with barMonths := 61 } : Withdrawal).barValid.established false ∧
    ({ drunk with lifetime := true, maximumInsufficient := .yes } : Withdrawal).barValid.established := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"stgb-" ++ id, description, findings, none, [],
    ["Rechtskraft, Verwahrung des Führerscheins und Dauer der vorläufigen Entziehung sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "44-deposit" "Zwei Monate Fahrverbot, Führerschein neun Tage nach Rechtskraft abgegeben." speeder.findings,
  demo "44-late-deposit" "Der Führerschein wird erst zwei Monate nach Rechtskraft abgegeben."
    (Ban.findings { speeder with deposit := some (day 2026 5 1) }),
  demo "44-already-in-custody" "Der Führerschein war schon vor Rechtskraft verwahrt."
    (Ban.findings { speeder with deposit := some (day 2026 1 15) }),
  demo "44-too-long" "Ein Fahrverbot von sieben Monaten." (Ban.findings { speeder with months := 7 }),
  demo "69-drunk" "Trunkenheitsfahrt nach § 316, Sperre neun Monate." drunk.findings,
  demo "69-2-rebutted" "Die Regelvermutung ist ausnahmsweise widerlegt." (Withdrawal.findings { drunk with rebutted := .yes }),
  demo "69a-3-repeat" "Bereits eine Sperre in den letzten drei Jahren; neun Monate sind zu kurz."
    (Withdrawal.findings { drunk with earlierBarWithinThreeYears := true }),
  demo "69a-4-provisional" "Vier Monate vorläufige Entziehung; Sperre drei Monate."
    (Withdrawal.findings { drunk with provisionalMonths := 4, barMonths := 3 }),
  demo "69a-1-lifetime" "Sperre für immer, weil fünf Jahre nicht ausreichen."
    (Withdrawal.findings { drunk with lifetime := true, maximumInsufficient := .yes }),
  demo "69a-too-long" "Eine befristete Sperre von 61 Monaten." (Withdrawal.findings { drunk with barMonths := 61 })
]

end Examples

def package : Package := ⟨"driving-ban","Fahrverbot, Entziehung der Fahrerlaubnis und Sperre nach §§ 44, 69, 69a StGB",Examples.cases⟩

end GermanLegalLean.StGB.DrivingBan
