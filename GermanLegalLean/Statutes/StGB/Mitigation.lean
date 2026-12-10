import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.StGB.Mitigation

open BGB (Branch Package PackageCase)

abbrev termSource := "stgb.38.1.1.fixed-term-unless-life-imprisonment"
abbrev termLimitsSource := "stgb.38.2.1.fixed-term-from-one-month-to-fifteen-years"
abbrev dailyRatesSource := "stgb.40.1.2.five-to-three-hundred-sixty-daily-rates"
abbrev lifeSource := "stgb.49.1.1.1.life-becomes-at-least-three-years"
abbrev maximumSource := "stgb.49.1.1.2.three-quarters-of-the-maximum"
abbrev minimumSource := "stgb.49.1.1.3.raised-minimum-reduced"
abbrev discretionarySource := "stgb.49.2.1.discretionary-mitigation-to-statutory-minimum-or-fine"

/-- Strafrahmen in Monaten Freiheitsstrafe und Tagessätzen. `life` steht für allein angedrohte lebenslange Freiheitsstrafe. -/
structure Range where
  life : Bool := false
  minMonths : Nat := 1
  maxMonths : Nat := 180
  fineMaxRates : Option Nat := none
  deriving BEq, DecidableEq, Repr

def statutoryMinimumMonths : Nat := 1
def statutoryMaximumMonths : Nat := 180
def statutoryMinimumRates : Nat := 5
def statutoryMaximumRates : Nat := 360

def Range.valid (r : Range) : Bool :=
  r.life || (statutoryMinimumMonths ≤ r.minMonths && r.minMonths ≤ r.maxMonths && r.maxMonths ≤ statutoryMaximumMonths &&
    match r.fineMaxRates with | some n => statutoryMinimumRates ≤ n && n ≤ statutoryMaximumRates | none => true)

def reducedMinimum (months : Nat) : Nat :=
  if months == 120 || months == 60 then 24
  else if months == 36 || months == 24 then 6
  else if months == 12 then 3
  else statutoryMinimumMonths

/-- Pflicht- oder Kannmilderung nach § 49 Abs. 1. Bruchteile eines Monats werden abgerundet. -/
def mandatory (r : Range) : Range :=
  if r.life then { life := false, minMonths := 36, maxMonths := statutoryMaximumMonths, fineMaxRates := none }
  else { life := false, minMonths := reducedMinimum r.minMonths, maxMonths := r.maxMonths * 3 / 4,
         fineMaxRates := r.fineMaxRates.map (· * 3 / 4) }

/-- Ermessensmilderung nach § 49 Abs. 2: bis zum gesetzlichen Mindestmaß, statt Freiheitsstrafe auch Geldstrafe. -/
def discretionary (r : Range) : Range :=
  { life := false, minMonths := statutoryMinimumMonths,
    maxMonths := if r.life then statutoryMaximumMonths else r.maxMonths,
    fineMaxRates := some (r.fineMaxRates.getD statutoryMaximumRates) }

/-- Dativform für „von … bis …“. -/
def monthsText (m : Nat) : String :=
  let unit (n : Nat) (one many : String) := if n == 1 then s!"1 {one}" else s!"{n} {many}"
  let y := m / 12
  let rest := m % 12
  if y == 0 then unit rest "Monat" "Monaten"
  else if rest == 0 then unit y "Jahr" "Jahren"
  else unit y "Jahr" "Jahren" ++ " und " ++ unit rest "Monat" "Monaten"

def Range.text (r : Range) : String :=
  if r.life then "lebenslange Freiheitsstrafe"
  else
    let prison := s!"Freiheitsstrafe von {monthsText r.minMonths} bis {monthsText r.maxMonths}"
    match r.fineMaxRates with
    | some n => prison ++ s!" oder Geldstrafe von {statutoryMinimumRates} bis {n} Tagessätzen"
    | none => prison

structure Sentence where
  offence : String
  range : Range
  deriving Repr

def Sentence.validRange (s : Sentence) : Guard := .all [
  .check "Der Straftatbestand ist bezeichnet" !s.offence.isEmpty,
  .check "Der Strafrahmen hält die Grenzen der §§ 38, 40 ein" s.range.valid]

def Sentence.findings (s : Sentence) : List (Branch String) :=
  [⟨"stgb-49-1-mandatory", [lifeSource, maximumSource, minimumSource, termLimitsSource, dailyRatesSource], s.offence,
     s!"Gemilderter Strafrahmen nach § 49 Abs. 1: {(mandatory s.range).text}", s.validRange, none⟩,
   ⟨"stgb-49-2-discretionary", [discretionarySource, termLimitsSource, dailyRatesSource, termSource], s.offence,
     s!"Ermessensmilderung nach § 49 Abs. 2: {(discretionary s.range).text}", s.validRange, none⟩]

namespace Examples

def murder : Range := { life := true }
def manslaughter : Range := { minMonths := 60, maxMonths := 180 }
def robbery : Range := { minMonths := 12, maxMonths := 180 }
def aggravatedRobbery : Range := { minMonths := 36, maxMonths := 180 }
def theft : Range := { maxMonths := 60, fineMaxRates := some 360 }
def assault : Range := { minMonths := 6, maxMonths := 120 }

theorem life_becomes_three_to_fifteen_years :
    mandatory murder = { minMonths := 36, maxMonths := 180 } := by decide

theorem raised_minimums_are_reduced_and_maximum_cut_to_three_quarters :
    mandatory manslaughter = { minMonths := 24, maxMonths := 135 } ∧
    mandatory robbery = { minMonths := 3, maxMonths := 135 } ∧
    mandatory aggravatedRobbery = { minMonths := 6, maxMonths := 135 } ∧
    mandatory assault = { minMonths := 1, maxMonths := 90 } := by decide

theorem fine_maximum_is_cut_to_three_quarters_too :
    mandatory theft = { minMonths := 1, maxMonths := 45, fineMaxRates := some 270 } := by decide

theorem mandatory_mitigation_never_raises_a_fixed_term_range (r : Range) (h : r.life = false) :
    (mandatory r).maxMonths ≤ r.maxMonths ∧ (mandatory r).minMonths ≤ max r.minMonths statutoryMinimumMonths := by
  simp only [mandatory, h, Bool.false_eq_true, if_false, reducedMinimum, statutoryMinimumMonths]
  constructor
  · omega
  · split <;> (try split) <;> (try split) <;> simp_all <;> omega

theorem discretionary_mitigation_reaches_the_statutory_minimum_and_allows_a_fine :
    discretionary robbery = { minMonths := 1, maxMonths := 180, fineMaxRates := some 360 } ∧
    discretionary murder = { minMonths := 1, maxMonths := 180, fineMaxRates := some 360 } := by decide

theorem ranges_outside_sections_38_and_40_are_rejected :
    ({ minMonths := 0, maxMonths := 12 } : Range).valid = false ∧
    ({ minMonths := 1, maxMonths := 240 } : Range).valid = false ∧
    ({ maxMonths := 12, fineMaxRates := some 400 } : Range).valid = false ∧
    robbery.valid := by decide

private def demo (id description : String) (s : Sentence) : PackageCase :=
  ⟨"stgb-" ++ id, description, s.findings, none, [],
    ["Der Regelstrafrahmen ist festgestellt. Bruchteile eines Monats werden abgerundet; Wochen und Tage sind nicht erfasst."]⟩

def cases : List PackageCase := [
  demo "49-murder" "Mord: lebenslange Freiheitsstrafe, etwa Beihilfe (§ 27 Abs. 2)." ⟨"Mord", murder⟩,
  demo "49-manslaughter" "Totschlag: fünf bis fünfzehn Jahre." ⟨"Totschlag", manslaughter⟩,
  demo "49-robbery" "Raub: ein bis fünfzehn Jahre." ⟨"Raub", robbery⟩,
  demo "49-aggravated-robbery" "Schwerer Raub: drei bis fünfzehn Jahre." ⟨"Schwerer Raub", aggravatedRobbery⟩,
  demo "49-theft" "Diebstahl: bis fünf Jahre oder Geldstrafe." ⟨"Diebstahl", theft⟩,
  demo "49-assault" "Gefährliche Körperverletzung: sechs Monate bis zehn Jahre." ⟨"Gefährliche Körperverletzung", assault⟩,
  demo "38-invalid-range" "Ein Strafrahmen von zwanzig Jahren überschreitet § 38 Abs. 2."
    ⟨"Fehlerhafte Eingabe", { minMonths := 12, maxMonths := 240 }⟩
]

end Examples

def package : Package := ⟨"mitigation","Strafrahmen und besondere gesetzliche Milderungsgründe nach §§ 38, 40, 49 StGB",Examples.cases⟩

end GermanLegalLean.StGB.Mitigation
