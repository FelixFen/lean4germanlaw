import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.Concurrence

open BGB (Branch Package PackageCase)
open Mitigation (Range monthsText)

abbrev oneActSource := "stgb.52.1.one-act-one-penalty"
abbrev heaviestLawSource := "stgb.52.2.1.heaviest-threat-governs"
abbrev notMilderSource := "stgb.52.2.2.not-milder-than-other-laws-allow"
abbrev severalActsSource := "stgb.53.1.several-offences-total-penalty"
abbrev mixedSource := "stgb.53.2.1.prison-and-fine-total-penalty"
abbrev lifeTotalSource := "stgb.54.1.1.life-sentence-absorbs"
abbrev increaseSource := "stgb.54.1.2.increase-of-highest-penalty"
abbrev belowSumSource := "stgb.54.2.1.below-sum-of-individual-penalties"
abbrev capSource := "stgb.54.2.2.fifteen-years-or-seven-hundred-twenty-rates"
abbrev rateEqualsDaySource := "stgb.54.3.one-rate-equals-one-day"
abbrev subsequentSource := "stgb.55.1.1.subsequent-total-penalty"

/-! ## § 52 Tateinheit -/

def heavier (a b : Range) : Bool :=
  if a.life != b.life then a.life
  else if a.maxMonths != b.maxMonths then a.maxMonths > b.maxMonths
  else a.minMonths ≥ b.minMonths

def heaviest : List Range → Option Range
  | [] => none
  | r :: rest => match heaviest rest with
    | some h => some (if heavier r h then r else h)
    | none => some r

/-- Strafrahmen bei Tateinheit: Rahmen des schwersten Gesetzes, Mindestmaß nicht unter dem der anderen. -/
def unityRange (laws : List Range) : Option Range :=
  (heaviest laws).map fun h =>
    if h.life then h
    else { h with minMonths := laws.foldl (fun m r => max m r.minMonths) h.minMonths,
                  fineMaxRates := if laws.all (·.fineMaxRates.isSome) then h.fineMaxRates else none }

/-! ## §§ 53–55 Tatmehrheit und Gesamtstrafe -/

inductive Penalty where
  | life
  | prison (months : Nat)
  | fine (rates : Nat)
  deriving BEq, DecidableEq, Repr

def Penalty.prisonMonths : Penalty → Nat
  | .prison m => m
  | _ => 0

def Penalty.rates : Penalty → Nat
  | .fine n => n
  | _ => 0

inductive Total where
  | life
  | prison (fromMonths toMonths : Nat)
  | fine (fromRates toRates : Nat)
  | none
  deriving BEq, DecidableEq, Repr

/-- Rahmen der Gesamtstrafe in vollen Monaten oder Tagessätzen; Tagessätze zählen bei gemischter Summe mit
    30 Tagen je Monat. -/
def totalRange (penalties : List Penalty) : Total :=
  if penalties.length < 2 then .none
  else if penalties.contains .life then .life
  else
    let prisons := penalties.map (·.prisonMonths)
    let fines := penalties.map (·.rates)
    if prisons.any (· > 0) then
      let base := prisons.foldl max 0
      let sum := prisons.foldl (· + ·) 0 + fines.foldl (· + ·) 0 / 30
      .prison (base + 1) (min (sum - 1) 180)
    else
      let base := fines.foldl max 0
      .fine (base + 1) (min (fines.foldl (· + ·) 0 - 1) 720)

def Total.feasible : Total → Bool
  | .life => true
  | .prison a b => a ≤ b
  | .fine a b => a ≤ b
  | .none => false

def Total.text : Total → String
  | .life => "lebenslange Freiheitsstrafe"
  | .prison a b => s!"Gesamtfreiheitsstrafe von {monthsText a} bis {monthsText b}"
  | .fine a b => s!"Gesamtgeldstrafe von {a} bis {b} Tagessätzen"
  | .none => "keine Gesamtstrafe"

structure Conviction where
  person : String
  penalties : List Penalty
  triedTogether : Bool := true
  earlierSentenceOutstanding : Evidence := .unknown
  committedBeforeEarlierJudgment : Evidence := .unknown
  deriving Repr

def Conviction.subsequent (c : Conviction) : Guard := .all [
  .check "Die Taten werden nicht gleichzeitig abgeurteilt" !c.triedTogether,
  .fact "Die frühere Strafe ist weder vollstreckt noch verjährt noch erlassen" c.earlierSentenceOutstanding [subsequentSource],
  .fact "Die neue Tat wurde vor der früheren Verurteilung begangen" c.committedBeforeEarlierJudgment [subsequentSource]]

def Conviction.totalPenalty (c : Conviction) : Guard := .all [
  .check "Der Verurteilte ist bezeichnet" !c.person.isEmpty,
  .check "Mehrere Freiheits- oder Geldstrafen sind verwirkt" (c.penalties.length ≥ 2),
  .any [.check "Die Taten werden gleichzeitig abgeurteilt" c.triedTogether, c.subsequent],
  .check "Ein Rahmen der Gesamtstrafe in vollen Monaten oder Tagessätzen besteht" (totalRange c.penalties).feasible]

def Conviction.findings (c : Conviction) : List (Branch String) :=
  [⟨"stgb-53-54-total", [severalActsSource, mixedSource, lifeTotalSource, increaseSource, belowSumSource, capSource,
      rateEqualsDaySource, subsequentSource], c.person,
     s!"Auf eine Gesamtstrafe ist zu erkennen: {(totalRange c.penalties).text}", c.totalPenalty, none⟩]

structure Unity where
  act : String
  laws : List Range
  deriving Repr

def Unity.onePenalty (u : Unity) : Guard := .all [
  .check "Die Handlung ist bezeichnet" !u.act.isEmpty,
  .check "Dieselbe Handlung verletzt mehrere Strafgesetze oder dasselbe mehrmals" (u.laws.length ≥ 2)]

def Unity.findings (u : Unity) : List (Branch String) :=
  let text := match unityRange u.laws with | some r => r.text | none => "kein Strafrahmen"
  [⟨"stgb-52-one-penalty", [oneActSource, heaviestLawSource, notMilderSource], u.act,
     s!"Es wird nur auf eine Strafe erkannt: {text}", u.onePenalty, none⟩]

namespace Examples

open Mitigation.Examples (murder manslaughter robbery theft assault)

def coercion : Range := { maxMonths := 36, fineMaxRates := some 360 }
def minimumThreeMonths : Range := { minMonths := 3, maxMonths := 60, fineMaxRates := some 360 }

theorem unity_takes_the_heaviest_law_and_the_highest_minimum :
    unityRange [theft, coercion] = some theft ∧
    unityRange [assault, minimumThreeMonths] = some { minMonths := 6, maxMonths := 120 } ∧
    unityRange [theft, minimumThreeMonths] = some { minMonths := 3, maxMonths := 60, fineMaxRates := some 360 } ∧
    unityRange [robbery, murder] = some murder := by decide

theorem fine_option_disappears_if_another_law_excludes_it :
    unityRange [{ maxMonths := 60, fineMaxRates := some 360 }, { maxMonths := 24 }] = some { maxMonths := 60 } := by decide

theorem total_penalty_lies_above_the_highest_and_below_the_sum :
    totalRange [.prison 24, .prison 12] = .prison 25 35 ∧
    totalRange [.prison 120, .prison 96] = .prison 121 180 ∧
    totalRange [.fine 90, .fine 60] = .fine 91 149 ∧
    totalRange [.fine 500, .fine 400] = .fine 501 720 := by decide

theorem fine_rates_count_as_days_in_a_mixed_sum :
    totalRange [.prison 6, .fine 90] = .prison 7 8 := by decide

theorem life_absorbs_every_other_penalty :
    totalRange [.prison 24, .life] = .life := by decide

theorem total_prison_penalty_never_exceeds_fifteen_years (ps : List Penalty) (a b : Nat)
    (h : totalRange ps = .prison a b) : b ≤ 180 := by
  simp only [totalRange] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h
  · cases h; exact Nat.min_le_right _ _
  · contradiction

def burglar : Conviction := ⟨"Rolf Hein", [.prison 24, .prison 12], true, .unknown, .unknown⟩

theorem subsequent_total_penalty_needs_outstanding_sentence_and_earlier_offence :
    ({ burglar with triedTogether := false, earlierSentenceOutstanding := .yes, committedBeforeEarlierJudgment := .yes } : Conviction).totalPenalty.established ∧
    ({ burglar with triedTogether := false, earlierSentenceOutstanding := .no, committedBeforeEarlierJudgment := .yes } : Conviction).totalPenalty.established false ∧
    ({ burglar with penalties := [.prison 1, .prison 1] } : Conviction).totalPenalty.established false := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"stgb-" ++ id, description, findings, none, [],
    ["Einzelstrafen und Strafrahmen sind festgestellt. Die Gesamtstrafe wird in vollen Monaten gebildet; Wochen und Tage sind nicht erfasst."]⟩

def cases : List PackageCase := [
  demo "52-theft-coercion" "Eine Handlung verwirklicht Diebstahl und Nötigung." (Unity.findings ⟨"Wegnahme unter Drohung", [theft, coercion]⟩),
  demo "52-minimum" "Eine Handlung verwirklicht gefährliche Körperverletzung und ein Gesetz mit drei Monaten Mindeststrafe."
    (Unity.findings ⟨"Angriff mit Waffe", [assault, minimumThreeMonths]⟩),
  demo "52-murder" "Eine Handlung verwirklicht Raub und Mord." (Unity.findings ⟨"Raubmord", [robbery, murder]⟩),
  demo "53-prison" "Zwei Einbrüche: zwei Jahre und ein Jahr." burglar.findings,
  demo "53-fines" "Zwei Geldstrafen: 90 und 60 Tagessätze." (Conviction.findings ⟨"Gina Wahl", [.fine 90, .fine 60], true, .unknown, .unknown⟩),
  demo "54-cap" "Zwei hohe Freiheitsstrafen: zehn und acht Jahre." (Conviction.findings ⟨"Rolf Hein", [.prison 120, .prison 96], true, .unknown, .unknown⟩),
  demo "54-3-mixed" "Sechs Monate Freiheitsstrafe und 90 Tagessätze." (Conviction.findings ⟨"Gina Wahl", [.prison 6, .fine 90], true, .unknown, .unknown⟩),
  demo "54-life" "Neben lebenslanger Freiheitsstrafe ist eine zeitige verwirkt." (Conviction.findings ⟨"Rolf Hein", [.prison 24, .life], true, .unknown, .unknown⟩),
  demo "55-subsequent" "Nach rechtskräftiger, noch nicht vollstreckter Verurteilung wird eine frühere Tat abgeurteilt."
    (Conviction.findings { burglar with triedTogether := false, earlierSentenceOutstanding := .yes, committedBeforeEarlierJudgment := .yes }),
  demo "55-served" "Die frühere Strafe ist bereits vollstreckt."
    (Conviction.findings { burglar with triedTogether := false, earlierSentenceOutstanding := .no, committedBeforeEarlierJudgment := .yes }),
  demo "54-months-too-coarse" "Zwei Strafen von je einem Monat lassen sich in vollen Monaten nicht zusammenführen."
    (Conviction.findings { burglar with penalties := [.prison 1, .prison 1] })
]

end Examples

def package : Package := ⟨"concurrence","Tateinheit, Tatmehrheit und Gesamtstrafe nach §§ 52–55 StGB",Examples.cases⟩

end GermanLegalLean.StGB.Concurrence
