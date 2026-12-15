import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.StGB

open GermanLegalLean.BGB

/-- Zeitbeobachtung wie in den BGB-Paketen: Der maßgebliche Zeitpunkt liegt
    spätestens zum Bezugspunkt (eine `.check`-Prämisse, kein Freitext). -/
def observedTime (label : String) (time asOf : Tick) : Guard :=
  Guard.check (label ++ " spätestens zum Bezugspunkt") (time ≤ asOf)

/-- Abwesenheitsbeleg: Nur ein ausdrückliches `.yes` wird zu `.no`; ein offener
    oder streitiger Bestand bleibt offen beziehungsweise streitig. -/
def absentEvidence : Evidence → Evidence
  | .yes => .no
  | .disputed => .disputed
  | _ => .unknown

/--decidierte Mindestmaßschwelle des § 12 Abs. 1: Freiheitsstrafe von einem
    Jahr oder darüber (Monate). -/
def felonyThreshold (minMonths : Nat) : Bool :=
  decide (12 ≤ minMonths)

theorem felonyThreshold_iff (minMonths : Nat) :
    felonyThreshold minMonths = true ↔ 12 ≤ minMonths := by
  simp [felonyThreshold]

/-- Ein festgestelltes Mindestmaß als Guard: ohne Feststellung bleibt der
    Schwellenbefund offen statt ihn stillschweigend zu verneinen. -/
def minMeasureGuard (label : String) (measure : Option Nat) (test : Nat → Bool)
    (sources : List String) : Guard :=
  match measure with
  | some months => .check label (test months)
  | none => .fact label .unknown sources

end GermanLegalLean.StGB
