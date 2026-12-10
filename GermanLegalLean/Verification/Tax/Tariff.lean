import GermanLegalLean.Statutes.EStG.Tariff

namespace GermanLegalLean.EStG

/-- Beide Seiten der vier Tarifgrenzen. Der Zonenwechsel kann auch dann
    entscheidend sein, wenn die abgerundeten Steuerbeträge gleich sind. -/
theorem tariff2026_brackets :
    [12_348, 12_349, 17_799, 17_800, 69_878, 69_879, 277_825, 277_826].map tariffZone2026 =
      [.allowance, .firstProgression, .firstProgression, .secondProgression,
       .secondProgression, .proportional, .proportional, .top] := by decide

/-- Erwartungswerte aus den Dezimalformeln des § 32a, mit den Abrundungen
    des Normtextes. Je Grenze stehen der letzte Cent davor und der erste
    Steuer-Euro der folgenden Zone nebeneinander. -/
theorem tariff2026_boundary_amounts :
    [1_234_899, 1_234_900, 1_779_999, 1_780_000, 6_987_899, 6_987_900,
     27_782_599, 27_782_600].map tariff2026 =
    [0, 0, 1_034, 1_035, 18_213, 18_213, 105_550, 105_551] := by decide

/-- Erste positive Steuer, innere Stützstellen jeder Zone und ein hoher Betrag. -/
theorem tariff2026_interior_amounts :
    [1_235_599, 1_235_600, 1_500_000, 3_000_000, 5_000_000, 10_000_000,
     100_000_000].map tariff2026 = [0, 1, 435, 4_217, 10_548, 30_864, 430_529] := by decide

/-- Die Halbierung eines ungeraden Centbetrags darf die Folgezone nicht vorziehen. -/
theorem splittingTariff2026_boundary :
    splittingTariff2026 3_559_999 = 2_068 ∧ splittingTariff2026 3_560_000 = 2_070 ∧
    splittingTariff2026 (-1) = 0 := by decide

end GermanLegalLean.EStG

#print axioms GermanLegalLean.EStG.tariff2026_floor
#print axioms GermanLegalLean.EStG.tariff2026_nonpositive
#print axioms GermanLegalLean.EStG.tariff2026_brackets
#print axioms GermanLegalLean.EStG.tariff2026_boundary_amounts
#print axioms GermanLegalLean.EStG.tariff2026_interior_amounts
#print axioms GermanLegalLean.EStG.splittingTariff2026_boundary
