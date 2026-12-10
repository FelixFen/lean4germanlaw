import Std

namespace GermanLegalLean.EStG

/-- § 32a Abs. 1 Satz 2 Nr. 1–5 EStG, Veranlagungszeitraum 2026.
    Die Quelle ist das archivierte EStG-XML mit Build 20261209215506.
    [Wortlaut](https://www.gesetze-im-internet.de/estg/__32a.html) -/
inductive TariffZone2026 where
  | allowance | firstProgression | secondProgression | proportional | top
  deriving Repr, DecidableEq

/-- Das Argument ist das bereits auf volle Euro abgerundete zu versteuernde Einkommen. -/
def tariffZone2026 (x : Nat) : TariffZone2026 :=
  if x ≤ 12_348 then .allowance
  else if x ≤ 17_799 then .firstProgression
  else if x ≤ 69_878 then .secondProgression
  else if x ≤ 277_825 then .proportional
  else .top

/-- Steuer vor der Abrundung, in Einheiten von 1/(100 · 10 000²) Euro.
    Die beiden Progressionsformeln verwenden ein Zehntausendstel des Mehrbetrags
    als y bzw. z. Die Dezimalkoeffizienten sind hier in Hundertsteln angegeben. -/
def unroundedTaxUnits2026 (x : Nat) : Nat :=
  let scale := 10_000
  match tariffZone2026 x with
  | .allowance => 0
  | .firstProgression =>
    let excess := x - 12_348
    (91_451 * excess + 140_000 * scale) * excess
  | .secondProgression =>
    let excess := x - 17_799
    (17_310 * excess + 239_700 * scale) * excess + 103_487 * scale^2
  | .proportional => (42 * x - 1_113_563) * scale^2
  | .top => (45 * x - 1_947_038) * scale^2

private def taxAtWholeEuros2026 (x : Nat) : Nat :=
  unroundedTaxUnits2026 x / 10_000_000_000

/-- Grundtarif für 2026 ohne die Sondervorschriften der §§ 32b, 32d, 34, 34a,
    34b und 34c. Eingang ist das zu versteuernde Einkommen in Cent, Ergebnis
    die tarifliche Einkommensteuer in ganzen Euro. Bei negativem Einkommen
    greift die Nullzone. -/
def tariff2026 (taxableIncomeCents : Int) : Nat :=
  taxAtWholeEuros2026 (taxableIncomeCents.toNat / 100)

/-- § 32a Abs. 5. Aufruf bei Zusammenveranlagung nach §§ 26, 26b im Jahr 2026
    ohne die Sondervorschriften des Grundtarifs. Die Eingabe erfolgt in Cent.
    Die Division durch 200 liefert die auf volle Euro abgerundete Einkommenshälfte.
    Der bereits abgerundete Steuerbetrag wird anschließend verdoppelt. -/
def splittingTariff2026 (jointIncomeCents : Int) : Nat :=
  2 * taxAtWholeEuros2026 (jointIncomeCents.toNat / 200)

/-- Beide Schranken charakterisieren die Abrundung auf volle Euro eindeutig. -/
theorem tariff2026_floor (income : Int) :
    let scaled := unroundedTaxUnits2026 (income.toNat / 100)
    tariff2026 income * 10_000_000_000 ≤ scaled ∧
      scaled < (tariff2026 income + 1) * 10_000_000_000 := by
  dsimp [tariff2026, taxAtWholeEuros2026]
  omega

theorem tariff2026_nonpositive (income : Int) (h : income ≤ 0) : tariff2026 income = 0 := by
  have zero : income.toNat = 0 := by omega
  simp [tariff2026, zero, taxAtWholeEuros2026, unroundedTaxUnits2026, tariffZone2026]

end GermanLegalLean.EStG
