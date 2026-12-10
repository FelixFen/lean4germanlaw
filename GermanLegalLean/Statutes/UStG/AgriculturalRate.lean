import Lean.Data.Json

namespace GermanLegalLean.UStG

/-- Aggregierte Beträge der landwirtschaftlichen Gesamtrechnung und der
    Umsatzsteuerstatistik im Dreijahreszeitraum nach Anlage 5 zu § 24 UStG.
    Alle Beträge verwenden dieselbe Geldeinheit. -/
structure AgriculturalTotals where
  neuberechnungsjahr : Nat
  vorsteuerBeideGruppen : Nat
  vorsteuerRegelbesteuerte : Nat
  produktionswert : Nat
  eigenfuttermittel : Nat
  tierverkaeufeAnLandwirte : Nat
  anlageverkaeufeAnLandwirte : Nat
  umsatzRegelbesteuerte : Nat
  deriving Lean.FromJson, Lean.ToJson

def inputTax (d : AgriculturalTotals) : Int :=
  (d.vorsteuerBeideGruppen : Int) - d.vorsteuerRegelbesteuerte

def agriculturalSales (d : AgriculturalTotals) : Int :=
  (d.produktionswert : Int) - d.eigenfuttermittel + d.tierverkaeufeAnLandwirte +
    d.anlageverkaeufeAnLandwirte - d.umsatzRegelbesteuerte

/-- Hundert mal der Quotient, kaufmännisch auf eine Nachkommastelle gerundet.
    Rückgabe in Zehntelprozent. Ein Umsatz von null liefert keinen Quotienten. -/
def rateTenths (vat sales : Nat) : Option Nat :=
  if sales = 0 then none else some ((2000 * vat + sales) / (2 * sales))

def agriculturalRate (d : AgriculturalTotals) : Except String Lean.Json := do
  if d.neuberechnungsjahr < 5 then throw "Kein vollständiger Dreijahreszeitraum"
  let tax := inputTax d
  let sales := agriculturalSales d
  if tax < 0 || sales ≤ 0 then throw "Die Tabellen ergeben negative Vorsteuer oder keinen positiven Umsatz"
  let some rate := rateTenths tax.toNat sales.toNat | throw "Umsatz ist null"
  return Lean.Json.mkObj [("erstesKalenderjahr", Lean.toJson (d.neuberechnungsjahr - 4)),
    ("letztesKalenderjahr", Lean.toJson (d.neuberechnungsjahr - 2)),
    ("vorsteuer", Lean.toJson tax), ("umsatz", Lean.toJson sales),
    ("durchschnittssatzZehntelprozent", Lean.toJson rate)]

def agriculturalRateJson (facts : Lean.Json) : Except String Lean.Json := do
  let data : AgriculturalTotals ← Lean.fromJson? facts
  unless facts == Lean.toJson data do throw "Unerwartete Eingabefelder für Anlage 5"
  agriculturalRate data

theorem zero_sales_has_no_rate (v : Nat) : rateTenths v 0 = none := by simp [rateTenths]

#guard rateTenths 0 100 = some 0
#guard rateTenths 774 10000 = some 77
#guard rateTenths 775 10000 = some 78
#guard rateTenths 776 10000 = some 78
#guard agriculturalSales ⟨2026, 90, 12, 1000, 40, 35, 18, 50⟩ = 963
#guard inputTax ⟨2026, 90, 12, 1000, 40, 35, 18, 50⟩ = 78

#print axioms GermanLegalLean.UStG.zero_sales_has_no_rate

end GermanLegalLean.UStG
