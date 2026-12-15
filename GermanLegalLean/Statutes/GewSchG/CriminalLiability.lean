import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.GewSchG.CriminalLiability

open BGB (Branch Package PackageCase)

abbrev penaltySource := "gewschg.4.1.penalty-two-years-or-fine"
abbrev orderSource := "gewschg.4.1.contravention-of-specific-enforceable-order"
abbrev settlementSource := "gewschg.4.1.contravention-of-confirmed-settlement"
abbrev otherSource := "gewschg.4.1.other-criminal-provisions-unaffected"

structure Facts where
  person : String
  specificEnforceableOrderContravened : Evidence
  settlementObligationContravened : Evidence
  settlementConfirmed214a : Evidence
  prisonMonths : Nat := 0
  fineImposed : Bool := false
  deriving Repr

/-- Höchstmaß der Freiheitsstrafe nach § 4 Satz 1: zwei Jahre in Monaten. -/
def maxPrisonMonths : Nat := 24

def prisonWithinFrame (m : Nat) : Bool := m ≤ 24

def penaltyText (f : Facts) : String :=
  if 0 < f.prisonMonths then
    s!"Mit Freiheitsstrafe bis zu zwei Jahren oder mit Geldstrafe wird bestraft: Freiheitsstrafe von {f.prisonMonths} Monaten"
  else if f.fineImposed then
    "Mit Freiheitsstrafe bis zu zwei Jahren oder mit Geldstrafe wird bestraft: Geldstrafe"
  else
    "Mit Freiheitsstrafe bis zu zwei Jahren oder mit Geldstrafe wird bestraft"

def Facts.orderLiability (f : Facts) : Guard := .all [
  .fact "Einer bestimmten vollstreckbaren Anordnung nach § 1 Absatz 1 Satz 1 oder 3, jeweils auch in Verbindung mit Absatz 2 Satz 1, wurde zuwidergehandelt" f.specificEnforceableOrderContravened [orderSource],
  .check "Die Freiheitsstrafe bleibt mit bis zu zwei Jahren im gesetzlichen Rahmen" (prisonWithinFrame f.prisonMonths)]

def Facts.settlementLiability (f : Facts) : Guard := .all [
  .fact "Einer Verpflichtung aus einem Vergleich wurde zuwidergehandelt" f.settlementObligationContravened [settlementSource],
  .fact "Der Vergleich ist nach § 214a Satz 1 FamFG in Verbindung mit § 1 Absatz 1 Satz 1 oder 3, jeweils auch in Verbindung mit § 1 Absatz 2 Satz 1, dieses Gesetzes bestätigt worden" f.settlementConfirmed214a [settlementSource],
  .check "Die Freiheitsstrafe bleibt mit bis zu zwei Jahren im gesetzlichen Rahmen" (prisonWithinFrame f.prisonMonths)]

/-- § 4 Satz 2 ist ein Vorbehalt und hängt nicht von der Wahl zwischen
    Freiheits- und Geldstrafe oder von der Höhe der Freiheitsstrafe ab. -/
def Facts.otherProvisions (f : Facts) : Guard := .any [
  .fact "Einer bestimmten vollstreckbaren Anordnung nach § 1 wurde zuwidergehandelt" f.specificEnforceableOrderContravened [orderSource],
  .all [
    .fact "Einer Verpflichtung aus einem Vergleich wurde zuwidergehandelt" f.settlementObligationContravened [settlementSource],
    .fact "Der Vergleich ist nach § 214a Satz 1 FamFG in Verbindung mit § 1 dieses Gesetzes bestätigt worden" f.settlementConfirmed214a [settlementSource]]]

def Facts.findings (f : Facts) : List (Branch String) :=
  [⟨"gewschg-4-order-liability", [penaltySource, orderSource], f.person,
     s!"{penaltyText f} — Zuwiderhandlung gegen eine bestimmte vollstreckbare Anordnung nach § 1", f.orderLiability, none⟩,
   ⟨"gewschg-4-settlement-liability", [penaltySource, settlementSource], f.person,
     s!"{penaltyText f} — Zuwiderhandlung gegen eine nach § 214a FamFG bestätigte Vergleichsverpflichtung", f.settlementLiability, none⟩,
   ⟨"gewschg-4-other-provisions", [penaltySource, orderSource, settlementSource, otherSource], f.person,
     "Die Strafbarkeit nach anderen Vorschriften bleibt unberührt.", f.otherProvisions, none⟩]

namespace Examples

def driver : Facts := {
  person := "Hans Berger"
  specificEnforceableOrderContravened := .yes
  settlementObligationContravened := .no
  settlementConfirmed214a := .no
  prisonMonths := 24
  fineImposed := false }

def settlementDriver : Facts := {
  person := "Hans Berger"
  specificEnforceableOrderContravened := .no
  settlementObligationContravened := .yes
  settlementConfirmed214a := .yes
  prisonMonths := 18
  fineImposed := false }

theorem prison_frame_is_two_years :
    maxPrisonMonths = 24 ∧ prisonWithinFrame 24 = true ∧
    prisonWithinFrame 0 = true ∧ prisonWithinFrame 25 = false := by decide

theorem order_liability_and_other_provisions_supported :
    driver.orderLiability.established = true ∧
    driver.otherProvisions.established = true ∧
    driver.settlementLiability.established = false ∧
    penaltyText driver =
      "Mit Freiheitsstrafe bis zu zwei Jahren oder mit Geldstrafe wird bestraft: Freiheitsstrafe von 24 Monaten" := by
  decide

theorem fine_instead_of_prison_keeps_order_liability :
    ({ driver with prisonMonths := 0, fineImposed := true } : Facts).orderLiability.established = true ∧
    penaltyText { driver with prisonMonths := 0, fineImposed := true } =
      "Mit Freiheitsstrafe bis zu zwei Jahren oder mit Geldstrafe wird bestraft: Geldstrafe" := by
  decide

theorem prison_above_frame_refutes_order_but_not_other_provisions :
    ({ driver with prisonMonths := 25 } : Facts).orderLiability.established = false ∧
    ({ driver with prisonMonths := 25 } : Facts).orderLiability.established false = true ∧
    ({ driver with prisonMonths := 25 } : Facts).otherProvisions.established = true := by
  decide

theorem absent_order_contravention_is_refuted :
    ({ driver with specificEnforceableOrderContravened := .no } : Facts).orderLiability.established = false ∧
    ({ driver with specificEnforceableOrderContravened := .no } : Facts).orderLiability.established false = true ∧
    ({ driver with specificEnforceableOrderContravened := .no } : Facts).otherProvisions.established false = true := by
  decide

theorem confirmed_settlement_liability_supported :
    settlementDriver.settlementLiability.established = true ∧
    settlementDriver.otherProvisions.established = true := by
  decide

theorem unconfirmed_settlement_refuted_and_unknown_confirmation_open :
    ({ settlementDriver with settlementConfirmed214a := .no } : Facts).settlementLiability.established = false ∧
    ({ settlementDriver with settlementConfirmed214a := .no } : Facts).settlementLiability.established false = true ∧
    ({ settlementDriver with settlementConfirmed214a := .unknown } : Facts).settlementLiability.established = false ∧
    ({ settlementDriver with settlementConfirmed214a := .unknown } : Facts).settlementLiability.established false = false := by
  decide

private def demo (id description : String) (f : Facts) : PackageCase :=
  ⟨"gewschg-4-" ++ id, description, f.findings, none, [],
    ["Bestimmtheit und Vollstreckbarkeit der Anordnung, die Zuwiderhandlung und die Bestätigung eines Vergleichs nach § 214a FamFG sind als Evidence-Prämissen festgestellt; die verhängte Freiheitsstrafe ist in Monaten und eine Geldstrafe als Bool eingegeben."]⟩

def cases : List PackageCase := [
  demo "order-supported" "Zuwiderhandlung gegen eine bestimmte vollstreckbare Anordnung mit 24 Monaten Freiheitsstrafe."
    driver,
  demo "order-fine" "Zuwiderhandlung gegen eine bestimmte vollstreckbare Anordnung mit Geldstrafe statt Freiheitsstrafe."
    { driver with prisonMonths := 0, fineImposed := true },
  demo "order-frame-exceeded" "Zuwiderhandlung gegen eine bestimmte vollstreckbare Anordnung, aber 25 Monate überschreiten den Strafrahmen."
    { driver with prisonMonths := 25 },
  demo "order-refuted" "Eine Zuwiderhandlung gegen eine bestimmte vollstreckbare Anordnung ist nicht festgestellt."
    { driver with specificEnforceableOrderContravened := .no },
  demo "settlement-supported" "Zuwiderhandlung gegen einen nach § 214a FamFG bestätigten Vergleich mit 18 Monaten Freiheitsstrafe."
    settlementDriver,
  demo "settlement-refuted" "Der Vergleich ist nicht nach § 214a FamFG bestätigt."
    { settlementDriver with settlementConfirmed214a := .no },
  demo "settlement-open" "Die Bestätigung des Vergleichs nach § 214a FamFG ist offen."
    { settlementDriver with settlementConfirmed214a := .unknown }
]

end Examples

def package : Package := ⟨"criminal-liability", "Strafbarkeit nach § 4 GewSchG: Freiheitsstrafe bis zu zwei Jahren oder Geldstrafe bei Zuwiderhandlung gegen bestimmte vollstreckbare Anordnungen oder bestätigte Vergleiche", Examples.cases⟩

end GermanLegalLean.GewSchG.CriminalLiability
