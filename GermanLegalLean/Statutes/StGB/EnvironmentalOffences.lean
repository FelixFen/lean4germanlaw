import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.EnvironmentalOffences

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev waterSource := "stgb.324.1.1.pollute-water"
abbrev waterAttemptSource := "stgb.324.2.1.attempt"
abbrev waterNegligentSource := "stgb.324.3.1.negligent"
abbrev soilSource := "stgb.324a.1.1.introduce-substances"
abbrev soilNr1Source := "stgb.324a.1.1.1.suitable-to-harm"
abbrev soilNr2Source := "stgb.324a.1.1.2.significant-extent"
abbrev soilAttemptSource := "stgb.324a.2.1.attempt"
abbrev soilNegligentSource := "stgb.324a.3.1.negligent"
abbrev airSource := "stgb.325.1.1.air-changes"
abbrev airAttemptSource := "stgb.325.1.2.attempt"
abbrev airSiteSource := "stgb.325.2.1.pollutants-outside-site"
abbrev airGeneralSource := "stgb.325.3.1.pollutants-general"
abbrev airNegligentSource := "stgb.325.4.1.negligent"
abbrev airRecklessSource := "stgb.325.5.1.reckless"
abbrev pollutantSource := "stgb.325.6.1.pollutant-definition"
abbrev pollutantNr1Source := "stgb.325.6.1.1.harmful-substance"
abbrev pollutantNr2Source := "stgb.325.6.1.2.lasting-pollution"
abbrev vehicleSource := "stgb.325.7.1.vehicles-excluded"
abbrev wasteSource := "stgb.326.1.1.unauthorised-waste"
abbrev wasteHandlingSource := "stgb.326.1.1.outside-plant-or-deviation"
abbrev wasteNr1Source := "stgb.326.1.1.1.toxic-or-pathogenic"
abbrev wasteNr2Source := "stgb.326.1.1.2.carcinogenic"
abbrev wasteNr3Source := "stgb.326.1.1.3.explosive-or-radioactive"
abbrev wasteNr4Source := "stgb.326.1.1.4.environmentally-harmful"
abbrev shipmentSource := "stgb.326.2.1.shipment"
abbrev radioactiveSource := "stgb.326.3.1.radioactive-waste"
abbrev wasteAttemptSource := "stgb.326.4.1.attempt"
abbrev wasteNegligentNr1Source := "stgb.326.5.1.1.negligent-waste"
abbrev wasteNegligentNr2Source := "stgb.326.5.1.2.negligent-radioactive"
abbrev smallQuantitySource := "stgb.326.6.1.small-quantity"

/-- §§ 324, 324a, 325 Abs. 1 bis 3, § 326 Abs. 1, 2: Freiheitsstrafe bis zu fünf Jahren oder Geldstrafe. -/
def range5 : Range := { maxMonths := 60, fineMaxRates := some 360 }
/-- § 325 Abs. 3, § 326 Abs. 3 und fahrlässige Taten nach §§ 324, 324a, 325 Abs. 4, § 326 Abs. 5 Nr. 1: bis zu drei Jahren. -/
def range3 : Range := { maxMonths := 36, fineMaxRates := some 360 }
/-- § 325 Abs. 5, § 326 Abs. 5 Nr. 2: bis zu einem Jahr. -/
def range1 : Range := { maxMonths := 12, fineMaxRates := some 360 }

/-! ### § 324 -/

structure Water where
  actor : String
  intent : Evidence := .yes
  negligent : Evidence := .no
  /-- Behördliche Erlaubnis oder Einwilligung (Gegenteil von „unbefugt“). -/
  permitted : Evidence := .no
  polluted : Evidence := .no
  adverseChange : Evidence := .no
  attemptStarted : Evidence := .no
  deriving Repr

def Water.effect (w : Water) (src : String) : Guard := .all [
  .deny (.fact "Der Täter ist befugt (behördliche Erlaubnis)" w.permitted [src]),
  .any [.fact "Das Gewässer wird verunreinigt" w.polluted [src],
        .fact "Die Eigenschaften des Gewässers werden nachteilig verändert" w.adverseChange [src]]]

def Water.offence (w : Water) : Guard := .all [.fact "Vorsatz" w.intent [waterSource], w.effect waterSource]

def Water.attempt (w : Water) : Guard := .all [
  .fact "Vorsatz" w.intent [waterAttemptSource],
  .deny (.fact "Der Täter ist befugt (behördliche Erlaubnis)" w.permitted [waterAttemptSource]),
  .fact "Der Täter setzt zur Tat an" w.attemptStarted [waterAttemptSource],
  .deny w.offence]

def Water.negligentOffence (w : Water) : Guard := .all [
  .fact "Fahrlässigkeit" w.negligent [waterNegligentSource], w.effect waterNegligentSource]

def Water.findings (w : Water) : List (Branch String) :=
  [⟨"stgb-324-1-water", [waterSource], w.actor,
     s!"Gewässerverunreinigung: {range5.text}", w.offence, none⟩,
   ⟨"stgb-324-2-attempt", [waterAttemptSource], w.actor,
     "Der Versuch der Gewässerverunreinigung ist strafbar", w.attempt, none⟩,
   ⟨"stgb-324-3-negligent", [waterNegligentSource], w.actor,
     s!"Fahrlässige Gewässerverunreinigung: {range3.text}", w.negligentOffence, none⟩]

/-! ### § 324a -/

structure Soil where
  actor : String
  intent : Evidence := .yes
  negligent : Evidence := .no
  /-- Verletzung verwaltungsrechtlicher Pflichten. -/
  adminBreach : Evidence := .yes
  introduced : Evidence := .no
  /-- Nr. 1: Eignung zur Schädigung von Gesundheit, Tieren, Pflanzen, Sachen oder Gewässern. -/
  suitableToHarm : Evidence := .no
  /-- Nr. 2: Verunreinigung in bedeutendem Umfang. -/
  significant : Evidence := .no
  attemptStarted : Evidence := .no
  deriving Repr

def Soil.base (s : Soil) (src : String) : Guard := .all [
  .fact "Der Täter verletzt verwaltungsrechtliche Pflichten" s.adminBreach [src],
  .fact "Stoffe werden in den Boden eingebracht, dringen ein oder werden freigesetzt" s.introduced [src]]

def Soil.harm (s : Soil) (src : String) : Guard :=
  .fact "Der Boden wird in einer zur Schädigung geeigneten Weise verunreinigt (Nr. 1)" s.suitableToHarm [src]

def Soil.extent (s : Soil) (src : String) : Guard :=
  .fact "Der Boden wird in bedeutendem Umfang verunreinigt (Nr. 2)" s.significant [src]

def Soil.nr1 (s : Soil) : Guard := .all [.fact "Vorsatz" s.intent [soilNr1Source], s.base soilNr1Source, s.harm soilNr1Source]
def Soil.nr2 (s : Soil) : Guard := .all [.fact "Vorsatz" s.intent [soilNr2Source], s.base soilNr2Source, s.extent soilNr2Source]

def Soil.offence (s : Soil) : Guard := .all [
  .fact "Vorsatz" s.intent [soilSource], s.base soilSource,
  .any [s.harm soilSource, s.extent soilSource]]

def Soil.attempt (s : Soil) : Guard := .all [
  .fact "Vorsatz" s.intent [soilAttemptSource],
  .fact "Der Täter verletzt verwaltungsrechtliche Pflichten" s.adminBreach [soilAttemptSource],
  .fact "Der Täter setzt zur Tat an" s.attemptStarted [soilAttemptSource],
  .deny s.offence]

def Soil.negligentOffence (s : Soil) : Guard := .all [
  .fact "Fahrlässigkeit" s.negligent [soilNegligentSource], s.base soilNegligentSource,
  .any [s.harm soilNegligentSource, s.extent soilNegligentSource]]

def Soil.findings (s : Soil) : List (Branch String) :=
  [⟨"stgb-324a-1-soil", [soilSource], s.actor,
     s!"Bodenverunreinigung: {range5.text}", s.offence, none⟩,
   ⟨"stgb-324a-1-nr1", [soilNr1Source], s.actor,
     "Der Boden wird in einer zur Schädigung geeigneten Weise verunreinigt", s.nr1, none⟩,
   ⟨"stgb-324a-1-nr2", [soilNr2Source], s.actor,
     "Der Boden wird in bedeutendem Umfang verunreinigt", s.nr2, none⟩,
   ⟨"stgb-324a-2-attempt", [soilAttemptSource], s.actor,
     "Der Versuch der Bodenverunreinigung ist strafbar", s.attempt, none⟩,
   ⟨"stgb-324a-3-negligent", [soilNegligentSource], s.actor,
     s!"Fahrlässige Bodenverunreinigung: {range3.text}", s.negligentOffence, none⟩]

/-! ### § 325 -/

structure Air where
  actor : String
  intent : Evidence := .yes
  negligent : Evidence := .no
  /-- Leichtfertigkeit (Abs. 5). -/
  reckless : Evidence := .no
  operatesPlant : Evidence := .yes
  adminBreach : Evidence := .yes
  airChange : Evidence := .no
  suitableOutside : Evidence := .no
  released : Evidence := .no
  /-- Abs. 6: 1 = Nr. 1 (gesundheitsschädlich), 2 = Nr. 2 (nachhaltige Verunreinigung), 0 = kein Schadstoff. -/
  pollutantKind : Nat := 0
  significant : Evidence := .no
  outsideSite : Evidence := .no
  /-- Die Anlage ist ein Kraft-, Schienen-, Luft- oder Wasserfahrzeug (Abs. 7). -/
  vehicle : Evidence := .no
  attemptStarted : Evidence := .no
  deriving Repr

def Air.pollutant (a : Air) : Bool := a.pollutantKind == 1 || a.pollutantKind == 2

def Air.plantBreach (a : Air) (src : String) : Guard := .all [
  .fact "Der Täter handelt beim Betrieb einer Anlage" a.operatesPlant [src],
  .fact "Der Täter verletzt verwaltungsrechtliche Pflichten" a.adminBreach [src]]

def Air.abs1Act (a : Air) : Guard := .all [
  a.plantBreach airSource,
  .fact "Der Täter verursacht Veränderungen der Luft" a.airChange [airSource],
  .fact "Die Veränderungen sind geeignet, außerhalb des Anlagenbereichs zu schädigen" a.suitableOutside [airSource],
  .deny (.fact "Die Anlage ist ein Kraft-, Schienen-, Luft- oder Wasserfahrzeug (Abs. 7)" a.vehicle [vehicleSource])]

def Air.abs2Act (a : Air) : Guard := .all [
  a.plantBreach airSiteSource,
  .fact "Schadstoffe werden freigesetzt" a.released [airSiteSource],
  .check "Die Stoffe sind Schadstoffe nach Abs. 6" a.pollutant,
  .fact "Die Freisetzung erfolgt in bedeutendem Umfang" a.significant [airSiteSource],
  .fact "Die Schadstoffe gelangen in die Luft außerhalb des Betriebsgeländes" a.outsideSite [airSiteSource]]

def Air.abs3Act (a : Air) : Guard := .all [
  .fact "Der Täter verletzt verwaltungsrechtliche Pflichten" a.adminBreach [airGeneralSource],
  .fact "Schadstoffe werden freigesetzt" a.released [airGeneralSource],
  .check "Die Stoffe sind Schadstoffe nach Abs. 6" a.pollutant,
  .fact "Die Freisetzung erfolgt in bedeutendem Umfang" a.significant [airGeneralSource],
  .deny a.abs2Act]

def Air.abs1 (a : Air) : Guard := .all [.fact "Vorsatz" a.intent [airSource], a.abs1Act]

def Air.abs1Attempt (a : Air) : Guard := .all [
  .fact "Vorsatz" a.intent [airAttemptSource],
  .fact "Der Täter setzt zur Tat an" a.attemptStarted [airAttemptSource],
  .deny a.abs1Act]

def Air.abs2 (a : Air) : Guard := .all [.fact "Vorsatz" a.intent [airSiteSource], a.abs2Act]
def Air.abs3 (a : Air) : Guard := .all [.fact "Vorsatz" a.intent [airGeneralSource], a.abs3Act]

def Air.abs4 (a : Air) : Guard := .all [
  .fact "Fahrlässigkeit" a.negligent [airNegligentSource], .any [a.abs1Act, a.abs2Act]]

def Air.abs5 (a : Air) : Guard := .all [
  .fact "Leichtfertigkeit" a.reckless [airRecklessSource], a.abs3Act]

def Air.definition (a : Air) : Guard := .check "Der Stoff ist ein Schadstoff nach Abs. 6" a.pollutant
def Air.definitionNr1 (a : Air) : Guard := .check "Der Stoff ist geeignet, Gesundheit, Tiere, Pflanzen oder Sachen zu schädigen (Nr. 1)" (a.pollutantKind == 1)
def Air.definitionNr2 (a : Air) : Guard := .check "Der Stoff ist geeignet, nachhaltig Gewässer, Luft oder Boden zu verunreinigen (Nr. 2)" (a.pollutantKind == 2)

def Air.vehicleExempt (a : Air) : Guard := .all [
  .fact "Die Anlage ist ein Kraft-, Schienen-, Luft- oder Wasserfahrzeug" a.vehicle [vehicleSource],
  .deny a.abs1Act]

def Air.findings (a : Air) : List (Branch String) :=
  [⟨"stgb-325-1-air", [airSource], a.actor,
     s!"Luftverunreinigung beim Betrieb einer Anlage: {range5.text}", a.abs1, none⟩,
   ⟨"stgb-325-1-attempt", [airAttemptSource], a.actor,
     "Der Versuch nach Abs. 1 ist strafbar", a.abs1Attempt, none⟩,
   ⟨"stgb-325-2-site", [airSiteSource], a.actor,
     s!"Freisetzen von Schadstoffen außerhalb des Betriebsgeländes: {range5.text}", a.abs2, none⟩,
   ⟨"stgb-325-3-general", [airGeneralSource], a.actor,
     s!"Freisetzen von Schadstoffen in die Luft: {range3.text}", a.abs3, none⟩,
   ⟨"stgb-325-4-negligent", [airNegligentSource], a.actor,
     s!"Fahrlässige Tat nach Abs. 1 oder 2: {range3.text}", a.abs4, none⟩,
   ⟨"stgb-325-5-reckless", [airRecklessSource], a.actor,
     s!"Leichtfertige Tat nach Abs. 3: {range1.text}", a.abs5, none⟩,
   ⟨"stgb-325-6-pollutant", [pollutantSource], a.actor,
     "Der Stoff ist ein Schadstoff", a.definition, none⟩,
   ⟨"stgb-325-6-nr1", [pollutantNr1Source], a.actor,
     "Der Stoff ist geeignet, Gesundheit, Tiere, Pflanzen oder Sachen zu schädigen", a.definitionNr1, none⟩,
   ⟨"stgb-325-6-nr2", [pollutantNr2Source], a.actor,
     "Der Stoff ist geeignet, nachhaltig Gewässer, Luft oder Boden zu verunreinigen", a.definitionNr2, none⟩,
   ⟨"stgb-325-7-vehicle", [vehicleSource], a.actor,
     "Abs. 1 gilt nicht für Fahrzeuge", a.vehicleExempt, none⟩]

/-! ### § 326 -/

structure Waste where
  actor : String
  intent : Evidence := .yes
  negligent : Evidence := .no
  /-- Genehmigung oder Befugnis (Gegenteil von „unbefugt“). -/
  permitted : Evidence := .no
  /-- Abs. 1 Nr. 1 bis 4 als Code; 0 = keine der Abfallarten. -/
  kind : Nat := 0
  /-- Sammeln, Befördern, Behandeln, Verwerten, Lagern, Ablagern, Ablassen, Beseitigen, Handeln, Makeln oder sonst Bewirtschaften. -/
  handled : Evidence := .no
  outsidePlant : Evidence := .no
  deviation : Evidence := .no
  shipped : Evidence := .no
  shipBanned : Evidence := .no
  shipPermit : Evidence := .no
  radioactive : Evidence := .no
  notDelivered : Evidence := .no
  adminBreach : Evidence := .yes
  smallQuantity : Evidence := .no
  attemptStarted : Evidence := .no
  deriving Repr

def Waste.listed (w : Waste) : Bool := 1 ≤ w.kind && w.kind ≤ 4

def Waste.abs1Act (w : Waste) : Guard := .all [
  .deny (.fact "Der Täter ist befugt" w.permitted [wasteSource]),
  .check "Die Abfälle gehören zu einer Art nach Abs. 1 Nr. 1 bis 4" w.listed,
  .fact "Die Abfälle werden gesammelt, befördert, behandelt, gelagert oder sonst bewirtschaftet" w.handled [wasteHandlingSource],
  .any [.fact "Das geschieht außerhalb einer dafür zugelassenen Anlage" w.outsidePlant [wasteHandlingSource],
        .fact "Das geschieht unter wesentlicher Abweichung von einem vorgeschriebenen oder zugelassenen Verfahren" w.deviation [wasteHandlingSource]],
  .deny (.fact "Schädliche Einwirkungen sind wegen der geringen Menge offensichtlich ausgeschlossen (Abs. 6)" w.smallQuantity [smallQuantitySource])]

def Waste.abs2Act (w : Waste) : Guard := .all [
  .check "Die Abfälle gehören zu einer Art nach Abs. 1 Nr. 1 bis 4" w.listed,
  .fact "Die Abfälle werden in den, aus dem oder durch den Geltungsbereich des Gesetzes verbracht" w.shipped [shipmentSource],
  .any [.fact "Das Verbringen verstößt gegen ein Verbot" w.shipBanned [shipmentSource],
        .deny (.fact "Die erforderliche Genehmigung liegt vor" w.shipPermit [shipmentSource])],
  .deny (.fact "Schädliche Einwirkungen sind wegen der geringen Menge offensichtlich ausgeschlossen (Abs. 6)" w.smallQuantity [smallQuantitySource])]

def Waste.abs3Act (w : Waste) : Guard := .all [
  .fact "Die Abfälle sind radioaktiv" w.radioactive [radioactiveSource],
  .fact "Der Täter liefert die Abfälle nicht ab" w.notDelivered [radioactiveSource],
  .fact "Der Täter verletzt verwaltungsrechtliche Pflichten" w.adminBreach [radioactiveSource]]

def Waste.abs1 (w : Waste) : Guard := .all [.fact "Vorsatz" w.intent [wasteSource], w.abs1Act]
def Waste.handling (w : Waste) : Guard := .all [.fact "Vorsatz" w.intent [wasteHandlingSource], w.abs1Act]
/-- Abs. 1 Nr. 1 bis 4: dieselbe Tat mit der jeweiligen Abfallart. -/
def Waste.nr (w : Waste) (n : Nat) (src : String) : Guard := .all [
  .fact "Vorsatz" w.intent [src], w.abs1Act,
  .check s!"Die Abfälle gehören zur Art nach Abs. 1 Nr. {n}" (w.kind == n)]
def Waste.abs2 (w : Waste) : Guard := .all [.fact "Vorsatz" w.intent [shipmentSource], w.abs2Act]
def Waste.abs3 (w : Waste) : Guard := .all [.fact "Vorsatz" w.intent [radioactiveSource], w.abs3Act]

def Waste.attempt (w : Waste) : Guard := .all [
  .fact "Vorsatz" w.intent [wasteAttemptSource],
  .deny (.fact "Der Täter ist befugt" w.permitted [wasteAttemptSource]),
  .check "Die Abfälle gehören zu einer Art nach Abs. 1 Nr. 1 bis 4" w.listed,
  .deny (.fact "Schädliche Einwirkungen sind wegen der geringen Menge offensichtlich ausgeschlossen (Abs. 6)" w.smallQuantity [wasteAttemptSource]),
  .fact "Der Täter setzt zur Tat an" w.attemptStarted [wasteAttemptSource],
  .deny (.any [w.abs1, w.abs2])]

def Waste.negligentNr1 (w : Waste) : Guard := .all [
  .fact "Fahrlässigkeit" w.negligent [wasteNegligentNr1Source], .any [w.abs1Act, w.abs2Act]]
def Waste.negligentNr2 (w : Waste) : Guard := .all [
  .fact "Fahrlässigkeit" w.negligent [wasteNegligentNr2Source], w.abs3Act]

def Waste.small (w : Waste) : Guard := .all [
  .fact "Schädliche Einwirkungen sind wegen der geringen Menge offensichtlich ausgeschlossen" w.smallQuantity [smallQuantitySource],
  .any [.fact "Die Abfälle werden bewirtschaftet" w.handled [smallQuantitySource],
        .fact "Die Abfälle werden verbracht" w.shipped [smallQuantitySource]]]

def Waste.findings (w : Waste) : List (Branch String) :=
  [⟨"stgb-326-1-waste", [wasteSource], w.actor,
     s!"Unerlaubter Umgang mit gefährlichen Abfällen: {range5.text}", w.abs1, none⟩,
   ⟨"stgb-326-1-handling", [wasteHandlingSource], w.actor,
     "Umgang außerhalb einer zugelassenen Anlage oder unter wesentlicher Abweichung vom Verfahren", w.handling, none⟩,
   ⟨"stgb-326-1-nr1", [wasteNr1Source], w.actor,
     "Giftige oder krankheitserregende Abfälle", w.nr 1 wasteNr1Source, none⟩,
   ⟨"stgb-326-1-nr2", [wasteNr2Source], w.actor,
     "Krebserzeugende, fortpflanzungsgefährdende oder erbgutverändernde Abfälle", w.nr 2 wasteNr2Source, none⟩,
   ⟨"stgb-326-1-nr3", [wasteNr3Source], w.actor,
     "Explosionsgefährliche, selbstentzündliche oder radioaktive Abfälle", w.nr 3 wasteNr3Source, none⟩,
   ⟨"stgb-326-1-nr4", [wasteNr4Source], w.actor,
     "Nach Art, Beschaffenheit oder Menge umweltgefährdende Abfälle", w.nr 4 wasteNr4Source, none⟩,
   ⟨"stgb-326-2-shipment", [shipmentSource], w.actor,
     s!"Verbringen von Abfällen entgegen Verbot oder ohne Genehmigung: {range5.text}", w.abs2, none⟩,
   ⟨"stgb-326-3-radioactive", [radioactiveSource], w.actor,
     s!"Nichtabliefern radioaktiver Abfälle: {range3.text}", w.abs3, none⟩,
   ⟨"stgb-326-4-attempt", [wasteAttemptSource], w.actor,
     "Der Versuch nach Abs. 1 oder 2 ist strafbar", w.attempt, none⟩,
   ⟨"stgb-326-5-nr1", [wasteNegligentNr1Source], w.actor,
     s!"Fahrlässige Tat nach Abs. 1 oder 2: {range3.text}", w.negligentNr1, none⟩,
   ⟨"stgb-326-5-nr2", [wasteNegligentNr2Source], w.actor,
     s!"Fahrlässige Tat nach Abs. 3: {range1.text}", w.negligentNr2, none⟩,
   ⟨"stgb-326-6-small", [smallQuantitySource], w.actor,
     "Die Tat ist wegen der geringen Menge nicht strafbar", w.small, none⟩]

namespace Examples

def pond : Water := { actor := "Karl Brandt" }
def farm : Soil := { actor := "Paul Weiss" }
def works : Air := { actor := "Ole Lang" }
def hauler : Waste := { actor := "Sven Roth" }

theorem water_needs_authorization_absent_and_effect :
    ({ pond with polluted := .yes } : Water).offence.established ∧
    ({ pond with adverseChange := .yes } : Water).offence.established ∧
    ({ pond with polluted := .yes, permitted := .yes } : Water).offence.established false ∧
    pond.offence.established false ∧
    ({ pond with intent := .no, negligent := .yes, polluted := .yes } : Water).negligentOffence.established ∧
    ({ pond with intent := .no, negligent := .yes, polluted := .yes } : Water).offence.established false ∧
    ({ pond with attemptStarted := .yes } : Water).attempt.established ∧
    ({ pond with attemptStarted := .yes, polluted := .yes } : Water).attempt.established false ∧
    ({ pond with attemptStarted := .yes, permitted := .yes } : Water).attempt.established false ∧
    range5.maxMonths = 60 ∧ range3.maxMonths = 36 := by decide

theorem soil_needs_administrative_breach_and_harm_or_extent :
    ({ farm with introduced := .yes, suitableToHarm := .yes } : Soil).offence.established ∧
    ({ farm with introduced := .yes, significant := .yes } : Soil).nr2.established ∧
    ({ farm with introduced := .yes, significant := .yes } : Soil).nr1.established false ∧
    ({ farm with introduced := .yes, suitableToHarm := .yes, adminBreach := .no } : Soil).offence.established false ∧
    ({ farm with introduced := .yes } : Soil).offence.established false ∧
    ({ farm with attemptStarted := .yes } : Soil).attempt.established ∧
    ({ farm with attemptStarted := .yes, introduced := .yes, significant := .yes } : Soil).attempt.established false ∧
    ({ farm with intent := .no, negligent := .yes, introduced := .yes, significant := .yes } : Soil).negligentOffence.established := by decide

theorem plant_emissions_need_a_plant_and_a_breach :
    ({ works with airChange := .yes, suitableOutside := .yes } : Air).abs1.established ∧
    ({ works with airChange := .yes } : Air).abs1.established false ∧
    ({ works with airChange := .yes, suitableOutside := .yes, adminBreach := .no } : Air).abs1.established false ∧
    ({ works with airChange := .yes, suitableOutside := .yes, operatesPlant := .no } : Air).abs1.established false ∧
    ({ works with attemptStarted := .yes } : Air).abs1Attempt.established ∧
    ({ works with released := .yes, pollutantKind := 1, significant := .yes, outsideSite := .yes } : Air).abs2.established ∧
    ({ works with released := .yes, pollutantKind := 1, significant := .yes } : Air).abs2.established false ∧
    ({ works with intent := .no, negligent := .yes, airChange := .yes, suitableOutside := .yes } : Air).abs4.established ∧
    range5.maxMonths = 60 := by decide

theorem general_emissions_are_subsidiary_and_vehicles_are_excluded :
    ({ works with operatesPlant := .no, released := .yes, pollutantKind := 2, significant := .yes } : Air).abs3.established ∧
    ({ works with released := .yes, pollutantKind := 2, significant := .yes, outsideSite := .yes } : Air).abs3.established false ∧
    ({ works with operatesPlant := .no, released := .yes, pollutantKind := 0, significant := .yes } : Air).abs3.established false ∧
    ({ works with intent := .no, reckless := .yes, operatesPlant := .no, released := .yes, pollutantKind := 2, significant := .yes } : Air).abs5.established ∧
    ({ works with vehicle := .yes, airChange := .yes, suitableOutside := .yes } : Air).abs1.established false ∧
    ({ works with vehicle := .yes, airChange := .yes, suitableOutside := .yes } : Air).vehicleExempt.established ∧
    ({ works with pollutantKind := 1 } : Air).definitionNr1.established ∧
    ({ works with pollutantKind := 1 } : Air).definitionNr2.established false ∧
    range3.maxMonths = 36 ∧ range1.maxMonths = 12 := by decide

theorem waste_needs_listed_kind_and_unauthorised_handling :
    ({ hauler with kind := 1, handled := .yes, outsidePlant := .yes } : Waste).abs1.established ∧
    (({ hauler with kind := 2, handled := .yes, deviation := .yes } : Waste).nr 2 wasteNr2Source).established ∧
    (({ hauler with kind := 3, handled := .yes, outsidePlant := .yes } : Waste).nr 3 wasteNr3Source).established ∧
    (({ hauler with kind := 4, handled := .yes, outsidePlant := .yes } : Waste).nr 4 wasteNr4Source).established ∧
    (({ hauler with kind := 4, handled := .yes, outsidePlant := .yes } : Waste).nr 1 wasteNr1Source).established false ∧
    ({ hauler with kind := 1, handled := .yes, outsidePlant := .yes, permitted := .yes } : Waste).abs1.established false ∧
    ({ hauler with kind := 0, handled := .yes, outsidePlant := .yes } : Waste).abs1.established false ∧
    ({ hauler with kind := 1, handled := .yes } : Waste).abs1.established false := by decide

theorem small_quantities_shipments_radioactive_and_attempt :
    ({ hauler with kind := 4, handled := .yes, outsidePlant := .yes, smallQuantity := .yes } : Waste).abs1.established false ∧
    ({ hauler with kind := 4, handled := .yes, outsidePlant := .yes, smallQuantity := .yes } : Waste).small.established ∧
    ({ hauler with kind := 1, shipped := .yes, shipBanned := .yes } : Waste).abs2.established ∧
    ({ hauler with kind := 1, shipped := .yes, shipPermit := .yes } : Waste).abs2.established false ∧
    ({ hauler with radioactive := .yes, notDelivered := .yes } : Waste).abs3.established ∧
    ({ hauler with radioactive := .yes } : Waste).abs3.established false ∧
    ({ hauler with kind := 1, attemptStarted := .yes } : Waste).attempt.established ∧
    ({ hauler with kind := 1, handled := .yes, outsidePlant := .yes, attemptStarted := .yes } : Waste).attempt.established false ∧
    ({ hauler with intent := .no, negligent := .yes, kind := 1, handled := .yes, outsidePlant := .yes } : Waste).negligentNr1.established ∧
    ({ hauler with intent := .no, negligent := .yes, radioactive := .yes, notDelivered := .yes } : Waste).negligentNr2.established ∧
    range3.maxMonths = 36 := by decide

private def wat (id description : String) (w : Water) : PackageCase :=
  ⟨"stgb-" ++ id, description, w.findings, none, [],
    ["Befugnis (behördliche Erlaubnis), Verunreinigung oder nachteilige Veränderung des Gewässers, Vorsatz und Fahrlässigkeit sind festgestellt."]⟩

private def soi (id description : String) (s : Soil) : PackageCase :=
  ⟨"stgb-" ++ id, description, s.findings, none, [],
    ["Pflichtverletzung, Einbringen der Stoffe, Eignung zur Schädigung, bedeutender Umfang, Vorsatz und Fahrlässigkeit sind festgestellt."]⟩

private def air (id description : String) (a : Air) : PackageCase :=
  ⟨"stgb-" ++ id, description, a.findings, none, [],
    ["Anlage, Pflichtverletzung, Luftveränderung, Eignung zur Schädigung, Schadstoffeigenschaft, bedeutender Umfang, Betriebsgelände und Verschuldensgrad sind festgestellt."]⟩

private def was (id description : String) (w : Waste) : PackageCase :=
  ⟨"stgb-" ++ id, description, w.findings, none, [],
    ["Befugnis, Abfallart, Bewirtschaftung, zugelassene Anlage, Verfahrensabweichung, Verbringen, Genehmigung, Menge und Verschuldensgrad sind festgestellt."]⟩

def cases : List PackageCase := [
  wat "324-pollution" "Brandt leitet Altöl in den Dorfbach; das Wasser wird verunreinigt." { pond with polluted := .yes },
  wat "324-permit" "Brandt leitet gereinigtes Abwasser mit wasserrechtlicher Erlaubnis ein; er handelt nicht unbefugt."
    { pond with polluted := .yes, permitted := .yes },
  wat "324-no-change" "Brandt entnimmt dem Teich Wasser; Eigenschaften des Gewässers ändern sich nicht nachteilig." pond,
  wat "324-negligent" "Brandt lässt aus Unachtsamkeit Diesel aus einem Tank in den Teich laufen."
    { pond with intent := .no, negligent := .yes, polluted := .yes },
  wat "324-attempt" "Brandt beginnt, Chemikalien in den Bach zu kippen, wird aber gestoppt, bevor etwas ins Wasser gelangt."
    { pond with attemptStarted := .yes },
  soi "324a-soil-contamination" "Die Agrar GmbH lässt unter Verstoß gegen Auflagen Pflanzenschutzmittel versickern, die das Grundwasser schädigen können und den Boden großflächig verunreinigen."
    { farm with introduced := .yes, suitableToHarm := .yes, significant := .yes },
  soi "324a-no-breach" "Weiss bringt Material mit behördlicher Genehmigung und ohne Pflichtverletzung in den Boden ein."
    { farm with introduced := .yes, suitableToHarm := .yes, adminBreach := .no },
  soi "324a-attempt" "Weiss setzt zum Ausbringen verbotener Stoffe an, das Vorhaben scheitert vor dem Einbringen."
    { farm with attemptStarted := .yes },
  soi "324a-negligent" "Weiss lässt aus Nachlässigkeit Gülle in bedeutendem Umfang in den Boden eindringen."
    { farm with intent := .no, negligent := .yes, introduced := .yes, significant := .yes },
  air "325-plant-emission" "Lang betreibt eine Anlage und stößt unter Verstoß gegen Auflagen Dämpfe aus, die Anwohner außerhalb des Werksgeländes gefährden."
    { works with airChange := .yes, suitableOutside := .yes },
  air "325-attempt" "Lang setzt zum unzulässigen Betrieb der Anlage an; es kommt noch nicht zu Luftveränderungen."
    { works with attemptStarted := .yes },
  air "325-site-emission" "Lang setzt in bedeutendem Umfang gesundheitsschädliche Schadstoffe außerhalb des Betriebsgeländes frei."
    { works with released := .yes, pollutantKind := 1, significant := .yes, outsideSite := .yes },
  air "325-no-plant" "Lang verbrennt außerhalb einer Anlage unter Verstoß gegen Pflichten in bedeutendem Umfang Schadstoffe; § 325 Abs. 3 greift, Abs. 1 und 2 nicht."
    { works with operatesPlant := .no, released := .yes, pollutantKind := 2, significant := .yes },
  air "325-no-breach" "Lang hält die behördlichen Auflagen ein; trotz Emissionen fehlt die Verletzung verwaltungsrechtlicher Pflichten."
    { works with adminBreach := .no, airChange := .yes, suitableOutside := .yes },
  air "325-negligent" "Lang lässt aus Unachtsamkeit Filter ausfallen; die Anlage emittiert geeignete Stoffe."
    { works with intent := .no, negligent := .yes, airChange := .yes, suitableOutside := .yes },
  air "325-reckless" "Lang verbrennt leichtfertig außerhalb einer Anlage Abfall, der Schadstoffe in bedeutendem Umfang freisetzt."
    { works with intent := .no, reckless := .yes, operatesPlant := .no, released := .yes, pollutantKind := 2, significant := .yes },
  air "325-vehicle" "Der Lkw eines Spediteurs stößt Abgase aus; Abs. 7 nimmt Kraftfahrzeuge von Abs. 1 aus."
    { works with vehicle := .yes, airChange := .yes, suitableOutside := .yes },
  was "326-toxic-waste" "Roth lagert giftige Abfälle auf einem Waldgrundstück ohne zugelassene Anlage."
    { hauler with kind := 1, handled := .yes, outsidePlant := .yes },
  was "326-carcinogenic" "Roth entsorgt krebserzeugende Abfälle abweichend vom zugelassenen Verfahren."
    { hauler with kind := 2, handled := .yes, deviation := .yes },
  was "326-explosive" "Roth lagert explosionsgefährliche Abfälle in einer Scheune."
    { hauler with kind := 3, handled := .yes, outsidePlant := .yes },
  was "326-environmental-volume" "Roth kippt große Mengen Bauschutt mit Schadstoffen, die den Boden nachhaltig verunreinigen können, in einen Steinbruch."
    { hauler with kind := 4, handled := .yes, outsidePlant := .yes },
  was "326-permit" "Roth lagert die Abfälle mit behördlicher Genehmigung und handelt damit nicht unbefugt."
    { hauler with kind := 1, handled := .yes, outsidePlant := .yes, permitted := .yes },
  was "326-small-quantity" "Roth entsorgt eine kleine Menge Abfall, bei der schädliche Einwirkungen offensichtlich ausgeschlossen sind; § 326 Abs. 6."
    { hauler with kind := 4, handled := .yes, outsidePlant := .yes, smallQuantity := .yes },
  was "326-shipment" "Roth verbringt verbotswidrig giftige Abfälle ins Ausland."
    { hauler with kind := 1, shipped := .yes, shipBanned := .yes },
  was "326-radioactive" "Roth liefert radioaktive Abfälle pflichtwidrig nicht ab."
    { hauler with radioactive := .yes, notDelivered := .yes },
  was "326-attempt" "Roth setzt zum Ablagern giftiger Abfälle an, wird aber vorher aufgehalten."
    { hauler with kind := 1, attemptStarted := .yes },
  was "326-negligent" "Roth lagert fahrlässig giftige Abfälle außerhalb einer Anlage und liefert radioaktive Abfälle fahrlässig nicht ab."
    { hauler with intent := .no, negligent := .yes, kind := 1, handled := .yes, outsidePlant := .yes, radioactive := .yes, notDelivered := .yes }
]

end Examples

def package : Package := ⟨"environmental-offences","Umweltstraftaten: Gewässer-, Boden- und Luftverunreinigung und unerlaubter Umgang mit Abfällen nach §§ 324 bis 326 StGB",Examples.cases⟩

end GermanLegalLean.StGB.EnvironmentalOffences
