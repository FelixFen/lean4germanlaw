import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.Embezzlement

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev embezzlementSource := "stgb.246.1.1.embezzlement"
abbrev entrustedSource := "stgb.246.2.1.entrusted-thing"
abbrev embezzlementAttemptSource := "stgb.246.3.1.attempt-punishable"
abbrev relativesSource := "stgb.247.1.relatives-need-complaint"
abbrev useSource := "stgb.248b.1.1.unauthorised-use-of-vehicle"
abbrev useAttemptSource := "stgb.248b.2.1.attempt-punishable"
abbrev useComplaintSource := "stgb.248b.3.1.complaint-required"
abbrev vehicleSource := "stgb.248b.4.1.motor-vehicle-definition"

def basicPenalty : Range := { maxMonths := 36, fineMaxRates := some 360 }
def entrustedPenalty : Range := { maxMonths := 60, fineMaxRates := some 360 }
def usePenalty : Range := { maxMonths := 36, fineMaxRates := some 360 }

structure Incident where
  actor : String
  foreignMovable : Evidence := .yes
  /-- Der Täter eignet sich die Sache rechtswidrig zu (Zueignung betätigt oder, beim Versuch, beabsichtigt). -/
  appropriated : Evidence := .yes
  entrusted : Evidence := .no
  completed : Bool := true
  /-- Die Tat ist in anderen Vorschriften mit schwererer Strafe bedroht (Subsidiarität). -/
  higherPenalty : Evidence := .no
  /-- § 247: Diebstahl nach § 242 ist festgestellt. -/
  theft : Evidence := .no
  /-- Der Verletzte ist Angehöriger, Vormund oder Betreuer des Täters. -/
  relative : Evidence := .no
  household : Evidence := .no
  /-- § 248b -/
  motorVehicle : Evidence := .no
  bicycle : Evidence := .no
  railBound : Evidence := .no
  againstWill : Evidence := .yes
  used : Evidence := .no
  deriving Repr

def Incident.elements (i : Incident) : Guard := .all [
  .fact "Eine fremde bewegliche Sache" i.foreignMovable [embezzlementSource],
  .any [.fact "Rechtswidrige Zueignung" i.appropriated [embezzlementSource],
        .check "Versuch (§ 246 Abs. 3)" !i.completed],
  .deny (.fact "Die Tat ist in anderen Vorschriften mit schwererer Strafe bedroht" i.higherPenalty [embezzlementSource])]

def Incident.entrustedCase (i : Incident) : Guard := .all [
  i.elements, .fact "Die Sache ist dem Täter anvertraut" i.entrusted [entrustedSource]]

def Incident.range (i : Incident) : Range :=
  if i.entrusted == .yes then entrustedPenalty else basicPenalty

def Incident.complaintRequired (i : Incident) : Guard := .all [
  .any [i.elements, .fact "Diebstahl (§ 242)" i.theft [relativesSource]],
  .any [.fact "Der Verletzte ist Angehöriger, Vormund oder Betreuer" i.relative [relativesSource],
        .fact "Der Verletzte lebt mit dem Täter in häuslicher Gemeinschaft" i.household [relativesSource]]]

def Incident.vehicle (i : Incident) : Guard := .any [
  .all [.fact "Durch Maschinenkraft bewegtes Fahrzeug" i.motorVehicle [vehicleSource],
        .deny (.fact "An Bahngleise gebunden" i.railBound [vehicleSource])],
  .fact "Fahrrad" i.bicycle [useSource]]

def Incident.unauthorisedUse (i : Incident) : Guard := .all [
  i.vehicle,
  .fact "Gegen den Willen des Berechtigten" i.againstWill [useSource],
  .any [.fact "Das Fahrzeug wird in Gebrauch genommen" i.used [useSource],
        .check "Versuch (§ 248b Abs. 2)" !i.completed],
  .deny (.fact "Die Tat ist in anderen Vorschriften mit schwererer Strafe bedroht" i.higherPenalty [useSource])]

def Incident.findings (i : Incident) : List (Branch String) :=
  [⟨"stgb-246-embezzlement", [embezzlementSource, embezzlementAttemptSource], i.actor,
     s!"{if i.completed then "Unterschlagung" else "Versuchte Unterschlagung"}: {basicPenalty.text}", i.elements, none⟩,
   ⟨"stgb-246-entrusted", [entrustedSource], i.actor,
     s!"Veruntreuende Unterschlagung: {entrustedPenalty.text}", i.entrustedCase, none⟩,
   ⟨"stgb-247-complaint", [relativesSource], i.actor,
     "Die Tat wird nur auf Antrag verfolgt", i.complaintRequired, none⟩,
   ⟨"stgb-248b-use", [useSource, useAttemptSource, vehicleSource], i.actor,
     s!"Unbefugter Gebrauch eines Fahrzeugs: {usePenalty.text}", i.unauthorisedUse, none⟩,
   ⟨"stgb-248b-complaint", [useComplaintSource], i.actor,
     "Die Tat wird nur auf Antrag verfolgt", i.unauthorisedUse, none⟩]

namespace Examples

def keeping : Incident := { actor := "Jan Voss" }
def joyride : Incident := { actor := "Kim Roth", appropriated := .no, motorVehicle := .yes, used := .yes }

theorem keeping_a_found_wallet_needs_appropriation :
    keeping.elements.established ∧
    ({ keeping with appropriated := .no } : Incident).elements.established false ∧
    ({ keeping with foreignMovable := .no } : Incident).elements.established false := by decide

theorem entrusted_things_carry_the_higher_range :
    keeping.range = basicPenalty ∧
    ({ keeping with entrusted := .yes } : Incident).range = entrustedPenalty ∧
    ({ keeping with entrusted := .yes } : Incident).entrustedCase.established ∧
    keeping.entrustedCase.established false := by decide

theorem embezzlement_is_subsidiary_and_attempt_is_punishable :
    ({ keeping with higherPenalty := .yes } : Incident).elements.established false ∧
    ({ keeping with appropriated := .no, completed := false } : Incident).elements.established := by decide

theorem theft_and_embezzlement_against_relatives_need_a_complaint :
    ({ keeping with relative := .yes } : Incident).complaintRequired.established ∧
    ({ keeping with household := .yes } : Incident).complaintRequired.established ∧
    ({ keeping with theft := .yes, higherPenalty := .yes, relative := .yes } : Incident).complaintRequired.established ∧
    keeping.complaintRequired.established false ∧
    ({ keeping with relative := .yes, appropriated := .no } : Incident).complaintRequired.established false := by decide

theorem joyriding_needs_a_vehicle_and_no_higher_penalty :
    joyride.unauthorisedUse.established ∧
    ({ joyride with motorVehicle := .no, bicycle := .yes } : Incident).unauthorisedUse.established ∧
    ({ joyride with railBound := .yes } : Incident).unauthorisedUse.established false ∧
    ({ joyride with higherPenalty := .yes } : Incident).unauthorisedUse.established false ∧
    ({ joyride with againstWill := .no } : Incident).unauthorisedUse.established false := by decide

private def demo (id description : String) (i : Incident) : PackageCase :=
  ⟨"stgb-" ++ id, description, i.findings, none, [],
    ["Zueignung, Anvertrautsein, Angehörigeneigenschaft, Fahrzeugart und die Frage, ob eine andere Vorschrift schwerer straft, sind festgestellt; Antrag und Strafantragsfrist sind nicht modelliert."]⟩

def cases : List PackageCase := [
  demo "246-keeping-found-wallet" "Jan Voss behält eine gefundene fremde Geldbörse samt Inhalt." keeping,
  demo "246-wallet-returned" "Jan Voss steckt die gefundene Geldbörse ein, um sie dem Fundbüro zu bringen." { keeping with appropriated := .no },
  demo "246-entrusted-laptop" "Jan Voss verkauft den ihm geliehenen Laptop." { keeping with entrusted := .yes },
  demo "246-attempt" "Jan Voss wird gestellt, bevor er die Sache verkaufen kann." { keeping with appropriated := .no, completed := false },
  demo "246-subsidiary-theft" "Die Zueignung erfolgt durch Wegnahme; der Diebstahl ist schwerer bedroht." { keeping with higherPenalty := .yes, theft := .yes },
  demo "247-spouse-theft" "Jan Voss nimmt seiner Ehefrau Schmuck weg." { keeping with higherPenalty := .yes, theft := .yes, relative := .yes },
  demo "247-flatmate-embezzlement" "Jan Voss behält das Fahrrad seines Mitbewohners, mit dem er in häuslicher Gemeinschaft lebt." { keeping with household := .yes },
  demo "247-stranger" "Jan Voss behält das Fahrrad eines Fremden." keeping,
  demo "248b-joyride" "Kim Roth fährt mit dem Auto eines Nachbarn eine Runde und stellt es zurück." joyride,
  demo "248b-theft-intent" "Kim Roth will das Auto behalten; die schwerer bedrohte Tat verdrängt § 248b." { joyride with higherPenalty := .yes },
  demo "248b-bicycle" "Kim Roth nimmt das Fahrrad ihres Bruders ohne Erlaubnis in Gebrauch." { joyride with motorVehicle := .no, bicycle := .yes },
  demo "248b-tram" "Kim Roth fährt unbefugt eine Straßenbahn, die an Gleise gebunden ist." { joyride with railBound := .yes }
]

end Examples

def package : Package := ⟨"embezzlement","Unterschlagung, Haus- und Familiendiebstahl und unbefugter Gebrauch eines Fahrzeugs nach §§ 246, 247, 248b StGB",Examples.cases⟩

end GermanLegalLean.StGB.Embezzlement
