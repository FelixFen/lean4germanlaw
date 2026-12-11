import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package
import Std.Time.Date.PlainDate

namespace GermanLegalLean.HGB.SeaPassengerCarriage

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)
open Std.Time (PlainDate)

-- § 536
abbrev scopeSource := "hgb.536.1.1.carrier-and-performing-carrier-are-liable-under-this-subsection"
abbrev limitSource := "hgb.536.1.2.limitation-of-liability-stays-untouched"
abbrev euSource := "hgb.536.2.1.nr1.directly-applicable-eu-rules-displace-the-subsection"
abbrev treatySource := "hgb.536.2.1.nr2.directly-applicable-treaty-rules-displace-the-subsection"
abbrev nuclearSource := "hgb.536.2.2.nuclear-event-with-liable-operator-excludes-the-subsection"
-- § 537
abbrev carrierDefSource := "hgb.537.1.nr1.carrier-concludes-the-passenger-contract"
abbrev passengerASource := "hgb.537.1.nr2a.passenger-is-carried-under-the-contract"
abbrev passengerBSource := "hgb.537.1.nr2b.passenger-accompanies-vehicle-or-animals-with-consent"
abbrev luggageSource := "hgb.537.1.nr3.luggage-is-every-object-carried-except-live-animals"
abbrev cabinSource := "hgb.537.1.nr4.cabin-luggage-is-in-cabin-possession-or-vehicle"
abbrev eventSource := "hgb.537.1.nr5.shipping-incident-is-a-listed-event-or-a-defect"
abbrev defectSource := "hgb.537.1.nr6.defect-is-malfunction-failure-or-non-compliance-of-a-part-in-use"
abbrev defectASource := "hgb.537.1.nr6a.defect-in-abandoning-evacuation-or-embarkation-gear"
abbrev defectBSource := "hgb.537.1.nr6b.defect-in-propulsion-steering-mooring-anchoring-or-leak-sealing"
abbrev defectCSource := "hgb.537.1.nr6c.defect-in-launching-life-saving-appliances"
-- § 538
abbrev faultSource := "hgb.538.1.1.carrier-is-liable-for-death-or-injury-caused-by-his-fault"
abbrev presumedSource := "hgb.538.1.2.fault-is-presumed-for-shipping-incidents"
abbrev strictSource := "hgb.538.2.1.strict-liability-up-to-250000-units"
abbrev warSource := "hgb.538.2.2.nr1.hostilities-or-natural-event-free-the-carrier"
abbrev thirdSource := "hgb.538.2.2.nr2.intentional-act-of-a-third-party-frees-the-carrier"
abbrev boardSource := "hgb.538.3.1.nr1.carriage-covers-the-time-on-board"
abbrev waterSource := "hgb.538.3.1.nr2.carriage-covers-the-water-transfer-included-or-provided"
abbrev portSource := "hgb.538.3.2.time-in-port-facilities-is-not-covered"
-- § 539
abbrev luggageFaultSource := "hgb.539.1.1.carrier-is-liable-for-luggage-loss-or-damage-caused-by-his-fault"
abbrev luggagePresumedSource := "hgb.539.1.2.fault-is-presumed-for-cabin-luggage-incident-and-other-luggage"
abbrev delaySource := "hgb.539.2.1.carrier-is-liable-for-late-return-of-luggage"
abbrev labourSource := "hgb.539.2.2.labour-dispute-excludes-liability-for-delay"
abbrev valuablesSource := "hgb.539.3.1.no-liability-for-valuables-unless-deposited"
abbrev cabin1aSource := "hgb.539.4.1.nr1a.cabin-luggage-period-on-board"
abbrev cabin1bSource := "hgb.539.4.1.nr1b.cabin-luggage-period-water-transfer"
abbrev cabin1cSource := "hgb.539.4.1.nr1c.cabin-luggage-period-in-port-after-takeover"
abbrev otherPeriodSource := "hgb.539.4.1.nr2.other-luggage-from-takeover-to-return"
-- § 540
abbrev crewSource := "hgb.540.1.crew-fault-is-attributed-like-own-fault"
abbrev usedSource := "hgb.540.2.fault-of-other-persons-used-in-the-carriage-is-attributed"
-- § 541
abbrev personCapSource := "hgb.541.1.1.person-damage-capped-at-400000-units"
abbrev annuitySource := "hgb.541.1.2.capital-value-of-an-annuity-counts-towards-the-cap"
abbrev reducedWarSource := "hgb.541.2.1.nr1.war-or-unrest-reduces-the-cap-to-250000"
abbrev reducedSeizureSource := "hgb.541.2.1.nr2.seizure-or-restraint-reduces-the-cap-to-250000"
abbrev reducedMinesSource := "hgb.541.2.1.nr3.abandoned-mines-or-weapons-reduce-the-cap-to-250000"
abbrev reducedTerrorSource := "hgb.541.2.1.nr4.terrorist-attacks-reduce-the-cap-to-250000"
abbrev reducedExpropSource := "hgb.541.2.1.nr5.confiscation-or-expropriation-reduces-the-cap-to-250000"
abbrev shipCapSource := "hgb.541.3.1.ship-cap-of-340-million-replaces-the-per-passenger-cap-when-lower"
-- § 542
abbrev cabinCapSource := "hgb.542.1.cabin-luggage-capped-at-2250-units"
abbrev vehicleCapSource := "hgb.542.2.vehicle-capped-at-12700-units"
abbrev otherCapSource := "hgb.542.3.other-luggage-capped-at-3375-units"
abbrev deductibleSource := "hgb.542.4.1.deductible-may-be-agreed-unless-valuables-are-deposited"
abbrev deductibleMaxSource := "hgb.542.4.2.deductible-at-most-330-for-vehicles-and-149-for-luggage"
abbrev mobilitySource := "hgb.542.5.mobility-aids-are-replaced-at-value-or-repair-cost"
-- § 543, § 544
abbrev interestSource := "hgb.543.1.interest-and-costs-come-on-top-of-the-caps"
abbrev unitSource := "hgb.544.1.unit-is-the-special-drawing-right"
abbrev rateDaySource := "hgb.544.2.conversion-at-judgment-day-or-agreed-day"
abbrev rateMethodSource := "hgb.544.3.value-by-the-imf-method-of-that-day"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

/-- Gemeinsamer Rahmen: Fall bezeichnet, gepinnter HGB-Stand gilt. -/
def sc (subject : String) (pinned : Evidence) (source : String) : Guard := .all [
  .check "Der Fall ist bezeichnet" (!subject.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" pinned [source]]

/-! ### § 536: Anwendungsbereich -/

structure Scope where
  subject : String
  atTime : Moment
  bySea : Evidence := .unknown
  /-- Tod, Körperverletzung, Verlust, Beschädigung oder verspätete Aushändigung von Gepäck. -/
  damage : Evidence := .unknown
  carrier : Evidence := .unknown
  performing : Evidence := .unknown
  limitationRight : Evidence := .unknown
  /-- Eine unmittelbar anwendbare Regelung der Europäischen Union ist für den Schaden maßgeblich. -/
  euRule : Evidence := .unknown
  treatyRule : Evidence := .unknown
  nuclearEvent : Evidence := .unknown
  operatorLiable : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Scope.inScope (a : Scope) (s : String) : Guard := .all [
  sc a.subject a.pinnedVersionApplies s,
  .fact "Fahrgäste oder Gepäck werden über See befördert" a.bySea [s],
  .fact "Der Schaden entsteht durch Tod, Körperverletzung oder Gepäckverlust, -beschädigung oder verspätete Aushändigung" a.damage [s],
  .any [.fact "Der Haftende ist der Beförderer" a.carrier [s],
        .fact "Der Haftende ist der ausführende Beförderer" a.performing [s]]]

def Scope.nuclear (a : Scope) : Guard := .all [
  .fact "Der Schaden beruht auf einem nuklearen Ereignis einer Kernanlage" a.nuclearEvent [nuclearSource],
  .fact "Der Inhaber der Kernanlage haftet nach dem Pariser Übereinkommen oder dem Atomgesetz" a.operatorLiable [nuclearSource]]

def Scope.limitation (a : Scope) : Guard := .all [
  a.inScope limitSource,
  .fact "Ein Recht zur Haftungsbeschränkung nach §§ 611 bis 617 HGB oder §§ 4 bis 5n BinSchG besteht" a.limitationRight [limitSource]]

def Scope.eu (a : Scope) : Guard := .all [
  a.inScope euSource, .fact "Eine unmittelbar anwendbare Regelung der EU (etwa VO (EG) Nr. 392/2009) ist maßgeblich" a.euRule [euSource]]

def Scope.treaty (a : Scope) : Guard := .all [
  a.inScope treatySource, .fact "Eine unmittelbar anwendbare völkerrechtliche Regelung ist maßgeblich" a.treatyRule [treatySource]]

def Scope.nuclearExcluded (a : Scope) : Guard := .all [a.inScope nuclearSource, a.nuclear]

/-- Die Haftungsvorschriften des Unterabschnitts gelten für den Schaden. -/
def Scope.governs (a : Scope) : Guard := .all [
  a.inScope scopeSource,
  .deny (.fact "Eine unmittelbar anwendbare Regelung der EU ist maßgeblich" a.euRule [euSource]),
  .deny (.fact "Eine unmittelbar anwendbare völkerrechtliche Regelung ist maßgeblich" a.treatyRule [treatySource]),
  .deny a.nuclear]

def Scope.findings (a : Scope) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "in-scope" [scopeSource] "Beförderer und ausführender Beförderer haften nach diesem Unterabschnitt" (a.inScope scopeSource),
   b "limitation" [limitSource] "Das Recht auf Haftungsbeschränkung bleibt unberührt" a.limitation,
   b "eu" [euSource] "Eine unmittelbar anwendbare EU-Regelung verdrängt den Unterabschnitt" a.eu,
   b "treaty" [treatySource] "Eine unmittelbar anwendbare völkerrechtliche Regelung verdrängt den Unterabschnitt" a.treaty,
   b "nuclear" [nuclearSource] "Das nukleare Ereignis schließt die Haftungsvorschriften aus" a.nuclearExcluded,
   b "governs" [scopeSource] "Die Haftungsvorschriften gelten für den Schaden" a.governs]

/-! ### § 537: Begriffsbestimmungen -/

inductive Event where
  | wreck | capsizing | collision | stranding | explosionOrFire | defect | other
  deriving BEq, DecidableEq, Repr

/-- Zweck des Teils oder der Ausrüstung bei einem Mangel des Schiffes. -/
inductive Use where
  | evacuation | propulsion | lifesaving | other
  deriving BEq, DecidableEq, Repr

def Event.listed : Event → Bool
  | .wreck | .capsizing | .collision | .stranding | .explosionOrFire => true
  | _ => false

structure Terms where
  subject : String
  atTime : Moment
  concludesContract : Evidence := .unknown
  carriedUnderContract : Evidence := .unknown
  accompanies : Evidence := .unknown
  carrierConsent : Evidence := .unknown
  underFreightContract : Evidence := .unknown
  carriedObject : Evidence := .unknown
  liveAnimal : Evidence := .unknown
  inCabinOrPossession : Evidence := .unknown
  event : Event := .other
  malfunction : Evidence := .unknown
  use : Use := .other
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Terms.carrier (a : Terms) : Guard := .all [
  sc a.subject a.pinnedVersionApplies carrierDefSource,
  .fact "Die Person schließt einen Vertrag über die Beförderung eines Fahrgasts über See" a.concludesContract [carrierDefSource]]

def Terms.byContract (a : Terms) : Guard := .all [
  sc a.subject a.pinnedVersionApplies passengerASource,
  .fact "Die Person wird auf Grund eines Personenbeförderungsvertrags befördert" a.carriedUnderContract [passengerASource]]

def Terms.accompanying (a : Terms) : Guard := .all [
  sc a.subject a.pinnedVersionApplies passengerBSource,
  .fact "Die Person begleitet ein Fahrzeug oder lebende Tiere" a.accompanies [passengerBSource],
  .fact "Der Beförderer stimmt zu" a.carrierConsent [passengerBSource],
  .fact "Fahrzeug oder Tiere werden auf Grund eines Seefrachtvertrags befördert" a.underFreightContract [passengerBSource]]

def Terms.luggage (a : Terms) : Guard := .all [
  sc a.subject a.pinnedVersionApplies luggageSource,
  .fact "Der Gegenstand wird auf Grund eines Personenbeförderungsvertrags befördert" a.carriedObject [luggageSource],
  .deny (.fact "Der Gegenstand ist ein lebendes Tier" a.liveAnimal [luggageSource])]

def Terms.cabin (a : Terms) : Guard := .all [
  a.luggage, sc a.subject a.pinnedVersionApplies cabinSource,
  .fact "Der Fahrgast hat das Gepäck in der Kabine, sonst in seinem Besitz oder in oder auf seinem Fahrzeug" a.inCabinOrPossession [cabinSource]]

def Terms.defectVia (a : Terms) (u : Use) (s : String) : Guard := .all [
  sc a.subject a.pinnedVersionApplies s,
  .fact "Funktionsstörung, Versagen oder Nichteinhaltung von Sicherheitsvorschriften betrifft einen Teil des Schiffes oder der Ausrüstung" a.malfunction [s],
  .check "Der Teil wird für den Zweck der Vorschrift verwendet" (a.use == u)]

def Terms.defect (a : Terms) : Guard := .all [
  sc a.subject a.pinnedVersionApplies defectSource,
  .fact "Funktionsstörung, Versagen oder Nichteinhaltung von Sicherheitsvorschriften betrifft einen Teil des Schiffes oder der Ausrüstung" a.malfunction [defectSource],
  .check "Der Teil wird für einen der genannten Zwecke verwendet" (a.use != Use.other)]

def Terms.shipEvent (a : Terms) : Guard := .all [
  sc a.subject a.pinnedVersionApplies eventSource,
  .any [.check "Das Ereignis ist Schiffbruch, Kentern, Zusammenstoß, Strandung, Explosion oder Feuer" a.event.listed,
        .all [.check "Das Ereignis ist ein Mangel des Schiffes" (a.event == Event.defect), a.defect]]]

def Terms.defectA (a : Terms) : Guard := a.defectVia .evacuation defectASource
def Terms.defectB (a : Terms) : Guard := a.defectVia .propulsion defectBSource
def Terms.defectC (a : Terms) : Guard := a.defectVia .lifesaving defectCSource

def Terms.findings (a : Terms) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "carrier" [carrierDefSource] "Die Person ist Beförderer" a.carrier,
   b "passenger-contract" [passengerASource] "Die Person ist Fahrgast auf Grund des Vertrags" a.byContract,
   b "passenger-accompanying" [passengerBSource] "Die Person ist Fahrgast als Begleiter von Fahrzeug oder Tieren" a.accompanying,
   b "luggage" [luggageSource] "Der Gegenstand ist Gepäck" a.luggage,
   b "cabin" [cabinSource] "Das Gepäck ist Kabinengepäck" a.cabin,
   b "event" [eventSource] "Das Ereignis ist ein Schifffahrtsereignis" a.shipEvent,
   b "defect" [defectSource] "Es liegt ein Mangel des Schiffes vor" a.defect,
   b "defect-a" [defectASource] "Der Mangel betrifft Verlassen, Evakuierung oder Ein- und Ausschiffung" a.defectA,
   b "defect-b" [defectBSource] "Der Mangel betrifft Antrieb, Ruder, Führung, Festmachen, Ankern oder Lecksicherung" a.defectB,
   b "defect-c" [defectCSource] "Der Mangel betrifft das Aussetzen von Rettungsmitteln" a.defectC]

/-! ### § 538: Haftung für Personenschäden -/

structure Injury where
  subject : String
  atTime : Moment
  passenger : Evidence := .unknown
  shipEvent : Evidence := .unknown
  onBoard : Evidence := .unknown
  waterTransfer : Evidence := .unknown
  costsIncluded : Evidence := .unknown
  craftProvided : Evidence := .unknown
  inPortFacility : Evidence := .unknown
  /-- Das Verschulden des Beförderers (auch nach § 540) ist nachgewiesen. -/
  fault : Evidence := .unknown
  /-- Der Beförderer widerlegt die Verschuldensvermutung. -/
  exculpated : Evidence := .unknown
  hostilities : Evidence := .unknown
  thirdPartyIntent : Evidence := .unknown
  /-- Schaden in Rechnungseinheiten. -/
  damage : Nat := 0
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Injury.onBoardG (a : Injury) : Guard := .all [
  sc a.subject a.pinnedVersionApplies boardSource,
  .fact "Der Fahrgast befindet sich an Bord, auch beim Ein- und Ausschiffen" a.onBoard [boardSource]]

def Injury.waterG (a : Injury) : Guard := .all [
  sc a.subject a.pinnedVersionApplies waterSource,
  .fact "Der Fahrgast wird auf dem Wasserweg vom Land auf das Schiff oder umgekehrt befördert" a.waterTransfer [waterSource],
  .any [.fact "Die Kosten sind im Beförderungsentgelt inbegriffen" a.costsIncluded [waterSource],
        .fact "Der Beförderer hat das Wasserfahrzeug zur Verfügung gestellt" a.craftProvided [waterSource]]]

def Injury.portG (a : Injury) : Guard := .all [
  sc a.subject a.pinnedVersionApplies portSource,
  .fact "Der Fahrgast befindet sich in einer Hafenstation, auf einem Kai oder in einer Hafenanlage" a.inPortFacility [portSource]]

/-- Das Ereignis tritt während der Beförderung ein (Absatz 3). -/
def Injury.during (a : Injury) (s : String) : Guard := .all [
  sc a.subject a.pinnedVersionApplies s,
  .any [.fact "Der Fahrgast befindet sich an Bord" a.onBoard [s],
        .all [.fact "Der Fahrgast wird auf dem Wasserweg befördert" a.waterTransfer [s],
              .any [.fact "Die Kosten sind inbegriffen" a.costsIncluded [s], .fact "Das Wasserfahrzeug wird gestellt" a.craftProvided [s]]]],
  .deny (.fact "Der Fahrgast befindet sich in einer Hafenanlage" a.inPortFacility [s])]

def Injury.faultG (a : Injury) : Guard := .all [
  a.during faultSource, .fact "Die Person ist Fahrgast" a.passenger [faultSource],
  .fact "Das Ereignis beruht auf einem Verschulden des Beförderers" a.fault [faultSource]]

def Injury.presumedG (a : Injury) : Guard := .all [
  a.during presumedSource, .fact "Die Person ist Fahrgast" a.passenger [presumedSource],
  .fact "Das schadenverursachende Ereignis ist ein Schifffahrtsereignis" a.shipEvent [presumedSource],
  .deny (.fact "Der Beförderer widerlegt die Vermutung" a.exculpated [presumedSource])]

def Injury.liable (a : Injury) : Guard := .any [a.faultG, a.presumedG]

def Injury.strictG (a : Injury) : Guard := .all [
  a.during strictSource, .fact "Die Person ist Fahrgast" a.passenger [strictSource],
  .fact "Der Schaden entsteht auf Grund eines Schifffahrtsereignisses" a.shipEvent [strictSource],
  .deny (.fact "Feindseligkeit, Krieg, Aufstand oder unabwendbares Naturereignis" a.hostilities [warSource]),
  .deny (.fact "Vorsätzliche Handlung eines Dritten allein" a.thirdPartyIntent [thirdSource])]

/-- Ersatz ohne Verschulden: bis 250 000 Rechnungseinheiten. -/
def Injury.strictAmount (a : Injury) : Nat := if a.strictG.established then min a.damage 250000 else 0

def Injury.exemptG (a : Injury) (s : String) (e : Evidence) (label : String) : Guard := .all [
  a.during s, .fact "Das Ereignis ist ein Schifffahrtsereignis" a.shipEvent [s], .fact label e [s]]

def Injury.war (a : Injury) : Guard :=
  a.exemptG warSource a.hostilities "Feindseligkeiten, Krieg, Bürgerkrieg, Aufstand oder außergewöhnliches Naturereignis"

def Injury.third (a : Injury) : Guard :=
  a.exemptG thirdSource a.thirdPartyIntent "Das Ereignis wurde ausschließlich durch die Handlung eines Dritten in Verursachungsabsicht herbeigeführt"

def Injury.findings (a : Injury) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "fault" [faultSource] "Der Beförderer haftet für den Personenschaden bei nachgewiesenem Verschulden" a.faultG,
   b "presumed" [presumedSource] "Das Verschulden des Beförderers wird vermutet" a.presumedG,
   b "strict" [strictSource] "Der Beförderer haftet ohne Verschulden bis zu 250 000 Rechnungseinheiten" a.strictG,
   b "war" [warSource] "Feindseligkeit oder Naturereignis befreien den Beförderer von der Haftung ohne Verschulden"
     a.war,
   b "third" [thirdSource] "Die vorsätzliche Handlung eines Dritten befreit den Beförderer von der Haftung ohne Verschulden"
     a.third,
   b "board" [boardSource] "Die Beförderung umfasst die Zeit an Bord" a.onBoardG,
   b "water" [waterSource] "Die Beförderung umfasst die Überfahrt auf dem Wasserweg" a.waterG,
   b "port" [portSource] "Die Zeit in der Hafenanlage ist nicht erfasst" a.portG]

/-! ### § 539: Gepäck- und Verspätungsschäden -/

inductive Luggage where
  | cabin | other
  deriving BEq, DecidableEq, Repr

structure Baggage where
  subject : String
  atTime : Moment
  kind : Luggage := .other
  inVehicle : Evidence := .unknown
  /-- Verlust oder Beschädigung (nicht nur verspätete Aushändigung). -/
  lossOrDamage : Evidence := .unknown
  shipEvent : Evidence := .unknown
  onBoard : Evidence := .unknown
  waterTransfer : Evidence := .unknown
  costsIncluded : Evidence := .unknown
  craftProvided : Evidence := .unknown
  inPortFacility : Evidence := .unknown
  takenOver : Evidence := .unknown
  returned : Evidence := .unknown
  fault : Evidence := .unknown
  exculpated : Evidence := .unknown
  /-- Das Gepäck wurde nicht innerhalb angemessener Frist nach Ankunft ausgehändigt. -/
  late : Evidence := .unknown
  labourDispute : Evidence := .unknown
  valuable : Evidence := .unknown
  deposited : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Baggage.cabinKind (a : Baggage) (s : String) : Guard := .all [
  .check "Es handelt sich um Kabinengepäck außerhalb des Fahrzeugs" (a.kind == Luggage.cabin),
  .deny (.fact "Das Gepäck befindet sich in oder auf dem Fahrzeug" a.inVehicle [s])]

def Baggage.p1a (a : Baggage) : Guard := .all [
  sc a.subject a.pinnedVersionApplies cabin1aSource, a.cabinKind cabin1aSource,
  .fact "Das Kabinengepäck befindet sich an Bord, auch beim Ein- und Ausschiffen" a.onBoard [cabin1aSource]]

def Baggage.p1b (a : Baggage) : Guard := .all [
  sc a.subject a.pinnedVersionApplies cabin1bSource, a.cabinKind cabin1bSource,
  .fact "Das Kabinengepäck wird auf dem Wasserweg vom Land auf das Schiff oder umgekehrt befördert" a.waterTransfer [cabin1bSource],
  .any [.fact "Die Kosten sind im Beförderungspreis inbegriffen" a.costsIncluded [cabin1bSource],
        .fact "Das Wasserfahrzeug ist vom Beförderer zur Verfügung gestellt" a.craftProvided [cabin1bSource]]]

def Baggage.p1c (a : Baggage) : Guard := .all [
  sc a.subject a.pinnedVersionApplies cabin1cSource, a.cabinKind cabin1cSource,
  .fact "Der Fahrgast befindet sich in einer Hafenanlage" a.inPortFacility [cabin1cSource],
  .fact "Der Beförderer oder seine Leute haben das Kabinengepäck übernommen" a.takenOver [cabin1cSource],
  .deny (.fact "Das Gepäck ist dem Fahrgast wieder ausgehändigt" a.returned [cabin1cSource])]

def Baggage.p2 (a : Baggage) : Guard := .all [
  sc a.subject a.pinnedVersionApplies otherPeriodSource,
  .any [.check "Es handelt sich um anderes Gepäck" (a.kind == Luggage.other),
        .fact "Das Kabinengepäck befindet sich in oder auf dem Fahrzeug" a.inVehicle [otherPeriodSource]],
  .fact "Der Beförderer hat das Gepäck übernommen" a.takenOver [otherPeriodSource],
  .deny (.fact "Das Gepäck ist wieder ausgehändigt" a.returned [otherPeriodSource])]

def Baggage.during (a : Baggage) : Guard := .any [a.p1a, a.p1b, a.p1c, a.p2]

def Baggage.valuablesExcluded (a : Baggage) : Guard := .all [
  sc a.subject a.pinnedVersionApplies valuablesSource,
  .fact "Es handelt sich um Geld, Wertpapiere, Edelmetall, Schmuck, Kunstgegenstände oder andere Wertsachen" a.valuable [valuablesSource],
  .deny (.fact "Die Wertsachen sind zur sicheren Aufbewahrung hinterlegt" a.deposited [valuablesSource])]

def Baggage.faultG (a : Baggage) : Guard := .all [
  sc a.subject a.pinnedVersionApplies luggageFaultSource, a.during,
  .fact "Das Gepäck geht verloren oder wird beschädigt" a.lossOrDamage [luggageFaultSource],
  .fact "Das Ereignis beruht auf einem Verschulden des Beförderers" a.fault [luggageFaultSource],
  .deny a.valuablesExcluded]

def Baggage.presumedG (a : Baggage) : Guard := .all [
  sc a.subject a.pinnedVersionApplies luggagePresumedSource, a.during,
  .fact "Das Gepäck geht verloren oder wird beschädigt" a.lossOrDamage [luggagePresumedSource],
  .any [.all [.check "Es handelt sich um Kabinengepäck" (a.kind == Luggage.cabin),
              .fact "Schaden auf Grund eines Schifffahrtsereignisses" a.shipEvent [luggagePresumedSource]],
        .check "Es handelt sich um anderes Gepäck" (a.kind == Luggage.other)],
  .deny (.fact "Der Beförderer widerlegt die Vermutung" a.exculpated [luggagePresumedSource]),
  .deny a.valuablesExcluded]

def Baggage.delayG (a : Baggage) : Guard := .all [
  sc a.subject a.pinnedVersionApplies delaySource,
  .fact "Das Gepäck wird nicht innerhalb angemessener Frist nach Ankunft des Schiffes ausgehändigt" a.late [delaySource],
  .fact "Das Verschulden des Beförderers ist nachgewiesen" a.fault [delaySource],
  .deny (.fact "Die Verspätung beruht auf Arbeitsstreitigkeiten" a.labourDispute [delaySource]),
  .deny a.valuablesExcluded]

def Baggage.labourG (a : Baggage) : Guard := .all [
  sc a.subject a.pinnedVersionApplies labourSource,
  .fact "Das Gepäck wird nicht innerhalb angemessener Frist ausgehändigt" a.late [labourSource],
  .fact "Die Verspätung beruht auf Arbeitsstreitigkeiten" a.labourDispute [labourSource]]

def Baggage.findings (a : Baggage) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "fault" [luggageFaultSource] "Der Beförderer haftet für Verlust oder Beschädigung bei Verschulden" a.faultG,
   b "presumed" [luggagePresumedSource] "Das Verschulden des Beförderers wird vermutet" a.presumedG,
   b "delay" [delaySource] "Der Beförderer haftet für die verspätete Aushändigung des Gepäcks" a.delayG,
   b "labour" [labourSource] "Die Haftung für die Verspätung ist wegen Arbeitsstreitigkeiten ausgeschlossen" a.labourG,
   b "valuables" [valuablesSource] "Für nicht hinterlegte Wertsachen haftet der Beförderer nicht" a.valuablesExcluded,
   b "cabin-board" [cabin1aSource] "Die Beförderung des Kabinengepäcks umfasst die Zeit an Bord" a.p1a,
   b "cabin-water" [cabin1bSource] "Die Beförderung des Kabinengepäcks umfasst die Überfahrt" a.p1b,
   b "cabin-port" [cabin1cSource] "Die Beförderung umfasst das in der Hafenanlage übernommene Kabinengepäck" a.p1c,
   b "other-period" [otherPeriodSource] "Die Beförderung anderen Gepäcks reicht von der Übernahme bis zur Aushändigung" a.p2]

/-! ### § 540: Haftung für andere -/

structure Helper where
  subject : String
  atTime : Moment
  crewOrLeute : Evidence := .unknown
  actingInDuties : Evidence := .unknown
  otherUsed : Evidence := .unknown
  usedInCarriage : Evidence := .unknown
  helperFault : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Helper.crew (a : Helper) : Guard := .all [
  sc a.subject a.pinnedVersionApplies crewSource,
  .fact "Der Handelnde gehört zu den Leuten oder zur Schiffsbesatzung" a.crewOrLeute [crewSource],
  .fact "Er handelt in Ausübung seiner Verrichtungen" a.actingInDuties [crewSource],
  .fact "Ihn trifft ein Verschulden" a.helperFault [crewSource]]

def Helper.other (a : Helper) : Guard := .all [
  sc a.subject a.pinnedVersionApplies usedSource,
  .fact "Der Beförderer bedient sich der Person bei der Ausführung der Beförderung" a.otherUsed [usedSource],
  .fact "Die Person handelt bei der Ausführung der Beförderung" a.usedInCarriage [usedSource],
  .fact "Sie trifft ein Verschulden" a.helperFault [usedSource]]

def Helper.findings (a : Helper) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "crew" [crewSource] "Der Beförderer hat das Verschulden von Leuten und Besatzung wie eigenes zu vertreten" a.crew,
   b "other" [usedSource] "Der Beförderer hat das Verschulden anderer eingesetzter Personen wie eigenes zu vertreten" a.other]

/-! ### § 541: Höchstbetrag bei Personenschäden -/

inductive Circumstance where
  | none | war | seizure | mines | terror | expropriation
  deriving BEq, DecidableEq, Repr

structure PersonCap where
  subject : String
  atTime : Moment
  /-- Schaden und Kapitalwert einer Rente in Rechnungseinheiten. -/
  damage : Nat := 0
  annuityCapital : Nat := 0
  circumstance : Circumstance := .none
  passengers : Nat := 1
  /-- Der Betrag je Schiff lässt sich verhältnismäßig aufteilen. -/
  distributable : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def PersonCap.total (a : PersonCap) : Nat := a.damage + a.annuityCapital

def PersonCap.perPassenger (a : PersonCap) : Nat := if a.circumstance == Circumstance.none then 400000 else 250000

def PersonCap.payable (a : PersonCap) : Nat := min a.total a.perPassenger

/-- Absatz 3: 340 Millionen je Schiff, wenn niedriger als die Summe der Einzelbeträge und aufteilbar. -/
def PersonCap.shipApplies (a : PersonCap) : Bool :=
  a.circumstance != Circumstance.none && a.passengers > 1 && 340000000 < a.passengers * 250000

def PersonCap.eventCap (a : PersonCap) (split : Bool) : Nat :=
  if a.shipApplies && split then 340000000 else a.passengers * a.perPassenger

def PersonCap.base (a : PersonCap) (s : String) : Guard := sc a.subject a.pinnedVersionApplies s

def PersonCap.cap1 (a : PersonCap) : Guard := .all [
  a.base personCapSource, .check "Es liegt kein Umstand des Absatzes 2 vor" (a.circumstance == Circumstance.none)]

def PersonCap.annuity (a : PersonCap) : Guard := .all [
  a.base annuitySource, .check "Eine Rente ist als Entschädigung zu leisten" (a.annuityCapital > 0)]

def PersonCap.reduced (a : PersonCap) (s : String) (c : Circumstance) : Guard := .all [
  a.base s, .check "Der Tod oder die Körperverletzung beruht auf dem genannten Umstand" (a.circumstance == c)]

def PersonCap.ship (a : PersonCap) : Guard := .all [
  a.base shipCapSource,
  .check "Es liegt ein Umstand des Absatzes 2 vor" (a.circumstance != Circumstance.none),
  .check "Mehrere Fahrgäste sind betroffen" (a.passengers > 1),
  .check "340 Millionen Rechnungseinheiten sind niedriger als die Summe der Einzelbeträge" (340000000 < a.passengers * 250000),
  .fact "Der Betrag lässt sich verhältnismäßig aufteilen" a.distributable [shipCapSource]]

def PersonCap.findings (a : PersonCap) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "cap" [personCapSource] "Die Haftung ist auf 400 000 Rechnungseinheiten je Fahrgast und Schadensereignis beschränkt" a.cap1,
   b "annuity" [annuitySource] "Der Kapitalwert einer Rente zählt zum Höchstbetrag" a.annuity,
   b "war" [reducedWarSource] "Krieg oder Unruhen senken den Höchstbetrag auf 250 000" (a.reduced reducedWarSource .war),
   b "seizure" [reducedSeizureSource] "Beschlagnahme oder Festhalten senken den Höchstbetrag auf 250 000" (a.reduced reducedSeizureSource .seizure),
   b "mines" [reducedMinesSource] "Zurückgelassene Waffen senken den Höchstbetrag auf 250 000" (a.reduced reducedMinesSource .mines),
   b "terror" [reducedTerrorSource] "Terroranschläge senken den Höchstbetrag auf 250 000" (a.reduced reducedTerrorSource .terror),
   b "expropriation" [reducedExpropSource] "Einziehung oder Enteignung senken den Höchstbetrag auf 250 000" (a.reduced reducedExpropSource .expropriation),
   b "ship" [shipCapSource] "Der Betrag von 340 Millionen je Schiff tritt an die Stelle der Einzelbeträge" a.ship]

/-! ### § 542: Höchstbeträge bei Gepäck und Verspätung -/

inductive Item where
  | cabin | vehicle | other | mobility
  deriving BEq, DecidableEq, Repr

structure LuggageCap where
  subject : String
  atTime : Moment
  item : Item := .cabin
  /-- Schaden bzw. Wiederbeschaffungswert oder Reparaturkosten in Rechnungseinheiten. -/
  damage : Nat := 0
  deductibleAgreed : Evidence := .unknown
  deductible : Nat := 0
  valuablesDeposited : Evidence := .unknown
  mobilityPassenger : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def LuggageCap.limit : Item → Nat
  | .cabin => 2250 | .vehicle => 12700 | .other => 3375 | .mobility => 0

def LuggageCap.deductibleMax (a : LuggageCap) : Nat := if a.item == Item.vehicle then 330 else 149

def LuggageCap.deductibleValid (a : LuggageCap) : Bool :=
  a.deductibleAgreed == .yes && a.valuablesDeposited != .yes && a.deductible ≤ a.deductibleMax

/-- Eine zulässig vereinbarte Selbstbeteiligung mindert den Schaden vor Anwendung des Höchstbetrags. -/
def LuggageCap.payable (a : LuggageCap) : Nat :=
  if a.item == Item.mobility then a.damage
  else min (a.damage - (if a.deductibleValid then a.deductible else 0)) (LuggageCap.limit a.item)

def LuggageCap.itemG (a : LuggageCap) (s : String) (i : Item) (label : String) : Guard := .all [
  sc a.subject a.pinnedVersionApplies s, .check label (a.item == i)]

def LuggageCap.agreement (a : LuggageCap) : Guard := .all [
  sc a.subject a.pinnedVersionApplies deductibleSource,
  .fact "Beförderer und Fahrgast vereinbaren einen Selbstbehalt" a.deductibleAgreed [deductibleSource],
  .deny (.fact "Die Wertsachen sind beim Beförderer hinterlegt" a.valuablesDeposited [deductibleSource])]

def LuggageCap.maxG (a : LuggageCap) : Guard := .all [
  sc a.subject a.pinnedVersionApplies deductibleMaxSource, a.agreement,
  .check "Der Selbstbehalt übersteigt 330 (Fahrzeug) beziehungsweise 149 (Gepäck) Rechnungseinheiten nicht" (a.deductible ≤ a.deductibleMax)]

def LuggageCap.mobilityG (a : LuggageCap) : Guard := .all [
  a.itemG mobilitySource .mobility "Es geht um Mobilitätshilfen oder Spezialausrüstung",
  .fact "Der Fahrgast hat eingeschränkte Mobilität" a.mobilityPassenger [mobilitySource]]

def LuggageCap.findings (a : LuggageCap) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "cabin" [cabinCapSource] "Kabinengepäck ist auf 2 250 Rechnungseinheiten beschränkt" (a.itemG cabinCapSource .cabin "Es geht um Kabinengepäck"),
   b "vehicle" [vehicleCapSource] "Fahrzeuge sind auf 12 700 Rechnungseinheiten beschränkt" (a.itemG vehicleCapSource .vehicle "Es geht um ein Fahrzeug samt Gepäck darin"),
   b "other" [otherCapSource] "Anderes Gepäck ist auf 3 375 Rechnungseinheiten beschränkt" (a.itemG otherCapSource .other "Es geht um anderes Gepäck"),
   b "deductible" [deductibleSource] "Ein Selbstbehalt kann vereinbart werden" a.agreement,
   b "deductible-max" [deductibleMaxSource] "Der Selbstbehalt hält die Höchstgrenze ein" a.maxG,
   b "mobility" [mobilitySource] "Mobilitätshilfen sind zum Wiederbeschaffungswert oder zu den Reparaturkosten zu ersetzen" a.mobilityG]

/-! ### §§ 543, 544: Zinsen, Verfahrenskosten, Rechnungseinheit -/

structure Extras where
  subject : String
  atTime : Moment
  capped : Nat := 0
  interest : Nat := 0
  procedure : Nat := 0
  /-- Rechnungseinheiten (Sonderziehungsrechte), Kurs in Cent je Einheit am Kurstag. -/
  units : Nat := 0
  rateCents : Nat := 0
  rateDay : Nat := 0
  judgmentDay : Nat := 0
  agreedDay : Option Nat := none
  unitIsSdr : Evidence := .unknown
  imfMethod : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Extras.total (a : Extras) : Nat := a.capped + a.interest + a.procedure

def Extras.conversionDay (a : Extras) : Nat := a.agreedDay.getD a.judgmentDay

def Extras.cents (a : Extras) : Nat := a.units * a.rateCents

def Extras.extra (a : Extras) : Guard := .all [
  sc a.subject a.pinnedVersionApplies interestSource,
  .check "Zinsen oder Verfahrenskosten sind angefallen" (a.interest + a.procedure > 0)]

def Extras.unit (a : Extras) : Guard := .all [
  sc a.subject a.pinnedVersionApplies unitSource,
  .fact "Die Rechnungseinheit ist das Sonderziehungsrecht des Internationalen Währungsfonds" a.unitIsSdr [unitSource]]

def Extras.day (a : Extras) : Guard := .all [
  sc a.subject a.pinnedVersionApplies rateDaySource,
  .check "Der Kurs gilt am Tag des Urteils oder am vereinbarten Tag" (a.rateDay == a.conversionDay)]

def Extras.method (a : Extras) : Guard := .all [
  sc a.subject a.pinnedVersionApplies rateMethodSource,
  .fact "Der Wert wird nach der Methode des Internationalen Währungsfonds an diesem Tag ermittelt" a.imfMethod [rateMethodSource]]

def Extras.findings (a : Extras) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "extra" [interestSource] "Zinsen und Verfahrenskosten sind über die Höchstbeträge hinaus zu erstatten" a.extra,
   b "unit" [unitSource] "Die Rechnungseinheit ist das Sonderziehungsrecht" a.unit,
   b "day" [rateDaySource] "Umgerechnet wird am Urteilstag oder am vereinbarten Tag" a.day,
   b "method" [rateMethodSource] "Der Kurs folgt der Methode des Internationalen Währungsfonds" a.method]

/-! ### Beispiele und Nachweise -/

namespace Examples

def evaluation : Moment := ⟨date("2026-12-10"), 0⟩

def scope : Scope :=
  { subject := "Fahrgast der Fähre Kiel–Oslo", atTime := evaluation, bySea := .yes, damage := .yes, carrier := .yes, performing := .no,
    limitationRight := .yes, euRule := .no, treatyRule := .no, nuclearEvent := .no, operatorLiable := .no, pinnedVersionApplies := .yes }

def terms : Terms :=
  { subject := "Fahrgast mit Koffer auf der Fähre", atTime := evaluation, concludesContract := .yes, carriedUnderContract := .yes,
    accompanies := .no, carrierConsent := .no, underFreightContract := .no, carriedObject := .yes, liveAnimal := .no,
    inCabinOrPossession := .yes, event := .collision, malfunction := .no, use := .other, pinnedVersionApplies := .yes }

def injury : Injury :=
  { subject := "Sturz bei Kollision an Bord", atTime := evaluation, passenger := .yes, shipEvent := .yes, onBoard := .yes,
    waterTransfer := .no, costsIncluded := .no, craftProvided := .no, inPortFacility := .no, fault := .unknown, exculpated := .no,
    hostilities := .no, thirdPartyIntent := .no, damage := 300000, pinnedVersionApplies := .yes }

def baggage : Baggage :=
  { subject := "Koffer in der Kabine", atTime := evaluation, kind := .cabin, inVehicle := .no, lossOrDamage := .yes, shipEvent := .yes,
    onBoard := .yes, waterTransfer := .no, costsIncluded := .no, craftProvided := .no, inPortFacility := .no, takenOver := .no,
    returned := .no, fault := .unknown, exculpated := .no, late := .no, labourDispute := .no, valuable := .no, deposited := .no,
    pinnedVersionApplies := .yes }

def helper : Helper :=
  { subject := "Steward verschüttet Brennstoff", atTime := evaluation, crewOrLeute := .yes, actingInDuties := .yes, otherUsed := .no,
    usedInCarriage := .no, helperFault := .yes, pinnedVersionApplies := .yes }

def personCap : PersonCap :=
  { subject := "Körperverletzung eines Fahrgasts", atTime := evaluation, damage := 300000, annuityCapital := 150000, circumstance := .none,
    passengers := 1, distributable := .yes, pinnedVersionApplies := .yes }

def luggageCap : LuggageCap :=
  { subject := "Beschädigter Koffer", atTime := evaluation, item := .cabin, damage := 3000, deductibleAgreed := .yes, deductible := 100,
    valuablesDeposited := .no, mobilityPassenger := .no, pinnedVersionApplies := .yes }

def extras : Extras :=
  { subject := "Urteil auf Ersatz", atTime := evaluation, capped := 400000, interest := 12000, procedure := 8000, units := 400000,
    rateCents := 120, rateDay := 5, judgmentDay := 5, agreedDay := none, unitIsSdr := .yes, imfMethod := .yes, pinnedVersionApplies := .yes }

theorem scope_governs_unless_eu_treaty_or_nuclear_rules_displace_it_and_limitation_stays :
    scope.governs.established ∧ scope.limitation.established ∧ !scope.eu.established ∧ !scope.treaty.established ∧
    !scope.nuclearExcluded.established ∧
    ({ scope with euRule := .yes } : Scope).eu.established ∧ !({ scope with euRule := .yes } : Scope).governs.established ∧
    ({ scope with treatyRule := .yes } : Scope).treaty.established ∧ !({ scope with treatyRule := .yes } : Scope).governs.established ∧
    ({ scope with nuclearEvent := .yes, operatorLiable := .yes } : Scope).nuclearExcluded.established ∧
    !({ scope with nuclearEvent := .yes, operatorLiable := .yes } : Scope).governs.established ∧
    ({ scope with nuclearEvent := .yes, operatorLiable := .no } : Scope).governs.established ∧
    ({ scope with carrier := .no, performing := .yes } : Scope).governs.established ∧
    !({ scope with carrier := .no, performing := .no } : Scope).governs.established ∧
    !({ scope with bySea := .no } : Scope).governs.established ∧
    !({ scope with limitationRight := .no } : Scope).limitation.established := by
  decide +kernel

theorem the_definitions_cover_passengers_luggage_shipping_incidents_and_defects :
    terms.carrier.established ∧ terms.byContract.established ∧ !terms.accompanying.established ∧
    ({ terms with carriedUnderContract := .no, accompanies := .yes, carrierConsent := .yes, underFreightContract := .yes } : Terms).accompanying.established ∧
    !({ terms with accompanies := .yes, carrierConsent := .no, underFreightContract := .yes } : Terms).accompanying.established ∧
    terms.luggage.established ∧ !({ terms with liveAnimal := .yes } : Terms).luggage.established ∧
    terms.cabin.established ∧ !({ terms with inCabinOrPossession := .no } : Terms).cabin.established ∧
    terms.shipEvent.established ∧ !({ terms with event := .other } : Terms).shipEvent.established ∧
    ({ terms with event := .defect, malfunction := .yes, use := .propulsion } : Terms).shipEvent.established ∧
    !({ terms with event := .defect, malfunction := .yes, use := .other } : Terms).shipEvent.established ∧
    !({ terms with event := .defect, malfunction := .no, use := .propulsion } : Terms).shipEvent.established ∧
    ({ terms with malfunction := .yes, use := .evacuation } : Terms).defectA.established ∧
    !({ terms with malfunction := .yes, use := .evacuation } : Terms).defectB.established ∧
    ({ terms with malfunction := .yes, use := .lifesaving } : Terms).defectC.established ∧
    ({ terms with malfunction := .yes, use := .propulsion } : Terms).defect.established ∧
    !({ terms with malfunction := .yes, use := .other } : Terms).defect.established := by
  decide +kernel

theorem fault_is_presumed_for_shipping_incidents_and_strict_liability_is_capped_and_excused_by_war_or_third_parties :
    injury.presumedG.established ∧ injury.liable.established ∧ !injury.faultG.established ∧
    !({ injury with exculpated := .yes } : Injury).liable.established ∧
    ({ injury with exculpated := .yes, fault := .yes } : Injury).liable.established ∧
    !({ injury with shipEvent := .no } : Injury).liable.established ∧
    ({ injury with shipEvent := .no, fault := .yes } : Injury).faultG.established ∧
    injury.strictG.established ∧ injury.strictAmount = 250000 ∧
    ({ injury with damage := 100000 } : Injury).strictAmount = 100000 ∧
    ({ injury with hostilities := .yes } : Injury).strictAmount = 0 ∧
    ({ injury with hostilities := .yes } : Injury).war.established ∧
    ({ injury with thirdPartyIntent := .yes } : Injury).strictAmount = 0 ∧
    ({ injury with thirdPartyIntent := .yes } : Injury).third.established ∧
    !({ injury with shipEvent := .no } : Injury).strictG.established ∧
    injury.onBoardG.established ∧ !injury.waterG.established ∧
    ({ injury with onBoard := .no, waterTransfer := .yes, costsIncluded := .yes } : Injury).waterG.established ∧
    ({ injury with onBoard := .no, waterTransfer := .yes, craftProvided := .yes } : Injury).liable.established ∧
    !({ injury with onBoard := .no, waterTransfer := .yes } : Injury).liable.established ∧
    ({ injury with onBoard := .no, inPortFacility := .yes } : Injury).portG.established ∧
    !({ injury with onBoard := .no, inPortFacility := .yes } : Injury).liable.established := by
  decide +kernel

theorem luggage_fault_is_presumed_for_cabin_incidents_and_other_luggage_but_not_for_valuables_or_labour_delays_and_helper_fault_is_attributed :
    baggage.presumedG.established ∧ !baggage.faultG.established ∧ baggage.p1a.established ∧
    ({ baggage with fault := .yes } : Baggage).faultG.established ∧
    !({ baggage with shipEvent := .no } : Baggage).presumedG.established ∧
    ({ baggage with kind := .other, shipEvent := .no, onBoard := .no, takenOver := .yes } : Baggage).presumedG.established ∧
    !({ baggage with kind := .other, shipEvent := .no, onBoard := .no, takenOver := .yes, returned := .yes } : Baggage).presumedG.established ∧
    ({ baggage with kind := .cabin, inVehicle := .yes, onBoard := .no, takenOver := .yes } : Baggage).p2.established ∧
    ({ baggage with onBoard := .no, inPortFacility := .yes, takenOver := .yes } : Baggage).p1c.established ∧
    !({ baggage with onBoard := .no, inPortFacility := .yes, takenOver := .no } : Baggage).during.established ∧
    ({ baggage with onBoard := .no, waterTransfer := .yes, craftProvided := .yes } : Baggage).p1b.established ∧
    !({ baggage with valuable := .yes } : Baggage).presumedG.established ∧
    ({ baggage with valuable := .yes } : Baggage).valuablesExcluded.established ∧
    !({ baggage with valuable := .yes, deposited := .yes } : Baggage).valuablesExcluded.established ∧
    ({ baggage with valuable := .yes, deposited := .yes } : Baggage).presumedG.established ∧
    ({ baggage with lossOrDamage := .no, late := .yes, fault := .yes } : Baggage).delayG.established ∧
    !({ baggage with lossOrDamage := .no, late := .yes, fault := .yes, labourDispute := .yes } : Baggage).delayG.established ∧
    ({ baggage with late := .yes, labourDispute := .yes } : Baggage).labourG.established ∧
    helper.crew.established ∧ !helper.other.established ∧
    ({ helper with crewOrLeute := .no, otherUsed := .yes, usedInCarriage := .yes } : Helper).other.established ∧
    !({ helper with actingInDuties := .no } : Helper).crew.established ∧
    !({ helper with helperFault := .no } : Helper).crew.established := by
  decide +kernel

theorem person_caps_are_400000_or_250000_with_annuity_and_a_ship_cap_only_above_1360_passengers :
    personCap.total = 450000 ∧ personCap.payable = 400000 ∧ personCap.cap1.established ∧ personCap.annuity.established ∧
    !({ personCap with annuityCapital := 0 } : PersonCap).annuity.established ∧
    ({ personCap with circumstance := .terror } : PersonCap).payable = 250000 ∧
    !({ personCap with circumstance := .terror } : PersonCap).cap1.established ∧
    (({ personCap with circumstance := .war } : PersonCap).reduced reducedWarSource .war).established ∧
    !(({ personCap with circumstance := .war } : PersonCap).reduced reducedTerrorSource .terror).established ∧
    ({ personCap with circumstance := .terror, passengers := 1361 } : PersonCap).ship.established ∧
    ({ personCap with circumstance := .terror, passengers := 1361 } : PersonCap).eventCap true = 340000000 ∧
    !({ personCap with circumstance := .terror, passengers := 1360 } : PersonCap).ship.established ∧
    ({ personCap with circumstance := .terror, passengers := 1360 } : PersonCap).eventCap true = 340000000 ∧
    ({ personCap with circumstance := .terror, passengers := 1361 } : PersonCap).eventCap false = 340250000 ∧
    !({ personCap with circumstance := .none, passengers := 2000, distributable := .yes } : PersonCap).ship.established ∧
    !({ personCap with circumstance := .terror, passengers := 2000, distributable := .no } : PersonCap).ship.established := by
  decide +kernel

theorem luggage_caps_deductibles_mobility_aids_interest_and_the_conversion_day_follow_the_text :
    luggageCap.payable = 2250 ∧ ({ luggageCap with damage := 1000 } : LuggageCap).payable = 900 ∧
    ({ luggageCap with deductible := 200 } : LuggageCap).payable = 2250 ∧
    !({ luggageCap with deductible := 200 } : LuggageCap).maxG.established ∧ luggageCap.maxG.established ∧
    !({ luggageCap with valuablesDeposited := .yes } : LuggageCap).deductibleValid ∧
    ({ luggageCap with item := .vehicle, damage := 20000, deductible := 330 } : LuggageCap).payable = 12700 ∧
    ({ luggageCap with item := .vehicle, damage := 20000, deductible := 330 } : LuggageCap).maxG.established ∧
    !({ luggageCap with item := .vehicle, damage := 20000, deductible := 331 } : LuggageCap).maxG.established ∧
    ({ luggageCap with item := .other, damage := 5000, deductible := 0 } : LuggageCap).payable = 3375 ∧
    ({ luggageCap with item := .mobility, damage := 30000, mobilityPassenger := .yes } : LuggageCap).payable = 30000 ∧
    ({ luggageCap with item := .mobility, mobilityPassenger := .yes } : LuggageCap).mobilityG.established ∧
    !({ luggageCap with item := .mobility, mobilityPassenger := .no } : LuggageCap).mobilityG.established ∧
    extras.total = 420000 ∧ extras.extra.established ∧ !({ extras with interest := 0, procedure := 0 } : Extras).extra.established ∧
    extras.cents = 48000000 ∧ extras.day.established ∧ extras.unit.established ∧ extras.method.established ∧
    !({ extras with rateDay := 4 } : Extras).day.established ∧
    ({ extras with rateDay := 4, agreedDay := some 4 } : Extras).day.established ∧
    !({ extras with rateDay := 5, agreedDay := some 4 } : Extras).day.established := by
  decide +kernel

private def mk (id description : String) (a : Moment) (fs : List (Branch String)) : PackageCase :=
  ⟨"hgb-sea-passenger-" ++ id, description, fs, a.tick?, [],
    ["Tatsachen, Verschulden, Vermutungswiderlegung, Zuordnung zu Umständen und Fristen werden als Belege eingegeben; Beträge sind ganze Rechnungseinheiten, der Kurs ist in Cent je Einheit eingegeben."]⟩

def cases : List PackageCase := [
  mk "scope" "Die Haftungsvorschriften gelten für den Fahrgast der Fähre; das Recht auf Haftungsbeschränkung besteht." evaluation scope.findings,
  mk "scope-eu" "Die Verordnung (EG) Nr. 392/2009 ist unmittelbar maßgeblich und verdrängt den Unterabschnitt." evaluation ({ scope with euRule := .yes } : Scope).findings,
  mk "scope-treaty" "Ein Übereinkommen ist unmittelbar maßgeblich; der ausführende Beförderer haftet."
    evaluation ({ scope with treatyRule := .yes, carrier := .no, performing := .yes } : Scope).findings,
  mk "scope-nuclear" "Der Schaden beruht auf einem nuklearen Ereignis, der Inhaber der Kernanlage haftet."
    evaluation ({ scope with nuclearEvent := .yes, operatorLiable := .yes, limitationRight := .no } : Scope).findings,
  mk "terms" "Fahrgast mit Kabinenkoffer bei einer Kollision." evaluation terms.findings,
  mk "terms-accompanying" "Begleiter eines Fahrzeugs im Seefrachtvertrag; lebendes Tier ist kein Gepäck; Mangel am Antrieb."
    evaluation ({ terms with carriedUnderContract := .no, accompanies := .yes, carrierConsent := .yes, underFreightContract := .yes, liveAnimal := .yes, event := .defect, malfunction := .yes, use := .propulsion } : Terms).findings,
  mk "terms-evacuation" "Mangel an der Evakuierungsausrüstung."
    evaluation ({ terms with event := .defect, malfunction := .yes, use := .evacuation } : Terms).findings,
  mk "terms-lifesaving" "Mangel beim Aussetzen von Rettungsmitteln."
    evaluation ({ terms with event := .defect, malfunction := .yes, use := .lifesaving } : Terms).findings,
  mk "terms-other" "Der Mangel dient keinem der genannten Zwecke; das Ereignis ist kein Schifffahrtsereignis."
    evaluation ({ terms with event := .defect, malfunction := .yes, use := .other, concludesContract := .no, carriedUnderContract := .no } : Terms).findings,
  mk "injury" "Schifffahrtsereignis an Bord: Verschulden wird vermutet, Haftung ohne Verschulden bis 250 000." evaluation injury.findings,
  mk "injury-fault" "Kein Schifffahrtsereignis, aber nachgewiesenes Verschulden an Bord."
    evaluation ({ injury with shipEvent := .no, fault := .yes } : Injury).findings,
  mk "injury-war" "Feindseligkeiten befreien von der Haftung ohne Verschulden; die Überfahrt im bereitgestellten Boot gehört zur Beförderung."
    evaluation ({ injury with hostilities := .yes, onBoard := .no, waterTransfer := .yes, craftProvided := .yes } : Injury).findings,
  mk "injury-third" "Ein Dritter hat das Ereignis vorsätzlich verursacht; Überfahrt im Beförderungspreis inbegriffen."
    evaluation ({ injury with thirdPartyIntent := .yes, onBoard := .no, waterTransfer := .yes, costsIncluded := .yes } : Injury).findings,
  mk "injury-port" "Der Fahrgast befindet sich in der Hafenanlage; die Beförderung ist nicht berührt."
    evaluation ({ injury with onBoard := .no, inPortFacility := .yes } : Injury).findings,
  mk "baggage" "Kabinenkoffer geht bei einem Schifffahrtsereignis an Bord verloren; Verschulden wird vermutet." evaluation baggage.findings,
  mk "baggage-fault" "Nachgewiesenes Verschulden; der Koffer liegt im Fahrzeug und ist übernommen."
    evaluation ({ baggage with fault := .yes, inVehicle := .yes, onBoard := .no, takenOver := .yes } : Baggage).findings,
  mk "baggage-port" "Kabinenkoffer wird in der Hafenanlage übernommen und nicht zurückgegeben; Überfahrt im bereitgestellten Boot."
    evaluation ({ baggage with onBoard := .no, inPortFacility := .yes, takenOver := .yes, waterTransfer := .yes, craftProvided := .yes } : Baggage).findings,
  mk "baggage-other" "Anderes Gepäck wird übernommen und beschädigt; Vermutung ohne Schifffahrtsereignis."
    evaluation ({ baggage with kind := .other, shipEvent := .no, onBoard := .no, takenOver := .yes } : Baggage).findings,
  mk "baggage-delay" "Verspätete Aushändigung mit Verschulden; keine Arbeitsstreitigkeit."
    evaluation ({ baggage with lossOrDamage := .no, late := .yes, fault := .yes, onBoard := .no, takenOver := .yes } : Baggage).findings,
  mk "baggage-labour" "Verspätung wegen Arbeitsstreitigkeiten; nicht hinterlegte Wertsachen."
    evaluation ({ baggage with lossOrDamage := .no, late := .yes, fault := .yes, labourDispute := .yes, valuable := .yes, deposited := .no } : Baggage).findings,
  mk "helper" "Ein Steward der Besatzung handelt schuldhaft in Ausübung seiner Verrichtungen." evaluation helper.findings,
  mk "helper-other" "Ein Subunternehmer führt die Beförderung schuldhaft aus."
    evaluation ({ helper with crewOrLeute := .no, otherUsed := .yes, usedInCarriage := .yes } : Helper).findings,
  mk "cap" "Schaden samt Rentenkapitalwert übersteigt 400 000; der Betrag ist gedeckelt." evaluation personCap.findings,
  mk "cap-war" "Krieg: Höchstbetrag 250 000." evaluation ({ personCap with circumstance := .war } : PersonCap).findings,
  mk "cap-seizure" "Beschlagnahme: Höchstbetrag 250 000." evaluation ({ personCap with circumstance := .seizure } : PersonCap).findings,
  mk "cap-mines" "Zurückgelassene Minen: Höchstbetrag 250 000." evaluation ({ personCap with circumstance := .mines } : PersonCap).findings,
  mk "cap-terror" "Terroranschlag bei 1 361 Fahrgästen: Schiffshöchstbetrag von 340 Millionen."
    evaluation ({ personCap with circumstance := .terror, passengers := 1361 } : PersonCap).findings,
  mk "cap-expropriation" "Enteignung: Höchstbetrag 250 000." evaluation ({ personCap with circumstance := .expropriation } : PersonCap).findings,
  mk "luggage-cap" "Kabinengepäck mit Selbstbehalt von 100." evaluation luggageCap.findings,
  mk "luggage-cap-vehicle" "Fahrzeugschaden mit Selbstbehalt von 330."
    evaluation ({ luggageCap with item := .vehicle, damage := 20000, deductible := 330 } : LuggageCap).findings,
  mk "luggage-cap-other" "Anderes Gepäck; Selbstbehalt zu hoch und Wertsachen hinterlegt."
    evaluation ({ luggageCap with item := .other, damage := 5000, deductible := 200, valuablesDeposited := .yes } : LuggageCap).findings,
  mk "luggage-cap-mobility" "Rollstuhl eines Fahrgasts mit eingeschränkter Mobilität wird ersetzt."
    evaluation ({ luggageCap with item := .mobility, damage := 30000, mobilityPassenger := .yes } : LuggageCap).findings,
  mk "extras" "Zinsen und Verfahrenskosten kommen hinzu; Umrechnung am Urteilstag." evaluation extras.findings,
  mk "extras-agreed" "Keine Zinsen; der Kurs gilt nicht am vereinbarten Tag; Methode nicht festgestellt."
    evaluation ({ extras with interest := 0, procedure := 0, agreedDay := some 4, imfMethod := .no, unitIsSdr := .no } : Extras).findings
]

end Examples

def package : Package :=
  ⟨"sea-passenger-carriage", "Personenbeförderungsvertrag im Seehandel nach §§ 536–544 HGB", Examples.cases⟩

end GermanLegalLean.HGB.SeaPassengerCarriage
