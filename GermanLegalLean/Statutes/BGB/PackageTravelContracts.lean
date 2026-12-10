import GermanLegalLean.Statutes.BGB.ConsumerContractScope
import GermanLegalLean.Statutes.BGB.Obligations

namespace GermanLegalLean.BGB.PackageTravelContracts

open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev supplySource := "bgb.651a.1.1.organiser-owes-package-travel"
abbrev priceSource := "bgb.651a.1.2.traveller-owes-agreed-price"
abbrev bundleSource := "bgb.651a.2.1.two-different-travel-service-types-for-same-trip"
abbrev wishSource := "bgb.651a.2.2.1.combination-at-traveller-request-or-selection"
abbrev laterChoiceSource := "bgb.651a.2.2.2.selection-right-after-contract"
abbrev transportSource := "bgb.651a.3.1.1.passenger-transport"
abbrev accommodationSource := "bgb.651a.3.1.2.non-residential-accommodation"
abbrev carSource := "bgb.651a.3.1.3a.rental-of-qualifying-four-wheel-motor-vehicles"
abbrev motorcycleSource := "bgb.651a.3.1.3b.rental-of-licence-class-a-motorcycles"
abbrev tourismSource := "bgb.651a.3.1.4.other-tourist-service"
abbrev componentSource := "bgb.651a.3.2.intrinsic-component-excluded"
abbrev minorSource := "bgb.651a.4.1.1.non-essential-minor-tourist-services"
abbrev lateSource := "bgb.651a.4.1.2.tourist-services-selected-and-agreed-after-main-performance-start"
abbrev fractionSource := "bgb.651a.4.2.less-than-twenty-five-percent"
abbrev occasionalSource := "bgb.651a.5.1.occasional-non-profit-limited-group"
abbrev dayTripSource := "bgb.651a.5.2.under-twenty-four-hours-no-overnight-price-at-most-five-hundred"
abbrev businessSource := "bgb.651a.5.3.business-travel-under-general-agreement"

def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
def gap (source label : String) : Guard := fact source label .unknown

structure Trip where
  id : String
  traveller : String
  asOf : Tick
  sourceAppliesToThisTrip : Evidence := .unknown
  deriving Repr

def Trip.inScope (t : Trip) (source : String) : Guard := .all [
  .check "Reise und Reisender sind bestimmt" (!t.id.isEmpty && !t.traveller.isEmpty),
  fact source "Gepinnter Normstand ist für diese Reise und den geprüften Zeitraum anwendbar" t.sourceAppliesToThisTrip]

inductive ServiceType where
  | transport | accommodation | rental | tourism
  deriving BEq, DecidableEq, Repr

def ServiceType.label : ServiceType → String
  | .transport => "Personenbeförderung"
  | .accommodation => "Beherbergung"
  | .rental => "Fahrzeugvermietung"
  | .tourism => "sonstige touristische Leistung"

inductive RentalVehicle where
  | fourWheel (underCitedEGVehicleApproval : Evidence)
  | motorcycle (subjectToLicenceClassA : Evidence)
  | other | unknown | disputed
  deriving Repr

def RentalVehicle.qualifies : RentalVehicle → Guard
  | .fourWheel e => fact carSource "Vierrädriges Kraftfahrzeug nach dem bezeichneten § 3 Abs. 1 EG-FGV" e
  | .motorcycle e => fact motorcycleSource "Kraftrad der Fahrerlaubnisklasse A nach § 6 Abs. 1 FeV" e
  | .other => fact carSource "Fahrzeug fällt unter die in Nummer 3 bezeichnete Vermietung" .no
  | .unknown => gap carSource "Rechtliche Fahrzeugklasse der vermieteten Sache"
  | .disputed => fact motorcycleSource "Rechtliche Fahrzeugklasse ist streitig" .disputed

inductive ServiceKind where
  | passengerTransport
  | accommodation (servesResidentialPurposes : Evidence)
  | rental (vehicle : RentalVehicle)
  | touristOther (isTouristServiceAndNotTypeOneToThree : Evidence)
  | other | unknown | disputed
  deriving Repr

def ServiceKind.hasType (k : ServiceKind) (s : ServiceType) : Guard :=
  match k,s with
  | .unknown,_ => gap bundleSource "Art der bezeichneten Reiseleistung"
  | .disputed,_ => fact bundleSource "Art der bezeichneten Reiseleistung ist streitig" .disputed
  | .passengerTransport,.transport => fact transportSource "Personenbeförderung ist als eigene Reiseleistung bezeichnet" .yes
  | .accommodation residential,.accommodation =>
    .deny (fact accommodationSource "Die Beherbergung dient Wohnzwecken" residential)
  | .rental vehicle,.rental => vehicle.qualifies
  | .touristOther tourist,.tourism =>
    fact tourismSource "Touristische Leistung fällt nicht unter die Typen 1 bis 3" tourist
  | _,_ => .check s!"Die Leistung gehört zur Reiseleistungsart {s.label}" false

structure Service where
  trip : String
  id : String
  kind : ServiceKind
  providedForThisTrip : Evidence := .unknown
  intrinsicComponentOfAnotherService : Evidence := .unknown
  deriving Repr

def Service.independent (s : Service) (t : Trip) : Guard := .all [
  t.inScope bundleSource,
  (if s.trip.isEmpty || s.id.isEmpty then gap bundleSource "Leistung ist als eigene Position der geprüften Reise identifiziert"
   else .check "Reiseleistung gehört zu derselben Reise" (s.trip == t.id)),
  fact bundleSource "Die bezeichnete Leistung dient gerade dem Zweck derselben Reise" s.providedForThisTrip,
  .deny (fact componentSource "Die Position ist wesensmäßig Bestandteil einer anderen Reiseleistung"
    s.intrinsicComponentOfAnotherService)]

def Service.hasType (s : Service) (t : Trip) (k : ServiceType) : Guard :=
  .all [s.independent t,s.kind.hasType k]

structure ServiceFile where
  items : List Service
  completeForTheLegalQuestion : Evidence := .unknown
  deriving Repr

def ServiceFile.has (b : ServiceFile) (t : Trip) (k : ServiceType) : Guard :=
  let identifiers := (b.items.filter (·.trip == t.id)).map (·.id)
  if !identifiers.Nodup then fact bundleSource "Mehrere Leistungen derselben Reise verwenden dieselbe Kennung" .disputed
  else .any (b.items.map (·.hasType t k) ++ [
    fact bundleSource s!"Weitere einschlägige Position der Art {k.label} ist in der Akte vorhanden"
      (absentEvidence b.completeForTheLegalQuestion)])

def ServiceFile.twoKinds (b : ServiceFile) (t : Trip) : Guard :=
  .any ([(.transport,.accommodation),(.transport,.rental),(.transport,.tourism),(.accommodation,.rental),
    (.accommodation,.tourism),(.rental,.tourism)].map fun (first,second) =>
      .all [b.has t first,b.has t second])

def majorKinds : List ServiceType := [.transport,.accommodation,.rental]

def ServiceFile.onlyOneMajorAndTourism (b : ServiceFile) (t : Trip) : Guard :=
  .all [b.has t .tourism, .any (majorKinds.map fun kind => .all [
    b.has t kind,
    .deny (.any ((majorKinds.filter (· != kind)).map (b.has t)))])]

structure TourismValue where
  trip : String
  tourismCents : Datum Nat
  combinedCents : Datum Nat
  priceOfAllAndOnlyTheseServicesAllocated : Evidence := .unknown
  deriving Repr

def TourismValue.lessThanQuarter (v : TourismValue) (t : Trip) : Guard := .all [
  .check "Wertansatz betrifft dieselbe Gesamtzusammenstellung" (v.trip == t.id),
  fact fractionSource "Werte für alle Leistungen und die touristischen Positionen sind vergleichbar und vollständig zugeordnet"
    v.priceOfAllAndOnlyTheseServicesAllocated,
  v.tourismCents.checked "Wert der touristischen Leistungen in Cent" [fractionSource] fun tourism =>
    v.combinedCents.checked "Gesamtwert der Zusammenstellung in Cent" [fractionSource] fun combined =>
      if combined == 0 || tourism > combined then
        fact fractionSource "Touristischer Teilwert und Gesamtwert ergeben keinen konsistenten positiven Bezugswert" .disputed
      else .check s!"Touristischer Wert {tourism} Cent liegt unter einem Viertel von {combined} Cent" (4 * tourism < combined)]

structure TouristTiming where
  trip : String
  performanceBegan : Occurrence
  earliestSelection : Occurrence
  earliestAgreement : Occurrence
  startWasPerformanceOfMajorService : Evidence := .unknown
  earliestTimesCoverAllTouristServices : Evidence := .unknown
  selectionAndAgreementOccurredAfterStartAtSameMark : Evidence := .unknown
  deriving Repr

def TouristTiming.afterStart (v : TouristTiming) (t : Trip) : Guard := .all [
  .check "Beginn, erste Auswahl und erste Vereinbarung betreffen dieselbe Reise"
    (v.trip == t.id && !v.performanceBegan.name.isEmpty && !v.earliestSelection.name.isEmpty && !v.earliestAgreement.name.isEmpty),
  v.performanceBegan.observed t.asOf "Beginn der Erbringung einer Hauptreiseleistung" [lateSource],
  v.earliestSelection.observed t.asOf "Früheste Auswahl einer touristischen Leistung" [lateSource],
  v.earliestAgreement.observed t.asOf "Früheste Vereinbarung einer touristischen Leistung" [lateSource],
  fact lateSource "Der Ausgangsvorgang war die Erbringung einer Reiseleistungsart nach Nr. 1 bis 3"
    v.startWasPerformanceOfMajorService,
  fact lateSource "Beide frühesten Zeitpunkte berücksichtigen alle zugeordneten touristischen Positionen"
    v.earliestTimesCoverAllTouristServices,
  (if v.earliestSelection.atTime < v.performanceBegan.atTime || v.earliestAgreement.atTime < v.performanceBegan.atTime then
    fact lateSource "Die touristischen Leistungen wurden erst nach Leistungsbeginn ausgewählt und vereinbart" .no
   else if v.earliestSelection.atTime == v.performanceBegan.atTime ||
       v.earliestAgreement.atTime == v.performanceBegan.atTime then
    fact lateSource "Die zeitliche Reihenfolge bei gleicher Zeitmarke ist für beide touristischen Schritte festgestellt"
      v.selectionAndAgreementOccurredAfterStartAtSameMark
   else .top)]

structure TourismException where
  value : TourismValue
  timing : TouristTiming
  essentialFeatureOfCombination : Evidence := .unknown
  advertisedAsEssentialFeature : Evidence := .unknown
  deriving Repr

def TourismException.minor (x : TourismException) (t : Trip) : Guard := .all [
  x.value.lessThanQuarter t,
  .deny (fact minorSource "Die touristischen Leistungen sind ein wesentliches Merkmal der Zusammenstellung"
    x.essentialFeatureOfCombination),
  .deny (fact minorSource "Die touristischen Leistungen werden als wesentliches Merkmal beworben"
    x.advertisedAsEssentialFeature)]

def TourismException.excludes (x : TourismException) (b : ServiceFile) (t : Trip) : Guard :=
  .all [b.onlyOneMajorAndTourism t,.any [x.minor t,x.timing.afterStart t]]

inductive Arrangement where
  | assembledInAdvance
  | requestedOrChosen (individualCombinationDesired : Evidence)
  | laterChoice (contractGivesChoiceFromOrganiserOffer : Evidence) (sameTripAllGuaranteedTypesCanBeChosen : Evidence)
  | unknown | disputed
  deriving Repr

def Arrangement.qualified : Arrangement → Guard
  | .assembledInAdvance => .top
  | .requestedOrChosen desired =>
    fact wishSource "Reiseleistungen wurden auf Wunsch des Reisenden oder entsprechend seiner Auswahl zusammengestellt" desired
  | .laterChoice right same => .all [
    fact laterChoiceSource "Der Veranstalter hat im Vertrag ein Auswahlrecht aus seinem Angebot nach Vertragsschluss eingeräumt" right,
    fact laterChoiceSource "Das Auswahlrecht erfasst die benannten verschiedenen Arten für den Zweck derselben Reise" same]
  | .unknown => gap bundleSource "Vertragliche Zusammenstellung oder eingeräumtes Auswahlrecht"
  | .disputed => fact bundleSource "Zusammenstellung der Reiseleistungen oder Auswahlrecht ist streitig" .disputed

structure PackageBundle where
  file : ServiceFile
  arrangement : Arrangement
  exception : TourismException
  deriving Repr

def PackageBundle.isPackage (b : PackageBundle) (t : Trip) : Guard :=
  .all [t.inScope bundleSource,b.file.twoKinds t,b.arrangement.qualified,.deny (b.exception.excludes b.file t)]

structure OccasionalOffer where
  occasionalOnly : Evidence := .unknown
  nonProfitPurpose : Evidence := .unknown
  limitedGroupOnly : Evidence := .unknown
  deriving Repr

def OccasionalOffer.excludes (o : OccasionalOffer) : Guard := .all [
  fact occasionalSource "Reise wird nur gelegentlich angeboten" o.occasionalOnly,
  fact occasionalSource "Angebot erfolgt nicht zum Zweck der Gewinnerzielung" o.nonProfitPurpose,
  fact occasionalSource "Reise wird nur einem begrenzten Personenkreis angeboten" o.limitedGroupOnly]

structure DayTrip where
  elapsedTravelSeconds : Datum Nat := .unknown
  includesOvernight : Evidence := .unknown
  priceCents : Datum Nat := .unknown
  deriving Repr

inductive Route where
  | ordinary | linkedOnline
  deriving Repr

def DayTrip.excludes (d : DayTrip) (r : Route) : Guard := .all [
  d.elapsedTravelSeconds.checked "Rechtlich bestimmte Dauer der konkreten Reise in Sekunden" [dayTripSource] fun duration =>
    .check "Reise dauert weniger als 24 Stunden" (duration < 24 * 60 * 60),
  .deny (fact dayTripSource "Reise umfasst eine Übernachtung" d.includesOvernight),
  match r with
  | .ordinary => d.priceCents.checked "Reisepreis in Cent bei gewöhnlicher Buchung" [dayTripSource] fun cost =>
      .check "Der Reisepreis übersteigt 500 Euro nicht" (cost ≤ 50000)
  | .linkedOnline => .assumed "Im Fall des § 651c gilt die Tagesreiseausnahme unabhängig vom Reisepreis" true
      ["bgb.651c.3.1.day-trip-exclusion-without-price-threshold"]]

inductive BusinessBasis where
  | underFramework (framework : String) (organisesBusinessTravel : Evidence)
      (concreteTripBasedOnFramework : Evidence) (travellerIsBusiness : Evidence) (forHisBusinessPurposes : Evidence)
  | absent | unknown | disputed
  deriving Repr

def BusinessBasis.excludes : BusinessBasis → Guard
  | .underFramework id organisation linked trader purpose => .all [
    if id.isEmpty then gap businessSource "Rahmenvertrag ist bezeichnet" else .top,
    fact businessSource "Es besteht ein Rahmenvertrag zur Organisation von Geschäftsreisen" organisation,
    fact businessSource "Dieser Reisevertrag wird auf Grundlage des bezeichneten Rahmenvertrags geschlossen" linked,
    fact businessSource "Der Reisende handelt als Unternehmer" trader,
    fact businessSource "Der Reisevertrag dient seinen unternehmerischen Zwecken" purpose]
  | .absent => fact businessSource "Der Vertrag beruht auf einem einschlägigen Geschäftsreise-Rahmenvertrag" .no
  | .unknown => gap businessSource "Rahmenvertrag und unternehmerischer Zweck für diese konkrete Reise"
  | .disputed => fact businessSource "Rahmenvertrag oder unternehmerischer Reisezweck ist streitig" .disputed

structure RegimeLimit where
  trip : String
  offer : OccasionalOffer
  dayTrip : DayTrip
  business : BusinessBasis
  deriving Repr

def RegimeLimit.excludes (x : RegimeLimit) (t : Trip) (r : Route) : Guard :=
  if x.trip != t.id || x.trip.isEmpty then gap bundleSource "Ausnahmebefund betrifft diese Reise"
  else .any [x.offer.excludes,x.dayTrip.excludes r,x.business.excludes]

structure Contract where
  trip : String
  id : String
  organiser : String
  traveller : String
  concluded : Occurrence
  legallyAgreedForThisPackage : Evidence := .unknown
  isEntrepreneurForThisContract : Evidence := .unknown
  priceWasAgreed : Evidence := .unknown
  price : Datum Nat := .unknown
  deriving Repr

def Contract.bound (c : Contract) (t : Trip) (source : String) : Guard := .all [
  t.inScope source,
  .check "Vertrag ordnet dieselbe Reise und unterschiedliche beteiligte Personen zu"
    (c.trip == t.id && c.traveller == t.traveller && !c.id.isEmpty && !c.organiser.isEmpty &&
      c.organiser != c.traveller && c.concluded.name == c.id),
  c.concluded.observed t.asOf "Pauschalreisevertrag ist geschlossen" [source],
  fact source "Der Vertrag ist für die bezeichnete Zusammenstellung verbindlich vereinbart" c.legallyAgreedForThisPackage,
  fact source "Der Reiseveranstalter handelt für diesen Vertrag als Unternehmer" c.isEntrepreneurForThisContract]

def Contract.applies (c : Contract) (b : PackageBundle) (x : RegimeLimit) (t : Trip) : Guard :=
  let agreedPrice := match x.dayTrip.priceCents.value?,c.price.value? with
    | some inScope,some inContract =>
      if inScope == inContract then .top
      else fact dayTripSource "Reisepreis im Vertrag und in der zeitgleichen Ausnahmeprüfung ist widersprüchlich" .disputed
    | _,_ => .top
  .all [c.bound t supplySource,b.isPackage t,agreedPrice,
    .deny (({x with dayTrip.priceCents := c.price}).excludes t .ordinary)]

def Contract.supplyOwed (c : Contract) (b : PackageBundle) (x : RegimeLimit) (t : Trip) : Guard :=
  c.applies b x t

def Contract.paymentOwed (c : Contract) (b : PackageBundle) (x : RegimeLimit) (t : Trip) : Guard :=
  .all [c.applies b x t,fact priceSource "Der Preis für diese Pauschalreise ist vereinbart" c.priceWasAgreed]

def Contract.owedPrice (c : Contract) (b : PackageBundle) (x : RegimeLimit) (t : Trip) : Option Nat :=
  if (c.paymentOwed b x t).established then c.price.value? else none

def evidenceFrom (guard : Guard) : Evidence :=
  if guard.established then .yes
  else if guard.established false then .no
  else if guard.gaps.any (·.evidence == .disputed) then .disputed
  else .unknown

def Contract.consumerScopeKind (c : Contract) (b : PackageBundle) (x : RegimeLimit) (t : Trip) :
    ConsumerContractScope.Classifications :=
  {values := [(.package651a,evidenceFrom (c.applies b x t))]}

def caseFor (t : Trip) (id description : String) (findings : List (Branch String)) : PackageCase :=
  {id,description,findings,asOf := some t.asOf}

def finding (t : Trip) (id : String) (sources : List String) (outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨id,sources,t.id,outcome,guard,eventAt⟩

end GermanLegalLean.BGB.PackageTravelContracts
