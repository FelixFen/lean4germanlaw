import GermanLegalLean.Statutes.BGB.PackageTravelContracts

namespace GermanLegalLean.BGB.PackageTravelContractCases

open PackageTravelContracts
open PerformanceBreach (Occurrence)

def tick (seconds : Nat) : Tick := 1943395200 + seconds
def trip : Trip := ⟨"Reise Riga T13","Milan",tick (4 * 86400),.yes⟩
def event (name : String) (seconds : Nat) : Occurrence := ⟨name,tick seconds,.yes⟩
def carrier : Service := ⟨trip.id,"Beförderung B12",.passengerTransport,.yes,.no⟩
def hotel : Service := ⟨trip.id,"Hotel H8",.accommodation .no,.yes,.no⟩
def apartment : Service := {hotel with kind := .accommodation .yes}
def car : Service := ⟨trip.id,"Mietauto A9",.rental (.fourWheel .yes),.yes,.no⟩
def motorcycle : Service := ⟨trip.id,"Mietmotorrad M4",.rental (.motorcycle .yes),.yes,.no⟩
def tour : Service := ⟨trip.id,"Stadtführung G9",.touristOther .yes,.yes,.no⟩
def includedMeal : Service := ⟨trip.id,"Frühstück F7",.touristOther .yes,.yes,.yes⟩
def earlyTour : TouristTiming := ⟨trip.id,event "Beginn der Beförderung" 4000,event "Auswahl Stadtrundgang" 110,
  event "Buchung der Führung" 210,.yes,.yes,.unknown⟩
def lateTour : TouristTiming :=
  {earlyTour with
    earliestSelection := event "Auswahl nach Fahrtantritt" 4100
    earliestAgreement := event "Vereinbarung nach Fahrtantritt" 4200}
def tourism : TourismException := ⟨⟨trip.id,.found 24999,.found 100000,.yes⟩,earlyTour,.no,.no⟩
def fromItems (xs : List Service) : PackageBundle := ⟨⟨xs,.yes⟩,.assembledInAdvance,tourism⟩
def standard : PackageBundle := fromItems [carrier,hotel]
def preciseQuarter : PackageBundle := {(fromItems [carrier,tour]) with exception.value.tourismCents := .found 25000}
def offered : OccasionalOffer := ⟨.no,.no,.no⟩
def limits : RegimeLimit := ⟨trip.id,offered,⟨.found (2 * 86400),.yes,.unknown⟩,.absent⟩
def rider : Contract := ⟨trip.id,"Reisevertrag R4","Reisebüro Linde",trip.traveller,event "Reisevertrag R4" 210,
  .yes,.yes,.yes,.found 58000⟩
def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 4096
set_option maxHeartbeats 15000000

theorem travel_requires_different_independent_types_for_the_same_trip :
    (standard.isPackage trip).established ∧
    ((fromItems [carrier,apartment]).isPackage trip).established false ∧
    ((fromItems [carrier,includedMeal]).isPackage trip).established false ∧
    ((fromItems [car,motorcycle]).isPackage trip).established false ∧
    ((fromItems [carrier,car]).isPackage trip).established ∧
    ((fromItems [hotel,motorcycle]).isPackage trip).established ∧
    ((fromItems [carrier,{hotel with trip := "Eine andere Reise"}]).isPackage trip).established false ∧
    openIssue ((fromItems [carrier,{car with kind := .rental (.fourWheel .unknown)}]).isPackage trip) := by decide

theorem customer_selection_and_real_later_choice_preserve_the_two_type_requirement :
    ({standard with arrangement := .requestedOrChosen .yes}.isPackage trip).established ∧
    ({standard with arrangement := .laterChoice .yes .yes}.isPackage trip).established ∧
    ({standard with arrangement := .laterChoice .yes .no}.isPackage trip).established false ∧
    ({standard with file.items := [hotel],arrangement := .laterChoice .yes .yes}.isPackage trip).established false :=
  by decide

theorem quarter_essential_feature_and_late_choices_apply_only_to_single_major_type :
    ((fromItems [carrier,tour]).isPackage trip).established false ∧
    (preciseQuarter.isPackage trip).established ∧
    ({(fromItems [carrier,tour]) with exception.advertisedAsEssentialFeature := .yes}.isPackage trip).established ∧
    ({preciseQuarter with exception.timing := lateTour}.isPackage trip).established false ∧
    ({preciseQuarter with exception.timing := {lateTour with earliestAgreement := earlyTour.earliestAgreement}}.isPackage trip).established ∧
    ({(fromItems [carrier,hotel,tour]) with exception.timing := lateTour}.isPackage trip).established ∧
    openIssue ({(fromItems [carrier,tour]) with exception.value.combinedCents := .unknown}.isPackage trip) :=
  by decide

theorem scope_exclusions_use_the_price_boundary_and_distinguish_all_conditions :
    (limits.excludes trip .ordinary).established false ∧
    ({limits with offer := ⟨.yes,.yes,.yes⟩}.excludes trip .ordinary).established ∧
    ({limits with offer := ⟨.yes,.yes,.no⟩}.excludes trip .ordinary).established false ∧
    (DayTrip.excludes ⟨.found 86399,.no,.found 50000⟩ .ordinary).established ∧
    (DayTrip.excludes ⟨.found 86399,.no,.found 50001⟩ .ordinary).established false ∧
    (DayTrip.excludes ⟨.found 86400,.no,.found 50000⟩ .ordinary).established false ∧
    (DayTrip.excludes ⟨.found 86399,.yes,.found 50000⟩ .ordinary).established false ∧
    ({limits with business := .underFramework "Rahmen F3" .yes .yes .yes .yes}.excludes trip .ordinary).established ∧
    ({limits with business := .underFramework "Rahmen F3" .yes .yes .yes .no}.excludes trip .ordinary).established false :=
  by decide

theorem actual_contract_binds_both_roles_but_agreed_price_is_its_own_question :
    (rider.supplyOwed standard limits trip).established ∧
    (rider.paymentOwed standard limits trip).established ∧
    rider.owedPrice standard limits trip = some 58000 ∧
    ({rider with priceWasAgreed := .unknown}.supplyOwed standard limits trip).established ∧
    openIssue ({rider with priceWasAgreed := .unknown}.paymentOwed standard limits trip) ∧
    ({rider with concluded.established := .no}.supplyOwed standard limits trip).established false ∧
    ((rider.consumerScopeKind standard limits trip).inKind .package651a bundleSource).established :=
  by decide

private def travellerCase (id description : String) (b : PackageBundle) (r : RegimeLimit := limits)
    (c : Contract := rider) : PackageCase := caseFor trip id description [
  finding trip "different-travel-service-types" [bundleSource]
    "Mindestens zwei verschiedene eigenständige Reiseleistungsarten sind für dieselbe Reise belegt." (b.file.twoKinds trip),
  finding trip "package-travel-character" [bundleSource,wishSource,laterChoiceSource]
    "Die Zusammenstellung erfüllt die Voraussetzungen einer Pauschalreise." (b.isPackage trip),
  finding trip "below-quarter-of-combined-value" [fractionSource]
    "Die zugeordneten touristischen Leistungen bleiben unter 25 Prozent des Gesamtwerts."
    (b.exception.value.lessThanQuarter trip),
  finding trip "tourist-services-insubstantial-and-not-essential" [minorSource]
    "Bei nur einer Hauptleistungsart scheidet die Pauschalreise wegen geringfügiger, nicht wesentlicher touristischer Leistungen aus."
    (.all [b.file.onlyOneMajorAndTourism trip,b.exception.minor trip]),
  finding trip "tourist-services-ordered-only-after-start" [lateSource]
    "Bei nur einer Hauptleistungsart greift die Ausnahme für erst nach Leistungsbeginn ausgewählte und vereinbarte touristische Leistungen."
    (.all [b.file.onlyOneMajorAndTourism trip,b.exception.timing.afterStart trip]),
  finding trip "occasional-offer-exclusion" [occasionalSource] "Gelegenheits-, Gewinnerzielungs- und Personenkreisprüfung führen zur Ausnahme."
    r.offer.excludes,
  finding trip "day-trip-exclusion" [dayTripSource] "Dauer, fehlende Übernachtung und Preis dieser Tagesreise erfüllen die Voraussetzungen der Ausnahme."
    ({r.dayTrip with priceCents := c.price}.excludes .ordinary),
  finding trip "business-travel-exclusion" [businessSource] "Die Reise fällt unter die Ausnahme für geschäftliche Reisen auf Grundlage eines Rahmenvertrags."
    r.business.excludes,
  finding trip "organiser-owes-agreed-package" [supplySource] "Der Reiseveranstalter schuldet die Verschaffung der Pauschalreise."
    (c.supplyOwed b r trip),
  finding trip "traveller-owes-agreed-price" [priceSource]
    ((c.owedPrice b r trip).elim "Der Reisende schuldet den vereinbarten Preis."
      (fun amount => s!"Der Reisende schuldet {amount} Cent.")) (c.paymentOwed b r trip)]

private def serviceCase (id description : String) (s : Service) : PackageCase := caseFor trip id description [
  finding trip "separate-passenger-transport" [transportSource] "Diese Position zählt als eigenständige Personenbeförderung."
    (s.hasType trip .transport),
  finding trip "separate-nonresidential-accommodation" [accommodationSource] "Diese Position zählt als Beherbergung zu Reisezwecken."
    (s.hasType trip .accommodation),
  finding trip "separate-rental-car" [carSource] "Diese gesonderte Position betrifft ein erfasstes vierrädriges Mietfahrzeug."
    (.all [s.independent trip,match s.kind with | .rental (.fourWheel e) => (RentalVehicle.fourWheel e).qualifies | _ => .bottom]),
  finding trip "separate-rental-motorcycle" [motorcycleSource] "Die gesonderte Vermietung betrifft ein erfasstes Kraftrad der Klasse A."
    (.all [s.independent trip,match s.kind with | .rental (.motorcycle e) => (RentalVehicle.motorcycle e).qualifies | _ => .bottom]),
  finding trip "separate-tourist-service" [tourismSource] "Diese Position zählt als eigenständige weitere touristische Leistung."
    (s.hasType trip .tourism),
  finding trip "intrinsic-component-of-another-service" [componentSource]
    "Die Position geht wesensmäßig in einer anderen Reiseleistung auf."
    (fact componentSource "Diese Position ist wesensmäßig Bestandteil einer anderen Reiseleistung" s.intrinsicComponentOfAnotherService)]

def cases : List PackageCase := [
  travellerCase "651a-TRANSPORT-HOTEL" "Beförderung und Beherbergung für dieselbe Reise sind gemeinsam verbindlich gebucht." standard,
  travellerCase "651a-ZUSAMMENSTELLUNG-AUF-WUNSCH" "Auf Wunsch des Reisenden werden Beförderung und Hotel individuell zusammen ausgewählt."
    {standard with arrangement := .requestedOrChosen .yes},
  travellerCase "651a-AUSWAHLRECHT-NACH-VERTRAG" "Der Vertrag eröffnet ein Auswahlrecht für die benannten eigenständigen Leistungen aus dem Angebot."
    {standard with arrangement := .laterChoice .yes .yes},
  travellerCase "651a-ZWEI-MIETFAHRZEUGE" "Ein Mietauto und ein Kraftrad der Klasse A gehören beide zur Art Fahrzeugvermietung."
    (fromItems [car,motorcycle]),
  travellerCase "651a-REISEFUeHRUNG-UNTER-VIERTEL" "Einzelne Führung neben der Beförderung bleibt unter einem Viertel und ist kein wesentliches Merkmal."
    (fromItems [carrier,tour]),
  travellerCase "651a-FUEHRUNG-GENAU-VIERTEL" "Die Führung erreicht genau 25 Prozent."
    preciseQuarter,
  travellerCase "651a-FUEHRUNG-ALS-WESENTLICH-BEWORBEN" "Die günstigere Führung ist vom Unternehmer als wesentliches Merkmal beworben."
    {(fromItems [carrier,tour]) with exception.advertisedAsEssentialFeature := .yes},
  travellerCase "651a-FUEHRUNG-ERST-NACH-LEISTUNGSBEGINN" "Auswahl und Vereinbarung der Führung erfolgen erst nach Beginn der Beförderung."
    {preciseQuarter with exception.timing := lateTour},
  travellerCase "651a-PREISANTEIL-OFFEN" "Wie hoch der Gesamtwert der Zusammenstellung ist, bleibt offen."
    {(fromItems [carrier,tour]) with exception.value.combinedCents := .unknown},
  travellerCase "651a-GELEGENHEIT-NICHTKOMMERZIELL-BEGRENZT" "Die Reise wird nur gelegentlich, ohne Gewinnerzielungszweck und für einen begrenzten Kreis angeboten."
    standard {limits with offer := ⟨.yes,.yes,.yes⟩},
  travellerCase "651a-TAGESREISE-GENAU-500-EUR" "Die Reise dauert weniger als 24 Stunden und umfasst keine Übernachtung."
    standard {limits with dayTrip := ⟨.found 86399,.no,.unknown⟩} {rider with price := .found 50000},
  travellerCase "651a-TAGESREISE-UEBER-500-EUR" "Die gewöhnlich gebuchte kurze Tagesreise kostet mehr als 500 Euro."
    standard {limits with dayTrip := ⟨.found 86399,.no,.unknown⟩} {rider with price := .found 50001},
  travellerCase "651a-GESCHAEFTSREISE-RAHMENVERTRAG" "Der Unternehmer bucht die Reise zu seinem unternehmerischen Zweck aufgrund des entsprechenden Rahmenvertrags."
    standard {limits with business := .underFramework "Rahmen F3" .yes .yes .yes .yes},
  travellerCase "651a-REISEPREISVEREINBARUNG-OFFEN" "Die Parteien haben eine Pauschalreise vereinbart. Der Nachweis des Reisepreises bleibt offen."
    standard limits {rider with priceWasAgreed := .unknown},
  serviceCase "651a-PERSONENBEFOERDERUNG" "Gebucht ist eine eigenständige Beförderung von Personen." carrier,
  serviceCase "651a-SCHLAFPLATZ-REISEZWECK" "Das Hotel dient der Reise und keinen Wohnzwecken." hotel,
  serviceCase "651a-DAUERWOHNUNG" "Die Unterkunft wird zur Nutzung als Wohnraum überlassen." apartment,
  serviceCase "651a-VIERRAD" "Die rechtliche Zuordnung des vierrädrigen Fahrzeugs unter den gesetzlich bezeichneten Tatbestand ist Fallprämisse." car,
  serviceCase "651a-KLASSE-A" "Vermietet wird ein der Fahrerlaubnisklasse A zugeordnetes Kraftrad." motorcycle,
  serviceCase "651a-FUEHRUNG" "Eine eigenständige Führung wird touristisch erbracht." tour,
  serviceCase "651a-FRUEHSTUECK-IN-UNTERKUNFT" "Im Fall ist die Mahlzeit wesensmäßig Bestandteil der Übernachtung." includedMeal]

def package : Package := ⟨"package-travel-contracts","Pauschalreise, Reiseleistungsarten und Ausnahmen nach § 651a BGB",cases⟩

end GermanLegalLean.BGB.PackageTravelContractCases
