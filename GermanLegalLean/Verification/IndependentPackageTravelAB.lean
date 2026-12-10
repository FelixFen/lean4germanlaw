import GermanLegalLean.Statutes.BGB.TravelIntermediation

namespace GermanLegalLean.Independent.PackageTravelAB

open GermanLegalLean.BGB.PackageTravelContracts
open GermanLegalLean.BGB.TravelIntermediation
open GermanLegalLean.BGB.PerformanceBreach (Occurrence)
open GermanLegalLean.BGB.Obligations (Datum)

set_option maxRecDepth 4096
set_option maxHeartbeats 20000000

def event (name : String) (time : Tick) : Occurrence := ⟨name,time,.yes⟩
def journey : Trip := ⟨"Rundreise M17","Isabel",200000,.yes⟩
def carrier : Service := ⟨journey.id,"Fährfahrt 17A",.passengerTransport,.yes,.no⟩
def coach : Service := {carrier with id := "Bus 17B"}
def lodge : Service := ⟨journey.id,"Unterkunft 17C",.accommodation .no,.yes,.no⟩
def guide : Service := ⟨journey.id,"Museum 17D",.touristOther .yes,.yes,.no⟩
def aquarium : Service := ⟨journey.id,"Aquarium 17E",.touristOther .yes,.yes,.no⟩
def car : Service := ⟨journey.id,"Auto 17F",.rental (.fourWheel .yes),.yes,.no⟩
def motorcycle : Service := ⟨journey.id,"Kraftrad 17G",.rental (.motorcycle .yes),.yes,.no⟩
def schedule : TouristTiming := ⟨journey.id,event "Fähre legt ab" 40000,event "Museum gewählt" 41000,
  event "Museumsvertrag" 42000,.yes,.yes,.unknown⟩
def worth (cents : Nat) : TourismValue := ⟨journey.id,.found cents,.found 80000,.yes⟩
def exception (cents : Nat := 22000) : TourismException :=
  ⟨worth cents,{schedule with earliestSelection := event "Museum vorher gewählt" 39999},.no,.no⟩
def makeBundle (items : List Service) : PackageBundle := ⟨⟨items,.yes⟩,.assembledInAdvance,exception⟩
def standard := makeBundle [carrier,lodge]
def limits : RegimeLimit := ⟨journey.id,⟨.yes,.yes,.no⟩,⟨.found 91000,.yes,.found 57500⟩,.absent⟩
def operator := "Küstenreisen Nord"
def contract : Contract := ⟨journey.id,"C-M17",operator,journey.traveller,event "C-M17" 10000,.yes,.yes,.yes,.found 57500⟩
def openGuard (g : Guard) : Bool := !g.established && !g.established false

theorem concluded_package_requires_delivery_and_payment_of_agreed_price :
    (contract.supplyOwed standard limits journey).established ∧
    (contract.paymentOwed standard limits journey).established ∧
    contract.owedPrice standard limits journey = some 57500 ∧
    ({contract with traveller := "Eve"}.supplyOwed standard limits journey).established false ∧
    ({contract with priceWasAgreed := .unknown}.supplyOwed standard limits journey).established ∧
    openGuard ({contract with priceWasAgreed := .unknown}.paymentOwed standard limits journey) := by decide

theorem different_contract_items_need_distinct_independent_statutory_types :
    (standard.isPackage journey).established ∧
    ((makeBundle [carrier,coach]).isPackage journey).established false ∧
    ((makeBundle [car,motorcycle]).isPackage journey).established false ∧
    ((makeBundle [guide,aquarium]).isPackage journey).established false ∧
    ((makeBundle [car,lodge]).isPackage journey).established ∧
    ((makeBundle [carrier,{lodge with trip := "Fremde Reise"}]).isPackage journey).established false ∧
    ((makeBundle [carrier,{lodge with kind := .accommodation .yes}]).isPackage journey).established false ∧
    ((makeBundle [carrier,{lodge with intrinsicComponentOfAnotherService := .yes}]).isPackage journey).established false ∧
    openGuard ((makeBundle [carrier,{lodge with intrinsicComponentOfAnotherService := .unknown}]).isPackage journey) := by decide

theorem customer_request_or_choice_later_does_not_replace_two_types :
    ({standard with arrangement := .requestedOrChosen .yes}.isPackage journey).established ∧
    ({standard with arrangement := .laterChoice .yes .yes}.isPackage journey).established ∧
    ({standard with arrangement := .laterChoice .yes .no}.isPackage journey).established false ∧
    ({(makeBundle [lodge]) with arrangement := .requestedOrChosen .yes}.isPackage journey).established false := by decide

theorem combined_tourism_value_at_quarter_differs_from_value_below_it :
    ({(makeBundle [carrier,guide,aquarium]) with exception := exception 19999}.isPackage journey).established false ∧
    ({(makeBundle [carrier,guide,aquarium]) with exception := exception 20000}.isPackage journey).established ∧
    ({(makeBundle [carrier,guide,aquarium]) with exception := {(exception 19999) with
      advertisedAsEssentialFeature := .yes}}.isPackage journey).established ∧
    ({(makeBundle [carrier,guide,aquarium]) with exception := {(exception 19999) with
      essentialFeatureOfCombination := .yes}}.isPackage journey).established := by decide

theorem tourism_selected_and_agreed_late_excludes_only_one_major_type :
    ({(makeBundle [carrier,guide]) with exception.timing := schedule}.isPackage journey).established false ∧
    ({(makeBundle [carrier,lodge,guide]) with exception.timing := schedule}.isPackage journey).established ∧
    ({(makeBundle [carrier,guide]) with exception.timing := {schedule with
      earliestAgreement := event "Zwei Nordmuseen gebucht" 39000}}.isPackage journey).established ∧
    openGuard ({(makeBundle [carrier,guide]) with exception.timing := {schedule with
      earliestSelection := event "Zeitgleiche Auswahl" 40000}}.isPackage journey) := by decide

theorem day_trip_price_duration_and_framework_boundaries_are_separate :
    (DayTrip.excludes ⟨.found 86340,.no,.found 50000⟩ .ordinary).established ∧
    (DayTrip.excludes ⟨.found 86340,.no,.found 50001⟩ .ordinary).established false ∧
    (DayTrip.excludes ⟨.found 86400,.no,.found 50000⟩ .ordinary).established false ∧
    (DayTrip.excludes ⟨.found 86340,.yes,.found 50000⟩ .ordinary).established false ∧
    ({limits with offer := ⟨.yes,.yes,.yes⟩}.excludes journey .ordinary).established ∧
    ({limits with offer := ⟨.yes,.yes,.no⟩}.excludes journey .ordinary).established false ∧
    ({limits with business := .underFramework "F9" .yes .yes .yes .yes}.excludes journey .ordinary).established ∧
    ({limits with business := .underFramework "F9" .yes .no .yes .yes}.excludes journey .ordinary).established false := by decide

def desk : Outlet := ⟨"Schalter M","Küstenreisen Nord",.fixedBusiness .yes⟩
def van : Outlet := ⟨"Buchungswagen B","Küstenreisen Nord",.mobileBusiness .yes⟩
def line : Outlet := ⟨"Hotline H","Küstenreisen Nord",.telephone .yes⟩
def site : Outlet := ⟨"angebotsseite-ost.example","Küstenreisen Nord",.website .yes⟩
def portal : Outlet := ⟨"rundfahrt-app.example","Küstenreisen Nord",.platform .yes⟩
def mixed : OutletPair := ⟨site,portal,.yes,.unknown⟩
def atDesk : OutletPair := ⟨desk,desk,.unknown,.yes⟩
def booking : Booking := ⟨journey.id,operator,atDesk,.actual (event "Konkreter Buchungsbeginn" 7500) .yes,
  event "Hotel und Fähre ausgewählt" 8200,.found (some (event "Zahlungsverpflichtung" 8500)),.yes,.unknown⟩
def noSales : SalesStatement := ⟨journey.id,operator,event "Vertriebsakte geprüft" 5600,.no,.no,.no,.no,.no,.yes⟩
def mediation : Mediation := ⟨journey.traveller,operator,.yes,.yes,standard.file,booking,noSales⟩
def adviceOnly : Mediation := {mediation with booking.stage := .enquiryAndAdviceOnly}

theorem distinct_sales_branches_can_keep_organiser_status_alive :
    (mediation.asOrganiser journey).established ∧
    (mediation.generalRules journey).established false ∧
    (adviceOnly.booking.stage.underConsultation).established ∧
    (adviceOnly.booking.stage.started journey).established false ∧
    (adviceOnly.generalRules journey).established ∧
    ({adviceOnly with sales.invoicesForTotalPrice := .yes}.asOrganiser journey).established ∧
    ({adviceOnly with sales.advertisesAsPackageOrSimilar := .yes}.asOrganiser journey).established ∧
    ({adviceOnly with sales.offersForTotalPrice := .yes, sales.concernsAllTheRelevantTravelServices := .no}.asOrganiser journey).established false := by decide

theorem one_sales_outlet_still_requires_one_booking_and_choice_before_payment :
    ({booking with outlets := mixed}.qualifies journey operator).established ∧
    openGuard ({booking with outlets := {mixed with unifiedAppearanceForTheseWebsites := .unknown}}.qualifies journey operator) ∧
    ({booking with outlets := {mixed with unifiedAppearanceForTheseWebsites := .no}}.qualifies journey operator).established false ∧
    ({booking with stage := .actual (event "Anderer Vorgang" 7500) .no}.qualifies journey operator).established false ∧
    ({booking with paymentObligation := .found (some (event "Bindung liegt bereits vor" 8199))}.qualifies journey operator).established false ∧
    openGuard ({booking with paymentObligation := .found (some (event "Zahlung zur selben Marke" 8200))}.qualifies journey operator) ∧
    ({booking with paymentObligation := .found (some (event "Zahlung zur selben Marke" 8200)), choiceBeforeObligationAtSameMark := .yes}.qualifies journey operator).established := by decide

theorem statutory_physical_online_and_telephone_outlets_are_distinct_kinds :
    (desk.bound operator).established ∧
    (van.bound operator).established ∧
    (line.bound operator).established ∧
    (site.bound operator).established ∧
    (portal.bound operator).established ∧
    (mixed.unifiedOnline operator).established ∧
    (({mixed with second := line} : OutletPair).unifiedOnline operator).established false ∧
    (({mixed with second.trader := "Eigener anderer Unternehmer"} : OutletPair).unifiedOnline operator).established false := by decide

#print axioms concluded_package_requires_delivery_and_payment_of_agreed_price
#print axioms different_contract_items_need_distinct_independent_statutory_types
#print axioms customer_request_or_choice_later_does_not_replace_two_types
#print axioms combined_tourism_value_at_quarter_differs_from_value_below_it
#print axioms tourism_selected_and_agreed_late_excludes_only_one_major_type
#print axioms day_trip_price_duration_and_framework_boundaries_are_separate
#print axioms distinct_sales_branches_can_keep_organiser_status_alive
#print axioms one_sales_outlet_still_requires_one_booking_and_choice_before_payment
#print axioms statutory_physical_online_and_telephone_outlets_are_distinct_kinds

end GermanLegalLean.Independent.PackageTravelAB
