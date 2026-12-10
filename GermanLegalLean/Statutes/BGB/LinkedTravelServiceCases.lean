import GermanLegalLean.Statutes.BGB.LinkedTravelProtection
import GermanLegalLean.Statutes.BGB.PackageTravelUnilateralChangesCases
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BGB.LinkedTravelServiceCases

open LinkedTravelServices
open LinkedTravelInstructions (DecisiveStatement PrecontractInformation OtherTraderReport)
open LinkedTravelProtection (ReceivedPrice Insolvency LossTrigger Carrier Compliance)
open LinkedOnlineTravel (ServiceContract)
open PackageTravelContracts (Service)
open PackageTravelContractCases (tick event carrier hotel tour tourism limits openIssue)
open PackageTravelUnilateralChangesCases (expedition delivery)
open PackageTravelChangeEvidence (Declaration)

private def link := (⟨expedition,"Vermittlung V79","Reisestelle L79",.yes,.no,limits,tourism,.unknown⟩ : LinkedTravelServices.Case)
private def service (nm seller : String) (item : Service) (atTime : Nat) : ServiceContract :=
  ⟨expedition.id,nm,expedition.traveller,seller,item,event ("Vertrag " ++ nm) atTime,.found 24000,.yes,.yes⟩
private def bus := service "Bus B79" "Fahrdienst B" carrier 170
private def hotelContract := service "Pension H79" "Pension H" hotel 270
private def excursion := service "Führung F79" "Ausflugsdienst F" tour 285
private def ownBus := service "Eigene Fahrt R79" link.mediator carrier 175
private def meet : Encounter :=
  ⟨link.combination,link.mediator,expedition.traveller,"Sitzung V79","Buchungsstelle K",event "Beginn Kontakt" 100,.found (tick 420),.yes⟩
private def choice (d : ServiceContract) (selected mediated payment commitment : Nat) : SeparateChoice :=
  ⟨meet.identity,d,event ("Auswahl " ++ d.id) selected,event ("Vermittlung " ++ d.id) mediated,.yes,.yes,
    .found (event ("Zahlung " ++ d.id) payment),.yes,.found (event ("Verpflichtung " ++ d.id) commitment),.yes⟩
private def firstChoice := choice bus 130 135 190 165
private def secondChoice := choice hotelContract 220 240 290 260
private def tourChoice := choice excursion 245 255 300 280
private def single : SingleEncounter := ⟨meet,[firstChoice,secondChoice],.yes⟩
private def majorAndTour : SingleEncounter := {single with choices := [firstChoice,tourChoice]}
private def linkWithTourism := {link with tourismScopeServices := .found [bus.performance.id,excursion.performance.id]}
private def unrelatedHotel : SingleEncounter := {majorAndTour with choices :=
  [firstChoice,tourChoice,{secondChoice with session := "Anderer Kontakt"}]}
private def unqualifiedTour : SingleEncounter := {single with choices :=
  [firstChoice,secondChoice,{tourChoice with paymentSeparatelyForThisService := .no,commitmentSeparatelyForThisService := .no}]}
private def openTour : SingleEncounter := {single with choices :=
  [firstChoice,secondChoice,{tourChoice with paymentSeparatelyForThisService := .unknown,commitmentSeparatelyForThisService := .no}]}
private def singleRoute : Route := .singleContact single
private def onlySeparateCommitments : SingleEncounter := {single with choices := [
  {firstChoice with paymentSeparatelyForThisService := .no},
  {secondChoice with paymentSeparatelyForThisService := .no}]}
private def combinedSelection : SingleEncounter := {single with choices := [
  {firstChoice with separatelySelectedByTraveller := .no},secondChoice]}
private def lateConcluded : SeparateChoice := {secondChoice with
  contract.concluded := event hotelContract.concluded.name 470,
  separatePayment := .found (event "Die vermittelte Pension wird nachträglich bezahlt" 485),
  separateCommitment := .found (event "Gesonderte Verpflichtung über die vermittelte Pension" 465)}
private def futureClosure := {single with choices := [firstChoice,lateConcluded]}
private def expensiveDay : LinkedTravelServices.Case := {link with limitations.dayTrip := ⟨.found 54000,.no,.found 99000⟩}
private def tourExactlyQuarter : LinkedTravelServices.Case := {linkWithTourism with tourism.value.tourismCents := .found 25000}

private def targetedHotel := service "Gezielt vermittelte Pension T79" "Pension H" hotel 700
private def offer : TargetedOffer :=
  ⟨ownBus,.concludedByMediator .yes,event "Bestätigung des zuerst geschlossenen Vertrags" 250,.yes,
    targetedHotel,event "Gezielte Vermittlung für diese Reise" 480,.yes,.no,.unknown,.unknown,.openInterpretation⟩
private def targetedRoute : Route := .targeted offer
private def atDeadline := {offer with second.concluded := event "Folgevertrag genau bei 24 Stunden" (250 + 24 * 60 * 60)}
private def exceeded := {offer with second.concluded := event "Folgevertrag eine Sekunde zu spät" (251 + 24 * 60 * 60)}
private def beforeConfirmation := {offer with firstConfirmation := event "Spätere Bestätigung des ersten Vertrags" 740}
private def onlyIntroduced := {offer with activelyInducedThisSpecificContract := .no,onlyIntroducedAnotherTrader := .yes}

private def send (transaction message sender recipient : String) (made received : Nat) : Declaration :=
  {delivery message sender recipient made received with contract := transaction}
private def marks (b : ServiceContract) (atTime : Nat) : DecisiveStatement :=
  ⟨b,event ("Entscheidende Vertragserklärung über " ++ b.id) atTime,.yes,.unknown,.unknown⟩
private def singleInformation : PrecontractInformation := {
  communication := send link.combination "Formblatt beim einzelnen Kontakt" link.mediator expedition.traveller 190 205,
  decisive := marks hotelContract 243, carrier := .noSuchCarrier .yes,contactMode := .online,form := .standardForm .sixteen,
  contentsCorrectAndCompleteForSelectedAnnex := .yes, clear := .yes,understandable := .yes,prominent := .yes}
private def singleFirstStatement : PrecontractInformation := {
  singleInformation with
  communication := send link.combination "Formblatt nur vor dem ersten Einzelkontaktvertrag" link.mediator expedition.traveller 118 124
  decisive := marks bus 150 }
private def singleThirdStatement : PrecontractInformation := {
  singleInformation with decisive := marks excursion 282 }
private def extraContactService : Route := .singleContact {single with choices := [firstChoice,secondChoice,tourChoice]}
private def targetedInformation : PrecontractInformation := {singleInformation with
  communication := send link.combination "Formblatt vor gezieltem Folgeabschluss" link.mediator expedition.traveller 500 550,
  decisive := marks targetedHotel 660,carrier := .established ownBus .yes,form := .standardForm .fifteen}
private def wrongForm := {targetedInformation with form := .standardForm .seventeen}
private def lateInfo := {targetedInformation with
  communication := send link.combination "Formblatt erst nach Folgevertragserklärung" link.mediator expedition.traveller 645 661}
private def phoneAdvice := {targetedInformation with contactMode := .neitherPhysicalNorOnline,form := .adaptedToTheSituation .fifteen}
private def firstStatement : PrecontractInformation := {
  targetedInformation with
  communication := send link.combination "Mitteilung vor dem Erstvertrag" link.mediator expedition.traveller 140 150
  decisive := marks ownBus 160 }
private def furtherOwnReturn (formed : Nat) : LinkedTravelInstructions.ReturnCarrier :=
  .established {ownBus with id := "Spätere Rückfahrt",concluded := event "Zusätzliche Rückfahrt vereinbart" formed} .yes
private def laterOwnReturn : PrecontractInformation := {
  targetedInformation with carrier := furtherOwnReturn 780 }
private def ownReturnAtStatement : PrecontractInformation := {
  targetedInformation with carrier := furtherOwnReturn 660 }

private def ownPrice : ReceivedPrice := ⟨ownBus,link.combination,link.mediator,"Fahrtzahlung Z1",
  .found (some (event "Vermittler hat Zahlung für eigene Fahrt erhalten" 260)),.found 21000,.yes,.own .yes,.unknown⟩
private def lodgingsPrice : ReceivedPrice := ⟨targetedHotel,link.combination,link.mediator,"Pensionszahlung Z3",
  .found (some (event "Vermittler hat Pensionsbetrag erhalten" 760)),.found 33500,.yes,.otherProvider .yes,.unknown⟩
private def coveredReturn : Carrier := ⟨ownBus,"Beförderungsposition Rückfahrt N3",.yes,.unknown⟩
private def ownReturnAtSingleContact : Carrier := {
  coveredReturn with contract.performance.id := "Eigene Zusatzrückfahrt N14" }
private def ownPriceAtSingleContact : ReceivedPrice := {
  ownPrice with contract := ownReturnAtSingleContact.contract, bill := "Eigene Zusatzbuchung N14" }
private def insolvency : Insolvency := ⟨link.mediator,link.combination,event "Verfahren über diesen Vermittler eröffnet" 900,.proceedingOpened⟩
private def serviceFailure : LossTrigger := .serviceFails (event "Teil der versprochenen Beförderung fällt aus" 950) .yes
private def secondPayment (amount : GermanLegalLean.BGB.Obligations.Datum Nat) : LossTrigger :=
  .fulfilsOtherDemand targetedHotel.provider
    (event "Zahlungsaufforderung für erbrachte Pension" 1000) (event "Zweitzahlung für Pension geleistet" 1050) .yes .yes amount
private def paidTwice := secondPayment (.found 33500)
private def cancelledBeforeInsolvency (stillUnreimbursed : Evidence) : LossTrigger :=
  .serviceFails (event "Zuvor gebuchte Fahrt abgesagt" 810) .yes stillUnreimbursed
private def properlyProtected : Compliance :=
  ⟨.found (some targetedInformation),[ownPrice,lodgingsPrice],.found (some coveredReturn),.yes,⟨link.combination,.yes,.yes⟩⟩
private def protectionMissing : Compliance := {properlyProtected with security.correspondingProtectionProvided := .no}
private def informationMissing : Compliance := {properlyProtected with information := .found none}
private def reportForService : OtherTraderReport :=
  ⟨targetedHotel,.no,some (send targetedHotel.id "Vertragsschluss gemeldet" targetedHotel.provider link.mediator 725 730),.yes,.unknown⟩

set_option maxRecDepth 15600
set_option maxHeartbeats 65000000

theorem a_single_contact_needs_separate_selection_and_one_statutory_payment_alternative :
    (single.qualifies link true).established ∧
    (onlySeparateCommitments.qualifies link false).established ∧
    (onlySeparateCommitments.qualifies link true).established false ∧
    (combinedSelection.qualifies link true).established false ∧
    (futureClosure.qualifies link true).established ∧
    ({single with contact.singleVisitOrSingleContactEstablished := .no}.qualifies link true).established false ∧
    ({single with choices := [firstChoice]}.qualifies link true).established false ∧
    openIssue ({single with choices := [firstChoice],exhaustiveChoices := .unknown}.qualifies link true) :=
  by decide +kernel

theorem package_priority_day_trip_and_tourism_exceptions_have_their_own_scope :
    (single.qualifies {link with specificallyExaminedCombinationIsAPackage := .yes} true).established false ∧
    openIssue (single.qualifies {link with specificallyExaminedCombinationIsAPackage := .unknown} true) ∧
    expensiveDay.dayTripExcluded.established ∧
    (single.qualifies expensiveDay true).established false ∧
    (linkWithTourism.otherExceptions (majorAndTour.serviceFile linkWithTourism true)).established ∧
    (majorAndTour.qualifies linkWithTourism true).established false ∧
    (unrelatedHotel.qualifies linkWithTourism true).established false ∧
    (unqualifiedTour.qualifies link true).established ∧
    ((Route.singleContact unqualifiedTour).involves link excursion).established false ∧
    openIssue ((Route.singleContact openTour).involves link excursion) ∧
    openIssue (majorAndTour.qualifies link true) ∧
    (majorAndTour.qualifies tourExactlyQuarter true).established ∧
    (majorAndTour.qualifies {tourExactlyQuarter with tourism.timing := PackageTravelContractCases.lateTour} true).established ∧
    (link.otherExceptions (single.serviceFile link true)).established false :=
  by decide +kernel

theorem targeted_further_contract_is_distinct_from_mere_advertising_and_has_an_inclusive_last_mark :
    (offer.qualifies link).established ∧
    (atDeadline.qualifies link).established ∧ (exceeded.qualifies link).established false ∧
    (onlyIntroduced.qualifies link).established false ∧
    openIssue (beforeConfirmation.qualifies link) ∧
    ({beforeConfirmation with assessmentOfEarlyFollowOn := .requiresConfirmationBeforeFurtherContract}.qualifies link).established false ∧
    ({beforeConfirmation with assessmentOfEarlyFollowOn := .appliesOnlyAnUpperBoundFromConfirmation}.qualifies link).established :=
  by decide +kernel

theorem form_selection_and_actual_delivery_before_the_decisive_statement_are_independent :
    (singleInformation.fulfilled singleRoute link).established ∧
    (singleFirstStatement.fulfilled singleRoute link).established false ∧
    (singleThirdStatement.fulfilled extraContactService link).established false ∧
    ({singleInformation with carrier := .established ownBus .yes,form := .standardForm .fourteen}.fulfilled singleRoute link).established ∧
    (targetedInformation.fulfilled targetedRoute link).established ∧
    ({targetedInformation with carrier := .noSuchCarrier .yes,form := .standardForm .seventeen}.fulfilled targetedRoute link).established ∧
    (wrongForm.fulfilled targetedRoute link).established false ∧
    (lateInfo.fulfilled targetedRoute link).established false ∧
    (firstStatement.deliveryTimely targetedRoute link).established false ∧
    openIssue (laterOwnReturn.fulfilled targetedRoute link) ∧
    ({laterOwnReturn with noOtherReturnContractHadBeenConcluded := .yes}.fulfilled targetedRoute link).established false ∧
    ({laterOwnReturn with noOtherReturnContractHadBeenConcluded := .yes,form := .standardForm .seventeen}.fulfilled targetedRoute link).established ∧
    openIssue (ownReturnAtStatement.fulfilled targetedRoute link) ∧
    ({ownReturnAtStatement with carrierContractConcludedBeforeStatementAtSharedMarker := .yes}.fulfilled targetedRoute link).established ∧
    (phoneAdvice.fulfilled targetedRoute link).established ∧
    ({targetedInformation with contactMode := .physicallyPresent,form := .adaptedToTheSituation .fifteen}.fulfilled
      targetedRoute link).established ∧
    openIssue ({targetedInformation with carrier := .unknown}.fulfilled targetedRoute link) :=
  by decide +kernel

theorem price_receipt_own_transport_and_qualified_insolvency_protect_specific_losses :
    (ownPrice.exposure targetedRoute link).established ∧
    (lodgingsPrice.exposure targetedRoute link).established ∧
    ({lodgingsPrice with unpaidService := .otherProvider .no}.exposure targetedRoute link).established false ∧
    ({lodgingsPrice with receipt := .found none}.exposure targetedRoute link).established false ∧
    (coveredReturn.returnAndAccommodationOwed targetedRoute link).established ∧
    openIssue (ownReturnAtSingleContact.returnAndAccommodationOwed singleRoute link) ∧
    ({ownReturnAtSingleContact with additionalOwnServiceAssigned := .yes}.returnAndAccommodationOwed singleRoute link).established ∧
    ({ownPriceAtSingleContact with additionalOwnServiceAssigned := .yes}.exposure singleRoute link).established ∧
    openIssue ({ownPrice with priceForThisComponentCents := .found 0}.exposure targetedRoute link) ∧
    (ownPrice.refund targetedRoute link insolvency serviceFailure).2 = some 21000 ∧
    (ownPrice.refund targetedRoute link insolvency (cancelledBeforeInsolvency .yes)).2 = some 21000 ∧
    (ownPrice.refund targetedRoute link insolvency (cancelledBeforeInsolvency .no)).1.established false ∧
    openIssue (ownPrice.refund targetedRoute link insolvency (cancelledBeforeInsolvency .unknown)).1 ∧
    (lodgingsPrice.refund targetedRoute link insolvency paidTwice).2 = some 33500 ∧
    (lodgingsPrice.refund targetedRoute link insolvency (secondPayment (.found 2500))).2 = some 2500 ∧
    (lodgingsPrice.refund targetedRoute link insolvency (secondPayment (.found 40000))).2 = some 33500 ∧
    openIssue (lodgingsPrice.refund targetedRoute link insolvency (secondPayment .unknown)).1 ∧
    (ownPrice.refund targetedRoute link {insolvency with kind := .applicationOnly} serviceFailure).1.established false ∧
    (ownPrice.refund targetedRoute link {insolvency with kind := .dismissedForInsufficientAssets} serviceFailure).2 = some 21000 ∧
    (ownPrice.refund targetedRoute link insolvency paidTwice).1.established false ∧
    (LinkedTravelProtection.securityCorresponds targetedRoute link (.fromSection651r 4)).established ∧
    (LinkedTravelProtection.securityCorresponds targetedRoute link (.fromSection651r 1)).established false :=
  by decide +kernel


theorem either_breach_enables_only_named_legal_referrals_and_representation_displaces_reporting :
    (properlyProtected.followOnRights targetedRoute link .withdrawalUnderSection312SixTwo).established false ∧
    (protectionMissing.followOnRights targetedRoute link .withdrawalUnderSection312SixTwo).established ∧
    (informationMissing.followOnRights targetedRoute link .travelRights651hUntil651q).established ∧
    (informationMissing.followOnRights targetedRoute link .authorisedReceiptOfPerformanceStatements651vFour).established ∧
    (informationMissing.followOnRights targetedRoute link .anyOtherClaim).established false ∧
    (reportForService.owed targetedRoute link).established ∧
    (reportForService.complied targetedRoute link).established ∧
    ({reportForService with mediatorClosedAsRepresentativeOfThatTrader := .yes}.exempt targetedRoute link).established ∧
    ({reportForService with mediatorClosedAsRepresentativeOfThatTrader := .yes}.owed targetedRoute link).established false :=
  by decide +kernel

private def finding (c : LinkedTravelServices.Case) (id source outcome : String) (g : Guard) (cents : Option Nat := none) :
    Branch String :=
  ⟨id,[source],c.combination,outcome ++ (cents.map (fun amount => s!" Betrag {amount} Cent.")).getD "",g,none⟩

private def singleCase (id description : String) (c : LinkedTravelServices.Case) (e : SingleEncounter) : PackageCase :=
  ⟨"651w-" ++ id,description,[
    finding c "linked-services-not-package" scopeSource "Die qualifizierte Zusammenstellung ist eine Vermittlung verbundener Reiseleistungen."
      ((Route.singleContact e).qualified c),
    finding c "single-encounter-with-separate-choices" contactSource "Zwei verschiedene Arten werden beim einzigen Kontakt in getrennten Vertrags- und Auswahlvorgängen vermittelt."
      (.any [e.qualifies c true,e.qualifies c false]),
    finding c "separate-payments" paymentSource "Für die getrennt ausgewählten Leistungen sind getrennte Zahlungen belegt."
      (e.qualifies c true),
    finding c "separate-commitments" separatelySource "Für die getrennt ausgewählten Leistungen bestehen getrennte Zahlungspflichten."
      (e.qualifies c false),
    finding c "scope-exception-payments" exemptionsSource "Nach den im Zahlungsweg zugeordneten Leistungen ist ein gesetzlicher Ausschluss belegt."
      (c.otherExceptions (e.serviceFile c true)),
    finding c "scope-exception-commitments" exemptionsSource "Nach den im Verpflichtungsweg zugeordneten Leistungen ist ein gesetzlicher Ausschluss belegt."
      (c.otherExceptions (e.serviceFile c false)),
    finding c "day-trip-excluded" daySource "Die kurze Reise ohne Übernachtung fällt unabhängig vom Preis unter die Tagesreiseausnahme."
      c.dayTripExcluded
  ],some c.trip.asOf,[],[]⟩

private def targetCase (id description : String) (e : TargetedOffer) : PackageCase :=
  ⟨"651w-" ++ id,description,[
    finding link "linked-services-not-package" scopeSource "Die qualifizierte Zusammenstellung ist eine Vermittlung verbundener Reiseleistungen."
      ((Route.targeted e).qualified link),
    finding link "targeted-further-contract" targetedSource "Die gezielte Vermittlung einer weiteren Reiseleistungsart ist unter der zeitlichen Regel qualifiziert."
      (e.qualifies link),
    finding link "merely-brought-into-contact" introductionSource "Der Unternehmer hat den Reisenden lediglich mit dem anderen Unternehmer in Kontakt gebracht."
      (.fact "Im konkret geprüften Verhalten ist ein bloßer Kontakt belegt" e.onlyIntroducedAnotherTrader [introductionSource])
  ],some link.trip.asOf,[],[]⟩

private def informationCase (id description : String) (p : PrecontractInformation) (r : Route) : PackageCase :=
  ⟨"651w-" ++ id,description,[
    finding link "information-owed" LinkedTravelInstructions.informationSource
      "Für die festgestellte Vermittlung ist die vorvertragliche Unterrichtung vorgeschrieben." (r.qualified link),
    finding link "information-timely" LinkedTravelInstructions.informationSource
      "Unterrichtung lag tatsächlich vor der entscheidenden Erklärung vor." (p.deliveryTimely r link),
    finding link "information-compliant" LinkedTravelInstructions.informationSource
      "Einschlägige Unterrichtung nach Art. 251 EGBGB ist nachgewiesen." (p.fulfilled r link)
  ],some link.trip.asOf,[],[]⟩

private def insuranceCase (id description : String) (p : ReceivedPrice) (i : Insolvency) (loss : LossTrigger) : PackageCase :=
  let (basis,amount) := p.refund targetedRoute link i loss
  let default := match loss with
    | .serviceFails .. => LinkedTravelProtection.failureSource
    | .fulfilsOtherDemand .. => LinkedTravelProtection.demandSource
    | _ => LinkedTravelProtection.coverageSource
  ⟨"651w-" ++ id,description,[
    finding link "security-for-received-travel-price" LinkedTravelProtection.coverageSource "Gezahlter Teilbetrag und offener zu sichernder Leistungsanspruch sind zugeordnet."
      (p.exposure targetedRoute link),
    finding link "loss-associated-with-this-insolvency" default "Der bezeichnete Verlust ist als Leistungswegfall oder tatsächliche Zahlung auf die Forderung des anderen Unternehmers belegt."
      (loss.qualifies p i link),
    finding link "deemed-insolvency" LinkedTravelProtection.equivalentSource "Zahlungsunfähigkeit oder ein gesetzlich gleichgestellter Insolvenzvorgang der Vermittlung ist belegt."
      (i.qualifies link),
    finding link "refund-for-insolvency-caused-loss" LinkedTravelProtection.coverageSource "Der konkret betroffene empfangene Teilbetrag ist von der Sicherung erfasst."
      basis amount,
    finding link "return-and-interim-accommodation" LinkedTravelProtection.returnSource "Der selbst verpflichtete Beförderer hat Rückreise und Unterkunft bis zur Rückreise zu sichern."
      (coveredReturn.returnAndAccommodationOwed targetedRoute link),
    finding link "security-rules-applied-correspondingly" LinkedTravelProtection.referenceSource "Die bezeichnete Norm zur wirksamen Sicherung des einschlägigen Vorgangs gilt entsprechend."
      (LinkedTravelProtection.securityCorresponds targetedRoute link .conditionsForPaymentsAndReturn)
  ],some link.trip.asOf,[],[]⟩

private def ownTransportAtSingleContact : PackageCase :=
  ⟨"651w-OWN-TRANSPORT-ALSO-AT-SINGLE-CONTACT",
    "Zum Einzelkontakt über zwei unterschiedliche Leistungen anderer Unternehmer kommt die demselben Vorgang zugeordnete eigene Rückbeförderung des Vermittlers.",[
    finding link "return-and-interim-accommodation" LinkedTravelProtection.returnSource "Die zugeordnete eigene Rückfahrt und Unterkunft sind auch bei der Einzelkontakt-Vermittlung zu sichern."
      ({ownReturnAtSingleContact with additionalOwnServiceAssigned := .yes}.returnAndAccommodationOwed singleRoute link),
    finding link "security-for-received-travel-price" LinkedTravelProtection.coverageSource "Der für die zugeordnete eigene Reiseleistung empfangene Teilbetrag kommt eigenständig in Betracht."
      ({ownPriceAtSingleContact with additionalOwnServiceAssigned := .yes}.exposure singleRoute link),
    finding link "return-scope-needs-assignment" LinkedTravelProtection.returnSource "Ob die eigene Rückfahrt dieser Einzelkontakt-Vermittlung zugeordnet ist, bleibt ohne Zuordnungsbeleg offen."
      (ownReturnAtSingleContact.returnAndAccommodationOwed singleRoute link)
  ],some link.trip.asOf,[],[]⟩

private def breachCase (id description : String) (registered : Compliance) : PackageCase :=
  ⟨"651w-" ++ id,description,[
    finding link "withdrawal-referred-after-breach" LinkedTravelProtection.protectionDefaultSource "Nach einer festgestellten Verletzung ist der Widerrufsanschluss nach § 312 Abs. 6 Satz 2 eröffnet."
      (registered.followOnRights targetedRoute link .withdrawalUnderSection312SixTwo),
    finding link "rights-referred-after-breach" LinkedTravelProtection.protectionDefaultSource "Die bezeichneten reiserechtlichen Rechtsbehelfe sind entsprechend anwendbar."
      (registered.followOnRights targetedRoute link .travelRights651hUntil651q)
  ],some link.trip.asOf,[],[]⟩

private def tradesCase (id description : String) (p : OtherTraderReport) : PackageCase :=
  ⟨"651w-" ++ id,description,[
    finding link "separate-trader-reports-contract" LinkedTravelInstructions.notificationSource "Der aufgrund der Vermittlung vertraglich gebundene andere Unternehmer muss den Abschluss mitteilen."
      (p.owed targetedRoute link),
    finding link "separate-trader-reported-contract" LinkedTravelInstructions.notificationSource "Der erfolgreiche Abschluss ist dem konkret berechtigten Vermittler mitgeteilt."
      (p.complied targetedRoute link),
    finding link "mediator-represented-provider" LinkedTravelInstructions.representativeSource "Die Pflicht entfällt aufgrund des nachgewiesenen Abschlusses durch den Vermittler als Vertreter."
      (p.exempt targetedRoute link)
  ],some link.trip.asOf,[],[]⟩

private def thirdReport (id description : String) (catalogue : SingleEncounter) : PackageCase :=
  let candidate : OtherTraderReport := ⟨excursion,.no,none,.unknown,.unknown⟩
  ⟨"651w-" ++ id,description,[
    finding link "separate-trader-reports-contract" LinkedTravelInstructions.notificationSource
      "Die dritte Leistung ist auf demselben gesetzlich einschlägigen Zahlungsweg zugeordnet und ihr Anbieter muss den Abschluss melden."
      (candidate.owed (.singleContact catalogue) link)
  ],some link.trip.asOf,[],[]⟩

def package : Package := ⟨"linked-travel-services-protection",
  "Vermittlung verbundener Reiseleistungen, Unterrichtung und Insolvenzschutz nach § 651w BGB",[
  singleCase "SEPARATE-PAYMENTS" "Im einzigen Kontakt werden zwei verschiedene Reiseleistungsverträge getrennt ausgewählt und bezahlt." link single,
  singleCase "SEPARATE-COMMITMENTS" "Die Reisende wählt zwei Leistungsarten getrennt aus und verpflichtet sich hinsichtlich jeder Leistung getrennt zur Zahlung." link onlySeparateCommitments,
  singleCase "COMBINED-SELECTION" "Getrennte Zahlungsvorgänge liegen vor. Der erste Leistungsgegenstand wurde nachweislich gemeinsam ausgewählt." link combinedSelection,
  singleCase "FORMAL-CONCLUSION-LATER" "Die getrennten Auswahl- und Vermittlungsvorgänge finden beim selben Kontakt statt. Ein förmlicher Vertragsschluss folgt später." link futureClosure,
  singleCase "PACKAGE-OVERRIDES" "Die konkret betrachtete Zusammenstellung ist als Pauschalreise rechtlich geprüft." {link with specificallyExaminedCombinationIsAPackage := .yes} single,
  singleCase "DAY-TRIP-FROM-PRICE-INDEPENDENT" "Die weniger als 24 Stunden dauernde Reise ohne Übernachtung kostet mehr als 500 Euro." expensiveDay single,
  singleCase "MINOR-TOURISM-EXCLUDED" "Die zweite Art ist weder wesentlich noch als wesentlich beworben und macht einen geprüften Anteil von weniger als 25 Prozent aus." linkWithTourism majorAndTour,
  singleCase "HOTEL-FROM-OTHER-CONTACT" "Die Belege enthalten zusätzlich eine Hotelbuchung aus einem anderen Kontakt. Zum geprüften Kontakt gehören nur der Bus und die geringwertige Führung." linkWithTourism unrelatedHotel,
  singleCase "TOURISM-AT-THE-LIMIT" "Die zweite Art ist eine touristische Leistung mit genau 25 Prozent des relevanten Werts." tourExactlyQuarter majorAndTour,
  targetCase "TARGETED-NOT-ONLINE-ONLY" "Ein weiterer Vertrag über eine andere Leistungsart wird konkret gezielt vermittelt." offer,
  targetCase "LAST-PERMITTED-TIME" "Der weitere Vertrag wird exakt 24 Stunden nach Bestätigung des ersten Vertrags geschlossen." atDeadline,
  targetCase "ONE-SECOND-LATE" "Der weitere Vertrag wird eine Sekunde nach dem letzten Zeitpunkt geschlossen." exceeded,
  targetCase "JUST-INTRODUCTION" "Nur ein allgemeiner Kontakt zu einem anderen Anbieter wird hergestellt." onlyIntroduced,
  targetCase "TIMELINE-INTERPRETATION-OPEN" "Weiterer Vertrag folgt dem ersten Abschluss und liegt vor dessen Bestätigung. Die Bedeutung dieser Reihenfolge bleibt im neutralen Profil offen." beforeConfirmation,
  targetCase "TIMELINE-COMPARISON-WITH-LOWER-BOUND" "Derselbe frühere Folgevertrag im künstlichen Profil, das einen Abschluss erst nach Bestätigung verlangt." {beforeConfirmation with assessmentOfEarlyFollowOn := .requiresConfirmationBeforeFurtherContract},
  targetCase "TIMELINE-COMPARISON-WITHOUT-LOWER-BOUND" "Derselbe frühere Folgevertrag im künstlichen Profil, das den Bestätigungszeitpunkt nur für die späteste Grenze verwendet." {beforeConfirmation with assessmentOfEarlyFollowOn := .appliesOnlyAnUpperBoundFromConfirmation},
  informationCase "SINGLE-FORM-16" "Die Nichtbeförderer-Vermittlung ist in einem einzelnen Kontakt vorbereitet. Das dafür einschlägige Formblatt wurde rechtzeitig bereitgestellt." singleInformation singleRoute,
  informationCase "SINGLE-FIRST-STATEMENT-TOO-EARLY" "Die erste Erklärung führt lange vor der Auswahl der zweiten Reiseleistung bereits zum ersten Abschluss. Sie ist nicht die Erklärung, die die Einzelkontakt-Vermittlung vervollständigt." singleFirstStatement singleRoute,
  informationCase "SINGLE-THIRD-STATEMENT-TOO-LATE" "Ein dritter Vertrag wird vermittelt, nachdem bereits ein vollständiges Paar unterschiedlicher Reiseleistungen zustande kam. Die spätere Erklärung begründet die erstmalige Zusammenstellung nicht." singleThirdStatement extraContactService,
  informationCase "TARGETED-FORM-15" "Der Vermittler schuldet eine Rückbeförderung selbst. Für den gezielten Folgevertrag steht das einschlägige Formblatt vor Abgabe der Reisendenerklärung zur Verfügung." targetedInformation targetedRoute,
  informationCase "WRONG-FORM" "Das gewählte Formblatt passt nicht zur als Beförderer qualifizierten Vermittlung." wrongForm targetedRoute,
  informationCase "LATE-INFORMATION" "Die zutreffenden Angaben gehen erst nach Abgabe der entscheidenden Erklärung zu." lateInfo targetedRoute,
  informationCase "FIRST-STATEMENT-IS-NOT-DECISIVE" "Die rechtzeitig vor dem Erstvertrag übermittelte Information ist ausschließlich der Erklärung zum Erstvertrag zugeordnet." firstStatement targetedRoute,
  informationCase "RETURN-CONTRACT-CLOSED-ONLY-LATER" "Der angeführte Beförderungsvertrag wird erst nach der maßgeblichen Erklärung geschlossen. Ein früher einschlägiger Vertrag ist ausdrücklich ausgeschlossen." {laterOwnReturn with noOtherReturnContractHadBeenConcluded := .yes} targetedRoute,
  informationCase "RETURN-CONTRACT-TIMING-OPEN" "Ein eigener Rückbeförderungsvertrag und die entscheidende Erklärung verwenden dieselbe Zeitmarke. Ihre Reihenfolge bleibt offen." ownReturnAtStatement targetedRoute,
  informationCase "ADAPTED-FORMAT-OFFLINE" "Die weder online noch in körperlicher Anwesenheit erfolgende Vermittlung verwendet situationsgerecht die Angaben des erforderlichen Musters." phoneAdvice targetedRoute,
  insuranceCase "OWN-SERVICE-FAILURE" "Der Vermittler hat den Reisepreis für die eigene Beförderung empfangen. Die Leistung fällt im eröffneten Verfahren aus." ownPrice insolvency serviceFailure,
  insuranceCase "PRIOR-CANCELLATION-STILL-UNREIMBURSED" "Die Fahrt war vor der Eröffnung ausgefallen, und die erhaltene Zahlung war bei Eröffnung nachweislich noch nicht erstattet." ownPrice insolvency (cancelledBeforeInsolvency .yes),
  insuranceCase "PRIOR-CANCELLATION-ALREADY-REIMBURSED" "Die vor der Eröffnung abgesagte Fahrt ist bereits erstattet." ownPrice insolvency (cancelledBeforeInsolvency .no),
  insuranceCase "PRIOR-CANCELLATION-REFUND-OPEN" "Die Fahrt war vor der Eröffnung ausgefallen. Die Erstattung bis zur Eröffnung ist ungeklärt." ownPrice insolvency (cancelledBeforeInsolvency .unknown),
  insuranceCase "SECOND-PAYMENT-TO-UNPAID-HOTEL" "Der Reisende bezahlt die erbrachte Hotelposition nochmals an den nicht befriedigten Hotelbetrieb." lodgingsPrice insolvency paidTwice,
  insuranceCase "SECOND-PAYMENT-OF-PART-ONLY" "Der Reisende zahlt für die erbrachte Hotelposition von der offenen Aufforderung zunächst 25 Euro an den nicht befriedigten Hotelbetrieb." lodgingsPrice insolvency (secondPayment (.found 2500)),
  insuranceCase "SECOND-PAYMENT-AMOUNT-OPEN" "Eine Zahlung an den nicht befriedigten Betrieb ist nachgewiesen. Der Betrag der zweiten Zahlung ist noch offen." lodgingsPrice insolvency (secondPayment .unknown),
  insuranceCase "DIRECT-PAYMENT-NO-MEDIATOR-RECEIPT" "Der Reisende zahlt direkt an die Pension. Ein Empfang durch den Vermittler ist ausdrücklich ausgeschlossen." {lodgingsPrice with receipt := .found none} insolvency paidTwice,
  insuranceCase "INSOLVENCY-APPLICATION-ONLY" "Ein Antrag ist gestellt. Eröffnung und Abweisung mangels Masse liegen nicht vor." ownPrice {insolvency with kind := .applicationOnly} serviceFailure,
  insuranceCase "INSOLVENCY-DISMISSAL-FOR-NO-ASSETS" "Die Eröffnung erfolgte mangels Masse nicht. Die gesetzlich gleichgestellte Abweisung ist festgestellt." ownPrice {insolvency with kind := .dismissedForInsufficientAssets} serviceFailure,
  ownTransportAtSingleContact,
  breachCase "NO-DEFAULT" "Vorvertragliche Unterrichtung und konkret erforderliche wirksame Absicherung sind belegt." properlyProtected,
  breachCase "SECURITY-DEFAULT" "Die für genau den angenommenen Reisepreis erforderliche Sicherung ist nach ausdrücklicher Prüfung nicht geleistet." protectionMissing,
  breachCase "DISCLOSURE-DEFAULT" "Trotz tatsächlich entstandener Vermittlung fehlt die nach Art. 251 erforderliche Information." informationMissing,
  tradesCase "OTHER-TRADER-REPORTS" "Die selbst vertragsschließende Pension informiert den Vermittler über den festgestellten Abschluss." reportForService,
  thirdReport "THIRD-NOT-IN-PAYMENT-ROUTE" "Zwei Leistungen sind getrennt bezahlt. Deren Vermittlung steht fest. Für die dritte Leistung ist sowohl die gesonderte Zahlung als auch die gesonderte Verpflichtung ausgeschlossen." unqualifiedTour,
  thirdReport "THIRD-MEMBERSHIP-OPEN" "Die qualifizierte Vermittlung zweier Leistungen wird durch separat bezahlte Buchungen belegt. Die entsprechende Zuordnung der zusätzlichen Führung bleibt ungeklärt." openTour,
  tradesCase "REPRESENTATIVE-EXCEPTION" "Der Vermittler schloss den Vertrag als Vertreter genau des betroffenen anderen Unternehmers." {reportForService with mediatorClosedAsRepresentativeOfThatTrader := .yes},
  tradesCase "REPRESENTATIVE-ROLE-UNKNOWN" "Ob der Vermittler den Vertrag für die Pension als Vertreter schloss, bleibt offen." {reportForService with mediatorClosedAsRepresentativeOfThatTrader := .unknown}
  ]⟩

end GermanLegalLean.BGB.LinkedTravelServiceCases
