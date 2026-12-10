import GermanLegalLean.Statutes.BGB.LinkedTravelProtection
import GermanLegalLean.Statutes.BGB.PackageTravelUnilateralChangesCases

namespace GermanLegalLean.Verification.IndependentLinkedTravelScope
open BGB.LinkedTravelServices
open BGB.LinkedTravelInstructions
open BGB.LinkedTravelProtection
open BGB.LinkedOnlineTravel (ServiceContract)
open BGB.PackageTravelContracts (Service)
open BGB.PackageTravelContractCases (tick event carrier hotel tour tourism limits openIssue)
open BGB.PackageTravelUnilateralChangesCases (expedition delivery)

private def file : BGB.LinkedTravelServices.Case :=
  ⟨expedition,"Reiseteilleistungen T23","Vermittler A23",.yes,.no,limits,tourism,.unknown⟩
private def service (label party : String) (shape : Service) (atTime : Nat) : ServiceContract :=
  ⟨expedition.id,label,expedition.traveller,party,shape,event ("Abschluss " ++ label) atTime,.found 24000,.yes,.yes⟩
private def firstRide := service "Andere Fahrt B9" "Anbieter B9" carrier 160
private def hotelBooked := service "Vor Ort gesondert gebuchte Unterkunft G1" "Hotelier G1" hotel 320
private def tourOffer := service "Kleine touristische Leistung T2" "Reiseleiter E8" tour 400
private def optionalHotel := service "Andere Unterkunft außerhalb der geprüften Sitzung M7" "Hotelier M7" hotel 720
private def meeting : Encounter := ⟨file.combination,file.mediator,expedition.traveller,"Belegter Kontakt K13",
  "Vermittlungsstelle K13",event "Einmaliger Kontakt beginnt" 60,.found (tick 490),.yes⟩
private def choice (b : ServiceContract) (select mediation payment commitment : Nat) : SeparateChoice :=
  ⟨meeting.identity,b,event ("Auswahl " ++ b.id) select,event ("Eigenständige Vermittlung " ++ b.id) mediation,.yes,.yes,
    .found (event ("Zahlung " ++ b.id) payment),.yes,.found (event ("Einzelne Zahlungsverpflichtung " ++ b.id) commitment),.yes⟩
private def transport := choice firstRide 90 110 185 145
private def hotelChoice := choice hotelBooked 240 250 335 310
private def tourismChoice := choice tourOffer 350 380 420 392
private def sameVisit : SingleEncounter := ⟨meeting,[transport,hotelChoice],.yes⟩
private def noSeparatedPayment := {
  tourismChoice with paymentSeparatelyForThisService := .no,commitmentSeparatelyForThisService := .no }
private def withUnqualifiedThird := {sameVisit with choices := [transport,hotelChoice,noSeparatedPayment]}
private def foreignChoice := {(choice optionalHotel 630 650 730 710) with session := "Andere Sitzung derselben Reise"}
private def effectivelyMinor := {sameVisit with choices := [transport,tourismChoice]}
private def minorAndWrongAddition := {sameVisit with choices := [transport,tourismChoice,foreignChoice]}
private def minorReview : BGB.LinkedTravelServices.Case := {
  file with tourismScopeServices := .found [firstRide.performance.id,tourOffer.performance.id] }

private def ownRide := service "Eigenständig geschlossene Fahrt T23" file.mediator carrier 150
private def targetHotel := service "Vermitteltes Einzelhotel H51" "Beherbergung U22" hotel 610
private def offer : TargetedOffer := ⟨ownRide,.concludedByMediator .yes,event "Bestätigung der eigenen Fahrt" 200,.yes,
  targetHotel,event "Gezielte Weitervermittlung" 390,.yes,.no,.unknown,.unknown,.openInterpretation⟩
private def linked : Route := .targeted offer
private def note (label : String) (issued reached : Nat) :=
  {delivery label file.mediator expedition.traveller issued reached with contract := file.combination}
private def targetedInfo : PrecontractInformation := {
  communication := note "Angaben des Vermittlers" 430 465
  decisive := ⟨targetHotel,event "Erklärung zum fremden Vertrag" 530,.yes,.unknown,.unknown⟩
  carrier := .established ownRide .yes
  contactMode := .online
  form := .standardForm .fifteen
  contentsCorrectAndCompleteForSelectedAnnex := .yes
  clear := .yes
  understandable := .yes
  prominent := .yes }
private def subsequentReturn := {
  ownRide with id := "Spätere Sonderrückfahrt", concluded := event "Späterer Rückvertrag S10" 660 }
private def laterCarrier := {targetedInfo with carrier := .established subsequentReturn .yes}
private def firstInfo := {
  targetedInfo with
  communication := note "Angaben vor der eigenen Fahrt" 105 115
  decisive := ⟨ownRide,event "Erklärung zur eigenen Fahrt" 130,.yes,.unknown,.unknown⟩ }
private def infoAtMeeting := {
  targetedInfo with
  communication := note "Angaben zum einmaligen Besuch" 185 205
  decisive := ⟨hotelBooked,event "Erklärung zur Unterkunft" 275,.yes,.unknown,.unknown⟩
  carrier := .noSuchCarrier .yes
  form := .standardForm .sixteen }
private def firstDuringMeeting := {
  infoAtMeeting with
  communication := note "Angaben schon vor der ersten Auswahl" 67 75
  decisive := ⟨firstRide,event "Nur Erklärung zum anfänglichen Fahrschein" 130,.yes,.unknown,.unknown⟩ }
private def receivedPrice : ReceivedPrice := ⟨targetHotel,file.combination,file.mediator,"Hotelpreis H51-Q8",
  .found (some (event "Vermittler nimmt Hotelpreis entgegen" 670)),.found 32500,.yes,.otherProvider .yes,.unknown⟩
private def bankrupt : Insolvency := ⟨file.mediator,file.combination,event "Verfahren vor Gericht eröffnet" 820,.proceedingOpened⟩
private def repeatPayment (amount : BGB.Obligations.Datum Nat) : LossTrigger :=
  .fulfilsOtherDemand targetHotel.provider
    (event "Aufforderung für unbezahlte bereits erbrachte Unterkunft" 910)
    (event "Die Person erfüllt diese Aufforderung" 960) .yes .yes amount

set_option maxRecDepth 18000
set_option maxHeartbeats 65000000

theorem exactly_two_valid_choices_and_exclusion_of_unqualified_third :
    (sameVisit.qualifies file true).established ∧ (sameVisit.qualifies file false).established ∧
    (Route.involves (.singleContact sameVisit) file hotelBooked).established ∧
    (withUnqualifiedThird.qualifies file true).established ∧
    (noSeparatedPayment.transaction true file).1.established false ∧
    (noSeparatedPayment.transaction false file).1.established false ∧
    (Route.involves (.singleContact withUnqualifiedThird) file tourOffer).established false := by decide +kernel

theorem tourism_is_assessed_for_the_actual_collection :
    (foreignChoice.bound meeting minorReview).established false ∧
    (effectivelyMinor.qualifies minorReview true).established false ∧
    (minorAndWrongAddition.qualifies minorReview true).established false ∧
    (sameVisit.qualifies minorReview true).established ∧
    openIssue (effectivelyMinor.qualifies {
      minorReview with tourismScopeServices := .found [optionalHotel.performance.id] } true) := by decide +kernel

theorem only_the_declaration_for_the_targeted_further_contract_activates_the_notice_rule :
    (targetedInfo.fulfilled linked file).established ∧
    (firstInfo.decisive.bound linked file).established false ∧
    (firstInfo.deliveryTimely linked file).established false ∧
    ({targetedInfo with communication := note "Zu spätes Formblatt" 500 531}.deliveryTimely linked file).established false := by decide +kernel

theorem the_current_carrier_role_controls_the_notice_form :
    (targetedInfo.fulfilled linked file).established ∧
    openIssue (laterCarrier.fulfilled linked file) ∧
    ({laterCarrier with noOtherReturnContractHadBeenConcluded := .yes}.fulfilled linked file).established false ∧
    ({laterCarrier with
       noOtherReturnContractHadBeenConcluded := .yes
       form := .standardForm .seventeen}.fulfilled linked file).established := by decide +kernel

theorem repeat_payment_is_bounded_by_both_allocated_amounts :
    (receivedPrice.refund linked file bankrupt (repeatPayment (.found 800))).1.established ∧
    (receivedPrice.refund linked file bankrupt (repeatPayment (.found 800))).2 = some 800 ∧
    (receivedPrice.refund linked file bankrupt (repeatPayment (.found 41200))).2 = some 32500 ∧
    openIssue (receivedPrice.refund linked file bankrupt (repeatPayment .unknown)).1 ∧
    (receivedPrice.refund linked file bankrupt (repeatPayment .unknown)).2 = none := by decide +kernel

theorem targeted_deadline_and_ordinary_representation :
    ({offer with second.concluded := event "Innerhalb von 24 Stunden" (200 + 86400)}.qualifies file).established ∧
    ({offer with second.concluded := event "Jenseits von 24 Stunden" (201 + 86400)}.qualifies file).established false ∧
    ({offer with onlyIntroducedAnotherTrader := .yes}.qualifies file).established false ∧
    ((⟨targetHotel,.yes,none,.unknown,.unknown⟩ : OtherTraderReport).exempt linked file).established ∧
    ((⟨targetHotel,.no,none,.unknown,.unknown⟩ : OtherTraderReport).owed linked file).established := by decide +kernel

theorem initial_choice_before_any_other_selection_cannot_trigger_the_joint_notice :
    (infoAtMeeting.fulfilled (.singleContact sameVisit) file).established ∧
    firstDuringMeeting.decisive.statement.atTime < firstRide.concluded.atTime ∧
    firstRide.concluded.atTime < hotelChoice.selected.atTime ∧
    (firstDuringMeeting.decisive.bound (.singleContact sameVisit) file).established false ∧
    (firstDuringMeeting.fulfilled (.singleContact sameVisit) file).established false := by decide +kernel

#print axioms exactly_two_valid_choices_and_exclusion_of_unqualified_third
#print axioms tourism_is_assessed_for_the_actual_collection
#print axioms only_the_declaration_for_the_targeted_further_contract_activates_the_notice_rule
#print axioms the_current_carrier_role_controls_the_notice_form
#print axioms repeat_payment_is_bounded_by_both_allocated_amounts
#print axioms targeted_deadline_and_ordinary_representation
#print axioms initial_choice_before_any_other_selection_cannot_trigger_the_joint_notice
end GermanLegalLean.Verification.IndependentLinkedTravelScope
