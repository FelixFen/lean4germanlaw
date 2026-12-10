import GermanLegalLean.Statutes.BGB.GuestSchoolCloseout
import GermanLegalLean.Statutes.BGB.PackageTravelCureCases

namespace GermanLegalLean.Verification.IndependentGuestSchoolStay

open BGB.GuestSchoolStay
open BGB.GuestSchoolCloseout
open BGB.PackageTravelContractCases (tick event rider limits openIssue)
open BGB.PackageTravelUnilateralChangesCases (expedition booking delivery day)
open BGB.PackageTravelDefectsCases (hotelDue)
open BGB.PackageTravelCureCases (problem ordinaryRequest fixedPeriod)
open BGB.PackageTravelTermination (Termination Closeout FinishingMeasure)

private def exchange : BGB.GuestSchoolStay.Case :=
  ⟨expedition,rider,limits,"Fia als Gastschülerin",.yes,"Deutschland","Aufnahmestaat A",.yes,.yes,.school (.found 3) .yes,.no,.yes⟩
private def pupilInput : Cooperation := ⟨rider.id,exchange.pupil,.yes,.yes⟩
private def familyPhase : PerformancePhase := ⟨rider.id,exchange.pupil,.found (tick (34 * day)),.found (tick (36 * day)),.yes⟩
private def schoolPhase : PerformancePhase := ⟨rider.id,exchange.pupil,.found (tick (36 * day)),.found (tick (40 * day)),.yes⟩
private def familyPlacement : HostFamilyPerformance := ⟨rider.id,exchange.pupil,"Erste Gastfamilie G3",
  event "Tatsächliche Aufnahme in die geeignete Familie im Aufnahmeland" (35 * day),.yes,.yes,.yes,familyPhase⟩
private def organisedSchool : SchoolPerformance := ⟨rider.id,exchange.pupil,"Zugeordnete Bildungseinrichtung",
  event "Einverständnis der Schule bis zum Ende des Aufenthalts" (33 * day),.yes,schoolPhase⟩
private def dates : StayTimeline := ⟨rider.id,.found (tick (34 * day)),.ended (event "Tatsächliches Ende nach früherer Beendigung" (40*day)),
  .found (tick (20 * day)),.yes,.found (some (event "Die Reise hat tatsächlich begonnen" (34 * day)))⟩
private def backsOut : BGB.GuestSchoolCloseout.ExitNotice := ⟨delivery "Reisender erklärt den Rücktritt" expedition.traveller rider.organiser
  (24 * day) (24 * day + 10),.yes,.no,.unknown,.unknown,.unknown⟩
private def orientation : Preparation := ⟨rider.id,exchange.pupil,event "Angemessene Vorbereitung des Gastschülers" (19 * day),.yes,.unknown⟩
private def advance : AdvanceInformation := ⟨delivery "Zutreffende Familien- und Ansprechpartnerdaten" rider.organiser expedition.traveller
  (20 * day - 20) (20 * day),exchange.pupil,⟨"Gastfamilie G3","Familie G3","Eigene vollständige Anschrift",.yes⟩,
  ⟨"Abhilfestelle AB","Verantwortliche Person","Gesichertes Telefon im Aufnahmeland",exchange.hostState,.yes⟩,.unknown⟩
private def conditions : CompensationConditions := ⟨orientation,advance,.no⟩
private def lateFamilyArrival := {advance with
  communication := delivery "Versand fristgemäß, Ankunft verspätet" rider.organiser expedition.traveller (20 * day - 20) (20 * day + 1)}
private def reason : ExplanationRequest := ⟨backsOut.declaration.issued.name,
  delivery "Der Veranstalter verlangt beziffert 350 Euro Entschädigung" rider.organiser expedition.traveller (25 * day) (25 * day + 5),
  delivery "Der Reisende verlangt Begründung dieser Entschädigungshöhe" expedition.traveller rider.organiser (25 * day + 40) (25 * day + 90),.yes,.found 35000,.unknown⟩
private def defectMoment := tick (hotelDue + 4300)
private def cancel : BGB.GuestSchoolCloseout.ExitNotice :=
  ⟨delivery "Kündigung des Aufenthaltvertrags" expedition.traveller rider.organiser (hotelDue + 4250) (hotelDue + 4300),.no,.yes,.unknown,.unknown,.unknown⟩
private def adverse651l : Section651lFinding := ⟨rider.id,expedition.id,expedition.traveller,rider.organiser,.found defectMoment,.no⟩
private def earlyExit := {cancel with
  declaration := delivery "Ordentliche Kündigung vor Antritt des Aufenthalts" expedition.traveller rider.organiser (25 * day - 100) (25 * day - 40)}
private def winding : WindingUp := ⟨cancel,.otherwiseAssessed adverse651l⟩
private def windingBeforeBeginning : WindingUp := ⟨earlyExit,.otherwiseAssessed {adverse651l with evaluatedAt := .found (tick (25 * day - 40))}⟩
private def price : PriceAccount := ⟨rider.id,cancel.declaration.issued.name,.found 24000,.yes⟩
private def earlyPrice : PriceAccount := {price with ending := earlyExit.declaration.issued.name}
private def lodging : NecessaryMeasure := ⟨rider.id,cancel.declaration.issued.name,"Unterkunft bis zur konkreten Heimreise",.yes⟩
private def travelBack : TransportMeasure := ⟨{lodging with measure := "Noch nötige Heimreise"},exchange.pupil,.yes⟩
private def noLongerNeededTransport : TransportMeasure := ⟨{lodging with
  measure := "Der schon sicher zurückgekehrte Schüler braucht keine weitere Rückbeförderung"
  necessaryBecauseOfThisTermination := .no},exchange.pupil,.yes⟩
private def ordinaryLaw : Termination := ⟨problem,.expired ordinaryRequest fixedPeriod,⟨rider.id,problem.id,defectMoment,.yes⟩,
  ⟨cancel.declaration,.unknown⟩,.yes,.no,.unknown⟩
private def substitute : WindingUp := ⟨cancel,.checkedRule booking ordinaryLaw⟩
private def lAccommodation : FinishingMeasure := ⟨rider.id,cancel.declaration.issued.name,"Unterkunft nach § 651l Abs. 3",.yes⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 60000000

theorem three_month_boundary_and_analogy_are_independent_of_early_actual_end :
    exchange.longSchool.established ∧
    ({exchange with activity := .school (.found 2) .yes}.applies).established false ∧
    ({exchange with activity := .school (.found 2) .yes,applicationAgreedForShortOrInternship := .yes}.applies).established ∧
    ({exchange with activity := .internship .yes}.applies).established false ∧
    ({exchange with activity := .internship .yes,applicationAgreedForShortOrInternship := .yes}.applies).established ∧
    (exchange.corresponds (.section651a 5)).established ∧
    (exchange.corresponds (.section651a 3)).established false ∧
    (exchange.corresponds .section651c).established false ∧
    (exchange.corresponds (.section651d 5)).established false ∧
    (exchange.corresponds (.section651eThrough651t .returnAndPrepayment)).established := by decide +kernel

theorem qualifying_performance_and_beneficiary_are_to_be_examined_in_both_domains :
    (familyPlacement.satisfies pupilInput exchange).established ∧ (organisedSchool.satisfies pupilInput exchange).established ∧
    ({familyPlacement with careAppropriateUnderLocalConditions := .no}.satisfies pupilInput exchange).established false ∧
    ({familyPlacement with pupil := "Anderer Gastschüler"}.satisfies pupilInput exchange).established false ∧
    openIssue ({organisedSchool with conditionsActuallyEnableRegularAttendance := .unknown}.satisfies pupilInput exchange) ∧
    ({organisedSchool with conditionsActuallyEnableRegularAttendance := .no}.satisfies pupilInput exchange).established false ∧
    (({pupilInput with cooperationForRegularAttendance := .no}).homeOwed exchange).established ∧
    (({pupilInput with cooperationForRegularAttendance := .no}).schoolOwed exchange).established false := by decide +kernel

theorem predeparture_withdrawal_survives_missing_advice_and_only_timely_actual_advice_can_unlock_compensation :
    (backsOut.withdrawal exchange dates (fun _ => .top)).established ∧
    (conditions.compensationMayBeDemanded backsOut exchange dates).established ∧
    ({conditions with advice := lateFamilyArrival}.compensationMayBeDemanded backsOut exchange dates).established false ∧
    ({conditions with advice.family.familyAssignedForArrivalOfThisPupil := .no}.compensationMayBeDemanded backsOut exchange dates).established false ∧
    ({conditions with advice.localContact.state := "Anderer Aufenthaltsstaat"}.compensationMayBeDemanded backsOut exchange dates).established false ∧
    ({conditions with advice.localContact.actuallyReachableAndCanTakeRequestsForRemedy := .no}.compensationMayBeDemanded backsOut exchange dates).established false ∧
    ({conditions with preparation.performed := event "Vorbereitung nach dem Rücktritt" (25 * day)}.compensationMayBeDemanded backsOut exchange dates).established false := by decide +kernel

theorem section_651l_availability_displaces_the_special_balance_and_measures_without_separate_exercise :
    (winding.specialCloseout exchange dates).established ∧
    (price.balance winding exchange dates).2 = some 34000 ∧
    (lodging.owed winding exchange dates).established ∧
    (travelBack.owed winding exchange dates).established ∧
    (substitute.displaced exchange dates).established ∧
    (price.balance substitute exchange dates).2 = none ∧
    (lodging.owed substitute exchange dates).established false ∧
    (ordinaryLaw.operative booking expedition).established false ∧
    (lAccommodation.owed (.terminated {ordinaryLaw with declaresTerminationOfThisTrip := .yes}) booking expedition).established := by decide +kernel

private def privateVisitBeforeContract := {familyPlacement with
  actuallyPlaced := event "Vor dem Vertrag schon erfolgter unabhängiger Besuch dieser Familie" 75}
private def afterClosingOfStay := {organisedSchool with
  arrangementsMade := event "Schulplatz erst nach Ende desselben Aufenthalts organisiert" (41 * day)}
private def earlySchool := {organisedSchool with
  arrangementsMade := event "Frühe Vorbereitung des späteren Schulabschnitts" 100}

theorem performance_is_dated_in_the_respective_stage_and_school_can_be_prepared_before_departure :
    (privateVisitBeforeContract.satisfies pupilInput exchange).established false ∧
    (afterClosingOfStay.satisfies pupilInput exchange).established false ∧
    (organisedSchool.satisfies pupilInput exchange).established ∧
    (earlySchool.satisfies pupilInput exchange).established ∧
    openIssue ({familyPlacement with phase.begins := .unknown}.satisfies pupilInput exchange) := by decide +kernel

private def departureAtCancellation : StayTimeline := {dates with
  actualDeparture := .found (some ⟨"Antritt bei derselben Zeitmarke wie Zugang",defectMoment,.yes⟩)}

theorem after_actual_departure_even_if_same_time_is_required_for_the_special_winding_up :
    (windingBeforeBeginning.specialCloseout exchange dates).established false ∧
    (earlyPrice.balance windingBeforeBeginning exchange dates).2 = none ∧
    ({lodging with ending := earlyExit.declaration.issued.name}.owed windingBeforeBeginning exchange dates).established false ∧
    openIssue (winding.specialCloseout exchange {dates with actualDeparture := .unknown}) ∧
    (winding.specialCloseout exchange {dates with actualDeparture := .found none}).established false ∧
    openIssue (winding.specialCloseout exchange departureAtCancellation) ∧
    ({winding with exit.receivedAfterDepartureAtSharedMark := .yes}.specialCloseout exchange departureAtCancellation).established := by decide +kernel

theorem additional_return_requires_a_concretely_necessary_measure :
    (noLongerNeededTransport.necessary.owed winding exchange dates).established false ∧
    (noLongerNeededTransport.owed winding exchange dates).established false ∧
    (travelBack.owed winding exchange dates).established := by decide +kernel

theorem a_demand_excluded_by_extraordinary_circumstances_still_requires_explanation_if_asked :
    let obstructed := {conditions with exceptionalCircumstancesExcludeUnderSection651h := .yes}
    (obstructed.referredCompensation backsOut exchange dates).established ∧
    (obstructed.compensationMayBeDemanded backsOut exchange dates).established false ∧
    (reason.reasoningOwed conditions backsOut exchange dates).established ∧
    (reason.reasoningOwed obstructed backsOut exchange dates).established ∧
    openIssue ({reason with amountDemanded := .unknown}.reasoningOwed obstructed backsOut exchange dates) := by decide +kernel

private def advancedDeparture : StayTimeline := {dates with
  actualDeparture := .found (some (event "Die vereinbart vorgezogene Reise ist schon begonnen" (23 * day)))}

private def departureAtWithdrawal : StayTimeline := {dates with
  actualDeparture := .found (some (event "Tatsächlicher Antritt und Rücktritt haben gleiche Zeitmarke" (24 * day + 10)))}

theorem withdrawal_uses_actual_departure_where_established_and_shared_time_needs_consistent_evidence :
    let contradictory := {backsOut with receivedBeforeDepartureAtSharedMark := .yes,receivedAfterDepartureAtSharedMark := .yes}
    (backsOut.withdrawal exchange advancedDeparture (fun _ => .top)).established false ∧
    (conditions.compensationMayBeDemanded backsOut exchange advancedDeparture).established false ∧
    (backsOut.withdrawal exchange {dates with actualDeparture := .found none} (fun _ => .top)).established ∧
    openIssue (backsOut.withdrawal exchange {dates with actualDeparture := .unknown} (fun _ => .top)) ∧
    openIssue (backsOut.withdrawal exchange departureAtWithdrawal (fun _ => .top)) ∧
    ({backsOut with receivedBeforeDepartureAtSharedMark := .yes}.withdrawal exchange departureAtWithdrawal (fun _ => .top)).established ∧
    ({backsOut with receivedBeforeDepartureAtSharedMark := .no}.withdrawal exchange departureAtWithdrawal (fun _ => .top)).established false ∧
    openIssue (contradictory.withdrawal exchange departureAtWithdrawal (fun _ => .top)) := by decide +kernel

#print axioms three_month_boundary_and_analogy_are_independent_of_early_actual_end
#print axioms qualifying_performance_and_beneficiary_are_to_be_examined_in_both_domains
#print axioms predeparture_withdrawal_survives_missing_advice_and_only_timely_actual_advice_can_unlock_compensation
#print axioms section_651l_availability_displaces_the_special_balance_and_measures_without_separate_exercise
#print axioms performance_is_dated_in_the_respective_stage_and_school_can_be_prepared_before_departure
#print axioms after_actual_departure_even_if_same_time_is_required_for_the_special_winding_up
#print axioms additional_return_requires_a_concretely_necessary_measure
#print axioms a_demand_excluded_by_extraordinary_circumstances_still_requires_explanation_if_asked

#print axioms withdrawal_uses_actual_departure_where_established_and_shared_time_needs_consistent_evidence

end GermanLegalLean.Verification.IndependentGuestSchoolStay
