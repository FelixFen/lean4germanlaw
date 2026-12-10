import GermanLegalLean.Statutes.BGB.PackageTravelChangeOffersCases
import GermanLegalLean.Statutes.BGB.PackageTravelRescissionCases

namespace GermanLegalLean.BGB.IndependentPackageTravelChanges

open PackageTravelChangeEvidence (Declaration)
open PackageTravelUnilateralChanges (PriceIncrease PriceNotice)
open PackageTravelUnilateralChangesCases (day booking expedition schedule delivery notice increase increaseNotice
  decrease excess expenseRequest reservations minor)
open PackageTravelChangeOffers (Acceptance Reply ReplyFile)
open PackageTravelChangeOffersCases (proposed properlyInformed otherOffer withReplacement alternative comparison equivalent responds)
open PackageTravelRescission (CompensationMethod)
open PackageTravelRescissionCases (travellerExit blocked byObstacle organiserAt affected closedWith noException individual
  minimum byMinimum demand query refund fullRefund tariff)
open PackageTravelContractCases (tick event rider openIssue)

set_option maxRecDepth 4096
set_option maxHeartbeats 30000000

private def exactIncrease : PriceIncrease := {increase with
  costChange.cause := .exchangeRate .yes
  costChange.occurrence := event "Kursänderung nach Vertragsschluss" 215}

private def exactNotice : PriceNotice := {increaseNotice with
  notice := notice "Nachweis der achtprozentigen Kursanpassung" 230 (15 * day)
  aboutCostEvent := exactIncrease.costChange.occurrence.name}

private def separateNotice : Declaration := delivery "Falscher Empfänger" rider.organiser "Reisevermittlung Fremd" 230
  (15 * day)

theorem statutory_price_limit_is_inclusive_only_in_the_matching_notice_and_case :
    (exactNotice.effective exactIncrease booking schedule expedition).established ∧
    ({exactNotice with announcedCents := .found 4641}.effective {exactIncrease with cents := .found 4641}
      booking schedule expedition).established false ∧
    ({ exactNotice with
      notice.declaration := separateNotice
     }.effective exactIncrease booking schedule expedition).established false ∧
    ({ exactNotice with
      aboutCostEvent := "Anderes Kursereignis"
     }.effective exactIncrease booking schedule expedition).established false ∧
    openIssue (exactNotice.effective exactIncrease booking
      {schedule with twentyDayBoundary := .unknown} expedition) := by decide

theorem the_nonprice_notice_distinguishes_unknown_importance_from_missing_emphasis :
    (minor.effective booking schedule expedition).established ∧
    openIssue ({minor with insignificant := .unknown}.effective booking schedule expedition) ∧
    ({minor with notice.prominent := .no}.effective booking schedule expedition).established false := by decide

theorem price_reduction_benefits_the_traveller_despite_missing_downward_price_clause_notice :
    (decrease.entitled booking schedule expedition).established ∧
    ({ decrease with
      reservations.expresslyMentionsDutyToReducePrice := .no
     }.entitled booking schedule expedition).established ∧
    ({ decrease with
      reservations.priceIncreaseProvided := .no
     }.entitled booking schedule expedition).established false ∧
    ({ excess with
      paidOnCurrentTravelPrice := .found 53000
     }.repayable decrease booking schedule expedition).established false ∧
    (expenseRequest.proofOwed excess decrease booking schedule expedition).established := by decide

theorem timely_change_offer_and_required_article_250_information_are_different_findings :
    (proposed.underlyingOffer booking schedule expedition).established ∧
    (proposed.informationProvided properlyInformed booking expedition).established ∧
    (proposed.informationProvided {properlyInformed with statesPriceIncreaseCalculation := .no}
      booking expedition).established false ∧
    openIssue (proposed.informationProvided {properlyInformed with statesFictionAfterSilence := .unknown}
      booking expedition) ∧
    (withReplacement.optionalTrip booking schedule expedition alternative.packageId).established ∧
    (withReplacement.optionalTrip booking schedule expedition "Ersatzreise aus anderer Akte").established false ∧
    (otherOffer.informationProvided {properlyInformed with
      statesPriceConsequencesOfOtherChange := .no} booking expedition).established false := by decide

theorem travellers_local_exception_and_organisers_obstacle_have_different_requirements :
    (travellerExit.noCompensation (closedWith affected) booking schedule expedition).established ∧
    (travellerExit.noCompensation (closedWith {affected with placeOfOccurrence := .found .elsewhere})
      booking schedule expedition).established false ∧
    (travellerExit.noCompensation (closedWith {affected with circumstance.outsideTheInvokingPartysControl := .no})
      booking schedule expedition).established false ∧
    ((organiserAt (7 * day)).organiserExercised (byObstacle blocked) booking schedule expedition).established ∧
    ((organiserAt (7 * day)).organiserExercised (byObstacle {blocked with
      withdrawalLegallyPromptAfterKnowledge := .no}) booking schedule expedition).established false := by decide

theorem statutory_and_earlier_contractual_minimum_attendance_limits_apply_independently :
    ((organiserAt (15 * day)).organiserExercised (byMinimum minimum) booking schedule expedition).established ∧
    ((organiserAt (15 * day + 1)).organiserExercised (byMinimum minimum) booking schedule expedition).established false ∧
    ((organiserAt (15 * day)).organiserExercised
      (byMinimum {minimum with latestContractualDeclaration := .found (tick (14 * day))})
      booking schedule expedition).established false ∧
    openIssue ((organiserAt (15 * day)).organiserExercised
      (byMinimum {minimum with participantsAtWithdrawal := .unknown}) booking schedule expedition) := by decide

theorem individual_amount_uses_two_separately_evidenced_subtractions :
    (CompensationMethod.individual individual).amountCents travellerExit noException booking schedule expedition = some 43000 ∧
    (CompensationMethod.individual {individual with actualSavings := .found 1000}).amountCents
      travellerExit noException booking schedule expedition = some 53000 ∧
    (CompensationMethod.individual {individual with actualOtherEarnings := .found 0}).amountCents
      travellerExit noException booking schedule expedition = some 47000 ∧
    (CompensationMethod.individual {individual with actualOtherEarnings := .unknown}).amountCents
      travellerExit noException booking schedule expedition = none := by decide

#print axioms statutory_price_limit_is_inclusive_only_in_the_matching_notice_and_case
#print axioms the_nonprice_notice_distinguishes_unknown_importance_from_missing_emphasis
#print axioms price_reduction_benefits_the_traveller_despite_missing_downward_price_clause_notice
#print axioms timely_change_offer_and_required_article_250_information_are_different_findings
#print axioms travellers_local_exception_and_organisers_obstacle_have_different_requirements
#print axioms statutory_and_earlier_contractual_minimum_attendance_limits_apply_independently
#print axioms individual_amount_uses_two_separately_evidenced_subtractions

private def earlyWithdrawal : Reply := responds proposed "Erste Wahl: bereits wirksam zurückgetreten" .declaresWithdrawal
  (8 * day) (9 * day)
private def laterAcceptance : Reply := responds proposed "Späterer Versuch der Annahme desselben Angebots" .acceptsChange
  (10 * day) (11 * day)
private def sameMomentAcceptance : Reply := responds proposed "Widersprechender gleichzeitiger Zugang" .acceptsChange
  (8 * day + 20) (9 * day)
private def completeHistory : ReplyFile := ⟨[laterAcceptance,earlyWithdrawal],.yes,.unknown⟩
private def simultaneous : ReplyFile := {completeHistory with recorded := [earlyWithdrawal,sameMomentAcceptance]}
private def partialHistory : ReplyFile := ⟨[earlyWithdrawal],.unknown,.found (tick (9 * day))⟩
private def concurrentChange := {minor with
  notice := notice "Abgabe in derselben Zeitmarke wie Vertragsschluss" 210 (10 * day)}
private def futureObstacle := {blocked with
  circumstances.circumstance := event "Ereignis tritt nach dem wirksamen Rücktritt ein" (9 * day)}
private def paidToStranger := {fullRefund with
  actualRecipient := "Unbeteiligte Dritte Barbara"
  paid := event "Überweisung an unbeteiligte Dritte" (12 * day)}

theorem an_earlier_effective_withdrawal_exhausts_the_offer_independently_of_list_order :
    (earlyWithdrawal.organiserLosesPrice proposed booking schedule expedition completeHistory).established ∧
    (laterAcceptance.acceptsChange proposed booking schedule expedition completeHistory).established false ∧
    (earlyWithdrawal.withdraws proposed booking schedule {expedition with asOf := tick (10 * day)} partialHistory).established ∧
    openIssue (earlyWithdrawal.withdraws proposed booking schedule expedition
      {partialHistory with confirmedCompleteThrough := .found (tick (8 * day))}) ∧
    openIssue (earlyWithdrawal.withdraws proposed booking schedule expedition simultaneous) ∧
    openIssue (sameMomentAcceptance.acceptsChange proposed booking schedule expedition simultaneous) := by decide

theorem explanations_of_actual_charges_are_independent_of_eligibility_and_bound_to_the_received_charge :
    openIssue (travellerExit.compensationMayBeDemanded .unknown booking schedule expedition) ∧
    (travellerExit.noCompensation (closedWith affected) booking schedule expedition).established ∧
    (query.explanationOwed travellerExit demand booking schedule expedition).established ∧
    ({query with concerningDemand := "Anderer Betrag in anderem Vertragsfall"}.explanationOwed travellerExit demand
      booking schedule expedition).established false ∧
    (query.explanationOwed travellerExit {demand with expresslyDemandsCompensationForThisWithdrawal := .no}
      booking schedule expedition).established false := by decide

theorem payment_to_a_third_person_requires_proved_discharge_of_the_specific_refund_claim :
    (fullRefund.travellerRefundTimely refund travellerExit booking schedule expedition).established ∧
    openIssue (paidToStranger.travellerRefundTimely refund travellerExit booking schedule expedition) ∧
    ({paidToStranger with paymentToOtherPersonDischargesThisTravelClaim := .no}.travellerRefundTimely refund travellerExit
      booking schedule expedition).established false ∧
    ({paidToStranger with paymentToOtherPersonDischargesThisTravelClaim := .yes}.travellerRefundTimely refund travellerExit
      booking schedule expedition).established := by decide

theorem a_recorded_order_is_required_when_formation_and_nonprice_notice_share_a_timestamp :
    openIssue (concurrentChange.effective booking schedule expedition) ∧
    ({concurrentChange with issuedAfterConclusionAtEqualMark := .no}.effective booking schedule expedition).established false ∧
    ({concurrentChange with issuedAfterConclusionAtEqualMark := .yes}.effective booking schedule expedition).established := by decide

theorem a_later_obstacle_only_justifies_withdrawal_with_a_relevant_forecast :
    openIssue ((organiserAt (7 * day)).organiserExercised (byObstacle futureObstacle) booking schedule expedition) ∧
    ((organiserAt (7 * day)).organiserExercised
      (byObstacle {futureObstacle with laterObstacleLegallyEstablishedByForecastAtWithdrawal := .no})
      booking schedule expedition).established false ∧
    ((organiserAt (7 * day)).organiserExercised
      (byObstacle {futureObstacle with laterObstacleLegallyEstablishedByForecastAtWithdrawal := .yes})
      booking schedule {expedition with asOf := tick (7 * day)}).established := by decide

#print axioms an_earlier_effective_withdrawal_exhausts_the_offer_independently_of_list_order
#print axioms explanations_of_actual_charges_are_independent_of_eligibility_and_bound_to_the_received_charge
#print axioms payment_to_a_third_person_requires_proved_discharge_of_the_specific_refund_claim
#print axioms a_recorded_order_is_required_when_formation_and_nonprice_notice_share_a_timestamp
#print axioms a_later_obstacle_only_justifies_withdrawal_with_a_relevant_forecast

private def mediumTravel := {minimum with duration := .found .fromTwoThroughSix}
private def shortTravel := {minimum with duration := .found .underTwo}
private def chosenReplacement : Reply := responds withReplacement "Nur die angebotene Ersatzreise angenommen"
  (.acceptsReplacement alternative.packageId) (10 * day) (11 * day)
private def oneChoice : ReplyFile := ⟨[chosenReplacement],.yes,.unknown⟩
private def replacementAcceptance : Acceptance := .express chosenReplacement oneChoice

theorem statutory_boundaries_for_two_through_six_days_and_under_two_days_are_distinct :
    ((organiserAt (28 * day)).organiserExercised (byMinimum mediumTravel) booking schedule expedition).established ∧
    ((organiserAt (28 * day + 1)).organiserExercised (byMinimum mediumTravel) booking schedule expedition).established false ∧
    ((organiserAt (33 * day)).organiserExercised (byMinimum shortTravel) booking schedule expedition).established ∧
    ((organiserAt (33 * day + 1)).organiserExercised (byMinimum shortTravel) booking schedule expedition).established false ∧
    ((organiserAt (28 * day)).organiserPriceLost (byMinimum mediumTravel) booking schedule expedition).established := by decide

theorem accepted_replacement_and_price_adjustment_depend_on_the_particular_offer_and_quality :
    (replacementAcceptance.confirms (.replacement alternative.packageId) withReplacement booking schedule expedition).established ∧
    (replacementAcceptance.confirms .changedTravel withReplacement booking schedule expedition).established false ∧
    (replacementAcceptance.confirms (.replacement alternative.packageId) otherOffer booking schedule expedition).established false ∧
    (comparison.reductionUnder651m replacementAcceptance withReplacement booking schedule expedition).established ∧
    (comparison.excessReimbursementRule replacementAcceptance withReplacement booking schedule expedition).established false ∧
    (equivalent.reductionUnder651m replacementAcceptance withReplacement booking schedule expedition).established false ∧
    equivalent.savingsCents replacementAcceptance withReplacement booking schedule expedition = some 10000 := by decide

theorem a_flat_rate_needs_consideration_of_all_three_statutory_factors :
    (CompensationMethod.flat tariff).amountCents travellerExit noException booking schedule expedition = some 8000 ∧
    (CompensationMethod.flat {tariff with timeFromNoticeToDepartureDeterminesRate := .no}).amountCents
      travellerExit noException booking schedule expedition = none ∧
    openIssue ((CompensationMethod.flat {tariff with reasonablyExpectedSavingsReflected := .unknown}).calculated
      travellerExit noException booking schedule expedition) ∧
    (CompensationMethod.flat {tariff with reasonablyExpectedOtherEarningsReflected := .no}).amountCents
      travellerExit noException booking schedule expedition = none := by decide

#print axioms statutory_boundaries_for_two_through_six_days_and_under_two_days_are_distinct
#print axioms accepted_replacement_and_price_adjustment_depend_on_the_particular_offer_and_quality
#print axioms a_flat_rate_needs_consideration_of_all_three_statutory_factors

private def directAcceptance : Reply := responds proposed "Fristgerechte Annahme A18" .acceptsChange (8 * day) (9 * day)
private def inconsistentEntry : ReplyFile :=
  ⟨[{directAcceptance with operativeAsResponseToThisOffer := .no}],.yes,.unknown⟩
private def allUntilDay14 : ReplyFile := ⟨[],.unknown,.found (tick (14 * day))⟩
private def deficientDisclosure := {properlyInformed with statesFictionAfterSilence := .no}

/-- Ein bestätigter Widerspruch zur selben Erklärung bleibt im Ergebnis sichtbar. -/
theorem response_validity_preserves_conflicting_findings_about_the_same_recorded_reply :
    (directAcceptance.acceptsChange proposed booking schedule expedition {inconsistentEntry with
      recorded := [directAcceptance]}).established ∧
    openIssue (directAcceptance.acceptsChange proposed booking schedule expedition inconsistentEntry) ∧
    let disputed := directAcceptance.acceptsChange proposed booking schedule expedition inconsistentEntry
    disputed.gaps.any (fun premise => premise.evidence == .disputed) := by decide

/-- Eine datierte vollständige Akte trägt die Annahmefiktion ab Fristablauf. -/
theorem dated_complete_record_is_sufficient_for_silence_after_but_never_before_expiry :
    (proposed.silenceAccepted properlyInformed allUntilDay14 booking schedule expedition).established ∧
    openIssue (proposed.silenceAccepted properlyInformed {allUntilDay14 with confirmedCompleteThrough := .found (tick (11 * day))}
      booking schedule expedition) ∧
    (proposed.silenceAccepted properlyInformed {allUntilDay14 with confirmedCompleteThrough := .found (tick (12 * day))}
      booking schedule {expedition with asOf := tick (12 * day)}).established false ∧
    openIssue (proposed.silenceAccepted deficientDisclosure allUntilDay14 booking schedule expedition) ∧
    (proposed.silenceAccepted deficientDisclosure allUntilDay14 booking schedule expedition .compliantNoticeRequired).established false ∧
    (proposed.silenceAccepted deficientDisclosure allUntilDay14 booking schedule expedition .otherwiseEffectiveOfferSuffices).established := by decide

#print axioms response_validity_preserves_conflicting_findings_about_the_same_recorded_reply
#print axioms dated_complete_record_is_sufficient_for_silence_after_but_never_before_expiry

end GermanLegalLean.BGB.IndependentPackageTravelChanges
