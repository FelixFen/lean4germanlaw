import GermanLegalLean.Statutes.BGB.PackageTravelCureCases
import GermanLegalLean.Statutes.BGB.PackageTravelDefectsCases
import GermanLegalLean.Statutes.BGB.PackageTravelLimitationCases
import GermanLegalLean.Statutes.BGB.PackageTravelLodgingCases

namespace GermanLegalLean.Verification.IndependentPackageTravelDefects

open GermanLegalLean GermanLegalLean.BGB
open PackageTravelDefects (DefectFile Assessment)
open PackageTravelDefectsCases (confirmed timelyTransport inaccessible delayed absentTransport allCovered hotelDue)
open PackageTravelCureCases (problem ordinaryRequest mediatorRequest noGrounds impossible tooExpensive
  travellerMeasure stillMissing warranted alternateOffer lesser insufficient replacements reject cannotOffer selfHelpTime endOfPeriod)
open PackageTravelReplacementServices (FollowOnRoute ReplacementUse)
open PackageTravelLimitationCases (damage before atUncertainEdge calendar beforeTrip boundaryTrip afterTrip usualHistory suspended)
open PackageTravelLodgingCases (obstacle roomNeeded noProtection extended knowledge pregnancyProtection
  laterKnowledge unionExtends bill room)
open PackageTravelContractCases (openIssue tick event rider)
open PackageTravelUnilateralChangesCases (day booking delivery expedition schedule)

set_option maxRecDepth 10000
set_option maxHeartbeats 60000000

theorem legal_standard_and_actual_underperformance_are_separate_routes_to_a_travel_defect :
    (inaccessible.isDefective booking expedition).established ∧
    ({confirmed with standard := .contractualPurpose "Rollstuhlgerechter Zimmerzugang" .yes .yes .no}.isDefective
      booking expedition).established ∧
    openIssue ({confirmed with standard := .ordinaryUse .unknown .yes .no .yes .yes}.isDefective booking expedition) ∧
    ({confirmed with standard := .ordinaryUse .yes .yes .yes .no .yes}.isDefective booking expedition).established ∧
    ({absentTransport with standard := .unknown}.isDefective booking expedition).established ∧
    openIssue ({delayed with
      performance :=
        .provided (event "Reisebus nach Leistungszeit" (hotelDue + 90)) (.found (tick hotelDue)) .unknown
     }.isDefective booking expedition) := by decide

theorem only_applicable_limitation_uses_the_contractual_end_and_adjusted_calendar :
    (damage.elapsed before usualHistory booking beforeTrip).established false ∧
    openIssue (damage.elapsed atUncertainEdge usualHistory booking boundaryTrip) ∧
    (damage.elapsed calendar usualHistory booking afterTrip).established ∧
    (damage.elapsed calendar suspended booking afterTrip).established false ∧
    openIssue (damage.elapsed calendar .unknown booking afterTrip) ∧
    ({damage with kind := .reductionByOperationOfLaw}.specialPeriodApplies booking afterTrip).established false ∧
    ({damage with kind := .wastedExpenses}.specialPeriodApplies booking afterTrip).established := by decide

theorem a_confirmed_remedy_request_and_actual_cost_assessment_separate_duty_and_refusal :
    (ordinaryRequest.cureOwed problem noGrounds booking expedition).established ∧
    (ordinaryRequest.mayRefuse problem impossible booking expedition).established ∧
    (ordinaryRequest.cureOwed problem impossible booking expedition).established false ∧
    (ordinaryRequest.mayRefuse problem tooExpensive booking expedition).established ∧
    openIssue (ordinaryRequest.mayRefuse problem {tooExpensive with assessmentConsidersSeverityOfDefect := .unknown}
      booking expedition) ∧
    (mediatorRequest.cureOwed problem noGrounds booking expedition).established := by decide

private def earlyAction := {travellerMeasure with
  unresolved.observedAt := tick endOfPeriod
  happens := .found (event travellerMeasure.id endOfPeriod)}

theorem necessary_cost_reimbursement_requires_self_help_after_expiry_for_the_same_defect :
    (travellerMeasure.lawfullyCarriedOut problem noGrounds booking expedition).established ∧
    (earlyAction.lawfullyCarriedOut problem noGrounds booking expedition).established false ∧
    ({travellerMeasure with unresolved.notCuredByTheOrganiserThroughThatTime := .no}.lawfullyCarriedOut
      problem noGrounds booking expedition).established false ∧
    warranted.maximumCents travellerMeasure problem noGrounds booking expedition = some 4200 ∧
    {warranted with fromAction := "Andere Maßnahme"}.maximumCents travellerMeasure problem noGrounds booking expedition = none := by decide

theorem justified_refusal_and_proved_unavailability_of_alternatives_have_different_evidentiary_paths :
    ((FollowOnRoute.entitledRefusal reject alternateOffer lesser insufficient).section651lTwoAndThree
      replacements booking expedition).established ∧
    ((FollowOnRoute.impossibleOffer cannotOffer).section651lTwoAndThree replacements booking expedition).established ∧
    ((FollowOnRoute.impossibleOffer {cannotOffer with defect := "Fremder Mangel"}).section651lTwoAndThree
      replacements booking expedition).established false ∧
    openIssue ((FollowOnRoute.impossibleOffer {cannotOffer with legallyUnableToOfferAlternatives := .unknown}).section651lTwoAndThree
      replacements booking expedition) := by decide

theorem lodging_cap_can_be_displaced_by_received_personal_notice_or_by_a_proved_union_duty :
    (roomNeeded.costBearingOwedFor obstacle noProtection booking schedule expedition 3).established ∧
    (roomNeeded.costBearingOwedFor obstacle noProtection booking schedule expedition 4).established false ∧
    (roomNeeded.costBearingOwedFor obstacle pregnancyProtection booking schedule expedition 4).established ∧
    (roomNeeded.costBearingOwedFor obstacle {pregnancyProtection with knowledge := .found laterKnowledge}
      booking schedule expedition 4).established false ∧
    (roomNeeded.costBearingOwedFor obstacle unionExtends booking schedule expedition 6).established ∧
    (roomNeeded.costBearingOwedFor obstacle unionExtends booking schedule expedition 7).established false ∧
    bill.maximumCents roomNeeded obstacle noProtection booking schedule expedition = some 5800 := by decide

#print axioms legal_standard_and_actual_underperformance_are_separate_routes_to_a_travel_defect
#print axioms only_applicable_limitation_uses_the_contractual_end_and_adjusted_calendar
#print axioms a_confirmed_remedy_request_and_actual_cost_assessment_separate_duty_and_refusal
#print axioms necessary_cost_reimbursement_requires_self_help_after_expiry_for_the_same_defect
#print axioms justified_refusal_and_proved_unavailability_of_alternatives_have_different_evidentiary_paths
#print axioms lodging_cap_can_be_displaced_by_received_personal_notice_or_by_a_proved_union_duty

private def futureService : Assessment := {inaccessible with performance := .notYetDue (.found (tick (50 * day)))}
private def partialHotel : DefectFile := {allCovered with examined := [confirmed]}
private def partialDefect : DefectFile := {allCovered with examined := [inaccessible]}
private def offeredId := alternateOffer.declaration.issued.name
private def laterUse : ReplacementUse := .provided rider.id offeredId
  (event "Alternative Unterbringung angenommen und bezogen" (hotelDue + 3001)) .yes
private def acceptedUse : ReplacementUse := .accepted offeredId
  ⟨delivery "Spätere, genau zugeordnete Annahme" expedition.traveller rider.organiser
    (hotelDue + 2950) (hotelDue + 2990),.unknown⟩ .yes .unknown

theorem actual_service_provision_is_required_for_the_examined_quality_defect :
    (inaccessible.isDefective booking expedition).established ∧
    (futureService.isDefective booking expedition).established false ∧
    openIssue ({futureService with performance := .unknown}.isDefective booking expedition) ∧
    (absentTransport.isDefective booking expedition).established := by decide

theorem comprehensive_assessment_can_neither_omit_a_known_service_nor_hide_a_proved_defect :
    (allCovered.provesDefectFree booking expedition).established ∧
    openIssue (partialHotel.provesDefectFree booking expedition) ∧
    (partialHotel.provesDefectFree booking expedition).gaps.any (fun p => p.evidence == .disputed) ∧
    openIssue (partialHotel.containsDefect booking expedition) ∧
    (partialDefect.containsDefect booking expedition).established := by decide

theorem rejecting_inferior_replacement_preserves_offer_duties_but_does_not_create_actual_reduction :
    (reject.operative alternateOffer lesser insufficient replacements booking expedition).established ∧
    (lesser.reducedPriceOfferRequired alternateOffer replacements booking expedition).established ∧
    (lesser.decreaseOwed alternateOffer (.declined offeredId .yes) replacements booking expedition).established false ∧
    openIssue (lesser.decreaseOwed alternateOffer .unknown replacements booking expedition) ∧
    (lesser.decreaseOwed alternateOffer acceptedUse replacements booking expedition).established ∧
    (lesser.decreaseOwed alternateOffer laterUse replacements booking expedition).established ∧
    (lesser.decreaseOwed alternateOffer (.provided rider.id "Andere Leistung"
      (event "Andere Unterbringung" (hotelDue + 3001)) .yes) replacements booking expedition).established false := by decide

#print axioms actual_service_provision_is_required_for_the_examined_quality_defect
#print axioms comprehensive_assessment_can_neither_omit_a_known_service_nor_hide_a_proved_defect
#print axioms rejecting_inferior_replacement_preserves_offer_duties_but_does_not_create_actual_reduction

end GermanLegalLean.Verification.IndependentPackageTravelDefects
