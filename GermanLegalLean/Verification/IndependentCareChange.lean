import GermanLegalLean.Statutes.BGB.AdultCareScopeChange

namespace GermanLegalLean.BGB.IndependentCareChange

open AdultCareAppointment
open AdultCareScopeChange
open AdultCareJudicialOversight (OfficeKey)
open AdultCareConsentReservation (Order OrderRef IssuanceAge)
open KinshipAndParentage (Event)

private def context : CaseRef := ⟨"AG Linden XVII 119","Nadine Shala",320⟩
private def court := "Betreuungsgericht Linden"
private def guardian := "Wanda Jahn"
private def money := Area.ordinary "Vermögenssorge für laufende Ausgaben"
private def doctor := Area.ordinary "Medizinische Einwilligungen"
private def housing := Area.ordinary "Sozialwohnung und Antrag auf Mietzuschuss"

private def event (id actor recipient topic : String) (when : Tick) : CaseEvent :=
  ⟨context.docket,context.person,id,actor,recipient,topic,Event.known when,.yes⟩

private def appointment : Scope.Facts :=
  let order : CourtOrder := {
    context
    court
    holder := guardian
    reference := "Bestellung 19-K"
    issued := event "Bestellung erlassen" court "Gerichtsakte" "Bestellung 19-K" 20
    appointsThisHolderInThisCase := .yes
    notice := .ordinary (event "Erste Bestellung bekannt gegeben" court guardian "Bestellung 19-K" 31)}
  {order := order
   assignments := [⟨money,.yes,.no⟩,⟨doctor,.yes,.no⟩]
   completeAssignmentList := .yes
   effectBasis := .ordinary ⟨{context with asOf := 20},court,order.reference,order.issued.eventId,some 63,.yes⟩
   stillOperativeInThisCase := .yes}

private def key := OfficeKey.of appointment
private def care : AdultCareTermination.CareReview := ⟨context,court,"Betreuung 19-R",.yes⟩
private def baseNeed (area : Area) : Need := {
  context
  area
  inabilityToHandleLegally := .yes
  causedByIllnessOrDisability := .yes
  exclusivelyPhysicalCause := .no
  unableToCommunicateOwnWill := .no
  freeWillOpposes := .no
  proxyFile := .noEquivalentProxyVerified .yes
  support := some ⟨context,area,.no,.yes⟩
  otherwiseNotRequired := .no}

private def record (n : Need) : AssignedTaskNeed := ⟨key,context.asOf,n.area,.ordinary n⟩
private def docStillNeeded := record (baseNeed doctor)
private def moneyNoLongerNeeded := record {baseNeed money with support := some ⟨context,money,.yes,.yes⟩}
private def original : OriginalAppointmentRequest := ⟨key,"Eigenantrag G83",
  event "Erstantrag E83" context.person court "Eigenantrag G83" 12,.yes⟩
private def requestedChange (kind : RequestedChange) (time : Tick) (will : Evidence) : ResidentChangeApplication :=
  ⟨key,kind,"Änderungsantrag A37",event "Antrag A37 eingegangen" context.person court "Änderungsantrag A37" time,.yes,will⟩
private def review : ScopeReview := ⟨appointment,care,[moneyNoLongerNeeded,docStillNeeded],.documented original .yes,.absentAfterReview,.yes⟩
private def openBy (g : Guard) : Bool := !g.established && !g.established false
private def currentEligibility : Eligibility := {
  need := {baseNeed housing with exclusivelyPhysicalCause := .yes}
  court
  applicationReference := "Erweiterung G9"
  completedAge := some 63
  initiation := .ownMotion (event "Sozialsachen geprüft von Amts wegen" court "Gerichtsakte" "Erweiterung G9" 290)}
private def enlarging : Extension := ⟨key,housing,currentEligibility,.yes,.yes⟩

set_option maxHeartbeats 19000000
set_option maxRecDepth 8192

theorem necessity_has_to_be_reviewed_for_each_currently_assigned_area :
    let noMedical := record {baseNeed doctor with inabilityToHandleLegally := .no}
    let neverNeeded := {review with needByArea := [moneyNoLongerNeeded,noMedical]}
    let stillOpen := {review with needByArea := [moneyNoLongerNeeded]}
    let hasOtherOffices := {neverNeeded with allScopeOfThisCareRepresentedHere := .no}
    let historical := {review with needByArea := [{moneyNoLongerNeeded with atTime := 60},docStillNeeded]}
    let notOperative := {neverNeeded with office := {appointment with stillOperativeInThisCase := .no}}
    (review.mustNarrow money).established = true ∧ review.mustRevoke.established false = true ∧
    neverNeeded.mustRevoke.established = true ∧ openBy stillOpen.mustRevoke = true ∧
    openBy hasOtherOffices.mustRevoke = true ∧ openBy (historical.areaMustCease money) = true ∧
    notOperative.mustRevoke.established false = true := by decide

theorem application_has_distinct_ties_to_the_order_time_and_scope :
    let freeRequest := {review with applicationForChange := .documented (requestedChange .endCare 280 .yes) .yes}
    let enteredBeforeOffice := {freeRequest with applicationForChange := .documented (requestedChange .endCare 25 .yes) .yes}
    let afterDecision := {freeRequest with initiallyApplied := .documented {original with
      lodged := event "Erstantrag tatsächlich erst nach Erlass" context.person court "Eigenantrag G83" 23} .yes}
    let targeted := {review with applicationForChange := .documented (requestedChange (.removeArea money) 280 .yes) .yes}
    let notFree := {review with applicationForChange := .documented (requestedChange .endCare 280 .no) .yes}
    (freeRequest.requested .endCare requestedRevocationId false).established = true ∧
    (enteredBeforeOffice.requested .endCare requestedRevocationId false).established false = true ∧
    (afterDecision.requested .endCare requestedRevocationId false).established false = true ∧
    (targeted.requested (.removeArea money) requestedNarrowingId false).established = true ∧
    (targeted.requested (.removeArea doctor) requestedNarrowingId false).established false = true ∧
    (notFree.requested .endCare requestedRevocationId true).established = true := by decide

theorem required_extension_of_a_task_distinguishes_a_personal_request_from_own_motion :
    let personallyRequested := {enlarging with assessment := {currentEligibility with
      initiation := .personalRequest (event "Eigenantrag Wohnhilfe" context.person court "Erweiterung G9" 295)}}
    let unable := {enlarging with assessment := {currentEligibility with
      need := {currentEligibility.need with unableToCommunicateOwnWill := .yes}}}
    let opposed := {personallyRequested with assessment := {personallyRequested.assessment with
      need := {personallyRequested.assessment.need with freeWillOpposes := .yes}}}
    (enlarging.necessary review).established = true ∧ (enlarging.required review).established false = true ∧
    (personallyRequested.required review).established = true ∧ (unable.required review).established = true ∧
    (opposed.required review).established false = true := by decide

private def reservationOrder : Order :=
  let ref : OrderRef := ⟨context,court,"Vorbehalt 31-V",money,"Giro und Sparkonten"⟩
  let issuance := event "Beschluss 31-V erlassen" court "Gerichtsakte" ref.orderId 54
  let age : IssuanceAge := ⟨ref,issuance.eventId,54,some 63,.yes⟩
  ⟨ref,guardian,issuance,.yes,some age,.ordinary (event "Beschluss 31-V zugegangen" court guardian ref.orderId 55),.ordinary⟩
private def giro := "Zahlungen aus Girokonto"
private def savings := "Auszahlungen Sparbuch"
private def investments := "Anlageauftrag für weiteres Konto"
private def part (name : String) (danger : Evidence) : ReservationPartNeed :=
  ⟨reservationOrder.reference,name,context.asOf,.no,danger,.yes,.yes,.no⟩
private def reserve : ReservationReview :=
  ⟨appointment,reservationOrder,[giro,savings],.yes,.yes,[part giro .no,part savings .yes],none⟩

theorem consent_reservation_is_separately_revised_for_only_the_current_necessary_declarations :
    let bothLapsed := {reserve with currentNeeds := [part giro .no,part savings .no]}
    let uncertainRemaining := {reserve with currentNeeds := [part giro .no]}
    let contrary := {part investments .yes with freeWillOpposesThisRestriction := .yes}
    let newPart := part investments .yes
    let futureNotice := {reserve with order := {reservationOrder with
      notice := .ordinary (event "Vorbehalt erst später bekannt gegeben" court guardian reservationOrder.reference.orderId 321)}}
    let wrongTimeForCurrent := {reserve with currentNeeds := [part giro .no,
      {part savings .yes with checkedAt := 130}]}
    reserve.mustRevoke.established false = true ∧ (reserve.mustNarrow giro).established = true ∧
    bothLapsed.mustRevoke.established = true ∧ openBy uncertainRemaining.mustRevoke = true ∧
    openBy (wrongTimeForCurrent.mustNarrow giro) = true ∧ (reserve.mustEnlarge newPart .yes).established = true ∧
    (reserve.mustEnlarge contrary .yes).established false = true ∧ futureNotice.mustRevoke.established false = true := by decide

theorem a_free_opposition_to_care_is_effective_even_if_a_separate_application_was_not_free :
    let freelyOpposed := record {baseNeed doctor with freeWillOpposes := .yes}
    let removeAll := {review with
      needByArea := [moneyNoLongerNeeded,freelyOpposed]
      applicationForChange := .documented (requestedChange .endCare 280 .no) .yes}
    let narrow := {removeAll with
      needByArea := [record (baseNeed money),freelyOpposed]
      applicationForChange := .documented (requestedChange (.removeArea doctor) 280 .no) .yes}
    removeAll.mustRevoke.established = true ∧
    (removeAll.requested .endCare requestedRevocationId true).established false = true ∧
    (removeAll.requested .endCare requestedRevocationId false).established = true ∧
    (narrow.mustNarrow doctor).established = true ∧
    (narrow.requested (.removeArea doctor) requestedNarrowingId true).established false = true ∧
    (narrow.requested (.removeArea doctor) requestedNarrowingId false).established = true := by decide

private def changedHolder : Scope.Facts :=
  let successor := "Rahel Wegner"
  let issuing := event "Betreuerwechsel erlassen" court "Gerichtsakte" "Bestellung 19-L" 141
  let decision := {appointment.order with
    holder := successor
    reference := "Bestellung 19-L"
    issued := issuing
    notice := .ordinary (event "Bestellung der Nachfolgerin bekannt gegeben" court successor "Bestellung 19-L" 148)}
  {appointment with
    order := decision
    effectBasis := .ordinary ⟨{context with asOf := 141},court,decision.reference,issuing.eventId,some 63,.yes⟩}

theorem a_continuing_reservation_can_be_revised_after_a_proved_change_of_caretaker :
    let historicalRef := {reservationOrder.reference with case := {context with asOf := 125}}
    let historicalOrder := {reservationOrder with
      reference := historicalRef
      age := some ⟨historicalRef,reservationOrder.issued.eventId,54,some 63,.yes⟩}
    let continuation : ReservationContinuation := ⟨historicalRef,guardian,OfficeKey.of changedHolder,context.asOf,.yes⟩
    let endGiro := {part giro .no with order := historicalRef}
    let endSavings := {part savings .no with order := historicalRef}
    let afterChange := {reserve with
      office := changedHolder
      order := historicalOrder
      currentNeeds := [endGiro,endSavings]
      continuedThroughReplacement := some continuation}
    let absent := {afterChange with continuedThroughReplacement := none}
    let wrong := {afterChange with continuedThroughReplacement := some {continuation with currentOffice := key}}
    let oldNeed := {afterChange with currentNeeds := [{endGiro with checkedAt := 125},endSavings]}
    let noContinuity := {afterChange with
      continuedThroughReplacement := some {continuation with legallyContinuesWithThisSuccessor := .no}}
    (changedHolder.active consentChangesId).established = true ∧
    (historicalOrder.inForceBy 125).established = true ∧
    changedHolder.effectTime = some 148 ∧ historicalOrder.effectTime = some 55 ∧
    (afterChange.need giro).established false = true ∧ (afterChange.need savings).established false = true ∧
    afterChange.mustRevoke.established = true ∧ openBy absent.mustRevoke = true ∧ openBy wrong.mustRevoke = true ∧
    openBy oldNeed.mustRevoke = true ∧ noContinuity.mustRevoke.established false = true := by decide

#print axioms necessity_has_to_be_reviewed_for_each_currently_assigned_area
#print axioms application_has_distinct_ties_to_the_order_time_and_scope
#print axioms required_extension_of_a_task_distinguishes_a_personal_request_from_own_motion
#print axioms consent_reservation_is_separately_revised_for_only_the_current_necessary_declarations
#print axioms a_free_opposition_to_care_is_effective_even_if_a_separate_application_was_not_free
#print axioms a_continuing_reservation_can_be_revised_after_a_proved_change_of_caretaker

end GermanLegalLean.BGB.IndependentCareChange
