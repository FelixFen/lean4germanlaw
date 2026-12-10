import GermanLegalLean.Verification.IndependentInheritanceChallenge
import GermanLegalLean.Statutes.BGB.InheritanceContractChallengePeriod

namespace GermanLegalLean.Verification.IndependentInheritanceChallengePeriod
open GermanLegalLean GermanLegalLean.BGB
open InheritanceContractChallenge (Attempt Ground)
open InheritanceContractChallengePeriod
open GermanLegalLean.Verification.IndependentInheritanceChallenge
open AvoidanceGrounds (Moment)
open AdultCareAppointment (Area CaseEvent CaseRef)
open AdultCareAssetNotices (ActionOccurrence)
open AdultCareApprovalProcedure (CourtDecision ProcedureDeal)
open AdultCareUnilateralApproval (ApprovalProceeding DeadlineReview UnilateralHistory)
open Deadlines (Date)
open Std.Time

def activeTrigger : Date := date 2027 4 18
def early (day : Date) : Attempt := file (ticks day - 180) (ticks day) (ticks assessmentDate)
def actTrigger (a : Attempt) (day : Date) (mode : TriggerMode) : Trigger :=
  ⟨a.id,a.matter.groundId,"Erste Kenntnis oder Ende der Zwangslage K93",mode,.occurred (moment day),.yes⟩
def holidays : Deadlines.Holidays :=
  ([date 2028 4 18,date 2028 4 19,date 2028 4 20,date 2028 4 21,
    date 2028 4 24,date 2028 8 15,date 2029 2 28] : List Date).map (⟨·,"Ort Nord",.no⟩)

def w (a : Attempt) : Window :=
  {attempt := a,ground := IndependentInheritanceChallenge.error,
   trigger := actTrigger a activeTrigger .relevantKnowledge,assessment := moment assessmentDate,
   completeHistoryThroughAssessment := .yes,legallyNormalizedWholeDays := .yes,capacityProtection := .noProtection .yes,
   place := some "Ort Nord",reviewOfApplicablePlace := .yes,holidays := holidays}

def closesOn (b : Window) (wanted : Date) : Bool := match b.lastDay with
  | .calculated _ _ _ last => compare last wanted == .eq
  | _ => false

def interveningProtection : Protection :=
  ⟨.yes,.incapable,.yes,.no,.known (date 2028 2 15),.absentThroughAssessment⟩

def recovered (a : Attempt) : Recovery :=
  let recoveredOn := date 2028 2 15
  let m := moment recoveredOn
  let thenCap := {a.capacityOfTestator with atConclusion := ticks recoveredOn}
  let earlierCap := {thenCap with atConclusion := ticks (date 2028 1 20),findings := incapable}
  ⟨caretaker,earlierCap,occurrence "Tatsächliche Wiedererlangung der Geschäftsfähigkeit" (ticks recoveredOn),
    m,thenCap,.yes,.no,.yes⟩

def properlyTimedForce : ForceEpisode :=
  ⟨"Drei Tage höherer Gewalt im massgeblichen letzten Halbjahr",.known (date 2027 12 10),
    .known (date 2027 12 13),.known (date 2027 10 18),.yes,.yes⟩

def beforeProbate : Attempt :=
  let a := reachedProbate (early (date 2028 4 16))
  {a with capacityOfTestator.findings := incapable}

def ctx : CaseRef := ⟨"Betreuungsakte XXI 41",testator,beforeProbate.issued.atTime⟩
def caseEvent (id actor recipient subject : String) (stamp : Tick) : CaseEvent :=
  ⟨ctx.docket,testator,id,actor,recipient,subject,.known stamp,.yes⟩

def deal : ProcedureDeal :=
  let appointmentAt := ticks (date 2026 1 17)
  let appointment : AdultCareAppointment.CourtOrder := {
    context := ctx,court := careCourt,holder := caretaker,reference := "Bestellungsbeschluss B1",
    issued := caseEvent "Beschlusserlass B1" careCourt "Gerichtsakte" "Bestellungsbeschluss B1" appointmentAt,
    appointsThisHolderInThisCase := .yes,
    notice := .ordinary (caseEvent "Wirksame Bekanntgabe der Bestellung B1" careCourt caretaker
      "Bestellungsbeschluss B1" (appointmentAt + 3600))}
  let area := Area.ordinary "Genau die vorgelegte Anfechtung des Erbvertrags EC41"
  let office : AdultCareAppointment.Scope.Facts := {
    order := appointment,assignments := [⟨area,.yes,.no⟩],completeAssignmentList := .yes,
    effectBasis := .ordinary ⟨{ctx with asOf := appointmentAt},careCourt,appointment.reference,
      appointment.issued.eventId,some (appointmentAt + 3600),.yes⟩,
    stillOperativeInThisCase := .yes}
  let files : AdultCareDutiesAndWishes.Matter := ⟨office,area,beforeProbate.id,"",.yes⟩
  let declared : ActionOccurrence :=
    ⟨caseEvent beforeProbate.issued.name caretaker probate files.question beforeProbate.issued.atTime,beforeProbate.id⟩
  ⟨files,⟨beforeProbate.id,.performed declared,.yes⟩,beforeProbate.issued.name,probate,.beforeCourt,beforeProbate.matter.asOf⟩

def courtDecision : CourtDecision :=
  let order := "Genehmigungsbeschluss P44"
  let givenAt := ticks (date 2028 4 21)
  { reference := deal.reference,order,direction := .approves,
    issued := caseEvent "Erlass P44" careCourt "Gerichtsakte" order (ticks (date 2028 4 20)),
    declared := caseEvent "Bekanntgabe P44" careCourt caretaker order givenAt,
    addressee := ⟨deal.reference,caretaker,some givenAt,.yes⟩,
    becameFinal := caseEvent "Formelle Rechtskraft P44" careCourt "Gerichtsakte" order (ticks (date 2028 6 1)),
    directionCertified := .yes }

def properApplication : ApprovalProceeding :=
  ⟨deal.reference,"Eigenes Genehmigungsverfahren zum Antrag H67",
    caseEvent "Einleitung des Verfahrens H67" caretaker careCourt deal.declaration (ticks (date 2028 4 17)),
    caretaker,.yes,.no⟩

def relevantDeadline : DeadlineReview :=
  ⟨deal.reference,properApplication.id,.statutory,.yes,(Moment.mk (date 2028 4 19) 0).tick?,.yes⟩

def history (p : ApprovalProceeding) (judgment : CourtDecision) (boundary : DeadlineReview) : UnilateralHistory :=
  { procedure := ⟨deal,.assessed deal.reference .inheritance .yes,.documented judgment .yes,.unknown⟩,
    proceeding := .documented p .yes,deadline := .documented boundary .yes }

def beforeCourt (h : UnilateralHistory) : Window :=
  let a := {beforeProbate with actor := .caretaker caretaker (some h)}
  {w a with approvalLink := some ⟨a.issued.name,properApplication.id,courtDecision.order,.yes⟩}

set_option maxRecDepth 28000
set_option maxHeartbeats 95000000

theorem calendar_year_distinguishes_computed_end_and_three_trigger_routes :
    let timely := w baseline
    let late := w (early (date 2028 4 19))
    let coerced := { late with
      ground := wrongfulThreat
      trigger := actTrigger late.attempt (date 2027 4 19) .coercionCeased }
    let wrongTrigger := {coerced with trigger.mode := .relevantKnowledge}
    let unsupportedPerson := {timely with trigger.pertainsToThisGroundAndLegallyRelevantPerson := .unknown}
    closesOn timely (date 2028 4 18) && timely.timelyAttempt.established &&
    late.timelyAttempt.established false && coerced.timelyAttempt.established &&
    wrongTrigger.start.established false && opened unsupportedPerson.start :=
  by decide +kernel

theorem late_working_day_and_missing_leap_day_follow_calendar :
    let weekendCase := w (early (date 2028 4 24))
    let shifted := {weekendCase with trigger := actTrigger weekendCase.attempt (date 2027 4 22) .relevantKnowledge}
    let leapAccess := date 2029 2 28
    let leapAssessment := date 2029 6 17
    let leapCase := w (file (ticks leapAccess - 10) (ticks leapAccess) (ticks leapAssessment))
    let leap := { leapCase with
      assessment := moment leapAssessment
      trigger := actTrigger leapCase.attempt (date 2028 2 29) .relevantKnowledge }
    closesOn shifted (date 2028 4 24) && shifted.timelyAttempt.established &&
    closesOn leap leapAccess && leap.timelyAttempt.established :=
  by decide +kernel

theorem higher_force_and_recovered_capacity_are_independent_extensions_with_own_conditions :
    let otherwiseLate := w (early (date 2028 4 20))
    let force := {otherwiseLate with forceEpisodes := [properlyTimedForce]}
    let lateWithProtection := w (early (date 2028 6 1))
    let restores := recovered lateWithProtection.attempt
    let afterRecovery := { lateWithProtection with
      capacityProtection := .statutoryProtection interveningProtection
      route := .afterRegaining restores }
    let alreadyActed := {afterRecovery with route := .afterRegaining {restores with earlierGuardianChallengeWasTimely := .yes}}
    closesOn force (date 2028 4 21) && force.timelyAttempt.established &&
    otherwiseLate.timelyAttempt.established false &&
    closesOn afterRecovery (date 2028 8 15) && afterRecovery.timelyAttempt.established &&
    alreadyActed.recoveryBound.established false :=
  by decide +kernel

theorem safe_early_access_stands_even_while_the_exact_last_working_day_is_open :
    let earlyArrival := w (early (date 2028 1 20))
    let missing := {earlyArrival with place := none, reviewOfApplicablePlace := .unknown}
    let necessarilyExamineEnd := w (early (date 2028 4 19))
    let incompleteEnd := {necessarilyExamineEnd with place := none, reviewOfApplicablePlace := .unknown}
    earlyArrival.timelyAttempt.established &&
    missing.calendarBoundary.2.isNone &&
    missing.calendarTimely.established &&
    missing.timelyAttempt.established &&
    opened incompleteEnd.timelyAttempt :=
  by decide +kernel

theorem an_application_started_during_the_original_period_can_carry_a_later_judicial_grant :
    let h := history properApplication courtDecision relevantDeadline
    let a := beforeCourt h
    let foreign := {courtDecision with reference.declaration := "Andere Erbvertragsanfechtung"}
    let noEffectiveGrant := {courtDecision with becameFinal.event :=  .known (ticks (date 2028 7 1))}
    let wrongBoundary := {relevantDeadline with firstTimeAfterOriginalExpiry := (Moment.mk (date 2028 4 20) 0).tick?}
    let missingLink := {a with approvalLink := none}
    let otherProceeding := {a with approvalLink := some ⟨a.attempt.issued.name,"Anderes Verfahren",courtDecision.order,.yes⟩}
    a.attempt.caretakerEligible.established && a.attempt.caretakerApproval.established &&
    a.courtExpirySuspension.established && a.timelyAttempt.established &&
    !(beforeCourt (history properApplication foreign relevantDeadline)).timelyAttempt.established &&
    !(beforeCourt (history properApplication noEffectiveGrant relevantDeadline)).timelyAttempt.established &&
    !(beforeCourt (history properApplication courtDecision wrongBoundary)).timelyAttempt.established &&
    opened missingLink.timelyAttempt &&
    !otherProceeding.timelyAttempt.established :=
  by decide +kernel

def lateJudicialApplication : ApprovalProceeding :=
  {properApplication with started.event :=  .known (ticks (date 2028 4 17) + 43200)}

theorem a_grant_issued_before_the_linked_proceeding_is_disputed :
    let issuedTooEarly := {courtDecision with issued.event :=  .known (ticks (date 2028 4 17) + 3600)}
    let w := beforeCourt (history lateJudicialApplication issuedTooEarly relevantDeadline)
    (ticks (date 2028 4 17) + 3600 < ticks (date 2028 4 17) + 43200) ∧
    disputed w.courtExpirySuspension ∧ opened w.timelyAttempt :=
  by decide +kernel

theorem final_grant_and_explicit_present_pendency_of_the_same_proceeding_are_disputed :
    let pending := {properApplication with underWayAtAssessment := .yes}
    let h := history pending courtDecision relevantDeadline
    let examined := beforeCourt h
    disputed h.deadlineSuspended ∧ disputed examined.courtExpirySuspension ∧ opened examined.timelyAttempt :=
  by decide +kernel

theorem one_event_id_cannot_bind_application_and_formal_finality :
    let duplicated := {properApplication with started.eventId := courtDecision.becameFinal.eventId}
    let examined := beforeCourt (history duplicated courtDecision relevantDeadline)
    disputed examined.courtExpirySuspension ∧ opened examined.timelyAttempt :=
  by decide +kernel

theorem a_contradictory_halftime_beginning_cannot_support_extra_days_in_month_two :
    let late := w (early (date 2028 4 20))
    let contradictory : ForceEpisode :=
      ⟨"Maßnahme im Monat nach der Kenntnis",.known (date 2027 5 10),.known (date 2027 5 13),
        .known (date 2027 5 1),.yes,.yes⟩
    let withForce := {late with forceEpisodes := [contradictory]}
    late.timelyAttempt.established false && withForce.calendarBoundary.2.isNone &&
    disputed withForce.calendarBoundary.1 && opened withForce.timelyAttempt :=
  by decide +kernel

theorem ordinary_timeliness_does_not_cure_a_positively_linked_disputed_approval_file :
    let issuedTooEarly := {courtDecision with issued.event := .known (ticks (date 2028 4 17) + 3600)}
    let h := history lateJudicialApplication issuedTooEarly relevantDeadline
    let examined := beforeCourt h
    let laterKnowledge := {examined with trigger.observation := .occurred (moment (date 2027 6 11))}
    laterKnowledge.calendarTimely.established &&
    disputed (laterKnowledge.approvalFileConsistent h) &&
    disputed laterKnowledge.timelyAttempt &&
    opened laterKnowledge.timelyAttempt :=
  by decide +kernel

theorem an_independently_confirmed_grant_within_the_calendar_year_needs_no_suspension_file :
    let h := history properApplication courtDecision relevantDeadline
    let noSuspension := {h with proceeding := .unknown, deadline := .unknown}
    let examined := beforeCourt noSuspension
    let laterKnowledge := { examined with
      trigger.observation := .occurred (moment (date 2027 6 11))
      approvalLink := none }
    laterKnowledge.calendarTimely.established && laterKnowledge.timelyAttempt.established &&
    !laterKnowledge.courtExpirySuspension.established :=
  by decide +kernel

#print axioms ordinary_timeliness_does_not_cure_a_positively_linked_disputed_approval_file
#print axioms an_independently_confirmed_grant_within_the_calendar_year_needs_no_suspension_file
#print axioms calendar_year_distinguishes_computed_end_and_three_trigger_routes
#print axioms late_working_day_and_missing_leap_day_follow_calendar
#print axioms higher_force_and_recovered_capacity_are_independent_extensions_with_own_conditions
#print axioms safe_early_access_stands_even_while_the_exact_last_working_day_is_open
#print axioms an_application_started_during_the_original_period_can_carry_a_later_judicial_grant
#print axioms a_grant_issued_before_the_linked_proceeding_is_disputed
#print axioms final_grant_and_explicit_present_pendency_of_the_same_proceeding_are_disputed
#print axioms one_event_id_cannot_bind_application_and_formal_finality
#print axioms a_contradictory_halftime_beginning_cannot_support_extra_days_in_month_two

end GermanLegalLean.Verification.IndependentInheritanceChallengePeriod
