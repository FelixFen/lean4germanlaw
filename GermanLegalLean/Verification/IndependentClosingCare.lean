import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.AdultCareClosingSupervision

namespace GermanLegalLean.BGB.IndependentClosingCare

open Std.Time
open AvoidanceGrounds (Moment)
open AdultCareAppointment
open AdultCareTermination
open AdultCareClosingAccounts
open AdultCareClosingSupervision
open AdultCareJudicialOversight (OfficeKey)
open AdultCareApprovalProcedure (CaseFile)
open AdultCareRelief (ReliefQuery AppointmentKey Withdrawal)
open KinshipAndParentage (Event)

set_option maxHeartbeats 18000000
set_option maxRecDepth 11000

private def on (m : Month.Ordinal) (d : Day.Ordinal) : Tick :=
  (⟨PlainDate.ofYearMonthDayClip 2026 m d,0⟩ : Moment).tick?.getD 0

private def ref : CaseRef := ⟨"XVII 731", "Evin König",on 11 27⟩
private def court := "Betreuungsgericht Erlenfeld"
private def former := "Petra König"
private def next := "Felix Nguyen"
private def heir := "Baran Klein"
private def taskArea : Area := .ordinary "Verwaltung von Girokonto und Verträgen"
private def care : CareReview := ⟨ref,court,"Betreuung H-73",.yes⟩

private def entry (id actor recipient subject : String) (atTime : Tick) : CaseEvent :=
  ⟨ref.docket,ref.person,id,actor,recipient,subject,Event.known atTime,.yes⟩

private def appointment (holder orderId : String) (decided effective checked : Tick) : Scope.Facts :=
  let snapshot := {ref with asOf := checked}
  let decision : CourtOrder :=
    ⟨snapshot,court,orderId,holder,entry ("B " ++ orderId) court "Gerichtsakte" orderId decided,.yes,
      .ordinary (entry ("G " ++ orderId) court holder orderId effective)⟩
  ⟨decision,[⟨taskArea,.yes,.no⟩],.yes,
    .ordinary ⟨{ref with asOf := decided},court,orderId,decision.issued.eventId,some 67,.yes⟩,.yes⟩

private def formerOffice := appointment former "Bestellung A-34" (on 1 4) (on 1 6) (on 4 12)
private def succeeding := appointment next "Bestellung A-35" (on 7 4) (on 7 9) (on 9 5)
private def exit := on 7 8
private def endByCourt (effectAt : Tick := on 5 10) : TerminationReview :=
  let id := "Aufhebung S-15"
  let decision : JudicialChange :=
    ⟨care.key,OfficeKey.of formerOffice,id,.endsCare,entry "Entscheidung X5" court "Gerichtsakte" id (on 5 2),
      .immediate .yes .yes .no (.affectedPerson (entry "Bekanntgabe X5" court ref.person id effectAt)),.yes,.yes⟩
  ⟨care,.documented decision .yes,.absentAfterReview⟩

private def endByDeath (atTime : Tick) : TerminationReview :=
  let registrar := "Standesamt Erlenfeld"
  let proof : RecordedDeath :=
    ⟨care.key,ref.person,registrar,Event.known atTime,
      entry "Todesnachweis T-17" registrar "Gerichtsakte" ref.person (on 6 24),.yes⟩
  ⟨care,.absentAfterReview,.documented proof .yes⟩

private def ended : ClosingReview := ⟨care,formerOffice,.fullEnd (endByCourt (on 5 10)),.yes⟩
private def deceased : ClosingReview := {ended with transition := .fullEnd (endByDeath (on 5 10))}
private def switched : ClosingReview :=
  ⟨care,formerOffice,.changeOfOffice succeeding
    (entry "Wirksamer Entlassungsbeschluss E-49" court "Gerichtsakte" formerOffice.order.reference exit) .yes,.yes⟩

private def regular : CaseFile ReliefAtDeparture := .absentAfterReview

private def item : ManagedItem := .document "Originaler Kontoauszug K-78" .yes

private def transfer (r : ClosingReview) (role : RecipientRole) (recipient : String) (atTime : Tick)
    (what : ManagedItem := item) : Transfer :=
  ⟨⟨r.key,recipient,role,.yes⟩,what,entry "Übergabebeleg RB-2" former recipient what.reference atTime,.yes⟩

private def demand (r : ClosingReview) (role : RecipientRole) (who : String) (atTime : Tick) : AccountingDemand :=
  ⟨⟨r.key,who,role,.yes⟩,entry "Rechenschaftsverlangen N-5" who former formerOffice.order.reference atTime,.yes⟩

private def filed (r : ClosingReview) (document : String) (atTime : Tick) : Filing :=
  ⟨r.key,document,entry "Eingangsvermerk EB-6" former court document atTime,.yes⟩

private def overview (r : ClosingReview) : EstateOverview :=
  ⟨filed r "Vermögensübersicht U-11" (on 8 17),.yes,.yes,.yes,.yes,.no⟩

private def falseBy (g : Guard) : Bool := g.established false
private def openBy (g : Guard) : Bool := !g.established && !g.established false

theorem proper_handover_depends_on_the_specific_end_and_authorized_recipient :
    let wrong := transfer switched .newGuardian "Sylvia Friese" (on 8 12)
    let tooSoon := transfer switched .newGuardian next (on 7 5)
    let unknownHeir := transfer deceased .heir heir (on 6 27)
    ((transfer ended .formerResident ref.person (on 6 27)).completed ended).established ∧
    ((transfer deceased .heir heir (on 6 27)).completed deceased).established ∧
    ((transfer switched .newGuardian next (on 8 12)).completed switched).established ∧
    falseBy (wrong.completed switched) ∧ falseBy (tooSoon.completed switched) ∧
    openBy ({unknownHeir with recipient := {unknownHeir.recipient with entitledForThisTransferAndAccounting := .unknown}}.completed deceased) ∧
    falseBy ((transfer switched .formerResident ref.person (on 8 12)).completed switched) := by decide

-- Neben Tod als Beendigungsgrund kann nach gerichtlicher Aufhebung ein späterer Tod
-- zwischen Betreuungsende und Herausgabe oder Rechenschaftsverlangen liegen.
theorem deceased_person_cannot_personally_accept_or_request_after_death :
    let ensuingDeath := {ended with transition := .fullEnd {endByCourt (on 5 10) with
      deathOfResident := (endByDeath (on 6 15)).deathOfResident}}
    (endByDeath (on 5 10)).byDeath.established ∧
    falseBy ((transfer deceased .formerResident ref.person (on 6 27)).completed deceased) ∧
    falseBy ((demand deceased .formerResident ref.person (on 6 27)).owed deceased) ∧
    ((transfer ensuingDeath .formerResident ref.person (on 6 11)).completed ensuingDeath).established ∧
    ((demand ensuingDeath .formerResident ref.person (on 6 11)).owed ensuingDeath).established ∧
    falseBy ((transfer ensuingDeath .formerResident ref.person (on 6 27)).completed ensuingDeath) ∧
    falseBy ((demand ensuingDeath .formerResident ref.person (on 6 27)).owed ensuingDeath) := by decide

theorem full_end_requires_assured_overview_and_account_only_on_demand_even_after_three_months :
    let o := overview ended
    let req := demand ended .formerResident ref.person (on 10 2)
    let heirRequest := demand deceased .heir heir (on 10 2)
    let substituted := {o with coversRecurringIncomeAndExpenses := .no,justifiedExceptionToRecurringInformation := .yes}
    ended.handoverOwed.established ∧ (ended.overviewOwed regular).established ∧
    falseBy (ended.ordinaryAccountOwed regular) ∧
    (o.submittedWithAssurances ended regular).established ∧ (o.recurringRequirement ended regular).established ∧
    (substituted.recurringRequirement ended regular).established ∧
    falseBy ({o with assuranceOfAccuracy := .no}.submittedWithAssurances ended regular) ∧
    (req.owed ended).established ∧ (heirRequest.owed deceased).established ∧
    falseBy ({req with appliesToManagementInThisClosing := .no}.owed ended) := by decide

private def releaseQuery : ReliefQuery :=
  let officeAtExit := {formerOffice with order := {formerOffice.order with context := {ref with asOf := exit}}}
  ⟨⟨officeAtExit,taskArea,"Vollständige Schlussrechnung H-73",court,.yes⟩,
    ⟨.accountToCourt,"Vermögen H-73","Schlussrechnung ab letztem geprüften Abschnitt","Gesamte Vermögensverwaltung"⟩⟩

private def relief (withdrawal : CaseFile Withdrawal := .absentAfterReview) : CaseFile ReliefAtDeparture :=
  let auto := ⟨AppointmentKey.of releaseQuery.matter,exit,.sibling .yes,withdrawal⟩
  .documented ⟨switched.key,releaseQuery,{automatic := some auto,completeInquiry := .yes},.yes⟩ .yes

private def withdrawal : Withdrawal :=
  let law := formerOffice.order.reference
  ⟨AppointmentKey.of releaseQuery.matter,.statutory1859,law,[.allMeasures .accountToCourt],
    entry "Beschluss W-14" court "Gerichtsakte" law (on 6 11),
    entry "Wirksamkeit W-14" court former law (on 6 12),.yes⟩

private def finalName := "Schlussrechnung F-917"
private def formerQuarter : PreviousAccount := ⟨"Rechnung R-56",on 3 31,
  entry "Eingang R-56" former court "Rechnung R-56" (on 4 3),.yes⟩
private def formerly : ManagementPeriod :=
  ⟨switched.key,on 1 6,.yes,.documented formerQuarter .yes⟩
private def finalAccount : ClosingAccount := ⟨filed switched finalName (on 8 3),on 3 31,exit,.yes⟩

theorem final_period_uses_last_filed_coverage_and_effective_relief_is_specific :
    let late := {withdrawal with effective := entry "Spätere Wirksamkeit" court former formerOffice.order.reference (on 7 11)}
    (switched.ordinaryAccountOwed regular).established ∧
    (finalAccount.filedInStatutoryForm switched formerly).established ∧
    falseBy ({finalAccount with startsAfterLastCoveredBoundary := on 4 3}.filedInStatutoryForm switched formerly) ∧
    (switched.allowOverviewInstead (relief)).established ∧
    ((overview switched).submittedWithAssurances switched (relief)).established ∧
    falseBy (switched.ordinaryAccountOwed (relief)) ∧
    switched.handoverOwed.established ∧
    falseBy (switched.allowOverviewInstead (relief (.documented withdrawal .yes))) ∧
    (switched.ordinaryAccountOwed (relief (.documented withdrawal .yes))).established ∧
    (switched.allowOverviewInstead (relief (.documented late .yes))).established := by decide

private def noticeName := "Schlussmitteilung K-17"

private def notification : ConcludingNotice :=
  ⟨ended.key,noticeName,entry "Versandpost V-3" former court noticeName (on 10 8),.yes,.yes,.yes,[],.yes⟩

private def absence : ActivityInventory := ⟨ended.key,[],ref.asOf,.yes⟩

theorem dispatch_and_handover_details_are_distinct_from_actual_court_receipt_and_financial_audit :
    let assetFile := overview ended
    let maybeReceipt := {assetFile with filing := {assetFile.filing with submitted := {assetFile.filing.submitted with
      event := {assetFile.filing.submitted.event with occurred := .unknown}}}}
    let noRecipientYet := transfer ended .otherEntitled "Möglicher Berechtigter" (on 5 30)
    (notification.basicContents ended).established ∧
    (notification.activityContents ended absence).established ∧
    falseBy (absence.additionalInformationOwed ended) ∧
    openBy (maybeReceipt.submittedWithAssurances ended regular) ∧
    openBy ({noRecipientYet with recipient := {noRecipientYet.recipient with entitledForThisTransferAndAccounting := .unknown}}.completed ended) ∧
    falseBy ({notification with closing := switched.key}.sent switched) ∧
    falseBy ((⟨assetFile.filing,.substituteOverview,.yes⟩ : SupervisoryDocument).reviewOwed ended regular) := by decide

private def continuation (ending : TerminationReview) (atTime : Tick) : PostEndActivity :=
  let act : AdultCarePostTermination.Review := ⟨.endOfCare ending,formerOffice,taskArea,
    "Unaufschiebbare Freigabe des Sicherheitsguthabens M-98",atTime,.yes,.yes⟩
  let key := act.key
  let logged : AdultCarePostTermination.RecordedManagement :=
    ⟨act,entry "Ausführung A-18" former "Kreditinstitut Eichenpark" act.affair atTime⟩
  ⟨logged,.continuation ⟨key,former,.absentThrough (on 5 19) .yes,.absentThrough (on 5 19) .yes⟩⟩

private def withUrgency (activity : PostEndActivity) : PostEndActivity :=
  let act := activity.management.review
  {activity with basis := .urgentDuty ⟨act.key,act.actionAt,.yes,.no⟩}

theorem notice_names_the_proven_post_end_activity_of_its_own_case :
    let act := continuation (endByCourt (on 5 10)) (on 5 15)
    let i := {absence with entries := [act]}
    let receipt := act.management.event
    let complete := {notification with describedActivities := [⟨receipt.eventId,receipt.subject,.yes⟩]}
    let different := {notification with describedActivities := [⟨"Fremde Buchung A-33",receipt.subject,.yes⟩]}
    (i.additionalInformationOwed ended).established ∧
    (complete.activityContents ended i).established ∧ falseBy (different.activityContents ended i) := by decide

-- Die Hauptakte belegt vollständige Aufhebung ohne Tod. Die Tätigkeitsakte
-- behauptet stattdessen Betreuungsende durch Tod an derselben Zeitmarke und setzt die Eilpflicht ein.
theorem confirmed_death_and_conflicting_bases_affect_the_urgent_activity_finding :
    let contrary := withUrgency (continuation (endByDeath (on 5 10)) (on 5 15))
    let acts := {absence with entries := [contrary]}
    let correct := {acts with closing := deceased.key}
    (endByCourt (on 5 10)).residentDeathRecorded.established false ∧
    openBy (contrary.confirmed ended) ∧ openBy (acts.additionalInformationOwed ended) ∧
    (contrary.confirmed deceased).established ∧ (correct.additionalInformationOwed deceased).established := by decide

private def audit : CourtAudit := ⟨⟨finalAccount.filing,.ordinaryFinalAccount,.yes⟩,
  entry "Prüfprotokoll P-11" court "Gerichtsakte" finalName (on 8 7),.yes,.yes,.yes⟩

private def deliverResult (atTime : Tick) (considered : Evidence := .yes) : AuditResult :=
  ⟨switched.key,audit.action.eventId,entry "Übersendung P-19" court next audit.action.eventId atTime,.yes,.yes,considered⟩

private def supplement : Supplement :=
  ⟨switched.key,audit.action.eventId,finalName,entry "Eingang Nachtrag N-90" former court finalName (on 8 16),.yes⟩

theorem substantive_and_arithmetic_review_and_targeted_supplement_are_independent :
    let wrongPerson := {deliverResult (on 8 18) with transmission := {(deliverResult (on 8 18)).transmission with
      recipient := former}}
    let beforeReceipt := {audit with action := {audit.action with event := Event.known (on 8 1)}}
    let prospective := {audit with substantiveReview := .no}
    (audit.document.reviewOwed switched regular).established ∧
    (audit.completed switched regular).established ∧ (audit.supplementOwed switched regular).established ∧
    (supplement.procured audit switched regular).established ∧
    falseBy (beforeReceipt.completed switched regular) ∧ falseBy (prospective.completed switched regular) ∧
    falseBy (wrongPerson.sentToSuccessor audit switched regular (.documented supplement .yes)) := by decide

-- Nachtrag am 16. August, Prüfungsergebnis am 9. oder 18. August.
theorem needed_supplement_must_precede_and_be_reflected_in_the_final_result :
    let filedSupplement := .documented supplement .yes
    let noDefect := {audit with needsSupplement := .no}
    (audit.supplementOwed switched regular).established ∧
    (supplement.procured audit switched regular).established ∧
    falseBy ((deliverResult (on 8 9)).sentToSuccessor audit switched regular filedSupplement) ∧
    ((deliverResult (on 8 18)).sentToSuccessor audit switched regular filedSupplement).established ∧
    falseBy ((deliverResult (on 8 18) .no).sentToSuccessor audit switched regular filedSupplement) ∧
    openBy ((deliverResult (on 8 18)).sentToSuccessor audit switched regular .unknown) ∧
    ((deliverResult (on 8 9)).sentToSuccessor noDefect switched regular .absentAfterReview).established := by decide

#print axioms proper_handover_depends_on_the_specific_end_and_authorized_recipient
#print axioms deceased_person_cannot_personally_accept_or_request_after_death
#print axioms full_end_requires_assured_overview_and_account_only_on_demand_even_after_three_months
#print axioms final_period_uses_last_filed_coverage_and_effective_relief_is_specific
#print axioms dispatch_and_handover_details_are_distinct_from_actual_court_receipt_and_financial_audit
#print axioms notice_names_the_proven_post_end_activity_of_its_own_case
#print axioms confirmed_death_and_conflicting_bases_affect_the_urgent_activity_finding
#print axioms substantive_and_arithmetic_review_and_targeted_supplement_are_independent
#print axioms needed_supplement_must_precede_and_be_reflected_in_the_final_result

end GermanLegalLean.BGB.IndependentClosingCare
