import GermanLegalLean.Statutes.BGB.AdultCareTermination
import GermanLegalLean.Statutes.BGB.AvoidanceGrounds

namespace GermanLegalLean.BGB.IndependentAdultCareEnd

open AdultCareAppointment AdultCareTermination
open AdultCareJudicialOversight (OfficeKey)
open AvoidanceGrounds (Moment)
open KinshipAndParentage (Event)
open Std.Time

set_option maxHeartbeats 16000000
set_option maxRecDepth 12000

private def mark (m : Month.Ordinal) (d : Day.Ordinal) (seconds : Fin 86400 := 0) : Tick :=
  (⟨PlainDate.ofYearMonthDayClip 2030 m d,seconds⟩ : Moment).tick?.getD 0

private def resident := "Malik Özkan"
private def old := "Judith Sander"
private def court := "Betreuungsgericht Bremen-Walle"
private def docket := "Amtsakte K48"
private def area : Area := .ordinary "Gesundheitssorge"
private def assessed := mark 6 9

private def reviewAt (time : Tick) : CareReview := ⟨⟨docket,resident,time⟩,court,"Betreuung M46",.yes⟩
private def review := reviewAt assessed

private def fileEvent (actor subject recipient id : String) (time : Tick) : CaseEvent := {
  docket, person := resident, eventId := id, actor, recipient, subject,
  event := Event.known time, qualified := .yes }

private def office (holder ref : String) (issued announced assessed : Tick) : Scope.Facts :=
  let context : CaseRef := ⟨docket,resident,assessed⟩
  let order : CourtOrder :=
    ⟨context,court,ref,holder,fileEvent court ref holder ("Erlass " ++ ref) issued,.yes,
      .ordinary (fileEvent court ref holder ("Bekanntgabe " ++ ref) announced)⟩
  ⟨order,[⟨area,.yes,.yes⟩],.yes,.ordinary ⟨{context with asOf := issued},court,ref,order.issued.eventId,some 67,.yes⟩,.yes⟩

private def oldOffice := office old "Ausgangsbestellung O48" (mark 1 3) (mark 1 4) (mark 1 5)
private def healthRef : OfficeKey := OfficeKey.of oldOffice
private def newOffice := office "Daniela Stahn" "Neue Bestellung N49" (mark 2 12) (mark 2 13) (mark 2 14)

private def certificate (person id : String) (when filed : Tick) : RecordedDeath :=
  let byWhom := "Standesamt Weser"
  ⟨review.key,person,byWhom,Event.known when,fileEvent byWhom person court id filed,.yes⟩

private def caregiverDeath := certificate old "Sterbeurkunde S2" (mark 2 5 24000) (mark 2 7)
private def residentDeath := certificate resident "Sterbeurkunde S9" (mark 3 8 40500) (mark 3 11)
private def stillInCare : TerminationReview := ⟨review,.absentAfterReview,.absentAfterReview⟩
private def afterDeath : SuccessorReview :=
  ⟨stillInCare,oldOffice,area,.yes,.yes,.absentAfterReview,.documented caregiverDeath .yes,.absentAfterReview⟩
private def affectedDied : TerminationReview := {stillInCare with deathOfResident := .documented residentDeath .yes}

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

theorem different_persons_produce_replacement_or_end_and_appointment_is_separate :
    let replacement := {afterDeath with replacement := .documented newOffice .yes}
    let wrongDeath := {afterDeath with deathOfCaretaker := .documented residentDeath .yes}
    afterDeath.requiredOnDeath.established ∧
    afterDeath.successorAppointed.established false ∧
    replacement.successorAppointed.established ∧ stillInCare.ended.established false ∧
    affectedDied.byDeath.established ∧ affectedDied.endAt = some (mark 3 8 40500) ∧
    wrongDeath.requiredOnDeath.established false := by decide

private def orderAt := mark 4 4 36000
private def announcedAt := mark 4 9 50400
private def revocation : JudicialChange :=
  let id := "Vollaufhebung G45"
  ⟨review.key,healthRef,id,.endsCare,fileEvent court id old "Aufhebung erlassen" orderAt,
    .ordinary (fileEvent court id old "Wirksame Bekanntgabe" announcedAt),.yes,.yes⟩

private def courtEnds (who : CareReview) (how : JudicialChange) : TerminationReview :=
  ⟨who,.documented how .yes,.absentAfterReview⟩

theorem full_revocation_begins_at_qualified_announcement_to_current_caretaker :
    let early := courtEnds (reviewAt (announcedAt - 1)) revocation
    let actual := courtEnds (reviewAt announcedAt) revocation
    let wrongRecipient := {revocation with notice := .ordinary (fileEvent court revocation.id resident "Kenntnis des Betroffenen" (mark 4 5))}
    let restriction := {revocation with disposition := .changesScope}
    early.ended.established false ∧ actual.byRevocation.established ∧ actual.endAt = some announcedAt ∧
    (courtEnds review wrongRecipient).revocationRecorded.established false ∧
    (courtEnds review restriction).ended.established false := by decide

theorem immediate_effect_requires_order_and_competent_statutory_delivery :
    let handoff := mark 4 4 42300
    let e := fileEvent court revocation.id "Geschäftsstelle W3" "Übergabe zur Bekanntgabe" handoff
    let v := {revocation with notice := .immediate .yes .no .yes (.courtOffice "Geschäftsstelle W3" .yes e)}
    let noReason := {revocation with notice := .immediate .yes .no .no (.courtOffice "Geschäftsstelle W3" .yes e)}
    let noOrder := {revocation with notice := .immediate .no .no .yes (.courtOffice "Geschäftsstelle W3" .yes e)}
    let badOffice := {revocation with notice := .immediate .yes .no .yes (.courtOffice "Geschäftsstelle W3" .no e)}
    (courtEnds (reviewAt handoff) v).endAt = some handoff ∧
    (courtEnds review noReason).ended.established false ∧
    (courtEnds review noOrder).ended.established false ∧
    (courtEnds review badOffice).ended.established false := by decide

private def laterFiledDeath := certificate resident "Sterbeurkunde vom Mai" (mark 4 8 32400) (mark 5 12)

theorem binding_earlier_end_controls_cause_and_blocks_later_replacement :
    let both := {(courtEnds review revocation) with deathOfResident := .documented laterFiledDeath .yes}
    let laterCaretaker := certificate old "Todesnachweis des Betreuers nach Beendigung" (mark 4 10) (mark 4 13)
    let vacancies := {afterDeath with termination := both,deathOfCaretaker := .documented laterCaretaker .yes}
    both.endAt = some (mark 4 8 32400) ∧ both.byDeath.established ∧ both.byRevocation.established false ∧
    vacancies.caretakerDied.established ∧ vacancies.requiredOnDeath.established false := by decide

theorem later_evidence_allows_retrospective_actual_death_time :
    let unseen := {stillInCare with care := reviewAt (mark 4 25),deathOfResident := .unknown}
    let later := {stillInCare with deathOfResident := .documented laterFiledDeath .yes}
    openGuard unseen.ended ∧ later.byDeath.established ∧ later.endAt = some (mark 4 8 32400) := by decide

theorem future_filing_preserves_open_priority_until_evidence_available :
    let onEarlyFile := {(courtEnds (reviewAt (mark 4 25)) revocation) with deathOfResident := .documented laterFiledDeath .yes}
    onEarlyFile.revocationRecorded.established ∧ onEarlyFile.ended.established ∧
    openGuard onEarlyFile.residentDeathRecorded ∧ openGuard onEarlyFile.byRevocation ∧
    onEarlyFile.endAt.isNone := by decide

theorem refuted_original_or_successor_order_cannot_support_appointment :
    let invalid := {oldOffice with order := {oldOffice.order with appointsThisHolderInThisCase := .no}}
    let wrong := {afterDeath with previousOffice := invalid}
    let invalidSuccessor := {newOffice with order := {newOffice.order with appointsThisHolderInThisCase := .no}}
    let claimed := {afterDeath with replacement := .documented invalidSuccessor .yes}
    (invalid.active replacementAfterDeathId).established false ∧
    wrong.caretakerDied.established false ∧ wrong.requiredOnDeath.established false ∧
    claimed.requiredOnDeath.established ∧ claimed.successorAppointed.established false := by decide

#print axioms different_persons_produce_replacement_or_end_and_appointment_is_separate
#print axioms full_revocation_begins_at_qualified_announcement_to_current_caretaker
#print axioms immediate_effect_requires_order_and_competent_statutory_delivery
#print axioms binding_earlier_end_controls_cause_and_blocks_later_replacement
#print axioms later_evidence_allows_retrospective_actual_death_time
#print axioms future_filing_preserves_open_priority_until_evidence_available
#print axioms refuted_original_or_successor_order_cannot_support_appointment

end GermanLegalLean.BGB.IndependentAdultCareEnd
