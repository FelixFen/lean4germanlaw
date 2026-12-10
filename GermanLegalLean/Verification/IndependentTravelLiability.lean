import GermanLegalLean.Statutes.BGB.PackageTravelDamages
import GermanLegalLean.Statutes.BGB.PackageTravelCureCases

namespace GermanLegalLean.Verification.IndependentTravelLiability

open GermanLegalLean GermanLegalLean.BGB
open PackageTravelCure (DefectCase)
open PackageTravelDefectNotification
open PackageTravelDamages (Grounds ThirdPartyFault ExtraordinaryCause Loss VacationTime Claim PaymentProof AnticipatoryEffect)
open PackageTravelContractCases (tick event hotel rider)
open PackageTravelUnilateralChangesCases (booking expedition delivery day)
open PackageTravelDefectsCases (hotelDue)

private def checkin : Nat := hotelDue + 40
private def when (delta : Nat) : Tick := tick (checkin + delta)
private def observed (name : String) (delta : Nat) := event name (checkin + delta)
private def failure : DefectCase := ⟨"Versäumte Anschlussunterkunft U13",
  ⟨⟨rider.id,hotel.id,"Die zugesicherte Unterkunft wurde bei Fälligkeit nicht gestellt",.yes⟩,
    .unknown,.omitted (.found (tick checkin)) .yes⟩⟩
private def key := DefectRef.ofCase booking failure
private def portion : AffectedPart := ⟨key,"Nacht vom 16. auf 17.",when 500,when 8100⟩
private def window : ReportingWindow :=
  ⟨key,observed "Die verspätete Unterbringung ist ab Ankunft bekannt" 50,.yes,.found (when 370),.yes⟩
private def atReception : ReportedDefect :=
  ⟨key,⟨delivery "E-Mail an Reiseveranstalter Q5" expedition.traveller rider.organiser
    (checkin + 100) (checkin + 170),.unknown⟩,.yes,.unknown⟩
private def throughAgent : ReportedDefect :=
  ⟨key,⟨delivery "Meldung an Reisevermittler QA" expedition.traveller "Vermittlungsstelle P17"
    (checkin + 102) (checkin + 180),.yes⟩,.yes,.unknown⟩
private def noNotice : NoticeHistory := ⟨key,[],.found expedition.asOf,.yes⟩
private def remedy : CureCausation := ⟨portion,.yes,.yes,.yes⟩
private def omitted : Exclusion := ⟨window,noNotice,.yes,remedy⟩
private def timely : Exclusion := {omitted with
  culpablyFailedToNotifyInTime := .no
  history.reported := [atReception] }
private def boundaries : Grounds := ⟨key,.no,[],.yes,[],.yes⟩
private def case : PackageTravelDamages.Case := ⟨booking,expedition,failure,boundaries,.found timely,.found none⟩
private def rejectedBy (exclusion : Exclusion) : PackageTravelDamages.Case :=
  {case with failureToNotify := .found exclusion}
private def fault : ThirdPartyFault :=
  ⟨key,"Außenstehender Herr Grund D13",observed "Nicht zu erwartende Handlung" 0,.no,.no,.yes,.yes,.no⟩
private def boundsWith (f : ThirdPartyFault) : PackageTravelDamages.Case :=
  {case with grounds.thirdParties := [f]}
private def luggage : Loss := ⟨portion,observed "Abschließbare Ersatzunterkunft auf eigene Kosten" 610,
  .yes,.yes,.yes,.found 8900,.yes⟩
private def vacation : VacationTime := ⟨portion,.no,.yes,.yes,.yes,.found 17500,.yes,"Eigenständige Urlaubsentschädigung U16"⟩
private def transfer : PaymentProof := ⟨portion,observed "Erforderlich geworden wegen Ersatzunterkunft" 670,.yes,
  .found (when 2500),.yes,.found (some (observed "Geldeingang für die Hotelzahlung" 800)),.yes,.ordinaryLoss,luggage.injury.name⟩

private def openG (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 23000
set_option maxHeartbeats 65000000

theorem genuinely_causal_loss_and_specific_defence_are_separate_from_notice_failure :
    (luggage.owed case).established &&
    (luggage.amount case).2 == some 8900 &&
    ({luggage with damageLegallyCausedByThisDefect := .no}.owed case).established false &&
    (luggage.owed (boundsWith fault)).established false &&
    (luggage.owed (boundsWith {fault with actorIsSupplier := .yes})).established &&
    (luggage.owed (boundsWith {fault with avoidableByThisOrganiser := .yes})).established &&
    (luggage.owed {case with grounds.travellerFaultInTheStatutorySense := .yes}).established false &&
    openG (luggage.owed {case with grounds.travellerFaultInTheStatutorySense := .unknown}) :=
  by decide +kernel

theorem only_timely_received_notice_or_causal_loss_of_cure_can_block_the_affected_claim_part :
    (atReception.prompt window failure booking expedition).established &&
    (throughAgent.prompt window failure booking expedition).established &&
    openG ({throughAgent with notice.receiptByMediatorEstablishedUnder651vFour := .unknown}.prompt
      window failure booking expedition) &&
    (omitted.excludesReduction portion failure booking expedition).established &&
    (omitted.excludesDamages portion failure booking expedition).established &&
    openG (omitted.excludesDamages {portion with component := "Weitere Übernachtung"} failure booking expedition) &&
    (luggage.owed (rejectedBy {omitted with
      prevention.possibleWithTimelyNotice := .no
      prevention.omissionCausedInabilityToCureThisPart := .no})).established &&
    (luggage.owed (rejectedBy {omitted with culpablyFailedToNotifyInTime := .no})).established &&
    openG (luggage.owed (rejectedBy {omitted with prevention.assessmentCoversAllOfThisSeparatePart := .no})) :=
  by decide +kernel

theorem vacation_compensation_needs_a_significant_impact_or_a_frustrated_trip_and_specific_loss_of_time :
    (vacation.amount case).2 == some 17500 &&
    ({vacation with vacationTimeWastedDueToTheFrustrationOrImpairment := .no}.owed case).established false &&
    ({vacation with packageSignificantlyImpaired := .no}.owed case).established false &&
    ({vacation with packageSignificantlyImpaired := .no, packageFrustrated := .yes}.owed case).established &&
    ({vacation with amountIsAppropriateForExactlyThisVacationTime := .unknown}.owed case).established &&
    ({vacation with amountIsAppropriateForExactlyThisVacationTime := .unknown}.amount case).2 == none :=
  by decide +kernel

theorem an_earlier_injury_or_vacation_part_requires_a_matching_established_anticipatory_event :
    let earlier := {portion with firstAffectedAt := tick (checkin - 400),lastAffectedAt := tick (checkin - 60)}
    let earlyLoss := {luggage with part := earlier, injury := event "Verlust vor Eintritt des Mangels" (checkin - 80)}
    let prior : AnticipatoryEffect := ⟨earlier,event "Nach Vertrag bewiesene endgültige Absage" (checkin - 800),
      "Beurteilte vorzeitige Vereitelung nach § 651n",.yes⟩
    let established := {case with anticipatedDefect := .found (some prior)}
    (failure.established booking {expedition with asOf := earlyLoss.injury.atTime}).established false &&
    (earlyLoss.owed case).established false &&
    ({vacation with part := earlier}.owed case).established false &&
    openG (earlyLoss.owed {case with anticipatedDefect := .unknown}) &&
    (earlyLoss.owed established).established &&
    ({vacation with part := earlier}.owed established).established := by decide +kernel

theorem a_later_incident_cannot_exclude_an_earlier_specific_damage :
    let later := {fault with incident := observed "Spätere Handlung, als der Verlust schon eingetreten war" 8400}
    luggage.injury.atTime < later.incident.atTime ∧
    (later.excludes failure booking expedition luggage.injury.atTime).established false = true ∧
    (luggage.owed (boundsWith later)).established = true := by decide +kernel

theorem a_transfer_for_loss_does_not_establish_fulfilment_of_vacation_compensation :
    (luggage.amount case).2 == some 8900 &&
    (vacation.amount case).2 == some 17500 &&
    (transfer.timely (.loss luggage) case).established &&
    openG (transfer.timely (.vacation vacation) case) &&
    ({transfer with
      claimKind := .vacationTime
      claimId := vacation.claimId}.timely (.vacation vacation) case).established := by decide +kernel

theorem an_anticipatory_event_does_not_support_travel_damages_before_booking :
    let earlier := {portion with firstAffectedAt := tick 20, lastAffectedAt := tick 180}
    let purported : AnticipatoryEffect := ⟨earlier,event "Endgültige Absage ohne vorherigen Reisevertrag" 30,
      "Vorwirkung der Fehlleistung",.yes⟩
    let earlyLoss := {luggage with part := earlier, injury := event "Behaupteter Schaden vor Buchung" 60}
    let premature := {case with anticipatedDefect := .found (some purported)}
    earlyLoss.injury.atTime < rider.concluded.atTime ∧
    (earlyLoss.owed premature).established = false := by decide +kernel

theorem two_different_cost_positions_require_distinct_allocation_even_for_the_same_part :
    let elsewhere := {luggage with injury := observed "Taxikosten ohne Unterbringung" 710,determinedAmount := .found 1600}
    (luggage.amount case).2 == some 8900 &&
    (elsewhere.amount case).2 == some 1600 &&
    (transfer.timely (.loss luggage) case).established &&
    openG (transfer.timely (.loss elsewhere) case) &&
    ({transfer with claimId := elsewhere.injury.name}.timely (.loss elsewhere) case).established :=
  by decide +kernel

#print axioms an_anticipatory_event_does_not_support_travel_damages_before_booking
#print axioms two_different_cost_positions_require_distinct_allocation_even_for_the_same_part
#print axioms genuinely_causal_loss_and_specific_defence_are_separate_from_notice_failure
#print axioms only_timely_received_notice_or_causal_loss_of_cure_can_block_the_affected_claim_part
#print axioms vacation_compensation_needs_a_significant_impact_or_a_frustrated_trip_and_specific_loss_of_time
#print axioms an_earlier_injury_or_vacation_part_requires_a_matching_established_anticipatory_event
#print axioms a_later_incident_cannot_exclude_an_earlier_specific_damage
#print axioms a_transfer_for_loss_does_not_establish_fulfilment_of_vacation_compensation

end GermanLegalLean.Verification.IndependentTravelLiability
