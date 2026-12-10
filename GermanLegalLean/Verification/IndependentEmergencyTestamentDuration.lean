import GermanLegalLean.Statutes.BGB.EmergencyTestamentDuration

namespace GermanLegalLean.Verification.IndependentEmergencyTestamentDuration

open GermanLegalLean.BGB
open GermanLegalLean.BGB.AvoidanceGrounds (Moment)
open GermanLegalLean.BGB.EmergencyMayoralTestament (MayoralAttempt MayorAuthority Witness WitnessGroup)
open GermanLegalLean.BGB.EmergencyTestamentDuration
open GermanLegalLean.BGB.EmergencyWitnessTestament (WitnessAttempt SeaVoyage)
open GermanLegalLean.BGB.InheritanceAcceptance (Observed)
open GermanLegalLean.BGB.PurchaseDefectRemediesAndLimitation (DatedOccurrence)
open GermanLegalLean.BGB.TestamentaryDesignations (Will)
open Std.Time

private def on (month : Month.Ordinal) (day : Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2041 month day,0⟩
private def tick (moment : Moment) : Tick := moment.tick?.getD 0
private def event (name : String) (atTime : Moment) : DatedOccurrence :=
  ⟨⟨name,tick atTime,.yes⟩,atTime,.yes⟩
private def execution := event "Letzter Wille F57" (on 1 17)
private def reviewAt := on 10 15

private def undisputedWill : Will :=
  ⟨⟨"Nottestamentssache U21","Frage zum Fortbestehen im Jahr 2041",tick reviewAt,.yes⟩,
    "Nottestament Kanalstraße","Greta Schwarz",Observed.at execution.occurrence.atTime⟩
private def assessment : TestamentaryCapacity.Assessment :=
  ⟨undisputedWill.id,undisputedWill.testator,execution.occurrence.atTime,some 67,
    ⟨.noCoveredCauseAfterReview,.no,.no,.no,.no⟩⟩
private def witnesses (names : List String) : WitnessGroup :=
  ⟨names.map (fun who => ⟨undisputedWill.id,who,execution.occurrence.atTime,.yes,.no,.no,.yes,.yes,.yes,[ ],.yes⟩),.yes⟩
private def minutes : EmergencyMayoralTestament.Record :=
  ⟨undisputedWill.id,"Notprotokoll Nr. 411",execution.occurrence.atTime,.yes,.yes,.signed .yes,.noCureAfterReview,.german⟩
private def declaration : TestamentaryDesignations.Execution.Facts :=
  ⟨undisputedWill,.yes,.personal undisputedWill.testator .yes⟩
private def authority : MayorAuthority := ⟨"Bürgermeister Jakob Rist","Hafenfeld",.yes,.incumbent .yes⟩
private def mayor : MayoralAttempt :=
  ⟨declaration,assessment,authority,witnesses ["Viktor Jost","Carla Stern"],minutes,
    .declarationToMayor .yes,.no,.no,.yes,.yes,.yes,.yes,.yes,.yes⟩
private def aboard : WitnessAttempt :=
  ⟨declaration,assessment,witnesses ["Viktor Jost","Carla Stern","Monika Stahl"],minutes,.yes,.yes,.unknown,.unknown,
    "Anordnung im Nottestament der Greta Schwarz",.yes,.yes⟩
private def firstVoyage : SeaVoyage :=
  ⟨undisputedWill.id,undisputedWill.testator,"MS Schlei","Nordsee-Reise Nr. 21",execution.occurrence.atTime,.yes,.yes,.yes⟩
private def landScope : Scope := ⟨.mayor mayor,execution,reviewAt⟩
private def seaScope : Scope := ⟨.maritime firstVoyage aboard,execution,reviewAt⟩

private def firstCycle : CycleHistory :=
  ⟨undisputedWill.id,undisputedWill.testator,execution.occurrence.name,reviewAt,.startsWithAnchor .yes,[],.yes⟩
private def regular : Review := ⟨landScope,firstCycle,.noneThroughReview .yes⟩
private def afterSea := event "Rückkehr von der ersten Reise" (on 1 24)
private def sea : Review :=
  ⟨seaScope,{firstCycle with beginning := .restored afterSea .yes .no},.noneThroughReview .yes⟩
private def depart := event "Abfahrt zu einer neuen Reise" (on 3 1)
private def returned := event "Ankunft nach neuer Reise" (on 5 6)
private def fresh : CycleHistory := {firstCycle with anchoredAt := returned.occurrence.name}
private def further : RenewedVoyage :=
  ⟨"Nordsee-Reise Nr. 29",undisputedWill.testator,depart,.yes,.arrived returned .yes fresh,.yes⟩
private def renewed : Review := {sea with voyages := .one further}

private def survived : SurvivalRecord :=
  .observedAlive undisputedWill.testator (event "Sichtung im September" (on 9 1)) .yes
private def diedEarly : SurvivalRecord :=
  .verifiedDeath undisputedWill.testator (event "Tatsächlicher Tod im April" (on 4 2)) .yes
private def missing : MissingPersonFile :=
  ⟨undisputedWill.testator,"Verschollenensache 23",.pronouncedDead,
    event "Wirksame Todeserklärung des zuständigen Gerichts" (on 8 4),
    event "Letzte einschlägige Nachricht" (on 3 12),.yes,.yes⟩

private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def showsDispute (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def atBoundary (r : Review) (expected : Moment) : Bool :=
  r.clock.boundary?.bind Moment.tick? == expected.tick?

set_option maxRecDepth 44000
set_option maxHeartbeats 65000000

theorem three_months_are_measured_at_end_of_day_without_prejudging_survival :
    let deadAtBoundary : SurvivalRecord := .verifiedDeath undisputedWill.testator
      (event "Gleicher Zeitmarker für Tod und Fristende" (on 4 18)) .yes
    atBoundary regular (on 4 18) ∧ (regular.deemedUnmade survived).established ∧
    (regular.deemedUnmade diedEarly).established false ∧ openGuard (regular.deemedUnmade deadAtBoundary) ∧
    openGuard (regular.deemedUnmade .unknown) :=
  by decide +kernel

theorem overlapping_notarial_inability_is_counted_once_and_late_pause_has_no_retroactive_effect :
    let first : PausedDays := ⟨"Hemmungsintervall A",(on 2 10).day,(on 2 17).day,.yes,.yes⟩
    let overlap : PausedDays := ⟨"Hemmungsintervall B",(on 2 13).day,(on 2 22).day,.yes,.yes⟩
    let later : PausedDays := ⟨"Unmöglichkeit im Mai",(on 5 10).day,(on 5 18).day,.yes,.yes⟩
    let together := {regular with originalHistory.pauses := [first,overlap,later]}
    let afterExpiry := {regular with originalHistory.pauses := [later]}
    let conditional := {regular with originalHistory.noOtherPauseInObservedHistory := .unknown}
    atBoundary together (on 4 30) ∧ atBoundary afterExpiry (on 4 18) ∧
    openGuard conditional.clock.ended :=
  by decide +kernel

theorem only_the_new_sea_voyage_of_a_maritime_testator_can_renew_a_full_term :
    let late := {further with departed := event "Belegte verspätete Abfahrt" (on 5 3)}
    let ongoing := {renewed with voyages := .one {further with ending := .continuing .yes}}
    let atLand := {regular with voyages := .one further}
    (further.qualifies renewed).established ∧ atBoundary renewed (on 8 7) ∧
    (late.qualifies sea).established false ∧ atBoundary {sea with voyages := .one late} (on 4 25) ∧
    (ongoing.clock.unelapsed).established ∧ atBoundary atLand (on 4 18) :=
  by decide +kernel

theorem a_binding_missing_person_file_is_distinct_from_true_survival_and_other_court_dates :
    let before := {missing with decision := event "Beschluss vor Fristende" (on 4 10)}
    let laterNews := {missing with lastKnownAlive := event "Nachricht nach Fristende" (on 4 26)}
    let combined := regular.findings survived (some missing)
    (missing.preserves regular).established ∧
    ({missing with category := .courtDeterminedTime}.preserves regular).established ∧
    (before.preserves regular).established false ∧
    (laterNews.preserves regular).established false ∧
    combined.any (fun item => item.id == "2252-retains-effect-for-the-assessed-missing-person-decision" &&
      showsDispute item.guard) ∧
    combined.any (fun item => item.id == "2252-emergency-testament-deemed-not-made-on-survival-of-the-period" &&
      showsDispute item.guard) :=
  by decide +kernel

theorem unproved_departure_date_cannot_establish_the_old_deadline_as_operational :
    let unsettled := {further with departed := { event "Ungeklärter Reiseantritt im Mai" (on 5 3) with
      occurrence.established := .disputed }}
    let r := {sea with voyages := .one unsettled}
    !(unsettled.departed.scope (tick reviewAt) "Antritt" restartSource).established ∧
    r.clock.boundary?.isNone ∧ openGuard r.clock.ended ∧ showsDispute r.clock.ended ∧
    openGuard (r.deemedUnmade survived) :=
  by decide +kernel

theorem insufficient_notarial_history_keeps_expiry_and_the_statutory_fiction_open :
    let shortHistory := {regular with originalHistory.availableThrough := on 3 13}
    shortHistory.clock.boundary?.isNone ∧ openGuard shortHistory.clock.ended ∧
    openGuard (shortHistory.deemedUnmade survived) :=
  by decide +kernel

theorem differently_dated_voyage_start_and_end_with_a_shared_identifier_are_disputed :
    let back := {returned with occurrence.name := depart.occurrence.name}
    let altered := {further with ending := .arrived back .yes {fresh with anchoredAt := back.occurrence.name}}
    let r := {sea with voyages := .one altered}
    openGuard (altered.afterReturn r).1 ∧ showsDispute (altered.afterReturn r).1 ∧
    r.clock.boundary?.isNone ∧ openGuard r.clock.ended :=
  by decide +kernel

theorem shared_identifiers_in_restoration_and_missing_person_evidence_are_disputed :
    let restored := {afterSea with occurrence.name := execution.occurrence.name}
    let conflicted := {regular with originalHistory.beginning := .restored restored .yes .no}
    let reported := {missing with lastKnownAlive.occurrence.name := missing.decision.occurrence.name}
    conflicted.clock.boundary?.isNone ∧ openGuard conflicted.clock.ended ∧
    showsDispute conflicted.clock.ended ∧ openGuard (reported.preserves regular) ∧
    showsDispute (reported.preserves regular) :=
  by decide +kernel

#print axioms three_months_are_measured_at_end_of_day_without_prejudging_survival
#print axioms overlapping_notarial_inability_is_counted_once_and_late_pause_has_no_retroactive_effect
#print axioms only_the_new_sea_voyage_of_a_maritime_testator_can_renew_a_full_term
#print axioms a_binding_missing_person_file_is_distinct_from_true_survival_and_other_court_dates
#print axioms unproved_departure_date_cannot_establish_the_old_deadline_as_operational
#print axioms insufficient_notarial_history_keeps_expiry_and_the_statutory_fiction_open
#print axioms differently_dated_voyage_start_and_end_with_a_shared_identifier_are_disputed
#print axioms shared_identifiers_in_restoration_and_missing_person_evidence_are_disputed

end GermanLegalLean.Verification.IndependentEmergencyTestamentDuration
