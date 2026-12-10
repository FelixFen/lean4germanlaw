import GermanLegalLean.Statutes.BGB.ModernisationDutyPresumptions

namespace GermanLegalLean.BGB.IndependentModernisationDutyPresumptions

open ModernisationDutyPresumptions
open ModernisationRentIncrease.Examples (point tick scopeAt measure project lease durable)
open ModernisationNotice (Notice)
open ResidentialRentAgreements (Scope)

set_option maxRecDepth 17000
set_option maxHeartbeats 39000000

private def scope : Scope := scopeAt (point 2028 7 14)
private def review : Review := ⟨scope,⟨measure,scope.atTime,.unknown,.no,.no,.ordinary559,.no⟩,.yes⟩
private def letter : Notice := ⟨⟨project,"Modernisierungshinweis M42",lease.key.landlord,lease.key.tenant⟩,
    .occurred (point 2027 1 17),.yes,durable,
    ⟨.yes,.yes,.day (point 2027 2 20).day,.yes,.yes,.found 126000,.yes,.yes,.no⟩,⟨.yes,.yes⟩⟩
private def notice : AnnouncedWorks := ⟨letter,.yes,.unknown,.yes,.unknown⟩
private def startAtExpiry : StartingHistory := .begun project (.occurred (point 2028 2 20)) .yes
private def startAfterExpiry : StartingHistory := .begun project (.occurred (point 2028 2 21)) .yes
private def startBetween : StartingHistory := .begun project (.occurred (point 2028 2 1)) .yes
private def noStart : StartingHistory := .notBegun project (point 2028 7 12) .yes
private def rent : MonthlyRent := ⟨project,letter.ref.document,.found 126000,.yes⟩
private def method : WorkMethod := ⟨project,"Dauerhafte Gerüstbefestigung gegen Lüftungszugang",
  .occurred (point 2028 5 5),.yes,.yes,.yes⟩
private def pause : WorkPause :=
  ⟨project,"Unerledigte Fassade",.occurred (point 2027 2 21),.occurred (point 2027 3 4),point 2028 3 5,.yes,.yes,.unknown⟩
private def reason : ReasonSubmission := ⟨project,.unnecessaryBurden,method.episode,lease.key.landlord,
    .occurred (point 2028 6 23),.yes,.yes⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

private def acrossYearScope (atDate : AvoidanceGrounds.Moment) : Scope :=
  let based := scopeAt atDate
  {based with residential.lease := {
    lease with
      formation.atTime := tick (point 2016 8 1)
      period.beginsAt := tick (point 2016 9 1)}}
private def acrossYear (atDate : AvoidanceGrounds.Moment) : Review :=
  {review with
    tenancy := acrossYearScope atDate
    project.assessment := atDate
    project.measure.ref.assessedAt := tick (point 2017 3 1)}
private def historicalNotice : AnnouncedWorks :=
  {notice with
    notice.receipt := .occurred (point 2017 8 2)
    notice.content.disclosedStart := .day (point 2017 12 29).day}
private def historicalPause : WorkPause := {pause with
    firstStart := .occurred (point 2017 10 10)
    startOfPause := .occurred (point 2017 12 29)
    continuousThrough := point 2019 1 2}

theorem actual_deadline_and_launch_dates_are_distinct_from_receipt :
    let missing : AnnouncedWorks := {notice with notice.content.disclosedStart := .missing,notice.content.prospectiveStartLegallyStated := .no}
    let unknown : AnnouncedWorks := {notice with notice.content.disclosedStart := .unknown}
    let unreceived : AnnouncedWorks := {missing with notice.receipt := .unknown}
    (review.startDelay notice startAtExpiry).established false ∧
    (review.startDelay notice startAfterExpiry).established ∧
    (review.startDelay notice noStart).established ∧
    (review.startDelay notice startBetween).established false ∧
    (review.startDelay missing startBetween).established ∧
    openGuard (review.startDelay unknown startBetween) ∧
    openGuard (review.startDelay unreceived startBetween) := by decide

theorem the_identified_announcement_amount_must_meet_the_exact_monthly_threshold :
    (review.announcedDoubling notice rent).established ∧
    (review.announcedDoubling {notice with notice.content.disclosedIncreaseInCents := .found 125999} rent).established false ∧
    (review.announcedDoubling notice {rent with noticeId := "Ankündigung zu einer anderen Maßnahme"}).established false ∧
    openGuard (review.announcedDoubling notice {rent with legallySameMonthlyRentBasis := .unknown}) ∧
    openGuard (review.announcedDoubling notice {rent with baselineCents := .unknown}) := by decide

theorem method_during_a_proved_tenancy_requires_post_transition_conduct_and_objective_unsuitability :
    let thirtyFirst := point 2018 12 31
    let newYear := point 2019 1 1
    let oldContract := acrossYear (point 2020 6 1)
    (review.unnecessaryBurden method).established ∧
    (review.unnecessaryBurden {method with burdensObjectivelyUnnecessary := .no}).established false ∧
    openGuard (review.unnecessaryBurden {method with suitedToSubstantialBurdens := .unknown}) ∧
    (oldContract.unnecessaryBurden {method with conduct := .occurred thirtyFirst}).established false ∧
    (oldContract.unnecessaryBurden {method with conduct := .occurred newYear}).established := by decide

theorem interruption_requires_evidence_it_continued_beyond_the_exact_twelve_months :
    (review.longInterruption pause).established ∧
    (review.longInterruption {pause with continuousThrough := point 2028 3 4}).established false ∧
    (review.longInterruption {pause with firstStart := .occurred (point 2027 3 5)}).established false ∧
    openGuard (review.longInterruption {pause with actualPauseForThisProject := .unknown}) ∧
    (review.longInterruption {pause with continuousThrough := point 2028 7 16}).established false := by decide

theorem an_explanation_is_scoped_to_the_named_landlord_and_the_conduct_and_displaces_only_its_presumption :
    let this := review.finding (.method method) (.submission reason)
    let otherPhase := review.finding (.method method) (.submission {reason with episode := "Andere überdachte Fassade"})
    let wrongLandlord := review.finding (.method method) (.submission {reason with landlord := "Andere Vermieterperson"})
    let noSpecified := review.finding (.pause pause) (.absent .yes)
    let incomplete := review.finding (.pause pause) (.absent .unknown)
    this.trigger.established ∧ this.displaced.established ∧ this.presumption.established false ∧
    openGuard otherPhase.presumption ∧ openGuard wrongLandlord.presumption ∧
    noSpecified.presumption.established ∧ openGuard incomplete.presumption := by decide

#print axioms actual_deadline_and_launch_dates_are_distinct_from_receipt
#print axioms the_identified_announcement_amount_must_meet_the_exact_monthly_threshold
#print axioms method_during_a_proved_tenancy_requires_post_transition_conduct_and_objective_unsuitability
#print axioms interruption_requires_evidence_it_continued_beyond_the_exact_twelve_months
#print axioms an_explanation_is_scoped_to_the_named_landlord_and_the_conduct_and_displaces_only_its_presumption


theorem an_unsupported_past_date_or_a_notice_after_its_calculated_period_cannot_establish_the_delay :
    let retroactive : AnnouncedWorks := {notice with
      notice.receipt := .occurred (point 2028 3 1)
      notice.content.prospectiveStartLegallyStated := .no}
    let receivedLate : AnnouncedWorks := {retroactive with notice.content.prospectiveStartLegallyStated := .yes}
    let alreadyStarted : StartingHistory := .begun project (.occurred (point 2028 2 22)) .yes
    let conflictingContents : AnnouncedWorks := {notice with notice.content.disclosedStart := .missing}
    (review.startDelay notice alreadyStarted).established ∧
    openGuard (review.startDelay retroactive alreadyStarted) ∧
    openGuard (review.startDelay receivedLate alreadyStarted) ∧
    openGuard (review.startDelay conflictingContents alreadyStarted) ∧
    ((review.startDelay conflictingContents alreadyStarted).gaps.any (·.evidence == .disputed)) := by decide

theorem the_crossing_period_needs_relevant_conduct_confirmed_within_the_proved_span :
    let before := acrossYear (point 2018 12 31)
    let after := acrossYear (point 2019 1 3)
    let noBeginning : StartingHistory := .notBegun project (point 2019 1 2) .yes
    let inCurrentRegime := AvoidanceGrounds.Observation.occurred (point 2019 1 1)
    let inPriorRegime := AvoidanceGrounds.Observation.occurred (point 2018 12 31)
    let outsideObservation := AvoidanceGrounds.Observation.occurred (point 2019 1 3)
    (before.longInterruption {historicalPause with continuousThrough := point 2018 12 31}).established false ∧
    openGuard (after.startDelay historicalNotice noBeginning) ∧
    openGuard (after.longInterruption historicalPause) ∧
    (after.startDelay {historicalNotice with relevantConductWhenCrossing := inCurrentRegime} noBeginning).established ∧
    (after.longInterruption {historicalPause with relevantConductWhenCrossing := inCurrentRegime}).established ∧
    (after.startDelay {historicalNotice with relevantConductWhenCrossing := inPriorRegime} noBeginning).established false ∧
    (after.longInterruption {historicalPause with relevantConductWhenCrossing := inPriorRegime}).established false ∧
    (after.startDelay {historicalNotice with relevantConductWhenCrossing := outsideObservation} noBeginning).established false ∧
    (after.longInterruption {historicalPause with relevantConductWhenCrossing := outsideObservation}).established false := by decide

#print axioms an_unsupported_past_date_or_a_notice_after_its_calculated_period_cannot_establish_the_delay
#print axioms the_crossing_period_needs_relevant_conduct_confirmed_within_the_proved_span

end GermanLegalLean.BGB.IndependentModernisationDutyPresumptions
