import GermanLegalLean.Statutes.BGB.JointRewardDistribution
import GermanLegalLean.Statutes.BGB.PrizeContest
import GermanLegalLean.Statutes.BGB.PrizeNotices

namespace GermanLegalLean.Verification.IndependentRewardsAndNotices

open GermanLegalLean
open GermanLegalLean.BGB
open PublicReward RewardAllocation JointRewardDistribution
open PerformanceBreach (Occurrence)
open Std.Internal (mkRat)

set_option maxRecDepth 12000
set_option maxHeartbeats 30000000

private def action (name : String) (position : Tick) : Occurrence := ⟨name,position,.yes⟩
private def endPosition : Tick := 150
private def promise : Announcement := {
  id := "Ausschreiben über die Rückführung eines verschollenen Koffers"
  issuer := "Zentrale S"
  published := action "Allen zugängliche Aushänge" 10
  manner := "Örtliche Gemeindetafeln"
  task := .result "Rückführung dieses bestimmten Koffers"
  reward := .money (.found 20000)
  legalVersionApplies := .yes
  actuallyAndEffectivelyMadePublic := .yes
  promisesRewardForExactlyThisPerformance := .yes
  requiresOnlyOneRecipient := .no
  latestPerformance := .found none
  validPeriodAssignedForThisTask := .yes
  waiver := .noWaiver .yes }
private def completion (id who : String) (time : Tick) : Completion :=
  ⟨promise.id,who,promise.task.identity,action id time,.yes,.yes,.no,.unknown,.unknown⟩
private def foundByFirst := completion "Ellen bringt den Koffer vollständig zurück" "Ellen" 46
private def foundBySecond := completion "Kai bringt den Koffer vollständig zurück" "Kai" 49
private def closed : RevocationFile := ⟨promise.id,[],.found endPosition,.yes⟩
private def withBoth : CompletedFile :=
  ⟨promise.id,[⟨foundByFirst,closed⟩,⟨foundBySecond,closed⟩],.found endPosition,.yes,.unknown⟩

private def withdrawn (recipient : String) : Revocation :=
  ⟨promise.id,promise.issuer,.yes,
    .particular recipient (action "Persönlicher schriftlicher Widerruf" 20)
      (some (.assessed ⟨"Persönlicher schriftlicher Widerruf",recipient,⟨20,24,.yes,.yes⟩,.yes⟩)),.unknown,.unknown⟩

private def collaborative : JointCase := {
  completion := {(completion "Gemeinsame Rückgabe" "Ellen" 46) with independentlyPerformed := .no}
  revocations := closed
  contributors := [
    ⟨promise.id,"Ellen","Genaue Ortung und Benachrichtigung",action "Ellen lokalisiert den Koffer" 30,.yes⟩,
    ⟨promise.id,"Kai","Rücktransport zum Auslobenden",action "Kai bringt den Koffer zur Zentrale" 43,.yes⟩]
  allAndOnlyRelevantContributors := .yes
  payoutIncludesAllOfThesePeopleAfterAnyPersonalLimit := .yes }

private def erroneousShares : Allocation :=
  ⟨promise.id,promise.issuer,action "Auslobender teilt den gesamten Betrag Ellen zu und übergeht Kai" 60,
    [⟨"Ellen",mkRat 1 1⟩],.no,.yes⟩
private def expresslyZeroed : Allocation := {
  erroneousShares with shares := [⟨"Ellen",mkRat 1 1⟩,⟨"Kai",mkRat 0 1⟩] }
private def reviewedShares : Judgment :=
  ⟨promise.id,erroneousShares.announcedAllocation.name,action "Gericht ordnet für beide angemessene Beträge an" 110,
   [⟨"Ellen",mkRat 1 4⟩,⟨"Kai",mkRat 3 4⟩],.yes⟩
private def challenged : Dispute :=
  ⟨promise.id,erroneousShares.announcedAllocation.name,"Kai",action "Kai erkennt die Verteilung nicht an" 62,.yes,.found none⟩

theorem successful_unaware_first_performance_is_the_one_rewarded :
    (foundByFirst.qualifies promise closed endPosition).established ∧
    foundByFirst.awarenessOfAndRelianceOnPublicPromise = .no ∧
    (withBoth.priorRecipient promise "Ellen" endPosition).established ∧
    (withBoth.priorRecipient promise "Kai" endPosition).established false :=
  by decide +kernel

theorem specifically_delivered_notice_affects_the_person_to_whom_it_was_given :
    ((withdrawn "Kai").effectiveAgainst promise foundBySecond endPosition).established ∧
    ((withdrawn "Kai").effectiveAgainst promise foundByFirst endPosition).established false ∧
    (foundByFirst.qualifies {promise with waiver := .explicit .yes} {closed with notices := [withdrawn "Ellen"]} endPosition).established :=
  by decide +kernel

theorem either_omission_or_explicit_zero_allows_court_to_correct_the_manifestly_unfair_allocation :
    (collaborative.qualifies promise endPosition).established ∧
    (erroneousShares.proposed collaborative promise endPosition).established ∧
    (erroneousShares.binding collaborative promise endPosition).established false ∧
    (erroneousShares.nonbindingForManifestInequity collaborative promise endPosition).established ∧
    (reviewedShares.binding erroneousShares collaborative promise endPosition).established ∧
    (reviewedShares.binding expresslyZeroed collaborative promise endPosition).established :=
  by decide +kernel

theorem either_omission_or_explicit_zero_allows_withholding_and_deposit_at_an_unsettled_objection :
    (challenged.mayRefusePerformance erroneousShares collaborative promise endPosition).established ∧
    (challenged.mayDemandDeposit "Kai" erroneousShares collaborative promise endPosition).established ∧
    (challenged.mayDemandDeposit "Another person" erroneousShares collaborative promise endPosition).established false ∧
    (challenged.mayRefusePerformance expresslyZeroed collaborative promise endPosition).established ∧
    (challenged.mayDemandDeposit "Kai" expresslyZeroed collaborative promise endPosition).established ∧
    (challenged.mayDemandDeposit "Another person" expresslyZeroed collaborative promise endPosition).established false :=
  by decide +kernel

private def announcedProperly : Allocation := {
  erroneousShares with shares := reviewedShares.shares,manifestlyInequitable := .no }
private def secondPersonallyExcluded : JointCase := {
  collaborative with revocations := {closed with notices := [withdrawn "Kai"]} }

theorem contrary_personal_revocation_is_visible_without_deciding_the_remaining_entitled_group :
    ((withdrawn "Kai").effectiveAgainst promise {collaborative.completion with person := "Kai"} endPosition).established ∧
    !(secondPersonallyExcluded.qualifies promise endPosition).established ∧
    !(secondPersonallyExcluded.qualifies promise endPosition).established false ∧
    (secondPersonallyExcluded.personalEligibility promise endPosition).gaps.any (·.evidence == .disputed) ∧
    (announcedProperly.monetaryShare "Kai" secondPersonallyExcluded promise endPosition) = none :=
  by decide +kernel

private def addressedOutsideGroup : JointCase := {
  collaborative with revocations := {closed with notices := [withdrawn "Außenstehende A"]} }
private def afterSuccess : Revocation := {
  withdrawn "Kai" with
  route := .particular "Kai" (action "Nachträgliche Mitteilung an Kai" 47)
    (some (.assessed ⟨"Nachträgliche Mitteilung an Kai","Kai",⟨47,52,.yes,.yes⟩,.yes⟩)) }
private def notifiedAfterSuccess : JointCase := {collaborative with revocations := {closed with notices := [afterSuccess]}}
theorem late_or_unrelated_notice_does_not_remove_the_validly_allocated_share :
    (addressedOutsideGroup.qualifies promise endPosition).established ∧
    (notifiedAfterSuccess.qualifies promise endPosition).established ∧
    (announcedProperly.monetaryShare "Kai" addressedOutsideGroup promise endPosition) = some (mkRat 15000 1) ∧
    (announcedProperly.monetaryShare "Kai" notifiedAfterSuccess promise endPosition) = some (mkRat 15000 1) :=
  by decide +kernel

private def competition : PrizeContest.Contest := {
  announcement := {promise with
    id := "Fotowettbewerb W9"
    task := .act "Einsendung eines Fotos vom Gemeindefest"
    latestPerformance := .found (some 80)
    waiver := .doubt .yes}
  actuallyOffersCompetitivePrize := .yes
  publiclyDesignatesJudge := .found (some "Die namentlich bestimmte A.")
  announcedTransferOfOwnership := .no }
private def submission : PrizeContest.Submission := ⟨competition.announcement.id,"S.",
  "Aufnahme des Ortsfests",action "Aufnahme am letzten zulässigen Tag empfangen" 80,.yes,.unknown,
  {closed with announcement := competition.announcement.id}⟩
private def admission : PrizeContest.Admission :=
  ⟨submission,"Die namentlich bestimmte A.",action "Beurteilung am Folgetag" 90,.yes,.yes,.unknown⟩

private def issuerAdmits : PrizeContest.Admission := {admission with assessor := competition.announcement.issuer}
private def noNamedAssessor : PrizeContest.Contest := {competition with publiclyDesignatesJudge := .found none}

theorem selection_respects_last_valid_time_and_named_assessor :
    (admission.admitted competition endPosition).established ∧
    ({admission with submission.entered.atTime := 81}.admitted competition endPosition).established false ∧
    (issuerAdmits.admitted competition endPosition).established false ∧
    (issuerAdmits.admitted noNamedAssessor endPosition).established :=
  by decide +kernel

private def businessLetter : PrizeNotices.Notice := ⟨"Preisbrief V25","Versender V","Adressatin R",action "Preisbrief versandt" 38,
  .given .yes,.given .yes,.yes,.yes,.received (action "Preisbrief zugegangen" 39) .yes .unknown,.comparableNotice,.yes,.yes,.money (.found 8500),.no⟩

theorem design_of_the_specific_notice_requires_a_consumer_and_effective_specified_impression :
    businessLetter.moneyOwed endPosition = some 8500 ∧
    ({businessLetter with recipientRole := .given .no}.prizeOwed endPosition).established false ∧
    ({businessLetter with appearanceOfExistingWinForThisRecipient := .no}.prizeOwed endPosition).established false ∧
    ({businessLetter with sendsPreciselyThisPrizeInTheImpression := .no}.moneyOwed endPosition) = none :=
  by decide +kernel

#print axioms successful_unaware_first_performance_is_the_one_rewarded
#print axioms specifically_delivered_notice_affects_the_person_to_whom_it_was_given
#print axioms either_omission_or_explicit_zero_allows_court_to_correct_the_manifestly_unfair_allocation
#print axioms either_omission_or_explicit_zero_allows_withholding_and_deposit_at_an_unsettled_objection
#print axioms contrary_personal_revocation_is_visible_without_deciding_the_remaining_entitled_group
#print axioms late_or_unrelated_notice_does_not_remove_the_validly_allocated_share
#print axioms selection_respects_last_valid_time_and_named_assessor
#print axioms design_of_the_specific_notice_requires_a_consumer_and_effective_specified_impression

end GermanLegalLean.Verification.IndependentRewardsAndNotices
