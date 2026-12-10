import GermanLegalLean.Statutes.BGB.ContinuedCommunityCertificate
import GermanLegalLean.Statutes.BGB.ContinuedCommunitySuccession

namespace GermanLegalLean.Verification.IndependentContinuationCertificate

open GermanLegalLean.BGB

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityJointManagement CommunityAssetAdministration CommunityLiquidation
open MarriageImpediments (Key)

set_option maxRecDepth 32000
set_option maxHeartbeats 55000000

private def spouses : Key := ⟨"Ehe X58", "Viola Stenzel", "Sven Krause"⟩
private def contract : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag CH72",.known 80,880,.existing ⟨spouses,80,880,.yes,.yes,.no⟩,.yes,.yes⟩
private def party (who : String) : SpouseParticipation :=
  ⟨who,who,.personally,⟨some 50,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def appearance (who : String) : Appearance := ⟨who,who,"Gemeinsamer Termin K91",.known 80,.yes⟩
private def agreement : OperativeAgreement :=
  ⟨contract,⟨contract.id,"Vereinbarung einer Gütergemeinschaft",.yes,[.chooseCommunity],.yes⟩,
    .jointNotarial ⟨contract.id,"Gemeinsamer Termin K91","Notarin M57","Urkunde F24",appearance spouses.first,appearance spouses.second,.yes⟩,
    party spouses.first,party spouses.second,.noRestrictiveReferrals .yes,.known 120,.yes,.yes,.yes⟩
private def joint (atTime : Tick) : JointManagement :=
  ⟨⟨agreement,atTime,.yes⟩,.joint "Verwaltungsklausel K4" .yes⟩
private def priorCommunity : Community := (joint 335).community
open ContinuedCommunityEntry

private def lost : DeathOfSpouse := ⟨priorCommunity,426,spouses.first,spouses.second,"Nachlass N80",.known 369,.yes,.yes,.unknown⟩
private def continuation : ContinuationInstrument := .agreed agreement .yes .yes
private def common : Descendant := ⟨"Karim Stenzel",.yes,.yes,.yes⟩
private def onlyDecedent : Descendant := ⟨"Ben Stenzel",.yes,.no,.yes⟩
private def remote : Descendant := ⟨"Anja Stenzel",.yes,.yes,.unknown⟩
private def visuallyDuplicate : Descendant := {common with legallyDescendsFromSurvivor := .no}
private def otherCommon : Descendant := ⟨"Ein eigenständig belegtes gemeinsames Kind",.yes,.yes,.yes⟩
private def localRoster : DescendantRoster := ⟨[common,onlyDecedent],.individuallyChecked,.yes⟩
private def localReview : ContinuationReview := ⟨lost,continuation,localRoster⟩
private def namedLiving (id : String) : IntestateSuccession.Person := ⟨id,{atFall := .living}⟩
private def hypothetically : IntestateSuccession.Facts := {
  context := ⟨"Hypothetische Quote für dieselbe Gütergemeinschaft","Nachlass ohne die Fortsetzung",
    spouses.first,lost.estateId,369,426,.yes,.yes,.yes⟩
  family := {
    people := [namedLiving spouses.second,namedLiving common.person,namedLiving onlyDecedent.person,namedLiving remote.person]
    legalRelationshipsReviewed := .yes
    descendants := ⟨[.line common.person .yes .yes [.line remote.person .yes .yes []],
      .line onlyDecedent.person .yes .yes []],.yes⟩
  }
  spouse := some ⟨spouses.second,.yes,.no,.no,.no,.no,.no,.no,.noneEstablished,.unknown⟩
  spouseHistoryClosed := .yes
}
private def computedRoster : DescendantRoster := ⟨[common,onlyDecedent,remote],.computed hypothetically .yes,.yes⟩
private def reviewedWithLaw : ContinuationReview := ⟨lost,continuation,computedRoster⟩
private def openIssue (g : Guard) : Bool := !g.established && !g.established false
private def hasDispute (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

open ContinuedCommunityRefusal
open InheritanceAcceptance (NominalPeriod)

private def timeFrame : CalendarLimit := ⟨381,413,.sixWeeks,.yes,.no,none,.unknown⟩
private def timeEvidence : RefusalClock :=
  ⟨contract.id,spouses.second,.known 373,.known 381,.no,.no,some 381,none,.yes,timeFrame⟩
open ContinuedCommunityAssets

private def refusal : RefusalReview := ⟨reviewedWithLaw,timeEvidence,.none .yes,.none .yes⟩
private def continuing : ActiveContinuation := ⟨refusal,.none .yes,"Fortgesetzte Masse V18",.yes⟩
open ContinuedCommunitySuccession

private def compatible : ContinuationReview :=
  {localReview with roster.candidates := [common,onlyDecedent,otherCommon]}
private def inForce : ActiveContinuation := {continuing with proceeding.continuation := compatible}
private def departing : ContinuedInterest := ⟨inForce.continuedPool,common.person,"Anteil der Linie Karim",.atFirstDeath,.yes⟩
private def further : ContinuedInterest := ⟨inForce.continuedPool,otherCommon.person,"Anteil der Linie Ursula",.atFirstDeath,.yes⟩
private def activeRoster : InterestRoster := ⟨[further],.yes⟩
private def exit : DescendantExit := ⟨inForce,departing,.known 409,.yes,.no,activeRoster⟩
private def potential : SubstituteDescendant := ⟨remote.person,departing.person,.yes,.yes,.yes⟩
open ContinuedCommunityCertificate

private def reviewed : ActiveContinuation := {inForce with proceeding.continuation.death.assessedAt := 560}
private def request : CourtApplication := {
  continuation := reviewed
  purpose := .continuingAtReview
  application := "Originaler Antrag C25 zum Fortsetzungszeugnis"
  applicant := spouses.second
  court := "Im Fall zuständiges Nachlassgericht G71"
  probate := lost.estateId
  atCourt := .known 390
  reviewedAt := 397
  ownContinuationLegallyExistedAtHistoricalReview := .yes
  competentProbateCourt := .yes
  filedBySurvivorOrProperRepresentativeForThisRight := .yes
  legallySufficientStatementsAndProofs := .yes
}
private def decision : IssueDecision := {
  application := request.application
  court := request.court
  proceeding := "3 VI 207/26"
  order := "Erteilungsbeschluss E56 zum Originalantrag"
  decidedAt := .known 400
  relevantFactsDeterminedByProbateCourt := .yes
  againstExpressPartyWish := .no
}
private def certificate : IssuedCertificate :=
  ⟨request,decision,"Fortsetzungszeugnis FZ44",reviewed.continuedPool,spouses.second,.known 420,.yes⟩
private def stable : CertificateStatus := ⟨certificate,.noWithdrawalProvedThrough 560 .yes⟩
private def protectedDeal : CertifiedTransaction := {
  document := certificate.document
  actor := spouses.second
  other := "Ricarda Lucius"
  object := "Zur Masse gehörender Motor M81"
  kind := .acquireAllocatedThing
  operatedAt := .known 450
  independentlyMeetsOtherRequirements := .yes
  concernsSameCertifiedMatrimonialPosition := .yes
  knewCertificateIncorrectWhenActed := .no
  knewCourtDemandedReturnWhenActed := .no
}
private def opposed : IssueDecision :=
  {decision with againstExpressPartyWish := .yes,decisionLegallyFinal := .known 424,decisionHasStayedUntilFinalityInOpposedCase := .yes}
private def publicInvalidation : CertificateStatus :=
  {stable with invalidation := .publiclyInvalidated (.known 428) (.known 479) .yes}
private def badDateWithdrawal : CertificateStatus := {stable with invalidation := .withdrawn (.known 410) .yes}
private def badDatePublication : CertificateStatus :=
  {stable with invalidation := .publiclyInvalidated (.known 415) (.known 479) .yes}
private def sameMarkWithdrawal := {stable with invalidation := .withdrawn (.known 450) .yes}

theorem issuing_authority_is_proved_independently_from_an_actually_documented_incorrect_certificate :
    request.duty.established ∧
    (decision.authorizesIssue request 420).established ∧
    (opposed.authorizesIssue request 420).established false ∧
    (opposed.authorizesIssue request 425).established ∧
    ({certificate with namedSurvivor := "Falsch als Statusinhaber bezeichneter Dritter"}.issued).established ∧
    ({request with applicant := onlyDecedent.person}.duty).established false ∧
    ({request with atCourt := .known 368}.recorded).established false ∧
    openIssue ({request with atCourt := .known 369}.recorded) :=
  by decide

theorem good_faith_and_operativeness_are_decided_for_the_exact_acquisition_time :
    (protectedDeal.protected stable).established ∧
    (protectedDeal.protected publicInvalidation).established ∧
    ({protectedDeal with operatedAt := .known 503}.protected publicInvalidation).established false ∧
    ({protectedDeal with knewCourtDemandedReturnWhenActed := .yes}.protected stable).established false ∧
    openIssue ({protectedDeal with knewCertificateIncorrectWhenActed := .unknown}.protected stable) ∧
    openIssue ({protectedDeal with document := "Fremdes Zeugnis"}.protected stable) :=
  by decide

theorem preissue_invalidation_is_disputed_and_order_within_one_tick_matters :
    hasDispute (badDateWithdrawal.revokedAt 450) ∧
    hasDispute (protectedDeal.protected badDateWithdrawal) ∧
    hasDispute (badDatePublication.revokedAt 503) ∧
    openIssue (protectedDeal.protected sameMarkWithdrawal) ∧
    ({protectedDeal with revokedBeforeTransactionWithinSameTick := .yes}.protected sameMarkWithdrawal).established false ∧
    ({protectedDeal with revokedBeforeTransactionWithinSameTick := .no}.protected sameMarkWithdrawal).established :=
  by decide

private def noticedOpposition : IssueDecision :=
  {opposed with partyNotification := .known 405,properNotificationOfThisDecisionToTheParties := .yes}

theorem the_duty_to_notify_an_opposed_decision_is_independent_of_actual_notice_and_finality :
    (opposed.mustNotify request 403).established ∧
    openIssue (opposed.notified request 403) ∧
    (decision.mustNotify request 403).established false ∧
    (noticedOpposition.notified request 410).established ∧
    (noticedOpposition.authorizesIssue request 410).established false ∧
    (noticedOpposition.authorizesIssue request 430).established :=
  by decide

#print axioms issuing_authority_is_proved_independently_from_an_actually_documented_incorrect_certificate
#print axioms good_faith_and_operativeness_are_decided_for_the_exact_acquisition_time
#print axioms preissue_invalidation_is_disputed_and_order_within_one_tick_matters
#print axioms the_duty_to_notify_an_opposed_decision_is_independent_of_actual_notice_and_finality

end GermanLegalLean.Verification.IndependentContinuationCertificate
