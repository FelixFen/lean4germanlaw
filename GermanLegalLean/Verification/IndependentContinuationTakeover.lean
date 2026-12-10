import GermanLegalLean.Statutes.BGB.ContinuedCommunityTakeover

namespace GermanLegalLean.Verification.IndependentContinuationTakeover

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
open ContinuedCommunityEnding

private def closedReview : ActiveContinuation := {
  inForce with
  proceeding.continuation.death.assessedAt := 700
  continuedPoolStillExistsAtAssessment := .no
}
private def context : EndContext := ⟨closedReview,spouses.second,.known 490,.yes,.unknown⟩
open ContinuedCommunityJudicial

private def applicationRights : PetitionReview :=
  ⟨closedReview,departing,spouses.second,450,.yes,none,none,none,none⟩
private def risk : ManagementRiskForClaimant :=
  ⟨inForce.continuedPool,spouses.second,departing.person,450,.no,.yes,.yes,.yes⟩
private def maintained : MaintenanceRiskForClaimant :=
  ⟨spouses.second,departing.person,"Konkrete Unterhaltspflicht M3",450,.yes,.yes,.yes⟩
private def carer : CareForSurvivor :=
  ⟨inForce.continuedPool,spouses.second,"Verena Waltz","Bestellung P17",450,.yes,.yes⟩
private def parental : ParentRightsReview :=
  ⟨spouses.second,departing.person,450,.actualForfeiture "Zugeordneter Beschluss J21" .yes⟩
private def procedure : ActualPetition :=
  ⟨"Wirksamer Antrag E54",departing.person,spouses.second,"Familiengericht Q2","6 F 19/26",.known 450,.yes,.yes,.unknown⟩
private def finalDecision : CourtTerminationDecision :=
  ⟨procedure.court,procedure.docket,"Beschluss B9",procedure.applicant,procedure.application,.known 485,.known 490,.yes,.yes,.unknown,.unknown⟩
private def finalReview : JudicialTerminationReview := ⟨context,applicationRights,procedure,finalDecision⟩

open ContinuedCommunitySettlement
open AssignmentDebtorProtection
open ClaimReleaseAndAssignment (PartRef ClaimFrame)

private def division : CompletedDivision := ⟨.known 630,.yes,.unknown⟩
private def phase : SettlementPhase := ⟨.courtOrder finalReview,.completed division⟩
private def measureTime : PhasePoint := ⟨590,.unknown,.unknown⟩
private def survivorRole : SettlementActor := .survivor spouses.second .yes
private def descendantRole : SettlementActor := .descendant departing .yes
open ContinuedCommunityDistribution
open CommunityLiquidationBalances (DebtKey)

private def activeDistribution : Distribution := ⟨phase,measureTime⟩
open ContinuedCommunityTakeover

private def ordinary : Distribution := ⟨{phase with ending := .establishedElsewhere context "Wirksam vereinbarte Aufhebung" .yes},measureTime⟩
private def chosen : TakeoverContext := ⟨ordinary,.item "Walzenstuhl E47" .movable .yes,⟨36900,.yes⟩,.no⟩
private def recordedAlive : SurvivorSurvivalRecord := ⟨.yes,{}⟩
private def survivorTakes : SurvivorTakeover := ⟨chosen,survivorRole,recordedAlive⟩
private def action : TakeoverExercise := ⟨"Persönlich ausgeübte Übernahme S31",chosen.target.id,spouses.second,.known 550,.yes,.unknown,.unknown,.yes,.yes,.unknown,.unknown⟩
private def successor : HeirAssertion := ⟨"Paul Rehm","Persönliches Übernahmerecht des Sven Krause",spouses.second,.yes,.yes,.known 565⟩
private def evidencedDeath : SurvivorTakeover := {survivorTakes with history := ⟨.no,.known 565⟩}
private def afterPartition : SurvivorTakeover := {survivorTakes with context.distribution.point.atTime := 650}
private def issue : TakeoverContext := {chosen with distribution := activeDistribution}
private def privilegedItem : EarlierTitle := ⟨contract.id,issue.target.id,spouses.first,.contributed spouses.first .yes,.unknown⟩
private def descendantsTake : DescendantTakeover := ⟨issue,privilegedItem,⟨[departing,further],.yes⟩⟩
private def actTogether : TakeoverExercise := ⟨"Gemeinschaftliche Ausübung A44",issue.target.id,activeDistribution.subject,.known 552,.yes,.unknown,.unknown,.yes,.unknown,.unknown,.unknown⟩
private def both : JointTakeoverAct := ⟨actTogether,
  [⟨departing.person,actTogether.document,actTogether.target,552,.yes⟩,
   ⟨further.person,actTogether.document,actTogether.target,548,.yes⟩]⟩
private def debt (id : String) (fs : List (Branch String)) : Bool := fs.any (fun f => f.id == id && f.supported)
private def valueRule := "ueberlebender-schuldet-wertersatz-nach-ausuebung"
private def groupValueRule := "wertersatz-nach-gemeinsam-ausgeuebter-uebernahme"

theorem the_real_post_1495_decision_brings_the_distinct_judicial_arrangement_into_effect :
    survivorTakes.applies.established ∧
    ({survivorTakes with context := issue}.applies).established false ∧
    ({survivorTakes with context.target := .wholePool ordinary.subject .yes}.applies).established ∧
    ({survivorTakes with context.target := .wholePool "Fremdes Gesamtgut" .yes}.applies).established false ∧
    (successor.noTransfer chosen).established ∧
    (descendantsTake.applies).established ∧
    ({descendantsTake with context.distribution.point.atTime := 489}.applies).established false ∧
    ({descendantsTake with earlier.item := "Fremde Maschine"}.applies).established = false ∧
    ({descendantsTake with context := chosen}.applies).established false := by decide

theorem joint_participation_is_about_the_specific_asset_and_actual_exercise_file :
    (descendantsTake.collectiveExercise both).established ∧
    openIssue (descendantsTake.collectiveExercise {both with signatures := both.signatures.take 1}) ∧
    openIssue (descendantsTake.collectiveExercise {both with act.document := "Fremder Ausübungsakt"}) ∧
    (descendantsTake.collectiveExercise {both with act.exercisedAt := .known 481}).established false ∧
    debt groupValueRule (descendantsTake.rules (some both)) := by decide

private def aroseSource := "wertersatzpflicht-entstand-aus-der-ausgeuebten-uebernahme"
private def aroseGroupSource := "wertersatzpflicht-entstand-aus-der-gemeinschaftlichen-ausuebung"
private def stillSource := "wertersatz-der-persoenlichen-uebernahme-besteht-heute-noch"
private def laterOngoing := {action with replacementStillOwedAtCurrentExamination := .yes}
private def ruledBeforeAct := {evidencedDeath with history.subsequentDeathByExamination := .known 541}
private def deathAtAct := {evidencedDeath with history.subsequentDeathByExamination := .known 550}
private def itemAlreadyMoved : SurvivorTakeover := {survivorTakes with context.target := .item chosen.target.id .movable .no}
private def unvaluedSurvivor := {survivorTakes with context.value := ⟨0,.unknown⟩}
private def unvaluedGroup := {descendantsTake with context.value := ⟨0,.unknown⟩}

theorem the_historical_obligation_survives_the_current_status_of_exercising_the_legal_power :
    debt aroseSource (survivorTakes.rules (some action) none) ∧
    debt valueRule (survivorTakes.rules (some action) none) ∧
    debt valueRule (evidencedDeath.rules (some action) (some successor)) ∧
    debt valueRule (afterPartition.rules (some action) none) ∧
    debt valueRule (itemAlreadyMoved.rules (some action) none) ∧
    debt aroseSource (unvaluedSurvivor.rules (some action) none) ∧
    !debt valueRule (unvaluedSurvivor.rules (some action) none) ∧
    debt aroseGroupSource (unvaluedGroup.rules (some both)) ∧
    !debt groupValueRule (unvaluedGroup.rules (some both)) ∧
    !debt stillSource (evidencedDeath.rules (some action) none) ∧
    debt stillSource (evidencedDeath.rules (some laterOngoing) none) ∧
    !debt stillSource (evidencedDeath.rules (some {action with replacementStillOwedAtCurrentExamination := .no}) none) := by decide

theorem the_survivors_death_still_bounds_actions_taken_in_his_own_name :
    hasDispute (ruledBeforeAct.replacementArose action) ∧
    openIssue (deathAtAct.replacementArose action) ∧
    (deathAtAct.replacementArose {action with survivorActedBeforeTheLaterDeathWithinSameTick := .yes}).established ∧
    (survivorTakes.replacementArose {action with targetWasThenWithinThisMass := .no}).established false := by decide

#print axioms the_real_post_1495_decision_brings_the_distinct_judicial_arrangement_into_effect
#print axioms joint_participation_is_about_the_specific_asset_and_actual_exercise_file
#print axioms the_historical_obligation_survives_the_current_status_of_exercising_the_legal_power
#print axioms the_survivors_death_still_bounds_actions_taken_in_his_own_name

end GermanLegalLean.Verification.IndependentContinuationTakeover
