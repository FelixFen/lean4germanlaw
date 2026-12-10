import GermanLegalLean.Statutes.BGB.ContinuedCommunityContribution

namespace GermanLegalLean.Verification.IndependentContinuationContribution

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
open ContinuedCommunityContribution
open CommunityLiquidationBalances (DebtKey)
open Std.Internal (Rat mkRat)

private def divided : Distribution := ⟨phase,⟨675,.unknown,.unknown⟩⟩
private def debtKey : DebtKey := ⟨"Bestimmte Gesamtschuld V83",divided.subject,"Almuth Kern"⟩
private def debt : MassDebt := ⟨debtKey,divided.subject,630,.yes,⟨9000,.yes⟩,.yes,.yes,.no,.no,
  ⟨0,.yes⟩,⟨0,.yes⟩,.pool .yes⟩
private def claimAt : AtDivisionDebt := ⟨divided,debt⟩
private def recipient := departing.person
private def creditor := further.person
private def forA : AdditionalDebtor := ⟨claimAt,.descendant departing .yes,.no⟩
private def forB : AdditionalDebtor := ⟨claimAt,.descendant further .yes,.no⟩
private def shareA : ContributionParticipant := ⟨forA,.partitionRecord recipient 630 (mkRat 1 3) .yes⟩
private def shareB : ContributionParticipant := ⟨forB,.partitionRecord creditor 630 (mkRat 1 6) .yes⟩
private def contribution : InteriorContribution := ⟨claimAt,[shareA,shareB],.yes,⟨9000,.yes⟩,.yes⟩
private def secured : AllocatedAsset := ⟨"Kühltruhe A6",divided.subject,recipient,630,.yes⟩
private def scarcity : InteriorShortage := ⟨contribution,recipient,creditor,.administrationNotAppropriate,.yes,
  ⟨3300,.yes⟩,.known 675,.unknown,.yes,.unknown⟩
private def covered : InteriorShortage := {scarcity with legallyAvailableAllocatedObjects := ⟨10000,.yes⟩}
private def noReason : InteriorShortage := {scarcity with specifiedCostGroundAppliesToThisInteriorMass := .no}
private def equalsValue (actual : Option Rat) (expected : Rat) : Bool := actual.any (· == expected)

theorem the_internal_ratio_uses_the_actual_liable_descendants_and_their_original_allocated_shares :
    (contribution.relationship recipient creditor).established ∧
    equalsValue (contribution.quotaOf recipient) (mkRat 2 3) ∧
    equalsValue (contribution.quotaOf creditor) (mkRat 1 3) ∧
    equalsValue (contribution.amountOf recipient creditor) (mkRat 6000 1) ∧
    equalsValue (contribution.amountOf creditor recipient) (mkRat 3000 1) ∧
    (contribution.allocatedSecurity recipient creditor secured).established ∧
    openIssue (contribution.allocatedSecurity recipient creditor {secured with recipient := creditor}) ∧
    ({contribution with balanceForInteriorApportionment.provedExact := .unknown}.amountOf recipient creditor).isNone ∧
    openIssue ({contribution with holders := [shareA,{shareB with liable.matter.debt.key.creditor := "Anderer Forderungsinhaber"}]}.relationship recipient creditor) ∧
    ({contribution with holders := [shareA,{shareB with liable.alreadyLiableAtDivision := .yes}]}.relationship recipient creditor).established false := by decide

theorem a_shortfall_and_its_incident_remedy_remain_tied_to_the_individual_assets :
    scarcity.mayRefuse.established ∧ equalsValue scarcity.shortfall (mkRat 2700 1) ∧
    scarcity.exercised.established ∧
    (scarcity.effect (.enforcementAsset secured)).established ∧
    openIssue (scarcity.effect (.enforcementAsset {secured with pool := "Andere Masse"})) ∧
    (scarcity.effect (.laterSecurity secured "Tatsächlich ausgewiesenes Pfandrecht" (.known 650) .yes .unknown)).established ∧
    (scarcity.effect (.laterSecurity secured "Voreiliges Sicherungsrecht" (.known 628) .yes .unknown)).established false := by decide

private def earlierCoverage := {covered with actuallyExercisedAt := .known 650}
private def continuingDefence := {scarcity with actuallyExercisedAt := .known 650,defenceRemainsRelevantAtCurrentReview := .yes}

theorem contradictory_contemporary_review_is_disputed_but_the_valid_historical_defence_is_preserved :
    covered.mayRefuse.established false ∧ hasDispute covered.exercised ∧
    hasDispute (covered.effect (.enforcementAsset secured)) ∧
    openIssue (covered.effect (.enforcementAsset secured)) ∧
    noReason.mayRefuse.established false ∧ hasDispute noReason.exercised ∧
    hasDispute (noReason.effect (.enforcementAsset secured)) ∧
    earlierCoverage.exercised.established ∧ openIssue earlierCoverage.currentlyEffective ∧
    openIssue (earlierCoverage.effect (.enforcementAsset secured)) ∧
    ({earlierCoverage with defenceRemainsRelevantAtCurrentReview := .no}.effect (.enforcementAsset secured)).established false ∧
    (continuingDefence.effect (.enforcementAsset secured)).established := by decide

#print axioms the_internal_ratio_uses_the_actual_liable_descendants_and_their_original_allocated_shares
#print axioms a_shortfall_and_its_incident_remedy_remain_tied_to_the_individual_assets
#print axioms contradictory_contemporary_review_is_disputed_but_the_valid_historical_defence_is_preserved

end GermanLegalLean.Verification.IndependentContinuationContribution
