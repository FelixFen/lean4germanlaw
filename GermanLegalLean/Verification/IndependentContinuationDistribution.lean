import GermanLegalLean.Statutes.BGB.ContinuedCommunityDistribution

namespace GermanLegalLean.Verification.IndependentContinuationDistribution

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
private def concludedDistribution : Distribution := ⟨phase,⟨675,.unknown,.unknown⟩⟩
private def debt : DebtKey := ⟨"Reparaturforderung U14",activeDistribution.subject,"Oliver Jung"⟩
private def outstanding : MassDebt :=
  ⟨debt,activeDistribution.subject,590,.yes,⟨8000,.yes⟩,.yes,.yes,.no,.no,⟨0,.yes⟩,⟨0,.yes⟩,.pool .yes⟩
private def ledger : DebtLedger := ⟨activeDistribution,[outstanding],.yes,⟨3000,.yes⟩⟩
private def paid : MassDebt := {outstanding with outstanding := ⟨0,.yes⟩,positiveBalanceIndependentOfExactValue := .no}
private def settled : DebtLedger := {ledger with debts := [paid]}
private def distributable : Surplus := ⟨settled,⟨11000,.yes⟩,.noneOwed .yes,.noneOwed .yes⟩
private def erroneousZero : MassDebt := {paid with positiveBalanceIndependentOfExactValue := .yes}
private def erroneousValue : MassDebt := {outstanding with positiveBalanceIndependentOfExactValue := .no}
private def atSplit : AtDivisionDebt := ⟨concludedDistribution,{outstanding with observedAt := 630}⟩
private def currentAdditional : AdditionalDebtor := ⟨atSplit,descendantRole,.no⟩
private def received : AllocatedAsset := ⟨"Hallenkran V83",concludedDistribution.subject,descendantRole.person,630,.yes⟩
private def reliefDemand : DebtDemand := ⟨debt,descendantRole.person,.known 640,⟨5100,.yes⟩,.yes,.unknown⟩
private def relief : Indemnity := ⟨atSplit,survivorRole,descendantRole,⟨6000,.yes⟩,some reliefDemand⟩
private def shortage : InsufficiencyReview := ⟨currentAdditional,.administrationNotAppropriate,.yes,
  ⟨8000,.yes⟩,⟨4000,.yes⟩,.known 642,.yes,.unknown⟩
private def ownOffset : Surplus := {
  distributable with
  remainingGrossWithoutReplacements := ⟨1000,.yes⟩
  survivorReplacement := .owed "Ausstehender Ersatz V71" ⟨5000,.yes⟩ .yes
}
private def descendantOffset : Surplus := {
  ownOffset with
  survivorReplacement := .noneOwed .yes
  descendantReplacement := ownOffset.survivorReplacement
}
private def credit : ResolvedCredit := ⟨concludedDistribution,6000,.yes,.yes⟩
private def survivorsCredit : Reimbursement := ⟨ownOffset,survivorRole,some credit⟩
private def descendantsCredit : Reimbursement := ⟨descendantOffset,descendantRole,some credit⟩

theorem payment_waterfall_reserves_the_pending_amount_before_computing_halves :
    (ledger.realization.supported) ∧ ledger.cashDeficit = 5000 ∧
    !({distributable with ledger := ledger}.halves.supported) ∧
    (distributable.halves.supported) ∧ distributable.halfInHalfCents = 11000 ∧
    ({outstanding with alreadyDue := .no}.reserveApplies activeDistribution).established ∧
    (outstanding.reserveApplies activeDistribution).established false ∧
    openIssue ({ledger with completelyEnumerated := .unknown}.realization.guard) := by decide

theorem the_dual_offset_rules_create_a_residual_only_for_the_survivors_side :
    survivorsCredit.applies.established ∧ descendantsCredit.applies.established ∧
    survivorsCredit.creditInHalfCents = 6000 ∧ descendantsCredit.creditInHalfCents = 6000 ∧
    survivorsCredit.residualInHalfCents = 4000 ∧ descendantsCredit.residualInHalfCents = 4000 ∧
    survivorsCredit.remains.established ∧ descendantsCredit.remains.established false ∧
    ({survivorsCredit with completedOffset := some {credit with stillOwedDespiteLaterPerformance := .no}}.remains).established false := by decide

theorem outside_liability_for_unsettled_debt_is_tied_to_the_original_allocation_and_role :
    currentAdditional.applies.established ∧
    ({currentAdditional with alreadyLiableAtDivision := .yes}.applies).established false ∧
    (received.within currentAdditional).established ∧
    openIssue ({received with recipient := spouses.second}.within currentAdditional) ∧
    relief.protection.established ∧ relief.concreteExcess.established ∧
    openIssue ({relief with demand := some {reliefDemand with key.creditor := "Fremde Forderung"}}.concreteExcess) ∧
    shortage.limit.established ∧ shortage.exercised.established := by decide

theorem arithmetical_claims_do_not_ignore_a_disputed_creditor_balance :
    hasDispute (erroneousZero.hasBalance excessSource) ∧
    hasDispute ({distributable with ledger.debts := [erroneousZero]}.halves).guard ∧
    openIssue ({distributable with ledger.debts := [erroneousZero]}.halves).guard ∧
    hasDispute (erroneousValue.hasBalance firstDebtSource) ∧
    hasDispute ({ledger with debts := [erroneousValue]}.realization).guard ∧
    openIssue ({ledger with debts := [erroneousValue]}.realization).guard := by decide

theorem exact_order_is_required_when_a_demand_or_defense_shares_the_division_mark :
    openIssue ({relief with demand := some {reliefDemand with demandedAt := .known 630}}.concreteExcess) ∧
    openIssue ({shortage with exercisedAt := .known 630}.exercised) ∧
    ({relief with demand := some {reliefDemand with demandedAt := .known 630,demandAfterDivisionWithinSameTick := .yes}}.concreteExcess).established ∧
    ({shortage with exercisedAt := .known 630,exercisedAfterDivisionWithinSameTick := .yes}.exercised).established ∧
    ({relief with demand := some {reliefDemand with demandedAt := .known 630,demandAfterDivisionWithinSameTick := .no}}.concreteExcess).established false ∧
    ({shortage with exercisedAt := .known 630,exercisedAfterDivisionWithinSameTick := .no}.exercised).established false ∧
    ({relief with demand := some {reliefDemand with demandedAt := .known 629}}.concreteExcess).established false ∧
    ({shortage with exercisedAt := .known 629}.exercised).established false := by decide

#print axioms payment_waterfall_reserves_the_pending_amount_before_computing_halves
#print axioms the_dual_offset_rules_create_a_residual_only_for_the_survivors_side
#print axioms outside_liability_for_unsettled_debt_is_tied_to_the_original_allocation_and_role
#print axioms arithmetical_claims_do_not_ignore_a_disputed_creditor_balance
#print axioms exact_order_is_required_when_a_demand_or_defense_shares_the_division_mark

end GermanLegalLean.Verification.IndependentContinuationDistribution
