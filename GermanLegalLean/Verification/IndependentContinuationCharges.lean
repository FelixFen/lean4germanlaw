import GermanLegalLean.Statutes.BGB.ContinuedCommunityCharges

namespace GermanLegalLean.Verification.IndependentContinuationCharges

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
open ContinuedCommunityCharges

private def debtId : DebtKey := ⟨"Konkrete Verbindlichkeit S36",spouses.second,"Sarah Logen"⟩
private def debt : MassDebt :=
  ⟨debtId,activeDistribution.subject,590,.yes,⟨18500,.yes⟩,.yes,.yes,.no,.no,⟨0,.yes⟩,⟨0,.yes⟩,.unknown⟩
private def historical : EntryDebtAssessment := ⟨debtId,contract.id,369,.yes,.no,.unknown⟩
private def afterEntry : LaterDebtAssessment := ⟨debtId,.known 452,contract.id,spouses.second,
  "Konkret zugeordnete Innenlast des früheren ehelichen Güterstands",.unknown,.yes⟩
private def entryDebt : SurvivorDebtCharge := ⟨activeDistribution,debt,.entry historical⟩
private def laterDebt : SurvivorDebtCharge := {entryDebt with origin := .afterEntry afterEntry}
private def equipment : EndowmentCharge := ⟨activeDistribution,"Ausstattung für Werkzeug M91",spouses.second,departing.person,
  .promised (.known 452) .yes,.yes,.participating departing,452,.yes,⟨19000,.yes⟩,⟨11000,.yes⟩,.unknown⟩
private def nonparticipant := "Eigener Sohn des überlebenden Ehegatten ohne Anteil"
private def nonpartyEquipment : EndowmentCharge := {
  equipment with
  recipient := nonparticipant
  participation := .outsideParticipation nonparticipant .yes .no
  conferral := .given (.known 453) .yes
}
private def nonpartyUnvalued : EndowmentCharge := {nonpartyEquipment with value := ⟨0,.unknown⟩,properLevel := ⟨0,.unknown⟩}
private def participantUnvalued : EndowmentCharge := {equipment with value := ⟨0,.unknown⟩,independentlyEstablishedAmountWasExcessive := .yes}

theorem the_entry_debt_is_bound_to_the_survivor_and_either_legal_historical_ground :
    entryDebt.applies.established ∧
    (entryDebt.inwardBurden.soleTo true chargesSource).established ∧
    ({entryDebt with origin := .entry {historical with formerMatrimonialPoolLiableToCreditor := .yes,formerSoleInternalBurdenOfSurvivor := .yes}}.applies).established ∧
    ({entryDebt with origin := .entry {historical with formerMatrimonialPoolLiableToCreditor := .yes,formerSoleInternalBurdenOfSurvivor := .no}}.applies).established false ∧
    openIssue ({entryDebt with origin := .entry {historical with key.creditor := "Fremde Gläubigerin"}}.applies) ∧
    openIssue ({entryDebt with origin := .entry {historical with priorAgreement := "Fremder Ehevertrag"}}.applies) ∧
    ({entryDebt with origin := .entry {historical with bindingDebtOfSurvivorImmediatelyOnEntry := .no}}.applies).established false := by decide

theorem a_later_real_debt_has_a_separate_counterfactual_legal_test :
    laterDebt.applies.established ∧
    ({laterDebt with origin := .afterEntry {afterEntry with arose := .known 368}}.applies).established false ∧
    openIssue ({laterDebt with origin := .afterEntry {afterEntry with arose := .known 369}}.applies) ∧
    ({laterDebt with origin := .afterEntry {afterEntry with arose := .known 369,aroseAfterEntryWithinSameTick := .yes}}.applies).established ∧
    openIssue ({laterDebt with origin := .afterEntry {afterEntry with legallyAssignedAsSoleBurdenInThisCounterfactual := .unknown}}.applies) ∧
    openIssue ({laterDebt with origin := .afterEntry {afterEntry with identityOfCounterfactualDebtor := "Fremder Schuldner"}}.applies) := by decide

theorem the_recipient_and_valuation_determine_which_part_of_the_endowment_the_survivor_bears :
    equipment.forParticipant.established ∧ equipment.excess = 8000 ∧ equipment.forNonparticipant.established false ∧
    nonpartyEquipment.forNonparticipant.established ∧ nonpartyEquipment.forParticipant.established false ∧
    ({equipment with value := ⟨11000,.yes⟩}.forParticipant).established false ∧
    ({equipment with donor := "Fremder Schenker"}.forParticipant).established false ∧
    ({equipment with conferral := .promised (.known 452) .no}.forParticipant).established false ∧
    ({nonpartyEquipment with participation := .outsideParticipation "Fremder Abkömmling" .yes .no}.forNonparticipant).established false := by decide

theorem legal_allocation_and_exact_pricing_remain_separately_reportable :
    nonpartyUnvalued.forNonparticipant.established ∧
    ((nonpartyUnvalued.rules.find? (·.id == "hoehe-der-gesamten-ausstattung-bestimmt")).any (fun b => openIssue b.guard)) ∧
    participantUnvalued.forParticipant.established ∧
    ((participantUnvalued.rules.find? (·.id == "hoehe-des-ausstattungsmehrbetrags-bestimmt")).any (fun b => openIssue b.guard)) ∧
    hasDispute ({equipment with independentlyEstablishedAmountWasExcessive := .no}.forParticipant) := by decide

#print axioms the_entry_debt_is_bound_to_the_survivor_and_either_legal_historical_ground
#print axioms a_later_real_debt_has_a_separate_counterfactual_legal_test
#print axioms the_recipient_and_valuation_determine_which_part_of_the_endowment_the_survivor_bears
#print axioms legal_allocation_and_exact_pricing_remain_separately_reportable

end GermanLegalLean.Verification.IndependentContinuationCharges
