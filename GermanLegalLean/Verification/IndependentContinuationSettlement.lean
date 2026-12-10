import GermanLegalLean.Statutes.BGB.ContinuedCommunitySettlement

namespace GermanLegalLean.Verification.IndependentContinuationSettlement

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
open CommunityLiquidationAssets (DebtorAction)
open ClaimReleaseAndAssignment (PartRef ClaimFrame)

private def division : CompletedDivision := ⟨.known 630,.yes,.unknown⟩
private def phase : SettlementPhase := ⟨.courtOrder finalReview,.completed division⟩
private def measureTime : PhasePoint := ⟨590,.unknown,.unknown⟩
private def survivorRole : SettlementActor := .survivor spouses.second .yes
private def descendantRole : SettlementActor := .descendant departing .yes
private def livingCase : ManagementMatter := ⟨measureTime,"Dringende Sicherung der ungeteilten Lagerhalle",survivorRole,.yes,.yes,.yes,.no⟩
private def livingApparent : RelianceAct := ⟨"Erik Herrmann","Sicherungsvertrag Q99",livingCase.matter,590,.yes,.no,.yes,.unknown⟩
private def debt : InterimAcquisition := ⟨"Vergütungsforderung M18",⟨550,.unknown,.unknown⟩,.yes,
  .poolTransaction "Bereitstellung der ungeteilten Halle" (.known 525) .yes,.unknown⟩
private def obligor := "Edda Scholz"
private def apparent := "Hallenvermieter H19"
private def debtCase : InterimClaim := ⟨debt,obligor,.yes,.noneThrough debt.acquired obligor 600 .yes⟩
private def heard : InterimClaim := {debtCase with knowledgeTimeline := .observed debt.acquired obligor (.known 590) .yes}
private def foreign : InterimClaim := {debtCase with knowledgeTimeline := .observed debt.acquired "Andere Schuldnerin" (.known 590) .yes}
private def portion : PartRef := ⟨⟨debt.acquired,"Vergütungsvereinbarung 19",obligor,apparent⟩,.whole⟩
private def paperClaim : ClaimFrame := ⟨portion,700,.yes,.yes⟩
private def comparison : Transfer := .byAttribution ⟨paperClaim,
  ⟨portion,"Entsprechende Zuordnung R21",apparent,phase.original.continuedPool⟩,
  ⟨debt.acquired,550,.yes⟩,"§ 1497 Abs. 2 mit § 1473 Abs. 2",.yes⟩
private def pay : DebtorAction := ⟨comparison.key,"Zahlung an bisherigen Vermieter Z17",obligor,apparent,.performance,
  ⟨"Gutschrift Z17",590,.yes⟩,.yes,.unknown,none,none⟩

theorem settlement_duties_and_individual_restrictions_follow_the_actual_undivided_phase :
    (phase.duty measureTime survivorRole descendantRole .yes).supported ∧
    (phase.duty ⟨640,.unknown,.unknown⟩ survivorRole descendantRole .yes).guard.established false ∧
    (phase.duty ⟨470,.unknown,.unknown⟩ survivorRole descendantRole .yes).guard.established false ∧
    openIssue (phase.duty ⟨490,.unknown,.unknown⟩ survivorRole descendantRole .yes).guard ∧
    (phase.duty ⟨490,.yes,.unknown⟩ survivorRole descendantRole .yes).supported ∧
    (phase.individualRestriction measureTime survivorRole (.disposeOfItemShare "Halle" "Hälfte" .yes)).supported ∧
    (phase.individualRestriction measureTime survivorRole (.disposeOfItemShare "Persönliche Aktie" "Hälfte" .no)).guard.established false ∧
    (phase.setOffBarrier measureTime ⟨"Mietschuld",obligor,"Privater Rückzahlungsanspruch",.yes,.no⟩).supported ∧
    (phase.setOffBarrier measureTime ⟨"Mietschuld",obligor,"Ersatzanspruch gegen die Masse",.yes,.yes⟩).guard.established false := by decide

theorem acquisitions_and_debtor_protection_use_the_right_claim_debtor_and_actual_attribution :
    (debt.addsToPool phase).established ∧
    ({debt with acquired := "Ersatzleistung",cause := .replacesPoolAsset "Zerstörte Laterne" (.known 530) .yes}.addsToPool phase).established ∧
    ({debt with cause := .poolRight "Bestehendes Verwertungsrecht" (.known 530) .yes}.addsToPool phase).established ∧
    ({debt with point.atTime := 640}.addsToPool phase).established false ∧
    ((debtCase.protectedAction phase comparison pay .unknown).supported) ∧
    (debtCase.protectedAction phase comparison {pay with other := "Nicht der bisherige Gläubiger"} .unknown).guard.established false ∧
    openIssue (foreign.knowledge phase 590 .unknown) := by decide

theorem matched_knowledge_supplies_the_same_legal_fact_to_both_legal_routes :
    (debtCase.opposability phase 590 .unknown).guard.established false ∧
    (debtCase.protectedAction phase comparison pay .unknown).supported ∧
    (heard.opposability phase 590 .yes).supported ∧
    (heard.protectedAction phase comparison pay .yes).guard.established false ∧
    openIssue (heard.opposability phase 590 .unknown).guard ∧
    openIssue (heard.protectedAction phase comparison pay .unknown).guard ∧
    (heard.protectedAction phase comparison pay .no).supported ∧
    (heard.opposability phase 600 .unknown).supported ∧
    openIssue (foreign.protectedAction phase comparison pay .yes).guard ∧
    hasDispute ({heard with knowledgeTimeline := .disputed}.protectedAction phase comparison pay .yes).guard := by decide

theorem the_informed_manager_and_the_third_partys_independent_protection_are_evaluated_separately :
    (livingCase.thirdPartyReliance phase livingApparent).established ∧
    (livingCase.thirdPartyReliance phase {livingApparent with thirdPartyKnewOrHadToKnowAboutEnd := .yes}).established false ∧
    openIssue (livingCase.thirdPartyReliance phase {livingApparent with matter := "Fremde Liegenschaft"}) ∧
    (livingCase.thirdPartyReliance phase {livingApparent with isLegallyOutsideBothSettlementSides := .no}).established false ∧
    ({livingCase with actorKnewOrHadToKnowAboutEndAtThisTime := .yes}.individualContinuance phase).established false ∧
    openIssue ({livingCase with actorKnewOrHadToKnowAboutEndAtThisTime := .yes}.thirdPartyReliance phase livingApparent) ∧
    ({livingCase with actorKnewOrHadToKnowAboutEndAtThisTime := .yes}.thirdPartyReliance phase
      {livingApparent with protectionDespiteLossOfPriorManagersInternalPower := .yes}).established := by decide

#print axioms settlement_duties_and_individual_restrictions_follow_the_actual_undivided_phase
#print axioms acquisitions_and_debtor_protection_use_the_right_claim_debtor_and_actual_attribution
#print axioms matched_knowledge_supplies_the_same_legal_fact_to_both_legal_routes
#print axioms the_informed_manager_and_the_third_partys_independent_protection_are_evaluated_separately

end GermanLegalLean.Verification.IndependentContinuationSettlement
