import GermanLegalLean.Statutes.BGB.CommunityPostDivision

namespace GermanLegalLean.Verification.IndependentPostDivision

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
private def pastEnd : UndividedPool := ⟨priorCommunity,.known 369,.yes,.yes,none⟩
private def settlement : SettlementContext := ⟨⟨agreement,415,.no⟩,pastEnd,.formerSpouses .yes⟩
open CommunityLiquidationAssets CommunityLiquidationBalances

private def openIssue (g : Guard) : Bool := !g.established && !g.established false
private def hasDispute (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def payments : SettlementPlan := ⟨settlement,.paymentOfPoolLiabilities,.noDeparture .yes⟩
private def division : SettlementPlan := ⟨settlement,.divisionOfSurplus,.noDeparture .yes⟩
private def rental : DebtKey := ⟨"Miete Werkstatt",spouses.second,"Yvonne Heuer"⟩
private def licenseFee : DebtKey := ⟨"Lizenzgebühr Software",spouses.first,"Sevim Kapusta"⟩
private def dueDebt : PoolDebt := {
  key := rental
  agreement := contract.id
  balanceAt := 415
  outstandingCents := 14323
  basis := .other "Tatsächlich zugeordnetes Nutzungsentgelt" .yes
  balanceEstablished := .yes
  isDue := .yes
  disputedDebt := .no
  necessaryPoolPayment := .yes
}
open CommunityPostDivision

private def continued : PartitionDebt :=
  ⟨settlement,{dueDebt with outstandingCents := 10000},"Teilungsurkunde R66",.known 423,452,.yes,.yes,.unknown,.unknown⟩
private def noPrior : PersonalLiabilityAtDivision := ⟨rental,spouses.first,423,.no⟩
private def external : ExternalReview := ⟨continued,spouses.first,some noPrior⟩
private def objectReceived : AllocatedObject :=
  ⟨"Teilungsurkunde R66","Zugewiesene Registrierkasse",spouses.first,423,.yes,.yes⟩
private def shortage : ShortageFile :=
  ⟨continued.partitionId,spouses.first,rental,452,.insolvencyNotAppropriate,.yes,7880,3500,.yes⟩
private def security : SubsequentSecurity :=
  ⟨rental,objectReceived.item,.known 431,.pledgeByEnforcement,.yes,.unknown⟩
private def invoked : DefenseUse := ⟨rental,spouses.first,.known 435,.yes,.yes⟩
private def otherCreditorOrder : SubsequentJudgment :=
  ⟨continued.partitionId,"Andere Gläubigerin",spouses.first,"Teilungsforderung F77","Urteil R2",.known 446,.yes⟩
private def analogy : AnalogyReview :=
  ⟨external,shortage,some security,some invoked,.yes,some otherCreditorOrder,some (.legacy,.yes)⟩

private def historicalSole : CommunitySoleManagement.SoleManagement :=
  ⟨priorCommunity,.sole spouses.second "Alleinverwaltung T4" .yes,spouses.second,spouses.first⟩
private def soleProtection : InteriorReview :=
  ⟨continued,⟨settlement,.liabilityBetweenSpouses,.noDeparture .yes⟩,spouses.second,spouses.first,
    .sole historicalSole .yes,.pool .yes,some ⟨continued.partitionId,spouses.first,423,3000,.yes⟩⟩
private def atAmount (amount : Nat) : CreditorDemand := ⟨rental,spouses.first,.known 441,amount,.yes⟩

theorem an_unpaid_debt_at_division_adds_only_the_previously_unbound_spouse_and_only_for_allocated_assets :
    external.additionalDebtor.established ∧ (objectReceived.within external).established ∧
    ({external with priorPersonal := some {noPrior with wasPersonallyLiable := .yes}}.additionalDebtor).established false ∧
    openIssue ({external with priorPersonal := some {noPrior with occurredAt := 422}}.additionalDebtor) ∧
    openIssue ({external with priorPersonal := some {noPrior with debt := licenseFee}}.additionalDebtor) ∧
    ({external with survivingDebt.debt.outstandingCents := 0}.additionalDebtor).established false ∧
    ({objectReceived with spouse := spouses.second}.within external).established false ∧
    ({objectReceived with legallyAllocatedInThisPartition := .no}.within external).established false := by decide

theorem shortage_and_later_security_or_judgment_need_the_correct_historical_act :
    analogy.mayRefuse.established ∧ analogy.shortfall = 4380 ∧ analogy.invoked.established ∧
    (analogy.laterSecurity objectReceived).established ∧ analogy.finalJudgmentEffect.established ∧
    ({analogy with shortage.correspondsToStatutoryGroundAndCostShortage := .no}.mayRefuse).established false ∧
    openIssue ({analogy with shortage.assessedAt := 451}.mayRefuse) ∧
    ({analogy with security := some {security with acquired := .known 422}}.laterSecurity objectReceived).established false ∧
    openIssue ({analogy with security := some {security with debt := licenseFee}}.laterSecurity objectReceived) ∧
    openIssue ({analogy with invocation := none}.finalJudgmentEffect) := by decide

theorem the_sole_managers_both_limits_the_joint_half_and_exclusive_internal_allocation_are_distinct :
    soleProtection.soleHalf.established ∧ soleProtection.soleByWhatReceived.established ∧
    soleProtection.confirmedMaximumHalfCents = some 6000 ∧
    (soleProtection.excessEstablished (atAmount 4000)).established ∧
    soleProtection.protectedExcess (atAmount 4000) = some 2000 ∧
    (soleProtection.excessEstablished (atAmount 3000)).established false ∧
    let jointProtection := {soleProtection with historical := .joint (joint 334) .yes,receipts := none}
    jointProtection.jointHalf.established ∧
    (jointProtection.excessEstablished (atAmount 4000)).established false ∧
    (jointProtection.excessEstablished (atAmount 6000)).established ∧
    let alone := {soleProtection with historical := .unknown,allocation := .spouseAlone spouses.second .yes,receipts := none}
    alone.fullIndemnity.established ∧
    (alone.excessEstablished (atAmount 1)).established ∧
    ({alone with allocation := .spouseAlone spouses.first .yes}.fullIndemnity).established false := by decide

theorem an_unknown_second_threshold_preserves_the_question_below_the_known_half :
    let unknownReceipts := {soleProtection with receipts := none}
    unknownReceipts.soleHalf.established ∧ openIssue unknownReceipts.soleByWhatReceived ∧
    openIssue (unknownReceipts.excessEstablished (atAmount 4000)) ∧
    (unknownReceipts.excessEstablished (atAmount 6000)).established ∧
    unknownReceipts.protectedExcess (atAmount 6000) = some 2000 ∧
    (soleProtection.excessEstablished (atAmount 4000)).established := by decide

theorem a_proved_positive_unpaid_balance_supports_the_role_before_a_number_can_be_proved :
    let positiveOnly := {continued with unpaidPositiveAtDivision := .yes,debt.balanceEstablished := .unknown}
    let zero := {continued with unpaidPositiveAtDivision := .yes,debt.outstandingCents := 0}
    openIssue ({external with survivingDebt.debt.balanceEstablished := .unknown}.additionalDebtor) ∧
    ({external with survivingDebt := positiveOnly}.additionalDebtor).established ∧
    openIssue ({external with survivingDebt := zero}.additionalDebtor) ∧
    hasDispute ({external with survivingDebt := zero}.additionalDebtor) ∧
    ({external with survivingDebt.debt.outstandingCents := 0}.additionalDebtor).established false ∧
    ({soleProtection with debt := positiveOnly}.soleHalf).established ∧
    (let onlyHalf := {soleProtection with debt := positiveOnly,receipts := none}
     openIssue (onlyHalf.excessEstablished (atAmount 6000)) ∧ onlyHalf.confirmedMaximumHalfCents = none) :=
  by decide

#print axioms an_unpaid_debt_at_division_adds_only_the_previously_unbound_spouse_and_only_for_allocated_assets
#print axioms shortage_and_later_security_or_judgment_need_the_correct_historical_act
#print axioms the_sole_managers_both_limits_the_joint_half_and_exclusive_internal_allocation_are_distinct
#print axioms an_unknown_second_threshold_preserves_the_question_below_the_known_half
#print axioms a_proved_positive_unpaid_balance_supports_the_role_before_a_number_can_be_proved

end GermanLegalLean.Verification.IndependentPostDivision
