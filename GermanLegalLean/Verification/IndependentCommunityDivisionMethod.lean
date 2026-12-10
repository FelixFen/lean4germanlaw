import GermanLegalLean.Statutes.BGB.CommunityDivisionMethod

namespace GermanLegalLean.Verification.IndependentCommunityDivisionMethod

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
private def concretelyHeld : Reserve := ⟨licenseFee,415,4450,4450,.yes,.yes⟩
private def deferred : PoolDebt := {
  dueDebt with
  key := licenseFee
  outstandingCents := 5100
  isDue := .no
  reserve := some concretelyHeld
}
private def review : DebtReview := ⟨payments,dueDebt⟩
private def cash : CashReview := ⟨⟨payments,[dueDebt,deferred],.yes,.yes⟩,14300,.yes⟩
private def accountAfterPaying : LiabilityAccount := ⟨payments,[{dueDebt with outstandingCents := 0},deferred],.yes,.yes⟩
private def surplus : SurplusReview :=
  ⟨division,accountAfterPaying,13950,.replacement "Ersatz für Werkzeug am 387" spouses.first 18010 415 .yes,.noneOwed .yes,.yes⟩
open CommunityDivisionMethod
open EstatePartition.PartitionMethods (ObjectKind)

private def methodPlan : SettlementPlan := ⟨settlement,.formOfPartition,.noDeparture .yes⟩
private def loom : DivisionObject := ⟨methodPlan,.statutory surplus,"Industrieller Webstuhl T55",.movable,.yes⟩
private def warehousePlot : DivisionObject := {loom with item := "Lagergrundstück A21",kind := .property}
private def fees : DivisionObject := {loom with item := "Ausstehende Lagergebühr K31",kind := .receivable}
private def firstSale : SaleAttempt := ⟨fees.item,.known 381,.yes,.failed,.yes⟩
private def secondSale : SaleAttempt := ⟨fees.item,.known 407,.yes,.failed,.yes⟩
private def repeated : RepeatSale := ⟨spouses.second,.known 389,secondSale,.yes,.yes⟩
private def collectibleNow : MethodReview :=
  ⟨fees,spouses.first,.no,.no,.no,.yes,some firstSale,some repeated⟩
private def pastDivision : SettlementContext :=
  {settlement with undivided.unpartitionedPoolStillExists := .no}
private def reviewedAfterPartition : MethodReview :=
  {collectibleNow with object.plan.context := pastDivision,object.stillAssignedToThisSurplus := .no}
private def personalClaim : TakeoverReview :=
  ⟨loom,spouses.first,.personalUse .yes,7440,.yes,438,.known 421,.yes⟩
private def supportedFor (r : MethodReview) (id : String) : Bool :=
  r.rules.any (fun result => result.id == id && result.supported)
private def costDate (r : MethodReview) : Option Tick :=
  (r.rules.find? (·.id == "kosten-erfolgloser-wiederholung-traegt-antragsteller")).bind (·.eventAt)

theorem natural_partition_lots_and_sale_have_distinct_conditions :
    let movableReview : MethodReview := ⟨loom,spouses.first,.no,.unknown,.no,.no,none,none⟩
    let natural := {movableReview with equalKindPartsInCorrespondingSharesWithoutLoss := .yes,partsOfEqualValueAndKind := .yes}
    supportedFor natural "teilung-in-natur-bei-wertgleicher-zerlegbarkeit" ∧
    supportedFor natural "gleiche-teile-werden-durch-das-los-zugeteilt" ∧
    natural.sale.established false ∧
    openIssue ({movableReview with equalKindPartsInCorrespondingSharesWithoutLoss := .unknown}.sale) ∧
    supportedFor movableReview "pfandverkaufsverfahren-zur-teilung" ∧
    supportedFor {movableReview with object := warehousePlot} "grundstueck-durch-zwangsversteigerung-verwerten" ∧
    supportedFor {movableReview with dispositionToThirdPartyForbidden := .yes} "versteigerung-unter-den-beteiligten-der-auseinandersetzung" := by decide

theorem present_collection_and_two_earlier_unsuccessful_bids_are_separate_questions :
    collectibleNow.sale.established false ∧
    supportedFor collectibleNow "einziehbare-forderung-darf-nicht-verkauft-werden" ∧
    supportedFor collectibleNow "einziehbare-forderung-gemeinschaftlich-einziehen" ∧
    collectibleNow.repetitionAllowed.established false ∧
    collectibleNow.repeatSaleCosts.established ∧ costDate collectibleNow = some 407 ∧
    ({collectibleNow with repetition := some {repeated with attempt.outcome := .succeeded}}.repeatSaleCosts).established false ∧
    ({collectibleNow with repetition := some {repeated with requested := .known 380}}.repeatSaleCosts).established false ∧
    ({collectibleNow with repetition := some {repeated with requesterWasParticipantAtRequest := .no}}.repeatSaleCosts).established false := by decide

theorem an_already_incurred_cost_remains_even_after_the_later_completed_partition :
    collectibleNow.repeatSaleCosts.established ∧ reviewedAfterPartition.repeatSaleCosts.established ∧
    costDate reviewedAfterPartition = some 407 ∧
    reviewedAfterPartition.sale.established false ∧
    ({reviewedAfterPartition with repetition := some {repeated with attempt.surplusStillUndividedAtAttempt := .no}}.repeatSaleCosts).established false ∧
    openIssue ({reviewedAfterPartition with repetition := some {repeated with attempt.surplusStillUndividedAtAttempt := .unknown}}.repeatSaleCosts) :=
  by decide

theorem personal_appropriation_and_completed_takeover_value_are_distinct :
    personalClaim.mayTakeAgainstValue.established ∧ personalClaim.owesValue.established ∧
    ({personalClaim with basis := .personalUse .no}.mayTakeAgainstValue).established false ∧
    openIssue ({personalClaim with legallyRelevantValueAscertained := .unknown}.owesValue) ∧
    ({personalClaim with legallyRelevantValueAscertained := .unknown}.mayTakeAgainstValue).established ∧
    ({personalClaim with object := fees}.mayTakeAgainstValue).established false ∧
    ({personalClaim with object := {loom with stillAssignedToThisSurplus := .no}}.mayTakeAgainstValue).established false ∧
    ({personalClaim with exercise := .known 444}.owesValue).established false := by decide

theorem the_contributing_or_privileged_spouse_may_take_that_item_without_personal_use :
    ({personalClaim with basis := .contributed spouses.first .yes}.mayTakeAgainstValue).established ∧
    ({personalClaim with basis := .contributed spouses.second .yes}.mayTakeAgainstValue).established false ∧
    ({personalClaim with basis := .acquired spouses.first .legacy (.known 270) .yes}.mayTakeAgainstValue).established ∧
    ({personalClaim with basis := .acquired spouses.first .endowment (.known 369) .yes}.mayTakeAgainstValue |> openIssue) ∧
    ({personalClaim with basis := .acquired spouses.first .gift (.known 370) .yes}.mayTakeAgainstValue).established false := by decide

#print axioms natural_partition_lots_and_sale_have_distinct_conditions
#print axioms present_collection_and_two_earlier_unsuccessful_bids_are_separate_questions
#print axioms an_already_incurred_cost_remains_even_after_the_later_completed_partition
#print axioms personal_appropriation_and_completed_takeover_value_are_distinct
#print axioms the_contributing_or_privileged_spouse_may_take_that_item_without_personal_use

end GermanLegalLean.Verification.IndependentCommunityDivisionMethod
