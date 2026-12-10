import GermanLegalLean.Statutes.BGB.CommunityLiquidationBalances

namespace GermanLegalLean.Verification.IndependentCommunityLiquidationBalances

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
private def credit : CreditReview := ⟨surplus,spouses.first,spouses.second,421,some (420,27510,.yes),.yes⟩
private def agreementLimitedToFirstDebt : SettlementAgreement :=
  ⟨"Absprache ausschließlich über Mietschuld",contract.id,.known 404,[.paymentOfPoolLiabilities],.yes,.yes⟩
private def partialExemption : SettlementPlan := {payments with alternatives := .limitedTo agreementLimitedToFirstDebt [dueDebt.settlementSubject] .yes}
private def mismatchedEnd : SettlementContext := {settlement with undivided.ended := .known 368}
private def inconsistentPaymentPlan : SettlementPlan := {payments with context := mismatchedEnd}
private def inconsistentSurplus : SurplusReview := {surplus with liabilityAccount.plan := inconsistentPaymentPlan}

theorem reserve_of_this_unmatured_or_disputed_debt_is_distinct_from_actual_held_money_and_payment :
    review.priority.established ∧
    (dueDebt.toPay settlement).established ∧
    (deferred.toPay settlement).established false ∧
    (DebtReview.mk payments deferred).mustReserve.established ∧
    ({deferred with isDue := .yes,disputedDebt := .yes}.reserveNeed settlement).established ∧
    openIssue ((DebtReview.mk payments {deferred with reserve := some {concretelyHeld with debt := rental}}).mustReserve) ∧
    openIssue ({deferred with reserve := some {concretelyHeld with actualRetentionEstablished := .unknown}}.reserveHeld settlement) ∧
    ({deferred with reserve := some {concretelyHeld with actualRetentionEstablished := .no}}.reserveHeld settlement).established false :=
  by decide

theorem a_spouse_bearing_the_debt_internally_cannot_demand_pool_payment_without_affecting_the_external_classification :
    let currentAssessment := {review with debt.burden := .current rental 415 spouses.second .yes}
    (currentAssessment.internalDemandExcluded spouses.second).established ∧
    (currentAssessment.internalDemandExcluded spouses.first).established false ∧
    (currentAssessment.debt.classified settlement settleDebtsSource).established ∧
    openIssue (({currentAssessment with debt.burden := .current licenseFee 415 spouses.second .yes}).internalDemandExcluded spouses.second) := by decide

theorem only_an_established_remaining_cash_shortfall_is_to_be_realized :
    cash.mustRealize.established ∧
    cash.gapToCover = 23 ∧
    ({cash with availableCents := 14323}.mustRealize).established false ∧
    openIssue ({cash with account.exhaustiveForThisPool := .unknown}.mustRealize) := by decide

theorem distribution_and_the_other_spouses_residual_require_settled_or_secured_debts_and_executed_credit :
    surplus.shareDetermined.established ∧ surplus.allocatedHalfCents = 27510 ∧ credit.creditHalfCents = 27510 ∧
    credit.remainingHalfCents = 8510 ∧ credit.residualOwed.established ∧
    openIssue ({credit with offsetAppliedOnCompletedDivision := none}.residualOwed) ∧
    ({credit with offsetAppliedOnCompletedDivision := some (420,27509,.yes)}.residualOwed).established false ∧
    ({surplus with liabilityAccount := cash.account}.shareDetermined).established false := by decide

private def unknownPayment : CashReview :=
  {cash with account.debts := [{dueDebt with necessaryPoolPayment := .unknown},deferred]}
private def unpricedSurplus : SurplusReview :=
  ⟨division,⟨payments,[],.yes,.yes⟩,0,.unknown,.noneOwed .yes,.yes⟩

theorem incomplete_measurements_stay_open_until_missing_positions_are_proved :
    openIssue unknownPayment.account.paymentCoverage ∧
    openIssue unknownPayment.mustRealize ∧
    openIssue unpricedSurplus.scope ∧
    openIssue unpricedSurplus.shareDetermined ∧
    ({unpricedSurplus with firstSpouseReplacement := .replacement "Ersatzposten T92" spouses.first 18010 415 .yes}.shareDetermined).established :=
  by decide

private def partialWithIncompleteFile : SettlementPlan := {
  partialExemption with
  alternatives := .limitedTo agreementLimitedToFirstDebt [dueDebt.settlementSubject] .unknown
}

theorem the_contractual_departure_is_only_for_the_particular_debt :
    (DebtReview.mk partialExemption dueDebt).priority.established false ∧
    (DebtReview.mk partialExemption deferred).priority.established ∧
    (DebtReview.mk partialExemption deferred).mustReserve.established ∧
    openIssue (DebtReview.mk partialWithIncompleteFile deferred).priority ∧
    openIssue ({accountAfterPaying with plan := partialExemption,debts := [dueDebt,deferred]}.readyForSurplus) := by decide

private def verifiedTreatment : AlternativeDebtHandling := ⟨agreementLimitedToFirstDebt.id,rental,415,1175,.yes⟩
private def accountUnderPartialAgreement : LiabilityAccount :=
  ⟨partialExemption,[{dueDebt with alternativeHandling := some verifiedTreatment},deferred],.yes,.yes⟩
private def cashUnderPartialAgreement : CashReview := ⟨accountUnderPartialAgreement,0,.yes⟩

theorem a_limited_agreement_and_the_other_statutory_reserve_are_both_counted_without_duplicate_payment :
    cashUnderPartialAgreement.account.readyForSurplus.established ∧
    cashUnderPartialAgreement.account.securedRequiredCents = 5625 ∧
    cashUnderPartialAgreement.mustRealize.established false ∧
    ({surplus with liabilityAccount := accountUnderPartialAgreement}.shareDetermined).established ∧
    ({surplus with liabilityAccount := accountUnderPartialAgreement}.allocatedHalfCents) = 26335 := by decide

theorem contrary_end_dates_for_the_same_community_are_an_input_dispute :
    inconsistentSurplus.plan.context.undivided.ended.time = some 369 ∧
    inconsistentSurplus.liabilityAccount.plan.context.undivided.ended.time = some 368 ∧
    openIssue inconsistentSurplus.shareDetermined ∧ hasDispute inconsistentSurplus.shareDetermined := by decide

#print axioms reserve_of_this_unmatured_or_disputed_debt_is_distinct_from_actual_held_money_and_payment
#print axioms a_spouse_bearing_the_debt_internally_cannot_demand_pool_payment_without_affecting_the_external_classification
#print axioms only_an_established_remaining_cash_shortfall_is_to_be_realized
#print axioms distribution_and_the_other_spouses_residual_require_settled_or_secured_debts_and_executed_credit
#print axioms incomplete_measurements_stay_open_until_missing_positions_are_proved
#print axioms the_contractual_departure_is_only_for_the_particular_debt
#print axioms a_limited_agreement_and_the_other_statutory_reserve_are_both_counted_without_duplicate_payment
#print axioms contrary_end_dates_for_the_same_community_are_an_input_dispute

end GermanLegalLean.Verification.IndependentCommunityLiquidationBalances
