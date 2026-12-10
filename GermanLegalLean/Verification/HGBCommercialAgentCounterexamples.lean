import GermanLegalLean.Statutes.HGB.CommercialAgentStatusCases
import GermanLegalLean.Statutes.HGB.CommercialAgentContractRecordCases
import GermanLegalLean.Statutes.HGB.CommercialAgentDutiesCases
import GermanLegalLean.Statutes.HGB.PrincipalAgentSupportCases
import GermanLegalLean.Statutes.HGB.AgentDelCredereCases
import GermanLegalLean.Statutes.HGB.AgentCommissionEntitlementCases
import GermanLegalLean.Statutes.HGB.AgentCommissionAccrualCases
import GermanLegalLean.Statutes.HGB.AgentCommissionAmountCases
import GermanLegalLean.Statutes.HGB.AgentCommissionAccountsCases
import GermanLegalLean.Statutes.HGB.AgentOrdinaryExpensesCases
import GermanLegalLean.Statutes.HGB.AgentRetentionCases
import GermanLegalLean.Statutes.HGB.CommercialAgentOrdinaryNoticeCases
import GermanLegalLean.Statutes.HGB.CommercialAgentExtraordinaryTerminationCases
import GermanLegalLean.Statutes.HGB.CommercialAgentIndemnityCases
import GermanLegalLean.Statutes.HGB.CommercialAgentSecretsCases
import GermanLegalLean.Statutes.HGB.CommercialAgentNonCompetitionCases
import GermanLegalLean.Statutes.HGB.AgentStatutoryAuthorityCases
import GermanLegalLean.Statutes.HGB.CommercialAgentRatificationCases
import GermanLegalLean.Statutes.HGB.InsuranceAgencyCases
import GermanLegalLean.Statutes.HGB.DependentAgentMinimumCases
import GermanLegalLean.Statutes.HGB.PartTimeAgencyCases
import GermanLegalLean.Statutes.HGB.AgencyDerogationCases

namespace GermanLegalLean.HGB.Verification

section CommercialAgentStatus

open CommercialAgentStatus.Examples

theorem section_84_small_trade_and_independence_are_distinct :
    smallAgent.isCommercialAgent.established ∧ smallEmployee.isEmployee.established ∧ smallEmployee.isCommercialAgent.established false := by decide

#print axioms section_84_small_trade_and_independence_are_distinct

theorem section_84_one_off_or_own_name_deal_does_not_establish_status :
    oneOff.isCommercialAgent.established false ∧ ownName.isCommercialAgent.established false ∧ closing.isCommercialAgent.established := by decide

#print axioms section_84_one_off_or_own_name_deal_does_not_establish_status

end CommercialAgentStatus

end GermanLegalLean.HGB.Verification

namespace GermanLegalLean.HGB.Verification

section CommercialAgentContractRecord

open CommercialAgentContractRecord.Examples

theorem section_85_missing_record_preserves_demand :
    laterOmitted.rightToRecord.established ∧ laterOmitted.recordSatisfies.established false := by decide

#print axioms section_85_missing_record_preserves_demand

theorem section_85_waiver_does_not_cure_wrong_signature :
    waiver.exclusionIneffective.established ∧ ownSignature.recordSatisfies.established false := by decide

#print axioms section_85_waiver_does_not_cure_wrong_signature

end CommercialAgentContractRecord

end GermanLegalLean.HGB.Verification

namespace GermanLegalLean.HGB.Verification

section CommercialAgentDuties

open CommercialAgentDuties.Examples

theorem section_86_subsequent_but_late_notice :
    tooLate.necessaryInformationGiven.established ∧ tooLate.promptDealReport.established false := by decide

#print axioms section_86_subsequent_but_late_notice

theorem section_86_appropriate_efforts_without_deal :
    noDeal.effortComplies.established ∧ noDeal.promptDealReport.established false := by decide

#print axioms section_86_appropriate_efforts_without_deal

end CommercialAgentDuties

end GermanLegalLean.HGB.Verification

namespace GermanLegalLean.HGB.Verification

section PrincipalAgentSupport

open PrincipalAgentSupport.Examples

theorem section_86a_authorised_conclusion_has_distinct_notice_triggers :
    closedWithPower.decisionReported.established false ∧ unperformed.nonperformanceReported.established := by decide

#print axioms section_86a_authorised_conclusion_has_distinct_notice_triggers

theorem section_86a_news_without_prompt_decision :
    late.requiredNewsGiven.established ∧ late.decisionReported.established false := by decide

#print axioms section_86a_news_without_prompt_decision

end PrincipalAgentSupport

end GermanLegalLean.HGB.Verification

namespace GermanLegalLean.HGB.Verification

section AgentDelCredere

open AgentDelCredere.Examples

theorem section_86b_fee_created_only_at_closing :
    beforeClosing.protectedUndertaking.established ∧ beforeClosing.claimArisen.established false := by decide

#print axioms section_86b_fee_created_only_at_closing

theorem section_86b_exception_does_not_remove_subsection_two :
    foreignWithContract.protectedUndertaking.established false ∧ foreignWithContract.claimArisen.established := by decide

#print axioms section_86b_exception_does_not_remove_subsection_two

end AgentDelCredere

end GermanLegalLean.HGB.Verification

namespace GermanLegalLean.HGB.AgentCommissionEntitlementCountercheck
open GermanLegalLean.HGB.AgentCommissionEntitlement
open GermanLegalLean.HGB.AgentCommissionEntitlement.Examples

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem predecessor_and_successor_do_not_each_obtain_the_full_fraction :
    partialPrior.remainingFractionBps = some 6500 ∧ fullPrior.remainingFractionBps = some 0 ∧
    direct.remainingFractionBps = some 10000 := by decide

theorem an_early_offer_is_a_separate_route_to_post_contract_commission :
    longAfter.postContractPreparation.established false ∧ timelyOffer.postContractPreparation.established false ∧
    timelyOffer.postContractOffer.established ∧ wrongAddressee.postContractOffer.established false := by decide

#print axioms predecessor_and_successor_do_not_each_obtain_the_full_fraction
#print axioms an_early_offer_is_a_separate_route_to_post_contract_commission

end GermanLegalLean.HGB.AgentCommissionEntitlementCountercheck

namespace GermanLegalLean.HGB.AgentCommissionAccrualCountercheck
open GermanLegalLean.HGB.AgentCommissionAccrual
open GermanLegalLean.HGB.AgentCommissionAccrual.Examples

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem separate_performance_lots_protect_only_the_earned_component :
    sale.earnedCents = some 12000 ∧ awaiting.earnedCents = some 0 ∧ failed.earnedCents = some 8000 ∧
    excused.earnedCents = some 0 ∧ breachLedToNonpayment.earnedCents = some 8000 := by decide

theorem refund_matches_receipt_and_maturity_uses_calendar_months :
    lost.repayableCents = some 6700 ∧ nothingReceived.repayableCents = some 0 ∧ paidOpen.repayableCents = none ∧
    subsequentDate.advanceDueDate = some date("2028-02-29") ∧
    monthEnd date("2027-12-09") 1 = date("2028-01-31") := by decide

#print axioms separate_performance_lots_protect_only_the_earned_component
#print axioms refund_matches_receipt_and_maturity_uses_calendar_months

end GermanLegalLean.HGB.AgentCommissionAccrualCountercheck

namespace GermanLegalLean.HGB.AgentCommissionAmountCountercheck
open GermanLegalLean.HGB.AgentCommissionAmount
open GermanLegalLean.HGB.AgentCommissionAmount.Examples

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem invoice_basis_preserves_cash_discount_and_tax_but_excludes_extra_packaging :
    sale.basisCents = some 12900 ∧ sale.exactCommission = some (12900,20) ∧
    fixedRate.exactCommission = some (12900,25) ∧ costsOpen.exactCommission = none := by decide

theorem renewing_lease_uses_each_supported_block_once :
    lease.basisCents = some 13500 ∧ extensionPeriod.basisCents = some 8000 ∧
    afterEnding.exactCommission = none ∧ continuationOpen.exactCommission = none := by decide

#print axioms invoice_basis_preserves_cash_discount_and_tax_but_excludes_extra_packaging
#print axioms renewing_lease_uses_each_supported_block_once

end GermanLegalLean.HGB.AgentCommissionAmountCountercheck

namespace GermanLegalLean.HGB.AgentCommissionAccountsCountercheck
open GermanLegalLean.HGB.AgentCommissionAccounts
open GermanLegalLean.HGB.AgentCommissionAccounts.Examples

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem leap_month_and_independent_promptness :
    ordinary.outerDeadline = some date("2028-02-29") ∧
    lastDay.timelyStatement.established ∧ delayed.timelyStatement.established false ∧
    late.timelyStatement.established false ∧
    AgentCommissionAccrual.monthEnd date("2027-12-31") 1 = date("2028-01-31") := by decide

theorem extract_request_and_inspector_choice_are_distinct :
    refusedStatement.extractMustInclude.established ∧ refusedStatement.inspectionRight.established false ∧
    choiceOpen.inspectionRight.established ∧
    !(choiceOpen.permittedInspector.established || choiceOpen.permittedInspector.established false) ∧
    bookExpert.permittedInspector.established ∧ principalDesignated.permittedInspector.established false := by decide

#print axioms leap_month_and_independent_promptness
#print axioms extract_request_and_inspector_choice_are_distinct

end GermanLegalLean.HGB.AgentCommissionAccountsCountercheck

namespace GermanLegalLean.HGB.Verification

section AgentOrdinaryExpenses

open AgentOrdinaryExpenses.Examples

theorem section_87d_trade_usage_does_not_replace_scope :
    outsideBusiness.ordinaryReimbursement.established false ∧ unrelated.ordinaryReimbursement.established false := by decide

#print axioms section_87d_trade_usage_does_not_replace_scope

theorem section_87d_trade_usage_does_not_establish_a_future_expense :
    futureExpense.ordinaryReimbursement.established false ∧ covered.ordinaryReimbursement.established := by decide

#print axioms section_87d_trade_usage_does_not_establish_a_future_expense

end AgentOrdinaryExpenses

end GermanLegalLean.HGB.Verification

namespace GermanLegalLean.HGB.Verification

section AgentRetention

open AgentRetention.Examples

theorem section_88a_damages_cannot_secure_documents_after_end :
    otherClaim.baseRight.established ∧ otherClaim.retentionAfterEnd.established false := by decide

#print axioms section_88a_damages_cannot_secure_documents_after_end

theorem section_88a_advance_waiver_does_not_remove_existing_right :
    waiver.advanceWaiverIneffective.established ∧ waiver.retentionAfterEnd.established := by decide

#print axioms section_88a_advance_waiver_does_not_remove_existing_right

end AgentRetention

end GermanLegalLean.HGB.Verification

namespace GermanLegalLean.HGB.CommercialAgentOrdinaryNotice.Counterchecks

open Examples
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem continued_term_does_not_restart_clock :
    rolled.minimumMonths = 6 ∧ ({ rolled with target := date("2025-03-31") }).permittedTermination.established false := by decide

#print axioms continued_term_does_not_restart_clock

theorem parity_operates_only_against_principal :
    parity.principalSteppedUp.established ∧ extendedAgent.principalSteppedUp.established false ∧ extendedAgent.effectiveMonths = 4 := by decide

#print axioms parity_operates_only_against_principal

end GermanLegalLean.HGB.CommercialAgentOrdinaryNotice.Counterchecks

namespace GermanLegalLean.HGB.CommercialAgentExtraordinaryTermination.Counterchecks

open Examples
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem ground_and_culpability_are_distinct :
    faultless.mayTerminateWithoutNotice.established ∧ faultless.terminationLossPayable.established false := by decide

#print axioms ground_and_culpability_are_distinct

theorem contract_clause_does_not_supply_cause :
    ({ tolerable with restrictiveAgreement := .yes }).restrictionIneffective.established ∧ tolerable.mayTerminateWithoutNotice.established false := by decide

#print axioms contract_clause_does_not_supply_cause

end GermanLegalLean.HGB.CommercialAgentExtraordinaryTermination.Counterchecks

namespace GermanLegalLean.HGB.CommercialAgentIndemnity.Counterchecks

open Examples
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem short_fraction_and_last_five_years :
    shortTerm.payable.established ∧ shortOver.payable.established false ∧ baseReview.payable.established ∧ overCap.payable.established false := by decide

#print axioms short_fraction_and_last_five_years

theorem sector_ceiling_does_not_replace_entitlement :
    insurance.payable.established ∧ savings.payable.established ∧ wrongAsset.insuranceCap.established ∧ wrongAsset.payable.established false ∧ tooHigh.payable.established false := by decide

#print axioms sector_ceiling_does_not_replace_entitlement

theorem premature_substitution_and_causeless_resignation :
    earlyTransfer.payable.established ∧ transfer.payable.established false ∧ resignation.payable.established false ∧ illness.payable.established := by decide

#print axioms premature_substitution_and_causeless_resignation

end GermanLegalLean.HGB.CommercialAgentIndemnity.Counterchecks

namespace GermanLegalLean.HGB.CommercialAgentSecrets.Counterchecks

open Examples
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem secrecy_must_persist :
    noLongerSecret.prohibitedUse.established false ∧ noLongerSecret.postContractBreach.established false := by decide

#print axioms secrecy_must_persist

theorem knowledge_is_not_disclosure :
    possession.protected.established ∧ possession.prohibitedUse.established false ∧ possession.prohibitedDisclosure.established false := by decide

#print axioms knowledge_is_not_disclosure

end GermanLegalLean.HGB.CommercialAgentSecrets.Counterchecks

namespace GermanLegalLean.HGB.Verification

section CommercialAgentNonCompetition

open CommercialAgentNonCompetition.Examples

theorem section_90a_waiver_ends_restraint_before_payment :
    waiverBeforeRelease.waiverEffective.established ∧ waiverBeforeRelease.restrictionInForce.established false ∧ waiverBeforeRelease.compensationObligation.established ∧ waiverAfterRelease.compensationObligation.established false := by decide

#print axioms section_90a_waiver_ends_restraint_before_payment

theorem section_90a_statutory_ceiling_limits_only_tested_scope :
    limitDay.restrictionInForce.established ∧ afterLimit.restrictionInForce.established false ∧ outsideMarket.restrictionInForce.established false ∧ differentSubject.restrictionInForce.established false := by decide

#print axioms section_90a_statutory_ceiling_limits_only_tested_scope

theorem section_90a_documents_and_general_form_are_separate :
    oral.documentDelivered.established ∧ oral.writtenFormHeld.established false ∧ missingTerms.writtenFormHeld.established ∧ missingTerms.documentDelivered.established false := by decide

#print axioms section_90a_documents_and_general_form_are_separate

end CommercialAgentNonCompetition

end GermanLegalLean.HGB.Verification

namespace GermanLegalLean.HGB.Verification

section AgentStatutoryAuthority

open AgentStatutoryAuthority
open AgentStatutoryAuthority.Examples

private def closingLimit : Review :=
  { base with field := { base.field with authority :=
    { base.field.authority with restrictions := [⟨.yes,.yes,.no⟩] } } }

private def noticeWithClosingLimit : Review :=
  { closingLimit with field := { closingLimit.field with act := .receiveDefectNotice } }

theorem section_91_known_closing_restriction_does_not_bind_separate_notice_authority :
    closingLimit.section55Applies.established ∧ closingLimit.mayClose.established false ∧
    noticeWithClosingLimit.receivesDefectNotice.established := by decide

#print axioms section_91_known_closing_restriction_does_not_bind_separate_notice_authority

theorem section_91_nonmerchant_extension_preserves_scope_and_special_authority :
    base.field.appliesSection54.established false ∧ base.section55Applies.established ∧ base.mayClose.established ∧ unusual.section55Applies.established ∧ unusual.mayClose.established false ∧ loan.mayClose.established false ∧ specialLoan.mayClose.established := by decide

#print axioms section_91_nonmerchant_extension_preserves_scope_and_special_authority

theorem section_91_nonmerchant_extension_preserves_amendment_and_collection_limits :
    amendment.closingPowerInsufficient.established ∧ amendment.mayAmend.established false ∧ amendmentGranted.mayAmend.established ∧ collect.mayCollect.established false ∧ collectGranted.mayCollect.established ∧ merchant.field.mayClose.established := by decide

#print axioms section_91_nonmerchant_extension_preserves_amendment_and_collection_limits

theorem section_91_mediation_without_grant_and_restriction_against_third_party :
    withoutGrant.section55Applies.established false ∧ withoutGrant.receivesDefectNotice.established ∧ hiddenLimit.receivesDefectNotice.established ∧ knownLimit.receivesDefectNotice.established false ∧ unrelatedLimit.receivesDefectNotice.established := by decide

#print axioms section_91_mediation_without_grant_and_restriction_against_third_party

theorem section_91_evidence_rights_require_entitlement_and_unopposable_restriction :
    evidence.mayPreserveEvidence.established ∧ evidenceHiddenLimit.mayPreserveEvidence.established ∧ evidenceKnownLimit.mayPreserveEvidence.established false ∧ noRight.mayPreserveEvidence.established false := by decide

#print axioms section_91_evidence_rights_require_entitlement_and_unopposable_restriction

end AgentStatutoryAuthority

end GermanLegalLean.HGB.Verification

namespace GermanLegalLean.HGB.CommercialAgentRatification.Counterchecks

open Examples
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem silence_while_response_possible_is_insufficient :
    pending.protectedThird.established ∧ pending.qualifyingNotification.established ∧ pending.intermediaryApproved.established false := by decide

#print axioms silence_while_response_possible_is_insufficient

theorem rejecting_to_agent_or_late_is_insufficient :
    agentOnly.intermediaryApproved.established ∧ late.intermediaryApproved.established ∧ rejected.intermediaryApproved.established false := by decide

#print axioms rejecting_to_agent_or_late_is_insufficient

end GermanLegalLean.HGB.CommercialAgentRatification.Counterchecks

namespace GermanLegalLean.HGB.Verification.InsuranceAgencyChecks

open GermanLegalLean.HGB.InsuranceAgency GermanLegalLean.HGB.InsuranceAgency.Examples

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem timely_payment_without_a_causal_agent_transaction_is_insufficient :
    paid.commissionAccrued.established ∧ districtOnly.commissionAccrued.established false ∧
    noContract.commissionAccrued.established false := by decide

theorem a_receipt_for_a_different_customer_does_not_trigger_accrual :
    ({ paid with receipt := { receipt with payer := "Roth" } }).commissionAccrued.established false := by decide

#print axioms timely_payment_without_a_causal_agent_transaction_is_insufficient
#print axioms a_receipt_for_a_different_customer_does_not_trigger_accrual

end GermanLegalLean.HGB.Verification.InsuranceAgencyChecks

namespace GermanLegalLean.HGB.Verification.DependentAgentMinimumChecks

open GermanLegalLean.HGB.DependentAgentMinimum GermanLegalLean.HGB.DependentAgentMinimum.Examples

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem contractual_minimum_requires_a_rule_in_force :
    noOrder.maySetMinimum.established ∧ noOrder.minimumApplies.established false ∧
    single.contractualReductionBarred.established := by decide

theorem two_contracts_with_the_same_insurer_do_not_make_a_network :
    ({ networkCase with network := some { group with insurers := ["Nord","Nord"] } }).connectedInsuranceMandates.established false := by decide

#print axioms contractual_minimum_requires_a_rule_in_force
#print axioms two_contracts_with_the_same_insurer_do_not_make_a_network

end GermanLegalLean.HGB.Verification.DependentAgentMinimumChecks

namespace GermanLegalLean.HGB.Verification.PartTimeAgencyChecks

open GermanLegalLean.HGB.PartTimeAgency GermanLegalLean.HGB.PartTimeAgency.Examples

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem leap_february_ends_only_on_the_twenty_ninth :
    let r : Review := { february with noticeReceived := .occurred ⟨date("2024-01-31"),0⟩, effectiveDay := date("2024-02-29") }
    r.statutorilyTimely.established ∧ ({ r with effectiveDay := date("2024-02-28") }).statutorilyTimely.established false := by decide

theorem agreeing_equal_periods_does_not_replace_express_appointment :
    ({ equalTerms with expressPartTimeAppointment := .no }).equalAgreedPeriods.established false := by decide

#print axioms leap_february_ends_only_on_the_twenty_ninth
#print axioms agreeing_equal_periods_does_not_replace_express_appointment

end GermanLegalLean.HGB.Verification.PartTimeAgencyChecks

namespace GermanLegalLean.HGB.Verification.AgencyDerogationChecks

open GermanLegalLean.HGB.AgencyDerogation GermanLegalLean.HGB.AgencyDerogation.Examples

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem an_agreement_for_a_different_mandate_does_not_replace_the_rule :
    ({ outside with clause := { clause with mandate := "Absatzgebiet B" } }).agreedDeparture.established false := by decide

theorem a_shipping_mandate_can_supply_an_independent_ground_with_an_unresolved_territory :
    let r : Review := { unresolved with mandate := { unresolved.mandate with business := .bookingShipPassages } }
    r.agreedDeparture.established ∧ !(r.contractualTerritoryOutside.established || r.contractualTerritoryOutside.established false) := by decide

#print axioms an_agreement_for_a_different_mandate_does_not_replace_the_rule
#print axioms a_shipping_mandate_can_supply_an_independent_ground_with_an_unresolved_territory

end GermanLegalLean.HGB.Verification.AgencyDerogationChecks
