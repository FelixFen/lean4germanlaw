import GermanLegalLean.Statutes.HGB.SilentPartnershipInsolvencyCases
import GermanLegalLean.Statutes.HGB.SilentPartnershipSettlementCases
import GermanLegalLean.Statutes.HGB.SilentPartnershipTerminationCases
import GermanLegalLean.Statutes.HGB.SilentPartnershipInformationCases
import GermanLegalLean.Statutes.HGB.SilentPartnershipAnnualCases
import GermanLegalLean.Statutes.HGB.SilentPartnershipSharingCases
import GermanLegalLean.Statutes.HGB.SilentPartnershipCases
namespace GermanLegalLean.HGB.Verification

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

section SilentPartnership

open SilentPartnership.Examples

theorem section_two_hundred_thirty_promised_contribution_differs_from_paid_contribution :
    participation.mustContributeToProprietor.established ∧
    (unpaid.transfersToProprietor participation).established false ∧
    (inKind.transfersToProprietor participation).established := by decide

theorem section_two_hundred_thirty_contribution_has_no_separate_partnership_destination :
    (performance.transfersToProprietor participation).established ∧
    (wrongEstate.transfersToProprietor participation).established false := by decide

theorem section_two_hundred_thirty_representative_binds_proprietor_only_in_business_scope :
    (representativeTrade.proprietorAloneThroughBusiness participation).established ∧
    (ownAccount.proprietorAloneThroughBusiness participation).established false := by decide

#print axioms section_two_hundred_thirty_promised_contribution_differs_from_paid_contribution
#print axioms section_two_hundred_thirty_contribution_has_no_separate_partnership_destination
#print axioms section_two_hundred_thirty_representative_binds_proprietor_only_in_business_scope

end SilentPartnership

section SilentPartnershipSharing

open SilentPartnershipSharing.Examples

theorem section_two_hundred_thirty_one_gap_differs_from_unknown_terms :
    (noAgreement.appropriateShareControls .profit).established ∧
    !(termsUnknown.appropriateShareControls .profit).established ∧
    !(termsUnknown.appropriateShareControls .profit).established false := by decide

theorem section_two_hundred_thirty_one_mandatory_profit_differs_from_waivable_loss :
    lossExcluded.mayExcludeLoss.established ∧ lossExcluded.profitExclusionIneffective.established false ∧
    bothExcluded.profitExclusionIneffective.established ∧ bothExcluded.effectiveFraction .profit = none := by decide

#print axioms section_two_hundred_thirty_one_gap_differs_from_unknown_terms
#print axioms section_two_hundred_thirty_one_mandatory_profit_differs_from_waivable_loss

end SilentPartnershipSharing

section SilentPartnershipAnnual

open SilentPartnershipAnnual.Examples

theorem section_two_hundred_thirty_two_remaining_profit_is_paid_after_loss_coverage :
    priorLoss.replenishmentCents = some 6000 ∧ priorLoss.distributableProfitCents = some 19000 ∧
    profitBelowDeficit.payoutAvailable.established false := by decide

theorem section_two_hundred_thirty_two_outstanding_contribution_changes_loss_cap :
    paidOnly.chargeableLossCents = some 5000 ∧ loss.chargeableLossCents = some 8000 ∧
    exhausted.chargeableLossCents = some 0 := by decide

theorem section_two_hundred_thirty_two_capitalisation_differs_from_retention :
    priorLoss.retentionWithoutIncrease.established ∧ capitalized.retentionWithoutIncrease.established false ∧
    capitalized.retentionIncreasesByAgreement.established := by decide

#print axioms section_two_hundred_thirty_two_remaining_profit_is_paid_after_loss_coverage
#print axioms section_two_hundred_thirty_two_outstanding_contribution_changes_loss_cap
#print axioms section_two_hundred_thirty_two_capitalisation_differs_from_retention

end SilentPartnershipAnnual

section SilentPartnershipInformation

open SilentPartnershipInformation.Examples

theorem section_two_hundred_thirty_three_retains_copy_without_inspection_of_unrelated_documents :
    (request.annualCopy accounts).established ∧
    (request.inspectSupportingRecords accounts .no).established false ∧
    (request.managementInformation .yes ordinary).established := by decide

theorem section_two_hundred_thirty_three_right_and_clauses_are_assessed_against_the_business_owner :
    (wrongRespondent.managementInformation .yes mismanagement).established false ∧
    (normalScheduling.ineffective request).established false ∧
    (restriction.ineffective request).established ∧
    !(disputedRestriction.ineffective request).established false := by decide

#print axioms section_two_hundred_thirty_three_retains_copy_without_inspection_of_unrelated_documents
#print axioms section_two_hundred_thirty_three_right_and_clauses_are_assessed_against_the_business_owner

end SilentPartnershipInformation

section SilentPartnershipTermination

open SilentPartnershipTermination.Examples

theorem section_two_hundred_thirty_four_term_for_life_keeps_termination_for_important_ground :
    (notice.ordinaryTermination .forLife prescribedEnd .yes).established false ∧
    (notice.immediateForImportantGround .forLife grossBreach).established ∧
    (notice.damagesForImproperTiming justifiedTiming).established false := by decide

theorem section_two_hundred_thirty_four_creditor_needs_attachment_on_the_required_title :
    (privateNotice.creditorTermination creditor prescribedEnd).established ∧
    (privateNotice.creditorTermination noRelevantAttachment prescribedEnd).established false ∧
    (privateNotice.creditorTermination provisionalTitle prescribedEnd).established false := by decide

theorem section_two_hundred_thirty_four_timing_of_dissolution_and_death_are_separate :
    (pastEndNotice.ordinaryDissolution .indefinite prescribedEnd .yes).established ∧
    ({ privateNotice with participation := afterFiscalEnd }.creditorDissolution creditor prescribedEnd).established ∧
    alreadyEnded.noDissolutionByDeath.established false ∧
    !disputedDeathClause.noDissolutionByDeath.established := by decide

#print axioms section_two_hundred_thirty_four_term_for_life_keeps_termination_for_important_ground
#print axioms section_two_hundred_thirty_four_creditor_needs_attachment_on_the_required_title
#print axioms section_two_hundred_thirty_four_timing_of_dissolution_and_death_are_separate

end SilentPartnershipTermination

section SilentPartnershipSettlement

open SilentPartnershipSettlement.Examples

theorem section_two_hundred_thirty_five_close_counts_annual_rights_before_final_account :
    (noAccount.creditPayableInMoney dissolved).established false ∧
    (completed.accountsMayBeDemanded dissolved firstFiscalClose).established ∧
    (firstFiscalClose.paymentMayBeDemanded dissolved [completed]).established ∧
    (openDeal.informationMayBeDemanded dissolved firstFiscalClose).established := by decide

theorem section_two_hundred_thirty_five_cutoff_distinguishes_same_day_events :
    let laterThatDay := { atDissolution with second := 1 }
    let prior := { openDeal with completed := .occurred atDissolution }
    let subsequent := { openDeal with completed := .occurred laterThatDay }
    (prior.windingUpRequired dissolved).established false ∧
    (subsequent.windingUpRequired dissolved).established ∧
    (subsequent.accountsMayBeDemanded dissolved firstFiscalClose).established ∧
    (subsequent.informationMayBeDemanded dissolved firstFiscalClose).established false := by decide

theorem section_two_hundred_thirty_five_nonbusiness_deal_supports_no_annual_claim :
    let transaction := { openDeal.trade with partOfBusiness := .no }
    let deal := { completed with trade := transaction }
    (deal.stillSharesInResult dissolved).established false ∧
    (deal.accountsMayBeDemanded dissolved firstFiscalClose).established false ∧
    (firstFiscalClose.paymentMayBeDemanded dissolved [deal]).established false := by decide

#print axioms section_two_hundred_thirty_five_close_counts_annual_rights_before_final_account
#print axioms section_two_hundred_thirty_five_cutoff_distinguishes_same_day_events
#print axioms section_two_hundred_thirty_five_nonbusiness_deal_supports_no_annual_claim

end SilentPartnershipSettlement

section SilentPartnershipInsolvency

open SilentPartnershipInsolvency.Examples

theorem section_two_hundred_thirty_six_one_cent_changes_the_direction_of_the_balance :
    let oneBelow := { surplus with paidContributionCents := some 5_999 }
    let oneAbove := { surplus with paidContributionCents := some 6_001 }
    let arrears := some (⟨1,1,.dueAtOpening⟩ : SilentPartnershipInsolvency.Arrears)
    oneBelow.insolvencyClaimCents = some 0 ∧ oneBelow.arrearsPaymentCents arrears = some 1 ∧
    oneAbove.insolvencyClaimCents = some 1 ∧ oneAbove.arrearsPaymentCents arrears = some 0 := by decide

theorem section_two_hundred_thirty_six_opening_same_day_requires_the_court_order_to_have_occurred :
    let followingSecond := { atOpening with second := 1 }
    let postponed := { opened with courtOpening := .occurred followingSecond }
    let beforeOpening := { surplus with asOf := atOpening, opening := postponed }
    beforeOpening.mayAssertContributionClaim.established false ∧
    (beforeOpening.mustPayArrearsToEstate (some largeArrears)).established false := by decide

theorem section_two_hundred_thirty_six_loss_cap_can_remove_the_due_date_dispute :
    let lossAtOneCent := { partlyPaid with allocatedLossCents := some 2_001 }
    let arrears := some (⟨1,2,.unresolved⟩ : SilentPartnershipInsolvency.Arrears)
    (lossAtOneCent.mustPayArrearsToEstate arrears).established ∧
    lossAtOneCent.arrearsPaymentCents arrears = some 1 := by decide

#print axioms section_two_hundred_thirty_six_one_cent_changes_the_direction_of_the_balance
#print axioms section_two_hundred_thirty_six_opening_same_day_requires_the_court_order_to_have_occurred
#print axioms section_two_hundred_thirty_six_loss_cap_can_remove_the_due_date_dispute

end SilentPartnershipInsolvency

end GermanLegalLean.HGB.Verification
