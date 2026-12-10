import GermanLegalLean.Statutes.HGB.BrokerStatusCases
import GermanLegalLean.Statutes.HGB.BrokerClosingNoteCases
import GermanLegalLean.Statutes.HGB.BrokerReservedPartyCases
import GermanLegalLean.Statutes.HGB.BrokerSamplesCases
import GermanLegalLean.Statutes.HGB.BrokerReceiptCases
import GermanLegalLean.Statutes.HGB.BrokerLiabilityCases
import GermanLegalLean.Statutes.HGB.BrokerFeesCases
import GermanLegalLean.Statutes.HGB.BrokerDiaryCases
import GermanLegalLean.Statutes.HGB.BrokerDiaryExtractCases
import GermanLegalLean.Statutes.HGB.BrokerDiaryProductionCases
import GermanLegalLean.Statutes.HGB.BrokerDiaryPenaltyCases
import GermanLegalLean.Statutes.HGB.BrokerRetailExemptionCases

namespace GermanLegalLean.HGB.Verification

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

section BrokerStatus

open BrokerStatus.Examples

theorem section_93_small_broker_qualifies_while_standing_agent_does_not :
    small.hasBrokerStatus.established ∧ permanent.hasBrokerStatus.established false := by decide

#print axioms section_93_small_broker_qualifies_while_standing_agent_does_not

theorem section_93_land_is_excluded_independently_of_business_size :
    land.excludedByObject.established ∧ sizeOpen.hasBrokerStatus.established ∧ otherTrade.excludedByObject.established false := by decide

#print axioms section_93_land_is_excluded_independently_of_business_size

end BrokerStatus

section BrokerClosingNote

open BrokerClosingNote
open BrokerClosingNote.Examples

theorem section_94_dispensation_requires_both_parties :
    oneWaiver.noteDue.established ∧ waived.noteDue.established false ∧ retail.noteDue.established false := by decide

#print axioms section_94_dispensation_requires_both_parties

theorem section_94_wrong_recipient_does_not_complete_exchange_or_notice :
    wrongExchange.submittedForSignatures.established ∧ wrongExchange.exchangedSignedNotes.established false ∧ wrongAddressee.notifiedOtherParty.established false := by decide

#print axioms section_94_wrong_recipient_does_not_complete_exchange_or_notice

end BrokerClosingNote

section BrokerReservedParty

open BrokerReservedParty
open BrokerReservedParty.Examples

theorem section_95_nomination_deadline_tracks_applicable_standard :
    late.inTime.established false ∧ reasonable.boundToNominee.established ∧ stillTime.groundForPerformance.established false := by decide

#print axioms section_95_nomination_deadline_tracks_applicable_standard

theorem section_95_broker_request_and_response_matter :
    prematureRequest.excludedAfterRequest.established false ∧ silence.excludedAfterRequest.established ∧ answered.maySeekBrokerPerformance.established := by decide

#print axioms section_95_broker_request_and_response_matter

end BrokerReservedParty

section BrokerSamples

open BrokerSamples
open BrokerSamples.Examples

theorem section_96_sample_and_sale_identity_control_custody :
    retail.custodyDue.established ∧ wrongSample.custodyDue.established false ∧ otherSaleAccepted.custodyDue.established := by decide

#print axioms section_96_sample_and_sale_identity_control_custody

theorem section_96_quality_and_marking_have_distinct_effects :
    objected.custodyDue.established ∧ settled.custodyDue.established false ∧ wrongMark.identifiablyMarked.established false := by decide

#print axioms section_96_quality_and_marking_have_distinct_effects

end BrokerSamples

section BrokerReceipt

open BrokerReceipt
open BrokerReceipt.Examples

theorem section_97_appointment_and_separate_authority_are_independent :
    authorised.noAuthorityFromRole.established ∧ authorised.separateAuthorityAtReceipt.established := by decide

#print axioms section_97_appointment_and_separate_authority_are_independent

theorem section_97_authority_depends_on_contract_and_time :
    wrongContract.separateAuthorityAtReceipt.established false ∧ late.separateAuthorityAtReceipt.established false ∧ delivery.noAuthorityFromRole.established := by decide

#print axioms section_97_authority_depends_on_contract_and_time

theorem section_97_claim_holder_can_be_a_beneficiary :
    beneficiary.noAuthorityFromRole.established ∧ beneficiary.separateAuthorityAtReceipt.established ∧ personWithoutRight.separateAuthorityAtReceipt.established false := by decide

#print axioms section_97_claim_holder_can_be_a_beneficiary

end BrokerReceipt

section BrokerLiability

open BrokerLiability
open BrokerLiability.Examples

theorem section_98_the_second_party_can_be_injured :
    second.liable.established ∧ wrongVictim.liable.established false := by decide

#print axioms section_98_the_second_party_can_be_injured

theorem section_98_damage_must_result_from_broker_fault :
    deliberate.liable.established ∧ earlier.liable.established false ∧ unrelated.liable.established false := by decide

#print axioms section_98_damage_must_result_from_broker_fault

end BrokerLiability

section BrokerFees

open BrokerFees
open BrokerFees.Examples

theorem section_99_contractual_half_share_has_its_own_basis :
    agreedHalf.halfByStatute.established false ∧ (agreedHalf.shareEquals BrokerFees.Examples.deal.firstParty 10001 2).established := by decide

#print axioms section_99_contractual_half_share_has_its_own_basis

theorem section_99_local_custom_and_agreement_can_allocate_unequally :
    (BrokerFees.Examples.localRule.shareEquals BrokerFees.Examples.deal.firstParty 30003 4).established ∧ (partiesAgreed.shareEquals BrokerFees.Examples.deal.firstParty 0 1).established := by decide

#print axioms section_99_local_custom_and_agreement_can_allocate_unequally

end BrokerFees

section BrokerDiary

open BrokerDiary
open BrokerDiary.Examples

theorem section_100_separate_signatures_can_cover_the_daily_entries :
    separatelySigned.everyDaySigned.established ∧ partialSignature.everyDaySigned.established false := by decide

#print axioms section_100_separate_signatures_can_cover_the_daily_entries

theorem section_100_archiving_does_not_cure_illegible_digital_keeping :
    unreadableDuringUse.bookkeepingMet.established false ∧ legiblePaper.bookkeepingMet.established := by decide

#print axioms section_100_archiving_does_not_cure_illegible_digital_keeping

theorem section_100_preservation_and_ordinary_retention_start_at_different_times :
    (compliant.mustPreserveAt lastEntryYearEnd).established ∧ (compliant.retentionRunsAt lastEntryYearEnd).established false ∧ (compliant.retentionRunsAt firstDayOfPeriod).established ∧ (compliant.retentionRunsAt followingYear).established false := by decide

#print axioms section_100_preservation_and_ordinary_retention_start_at_different_times

theorem section_100_an_observed_defect_survives_an_incomplete_inventory :
    observedDefect.defectiveDiary.established ∧ !(missingEvidence.defectiveDiary.established || missingEvidence.defectiveDiary.established false) := by decide

#print axioms section_100_an_observed_defect_survives_an_incomplete_inventory

end BrokerDiary

section BrokerDiaryExtract

open BrokerDiaryExtract
open BrokerDiaryExtract.Examples

theorem section_101_unrecorded_addition_defeats_fulfilment :
    inventedAddition.signed.established ∧ inventedAddition.fulfilled.established false ∧ genuineRepeat.fulfilled.established := by decide

#print axioms section_101_unrecorded_addition_defeats_fulfilment

theorem section_101_each_entry_is_matched_with_correct_multiplicity :
    foreignAddition.complete.established false ∧ repeatedAddition.complete.established false ∧ !(partialSource.complete.established || partialSource.complete.established false) := by decide

#print axioms section_101_each_entry_is_matched_with_correct_multiplicity

end BrokerDiaryExtract

section BrokerDiaryProduction

open BrokerDiaryProduction
open BrokerDiaryProduction.Examples

theorem section_102_court_can_act_on_its_own_motion :
    pending.mayOrderWithoutMotion.established ∧ pending.orderIssuedWithinPower.established false := by decide

#print axioms section_102_court_can_act_on_its_own_motion

theorem section_102_order_date_controls_judicial_power :
    validHistoricalOrder.orderIssuedWithinPower.established ∧ validHistoricalOrder.mayOrder.established false ∧ afterEnd.orderIssuedWithinPower.established false := by decide

#print axioms section_102_order_date_controls_judicial_power

end BrokerDiaryProduction

section BrokerDiaryPenalty

open BrokerDiaryPenalty
open BrokerDiaryPenalty.Examples

theorem section_103_negligence_and_economic_gain_affect_the_fine :
    (negligent.withinOrdinaryFineRange 2501).established false ∧ (negligent.gainAllowsExceedingMaximum (some 2500)).established := by decide

#print axioms section_103_negligence_and_economic_gain_affect_the_fine

theorem section_103_destruction_requires_intent_and_unexpired_retention :
    destroyed.earlyDestruction.established ∧ negligentDestruction.earlyDestruction.established false ∧ expired.earlyDestruction.established false := by decide

#print axioms section_103_destruction_requires_intent_and_unexpired_retention

theorem section_103_preservation_starts_before_the_formal_period :
    destroyedInEntryYear.earlyDestruction.established ∧ destroyedAfterYearEnd.earlyDestruction.established := by decide

#print axioms section_103_preservation_starts_before_the_formal_period

end BrokerDiaryPenalty

section BrokerRetailExemption

open BrokerRetailExemption
open BrokerRetailExemption.Examples

theorem section_104_small_business_and_retail_trade_are_distinct :
    (retailExclusion retail .closingNote).established ∧ (retailExclusion smallBusiness .closingNote).established false := by decide

#print axioms section_104_small_business_and_retail_trade_are_distinct

theorem section_104_diary_exemption_is_limited_to_named_provisions :
    (insuranceSavingsExclusion savings .diary).established ∧ (provisionApplies savings .closingNote).established := by decide

#print axioms section_104_diary_exemption_is_limited_to_named_provisions

end BrokerRetailExemption

end GermanLegalLean.HGB.Verification
