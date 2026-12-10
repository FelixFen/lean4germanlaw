import GermanLegalLean.Statutes.HGB.CommercialFirmCases
import GermanLegalLean.Statutes.HGB.FirmNameCriteriaCases
import GermanLegalLean.Statutes.HGB.FirmLegalForm
import GermanLegalLean.Statutes.HGB.FirmContinuationOnNameChange
import GermanLegalLean.Statutes.HGB.FirmContinuationOnAcquisition
import GermanLegalLean.Statutes.HGB.FirmTransferWithBusiness
import GermanLegalLean.Statutes.HGB.FirmContinuationOnPartnerChange
import GermanLegalLean.Statutes.HGB.AcquirerLiabilityOnFirmContinuationCases
import GermanLegalLean.Statutes.HGB.FormerHolderAfterLiabilityCases
import GermanLegalLean.Statutes.HGB.HeirBusinessLiabilityCases
import GermanLegalLean.Statutes.HGB.PartnershipAdmissionLiabilityCases
import GermanLegalLean.Statutes.HGB.InitialFirmRegistrationCases
import GermanLegalLean.Statutes.HGB.LocalFirmDistinctionCases
import GermanLegalLean.Statutes.HGB.FirmRegisterChangesCases
import GermanLegalLean.Statutes.HGB.InsolvencyRegisterCases
import GermanLegalLean.Statutes.HGB.LegalEntityRegistrationCases
import GermanLegalLean.Statutes.HGB.LegalEntityRegisterChangesCases
import GermanLegalLean.Statutes.HGB.UnauthorisedFirmUseCases
import GermanLegalLean.Statutes.HGB.BusinessLettersCases

namespace GermanLegalLean.HGB.Verification

open CommercialFirm
open CommercialFirm.Examples

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem section_seventeen_another_holders_register_entry_does_not_assign_the_name :
    let entry := RegisteredMerchant.Examples.entry
    let unrelatedHolder := { entry with business := { entry.business with operator := "Dritte Person" } }
    let unrelatedName := { elective with nameEvidence := .register unrelatedHolder }
    elective.isFirm.established ∧ unrelatedName.isFirm.established false := by decide

theorem section_seventeen_same_words_do_not_determine_identity_of_party :
    let nameTransferred := { defendant with party := { defendant.party with id := "Neues Unternehmen" } }
    defendant.suedUnderFirm.established ∧ nameTransferred.suedUnderFirm.established false := by decide

theorem section_seventeen_civil_name_and_firm_designations_do_not_create_two_holders :
    defendant.party == defendantOtherName.party ∧ defendant.suedUnderFirm.established ∧
    defendantOtherName.suedUnderFirm.established false := by decide

#print axioms section_seventeen_another_holders_register_entry_does_not_assign_the_name
#print axioms section_seventeen_same_words_do_not_determine_identity_of_party
#print axioms section_seventeen_civil_name_and_firm_designations_do_not_create_two_holders

open FirmNameCriteria
open FirmNameCriteria.Examples

theorem section_eighteen_an_articulable_industry_term_still_lacks_distinctiveness :
    branchTerm.identifying.established ∧ branchTerm.distinctive.established false ∧
    ({ plain with candidate := branchTerm }).meetsSectionAtRegister.established false := by decide

theorem section_eighteen_appearance_alone_does_not_make_a_business_statement_misleading :
    let apparentButTrue := { falseOfficialStatus with accurate := .yes }
    let apparentButImmaterial := { falseOfficialStatus with importantToAudience := .no }
    let assessed := { misleads with representations := [apparentButTrue, apparentButImmaterial] }
    assessed.registerBarForMisleadingName.established false ∧ assessed.materialProhibition.established false := by decide

theorem section_eighteen_unclear_appearance_leaves_the_register_issue_open :
    notClearIfApparent.materialProhibition.established ∧
    !(notClearIfApparent.meetsSectionAtRegister.established ||
      notClearIfApparent.meetsSectionAtRegister.established false) := by decide

#print axioms section_eighteen_an_articulable_industry_term_still_lacks_distinctiveness
#print axioms section_eighteen_appearance_alone_does_not_make_a_business_statement_misleading
#print axioms section_eighteen_unclear_appearance_leaves_the_register_issue_open

open FirmLegalForm
open FirmLegalForm.Examples

theorem section_nineteen_a_broken_path_cannot_establish_indirect_personal_liability :
    let broken := { thirdTier with links := [firstLink, ⟨"Andere Gesellschaft","Maria Beispiel",.yes⟩] }
    let supposedNatural := { warning with paths := [broken] }
    thirdTierNatural.warningRequired.established false ∧ supposedNatural.warningRequired.established := by decide

theorem section_nineteen_a_valid_form_label_does_not_replace_the_liability_warning :
    continuationWarningMissing.firm.limitedLabel.established ∧
    continuationWarningMissing.warningRequired.established ∧
    continuationWarningMissing.warningSatisfied.established false := by decide

theorem section_nineteen_an_unrelated_labels_general_intelligibility_does_not_correct_the_form :
    generalOtherShort.generalLabel.established ∧ generalWithWrongLabel.generalLabel.established false := by decide

#print axioms section_nineteen_a_broken_path_cannot_establish_indirect_personal_liability
#print axioms section_nineteen_a_valid_form_label_does_not_replace_the_liability_warning
#print axioms section_nineteen_an_unrelated_labels_general_intelligibility_does_not_correct_the_form

open FirmContinuationOnNameChange
open FirmContinuationOnNameChange.Examples

theorem section_twenty_one_a_simultaneous_first_use_is_not_a_previous_firm :
    let firstUsedAtChange := { newCivilName with priorFirmUse := .occurred changeEffective }
    newCivilName.continuationAllowed.established ∧ firstUsedAtChange.continuationAllowed.established false := by decide

theorem section_twenty_one_a_match_in_names_does_not_replace_continuity_of_the_person :
    let changedOperator := { renamedPartner with personAfter := "Andere Person" }
    renamedPartner.continuationAllowed.established ∧ changedOperator.continuationAllowed.established false := by decide

#print axioms section_twenty_one_a_simultaneous_first_use_is_not_a_previous_firm
#print axioms section_twenty_one_a_match_in_names_does_not_replace_continuity_of_the_person

open FirmContinuationOnAcquisition
open FirmContinuationOnAcquisition.Examples

theorem section_twenty_two_consent_cannot_make_an_assets_only_transfer_a_business_sale :
    (isolatedAssets.permission.covers isolatedAssets.takeover).established ∧
    isolatedAssets.allowedAfterAcquisition.established false := by decide

theorem section_twenty_two_another_acquirer_cannot_rely_on_the_named_acquirers_consent :
    let differentBuyer := { purchased with takeover := { take with newHolder := "Anderer Erwerber" } }
    differentBuyer.takeover.acquired.established ∧ differentBuyer.allowedAfterAcquisition.established false := by decide

theorem section_twenty_two_a_successor_suffix_does_not_replace_permission_for_the_lease :
    let unconsentedSuffix := { leasedWithoutConsent with suffix := withSuccessor.suffix }
    unconsentedSuffix.sameFirm.established ∧ unconsentedSuffix.allowedAfterTemporaryTakeover.established false := by decide

#print axioms section_twenty_two_consent_cannot_make_an_assets_only_transfer_a_business_sale
#print axioms section_twenty_two_another_acquirer_cannot_rely_on_the_named_acquirers_consent
#print axioms section_twenty_two_a_successor_suffix_does_not_replace_permission_for_the_lease

open FirmTransferWithBusiness
open FirmTransferWithBusiness.Examples

theorem section_twenty_three_the_transferees_identity_links_the_firm_and_business :
    together.transfersBusinessWithFirm.established ∧ otherAcquirer.transfersBusinessWithFirm.established false ∧
    otherAcquirer.isolatedTransferProhibited.established := by decide

theorem section_twenty_three_a_temporary_permission_does_not_transfer_the_firm_right :
    isolated.disposition.alienatesFirm.established ∧ transitionalPermission.disposition.alienatesFirm.established false ∧
    transitionalPermission.isolatedTransferProhibited.established false := by decide

#print axioms section_twenty_three_the_transferees_identity_links_the_firm_and_business
#print axioms section_twenty_three_a_temporary_permission_does_not_transfer_the_firm_right

open FirmContinuationOnPartnerChange
open FirmContinuationOnPartnerChange.Examples

theorem section_twenty_four_the_right_to_continue_is_subject_to_named_departing_partners :
    simultaneousJoinAndExit.groundForContinuation.established ∧ simultaneousJoinAndExit.allowed.established false := by decide

theorem section_twenty_four_another_firms_consent_does_not_cover_the_previous_firm :
    let otherFirm := { departure with
      kind := .departsCommercialPartnership .yes (some { stated with firm := "Andere Gesellschaft OHG" }) }
    let differentFirmConsent := { namedLeaves with changes := [otherFirm] }
    differentFirmConsent.groundForContinuation.established ∧ differentFirmConsent.allowed.established false := by decide

theorem section_twenty_four_a_consent_for_one_partner_does_not_apply_to_both :
    namedLeaves.allowed.established ∧ twoNamedDepartures.allowed.established false := by decide

#print axioms section_twenty_four_the_right_to_continue_is_subject_to_named_departing_partners
#print axioms section_twenty_four_another_firms_consent_does_not_cover_the_previous_firm
#print axioms section_twenty_four_a_consent_for_one_partner_does_not_apply_to_both

section AcquirerLiabilityOnFirmContinuation

open AcquirerLiabilityOnFirmContinuation
open AcquirerLiabilityOnFirmContinuation.Examples

theorem section_twenty_five_publication_or_notice_changes_the_relevant_third_party_result :
    (liableFor takeover debt (.agreement privateTerms)).established ∧
    (liableFor takeover debt (.agreement publishedTerms)).established false ∧
    (liableFor takeover debt (.agreement notified)).established false ∧
    (liableFor takeover debt (.agreement wrongCreditor)).established := by decide

theorem section_twenty_five_consent_affects_the_receivable_fiction_independently_of_debt_liability :
    (liableFor takeover debt .noAgreement).established ∧
    (deemedTransferredToAcquirer takeover receivable noConsent .noAgreement).established false ∧
    (deemedTransferredToAcquirer takeover receivable consent .noAgreement).established := by decide

theorem section_twenty_five_incomplete_insolvency_evidence_is_distinct_from_the_opened_estate :
    let unclear := liableFor openedProceedingsUnclear debt .noAgreement
    (liableFor acquiredFromEstate debt .noAgreement).established false ∧
    (liableFor acquiredInSelfAdministration debt .noAgreement).established false ∧
    !(unclear.established || unclear.established false) := by decide

#print axioms section_twenty_five_publication_or_notice_changes_the_relevant_third_party_result
#print axioms section_twenty_five_consent_affects_the_receivable_fiction_independently_of_debt_liability
#print axioms section_twenty_five_incomplete_insolvency_evidence_is_distinct_from_the_opened_estate

end AcquirerLiabilityOnFirmContinuation

section FormerHolderAfterLiability

open FormerHolderAfterLiability
open FormerHolderAfterLiability.Examples

theorem section_twenty_six_a_final_title_does_not_cure_late_maturity :
    ordinary.liabilityPreserved.established ∧ lateMaturity.limitReleases.established := by decide

theorem section_twenty_six_an_absent_registration_leaves_the_time_limit_unstarted :
    noRegister.starts.established false ∧ noRegister.limitReleases.established false ∧ noSteps.limitReleases.established := by decide

theorem section_twenty_six_a_withdrawn_enforcement_application_does_not_preserve_liability :
    application.liabilityPreserved.established ∧ withdrawnApplication.limitReleases.established := by decide

#print axioms section_twenty_six_a_final_title_does_not_cure_late_maturity
#print axioms section_twenty_six_an_absent_registration_leaves_the_time_limit_unstarted
#print axioms section_twenty_six_a_withdrawn_enforcement_application_does_not_preserve_liability

end FormerHolderAfterLiability

section HeirBusinessLiability

open HeirBusinessLiability
open HeirBusinessLiability.Examples

theorem section_twenty_seven_coheir_title_is_not_attribution_of_business_operation :
    byAuthorisedCoheir.operates.established ∧ otherHeirOnOwnAccount.operates.established false := by decide

theorem section_twenty_seven_a_timely_cessation_does_not_depend_on_an_open_extension_question :
    (timelyDespiteUnresolvedDisclaimer.timely continued).established ∧
    !((unresolvedDisclaimer.timely continued).established ||
      (unresolvedDisclaimer.timely continued).established false) := by decide

theorem section_twenty_seven_the_disclaimer_deadline_only_delays_the_ordinary_cutoff :
    lateClosed.finalBoundary continued == some (date("2026-07-01")) ∧
    lastForDisclaimer.finalBoundary continued == some (date("2026-10-01")) ∧
    (afterDisclaimer.timely continued).established false := by decide

#print axioms section_twenty_seven_coheir_title_is_not_attribution_of_business_operation
#print axioms section_twenty_seven_a_timely_cessation_does_not_depend_on_an_open_extension_question
#print axioms section_twenty_seven_the_disclaimer_deadline_only_delays_the_ordinary_cutoff

end HeirBusinessLiability

section PartnershipAdmissionLiability

open PartnershipAdmissionLiability
open PartnershipAdmissionLiability.Examples

theorem section_twenty_eight_the_former_owner_must_remain_a_partner_even_with_firm_continuity :
    let entirelyDeparted := { oldName with formerHolderRole := .nonpartner }
    (liableFor oldName debt .noContraryAgreement).established ∧
    (liableFor entirelyDeparted debt .noContraryAgreement).established false := by decide

theorem section_twenty_eight_a_notice_to_the_creditor_does_not_change_the_debtor_fiction :
    (noticed.opposable limited debt).established ∧
    (noticed.opposable limited receivable).established false ∧
    (deemedTransferredToPartnership limited receivable (.agreed noticed)).established := by decide

theorem section_twenty_eight_management_does_not_prevent_release_or_absorb_limited_partner_liability :
    managing.released.established ∧ (managing.limitedPartnerLiabilityPreserved .yes).established ∧
    managingPartnerCompany.released.established := by decide

#print axioms section_twenty_eight_the_former_owner_must_remain_a_partner_even_with_firm_continuity
#print axioms section_twenty_eight_a_notice_to_the_creditor_does_not_change_the_debtor_fiction
#print axioms section_twenty_eight_management_does_not_prevent_release_or_absorb_limited_partner_liability

end PartnershipAdmissionLiability

section InitialFirmRegistration

open InitialFirmRegistration
open InitialFirmRegistration.Examples

theorem section_twenty_nine_valid_content_does_not_make_another_court_competent :
    (wrongCourt.correctAddress merchant).established ∧
    (wrongCourt.correctCourt merchant).established false ∧ (wrongCourt.fulfilled merchant).established false := by decide

theorem section_twenty_nine_an_incomplete_address_does_not_displace_the_duty :
    merchant.duty.established ∧ (missingAddress.correctPlace merchant).established ∧
    (missingAddress.correctAddress merchant).established false ∧ (missingAddress.fulfilled merchant).established false := by decide

#print axioms section_twenty_nine_valid_content_does_not_make_another_court_competent
#print axioms section_twenty_nine_an_incomplete_address_does_not_displace_the_duty

end InitialFirmRegistration

section LocalFirmDistinction

open LocalFirmDistinction
open LocalFirmDistinction.Examples

theorem section_thirty_a_distinct_comparison_does_not_clear_a_second_conflict :
    (review proposal [older]).distinctFromAllLocalEntries.established ∧
    (review proposal [LocalFirmDistinction.Examples.older,stillConfusable]).distinctFromAllLocalEntries.established false := by decide

theorem section_thirty_a_branch_addition_must_change_the_confusing_name :
    (older.needsBranchAddition undifferentiatedBranch).established ∧
    (older.branchAdditionSuffices undifferentiatedBranch).established false ∧
    (older.branchAdditionSuffices branchProposal).established := by decide

theorem section_thirty_only_an_effective_land_designation_extends_the_comparison :
    (review clash [joinedInFuture]).distinctFromAllLocalEntries.established ∧
    (review clash [joined]).distinctFromAllLocalEntries.established false := by decide

#print axioms section_thirty_a_distinct_comparison_does_not_clear_a_second_conflict
#print axioms section_thirty_a_branch_addition_must_change_the_confusing_name
#print axioms section_thirty_only_an_effective_land_designation_extends_the_comparison

end LocalFirmDistinction

section FirmRegisterChanges

open FirmRegisterChanges
open FirmRegisterChanges.Examples

theorem section_thirty_one_address_change_does_not_imply_a_new_place :
    (addressOnly.changeDuty .domesticAddress).established ∧ (addressOnly.changeDuty .place).established false := by decide

theorem section_thirty_one_failed_coercion_does_not_allow_entry_over_pending_objection :
    (extinct.exOfficioCessation result).established ∧ (objectionPending.canEnter extinct result).established false := by decide

theorem initial_firm_registration_must_reach_the_court_designated_in_the_application :
    (InitialFirmRegistration.Examples.routedElsewhere.fulfilled InitialFirmRegistration.Examples.merchant).established false := by decide

#print axioms section_thirty_one_address_change_does_not_imply_a_new_place
#print axioms section_thirty_one_failed_coercion_does_not_allow_entry_over_pending_objection
#print axioms initial_firm_registration_must_reach_the_court_designated_in_the_application

end FirmRegisterChanges

section InsolvencyRegister

open InsolvencyRegister
open InsolvencyRegister.Examples

theorem section_thirty_two_case_id_and_debtor_must_both_match :
    opening.recordExOfficio.established ∧ wrongProceeding.recordExOfficio.established false ∧
    wrongDebtor.recordExOfficio.established false := by decide

theorem section_thirty_two_a_false_insolvency_entry_does_not_restore_register_reliance :
    invalid.recordExOfficio.established false ∧ invalid.excludesPublicity.established ∧
    (inaccurate .opened).mayInvoke.established false := by decide

theorem section_thirty_two_preliminary_appointment_requires_a_qualifying_restriction :
    (forEvent (.provisionalAdministrator .none)).recordExOfficio.established false ∧
    (forEvent (.provisionalAdministrator .administratorConsent)).recordExOfficio.established := by decide

#print axioms section_thirty_two_case_id_and_debtor_must_both_match
#print axioms section_thirty_two_a_false_insolvency_entry_does_not_restore_register_reliance
#print axioms section_thirty_two_preliminary_appointment_requires_a_qualifying_restriction

end InsolvencyRegister

section LegalEntityRegistration

open LegalEntityRegistration
open LegalEntityRegistration.Examples

theorem section_thirty_three_single_representation_does_not_replace_joint_initial_filing :
    (complete.allBoardMembersFile entity).established ∧ (oneSigner.allBoardMembersFile entity).established false ∧
    (branch.byBoard entity).established := by decide

theorem section_thirty_three_an_appointment_for_another_filing_does_not_complete_this_filing :
    (complete.attachmentsCorrect entity).established ∧ (otherApplication.attachmentsCorrect entity).established false := by decide

#print axioms section_thirty_three_single_representation_does_not_replace_joint_initial_filing
#print axioms section_thirty_three_an_appointment_for_another_filing_does_not_complete_this_filing

end LegalEntityRegistration

section LegalEntityRegisterChanges

open LegalEntityRegisterChanges
open LegalEntityRegisterChanges.Examples

theorem section_thirty_four_reference_does_not_replace_changed_register_details :
    (document.suffices charter).established ∧ (document.suffices charterWithRegisterChange).established false := by decide

theorem section_thirty_four_board_no_longer_files_after_first_liquidators_application :
    (boardAfter.correctOrgan ordinary).established false ∧ (liquidatorsAfter.correctOrgan ordinary).established := by decide

theorem section_thirty_four_dissolution_by_insolvency_uses_the_special_route :
    insolvencyDissolution.requiresDissolutionFiling.established false ∧ insolvency.insolvencyEntry.established := by decide

#print axioms section_thirty_four_reference_does_not_replace_changed_register_details
#print axioms section_thirty_four_board_no_longer_files_after_first_liquidators_application
#print axioms section_thirty_four_dissolution_by_insolvency_uses_the_special_route

end LegalEntityRegisterChanges

section UnauthorisedFirmUse

open UnauthorisedFirmUse
open UnauthorisedFirmUse.Examples

theorem section_thirty_seven_register_penalty_requires_misuse_after_notice :
    (penalty.mayImpose UnauthorisedFirmUse.Examples.misuse).established ∧
    (earlier.mayImpose UnauthorisedFirmUse.Examples.misuse).established false := by decide

theorem section_thirty_seven_civil_cessation_can_apply_without_an_effective_penalty_threat :
    (claimant.cessation UnauthorisedFirmUse.Examples.misuse).established ∧
    (noThreat.mayImpose UnauthorisedFirmUse.Examples.misuse).established false := by decide

theorem section_thirty_seven_damages_survive_absence_of_further_misuse :
    (noRecurrence.cessation UnauthorisedFirmUse.Examples.misuse).established false ∧
    (noRecurrence.damagesPreserved UnauthorisedFirmUse.Examples.misuse).established := by decide

#print axioms section_thirty_seven_register_penalty_requires_misuse_after_notice
#print axioms section_thirty_seven_civil_cessation_can_apply_without_an_effective_penalty_threat
#print axioms section_thirty_seven_damages_survive_absence_of_further_misuse

end UnauthorisedFirmUse

section BusinessLetters

open BusinessLetters
open BusinessLetters.Examples

theorem section_thirty_seven_a_order_form_does_not_inherit_the_report_exemption :
    routine.formExemption.established ∧ orderForm.formExemption.established false ∧ orderForm.detailsRequired.established := by decide

theorem section_thirty_seven_a_electronic_letters_and_paper_letters_require_same_disclosures :
    (email.compliant BusinessLetters.Examples.official).established ∧
    (paper.compliant BusinessLetters.Examples.official).established ∧
    (wrongNumber.violatesDuty BusinessLetters.Examples.official).established := by decide

theorem section_thirty_seven_a_individual_penalty_cannot_exceed_five_thousand_euros :
    (penalty.mayImpose missingFirm BusinessLetters.Examples.official).established ∧
    (excessive.mayImpose missingFirm BusinessLetters.Examples.official).established false := by decide

#print axioms section_thirty_seven_a_order_form_does_not_inherit_the_report_exemption
#print axioms section_thirty_seven_a_electronic_letters_and_paper_letters_require_same_disclosures
#print axioms section_thirty_seven_a_individual_penalty_cannot_exceed_five_thousand_euros

end BusinessLetters

end GermanLegalLean.HGB.Verification
