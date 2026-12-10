import GermanLegalLean.Statutes.HGB.CommercialRegister
import GermanLegalLean.Statutes.HGB.CommercialRegisterEntry
import GermanLegalLean.Statutes.HGB.CompanyRegisterCases
import GermanLegalLean.Statutes.HGB.CommercialRegisterAccessCases
import GermanLegalLean.Statutes.HGB.CompanyRegisterAuthorityCases
import GermanLegalLean.Statutes.HGB.EuropeanRegisterNetworkCases
import GermanLegalLean.Statutes.HGB.DirectorDisqualificationExchangeCases
import GermanLegalLean.Statutes.HGB.EuropeanAccessPointCases
import GermanLegalLean.Statutes.HGB.CommercialRegisterPublicationCases
import GermanLegalLean.Statutes.HGB.CommercialRegisterPrivacyCases
import GermanLegalLean.Statutes.HGB.CommercialRegisterTranslationCases
import GermanLegalLean.Statutes.HGB.CommercialRegisterFilingCases
import GermanLegalLean.Statutes.HGB.DomesticBranchRegistrationCases
import GermanLegalLean.Statutes.HGB.EuropeanBranchRegistrationCases
import GermanLegalLean.Statutes.HGB.ForeignCompanyBranchRegistrationCases
import GermanLegalLean.Statutes.HGB.ForeignCapitalCompanyBranchCases
import GermanLegalLean.Statutes.HGB.ForeignStockCompanyBranchCases
import GermanLegalLean.Statutes.HGB.ForeignLimitedCompanyBranchCases
import GermanLegalLean.Statutes.HGB.DomesticSeatRelocationCases
import GermanLegalLean.Statutes.HGB.CommercialRegisterCoercionCases
import GermanLegalLean.Statutes.HGB.CommercialRegisterPublicityCases
import GermanLegalLean.Statutes.HGB.PublicServiceOnCompaniesCases
import GermanLegalLean.Statutes.HGB.RegistrationByJudgmentCases

namespace GermanLegalLean.HGB.Verification

set_option maxRecDepth 8192

open CommercialRegister.Examples (privateCollection privateDistribution)

theorem section_eight_matches_the_official_collection_and_actual_distribution :
    let anotherCollection := { privateCollection.collection with keptByCourt := .yes }
    let courtCopy := { privateCollection with collection := anotherCollection }
    let futureIssue := { privateDistribution with introduced := .occurred ⟨date("2026-12-11"),0⟩ }
    let notYetDistributed := { privateCollection with distribution := some futureIssue }
    courtCopy.designationProhibited.established ∧ notYetDistributed.designationProhibited.established false := by decide

#print axioms section_eight_matches_the_official_collection_and_actual_distribution

theorem section_eight_a_cannot_give_effect_before_actual_storage :
    let a := CommercialRegisterEntry.Examples.entry
    let event := { a.stored with event := .occurred CommercialRegisterEntry.Examples.readyAt }
    let readable := { a.readable with event := .occurred CommercialRegisterEntry.Examples.storedAt }
    let review := { a with stored := event, readable := readable }
    review.effectiveAt = CommercialRegisterEntry.Examples.readyAt.tick? := by decide

theorem section_eight_a_rejects_a_delegation_that_belongs_to_another_state :
    let a := CommercialRegisterEntry.Examples.delegated
    let foreign : CommercialRegisterEntry.Delegation :=
      ⟨"Land B",.registration,.occurred CommercialRegisterEntry.Examples.storedAt,.yes,.yes⟩
    ({ a with delegation := some foreign } : CommercialRegisterEntry.OrdinanceAssessment).authorised.established false := by decide

#print axioms section_eight_a_cannot_give_effect_before_actual_storage
#print axioms section_eight_a_rejects_a_delegation_that_belongs_to_another_state

section CompanyRegister

open CompanyRegister
open CompanyRegister.Examples

theorem section_eight_b_refers_to_the_original_state_and_limits_the_reuse :
    let foreign := { state with transmitter := .stateJusticeAdministration "Land B" }
    let irrelevant := { reuse with purpose := .matchSubmission (.accounting .hgb) }
    foreign.stateTransmission.established false ∧
    irrelevant.discloseToGazette.established false ∧ irrelevant.gazetteUseAllowed.established false := by decide

theorem section_eight_b_distinguishes_oversight_from_publication_inclusion :
    let notForWebsite := input (.publicMarketInformation ⟨118,some 4,none⟩)
    let report := { supervision with reference := ⟨118,some 4,none⟩ }
    let beyondRange := { supervision with reference := ⟨116,some 3,none⟩ }
    notForWebsite.websiteAccess.established false ∧ report.monitor.established ∧
    beyondRange.monitor.established false := by decide

theorem section_eight_b_substitution_requires_a_duty_even_when_filing_was_omitted :
    let noDuty := { supervision with obligation := .no, transmission := .omitted }
    let neededButUnfit := { supervision with enforcementSuitable := .no, transmission := .omitted }
    noDuty.substituteAtDebtorCost.established false ∧ neededButUnfit.enforcementOrder.established false ∧
    neededButUnfit.substituteAtDebtorCost.established := by decide

theorem section_eight_b_applies_the_term_of_delegation_and_start_of_exchange :
    let lastDay := { delegated with assessment := { review with asOf := appointment.lastDay } }
    let afterExpiration := { delegated with assessment := { review with asOf := ⟨date("2032-01-01"),0⟩ } }
    let beforeExchange := { delegated with assessment := { review with asOf := ⟨date("2023-07-31"),86399⟩ } }
    let startsExchange := { delegated with assessment := { review with asOf := ⟨date("2023-08-01"),0⟩ } }
    lastDay.electronicOperation.established ∧ afterExpiration.electronicOperation.established false ∧
    (beforeExchange.informationExchange .yes).established false ∧
    (startsExchange.informationExchange .yes).established := by decide

#print axioms section_eight_b_refers_to_the_original_state_and_limits_the_reuse
#print axioms section_eight_b_distinguishes_oversight_from_publication_inclusion
#print axioms section_eight_b_substitution_requires_a_duty_even_when_filing_was_omitted
#print axioms section_eight_b_applies_the_term_of_delegation_and_start_of_exchange

end CompanyRegister

section CommercialRegisterAccess

open CommercialRegisterAccess
open CommercialRegisterAccess.Examples

theorem section_nine_does_not_authorise_a_retrieval_for_another_sheet :
    let differentSheet : Retrieval := ⟨.yes,.recorded ["HRA 10","HRA 10"]⟩
    (entry.publicInspection differentSheet).established false ∧
    (entry.publicInspection sameSheetRetrieval).established := by decide

theorem section_nine_uses_the_request_time_for_the_paper_age_limit :
    let lateDecision := { register with asOf := ⟨date("2026-12-10"),0⟩ }
    let file := { paperRequest.material with register := lateDecision }
    let first := { paperRequest with material := file }
    let muchLater := { paperRequest with material := file, requested := .occurred lateDecision.asOf }
    first.paperTransmission.established ∧ muchLater.paperTransmission.established false ∧
    muchLater.transcript.established := by decide

theorem section_nine_does_not_transfer_court_competence_with_the_application :
    let other := { relay with service := .other }
    let wrong := { certificate with certifyingCourt := "Anderes Gericht" }
    other.allowed.established false ∧ wrong.courtCertification.established false := by decide

theorem section_nine_needs_evidence_for_the_kind_of_negative_certificate :
    let different := { noFurtherEntry with claim := .noFurtherEntry "Anderer Gegenstand" .no .no }
    let openSpecific := { specificEntryAbsent with claim := .specificEntryAbsent "Bestellung einer Prokuristin" .disputed }
    different.required.established false ∧
    !(openSpecific.required.established || openSpecific.required.established false) := by decide

#print axioms section_nine_does_not_authorise_a_retrieval_for_another_sheet
#print axioms section_nine_uses_the_request_time_for_the_paper_age_limit
#print axioms section_nine_does_not_transfer_court_competence_with_the_application
#print axioms section_nine_needs_evidence_for_the_kind_of_negative_certificate

end CommercialRegisterAccess

section CompanyRegisterAuthority

open CompanyRegisterAuthority
open CompanyRegisterAuthority.Examples

theorem section_nine_a_federal_authority_ends_at_the_fixed_term :
    let expired := { ordinary with ordinance := { ordinary.ordinance with assessment := { review with asOf := endOfTerm } } }
    expired.authority.established ∧ (expired.officeHasAuthority qualified.identity).established false ∧
    (ordinary.officeHasAuthority "Unbeteiligte GmbH").established false := by decide

theorem section_nine_a_does_not_conflate_bundesrat_consent_and_finance_agreement :
    let bundesratButNoFinance := { unapprovedMarketRules with ordinance := constitutionalOrdinance }
    let financeButNoBundesrat := { stateWithoutConsent with financeMinistryAgreement := .yes }
    bundesratButNoFinance.otherFederalRules.established false ∧
    financeButNoBundesrat.stateTransfer.established false ∧
    marketRules.otherFederalRules.established := by decide

theorem section_nine_a_exception_to_duration_cannot_cure_an_unqualified_candidate :
    let invalid := { exceptionalTerm with candidate := { qualified with financialCapacity := .no } }
    invalid.standardDuration.established ∧ invalid.authority.established false := by decide

#print axioms section_nine_a_federal_authority_ends_at_the_fixed_term
#print axioms section_nine_a_does_not_conflate_bundesrat_consent_and_finance_agreement
#print axioms section_nine_a_exception_to_duration_cannot_cure_an_unqualified_candidate

end CompanyRegisterAuthority

section EuropeanRegisterNetwork

open EuropeanRegisterNetwork
open EuropeanRegisterNetwork.Examples

theorem section_nine_b_state_cannot_supply_accounting_data_just_because_access_is_needed :
    let proposed := { accountingSupply with actor := .stateJusticeAdministration "Land A" }
    proposed.item.access.established ∧ proposed.commercialRegister.established false ∧
    proposed.companyRegister.established false := by decide

theorem section_nine_b_the_same_number_in_another_register_does_not_identify_the_subject :
    let another := { official with collection := { official.collection with id := "Anderes Register" } }
    let different := { assignment with entity := { entity with domesticRegister := another } }
    let proposed := { deletion with identification := different }
    proposed.required.established ∧ proposed.viaEUProcedure.established false := by decide

theorem section_nine_b_incoming_receipt_requires_the_local_branch_of_that_company :
    let unrelated := { receiveAmendment with branchBelongsToCompany := .no }
    let notLocal := { receiveAmendment with domesticBranch := .no }
    let incoming := { receiveAmendment with companyLaw := .otherEEA }
    unrelated.acknowledgeReceipt.established false ∧ notLocal.acknowledgeReceipt.established false ∧
    incoming.acknowledgeReceipt.established := by decide

theorem section_nine_b_outgoing_amendment_cannot_count_a_transmission_before_disclosure :
    let early := { amend with transmission := .occurred ⟨date("2026-01-01"),0⟩ }
    early.sendPromptly.established ∧ early.sentInCompliance.established false := by decide

#print axioms section_nine_b_state_cannot_supply_accounting_data_just_because_access_is_needed
#print axioms section_nine_b_the_same_number_in_another_register_does_not_identify_the_subject
#print axioms section_nine_b_incoming_receipt_requires_the_local_branch_of_that_company
#print axioms section_nine_b_outgoing_amendment_cannot_count_a_transmission_before_disclosure

end EuropeanRegisterNetwork

section DirectorDisqualificationExchange

open DirectorDisqualificationExchange
open DirectorDisqualificationExchange.Examples

theorem section_nine_c_a_verified_record_does_not_always_mean_disqualification :
    let unrelatedBusiness := { directorBanned.trade with impediments := [.officialOccupationalBan .yes .no] }
    let differentCompany := { directorBanned with trade := unrelatedBusiness }
    let inconsistent := { directorBanned.trade with relevantInformation := .no }
    let contradictory := { directorBanned with trade := inconsistent }
    differentCompany.response = some ⟨false,true⟩ ∧ contradictory.response = none := by decide

theorem section_nine_c_forwarding_requires_a_response_after_the_actual_query :
    let premature := { DirectorDisqualificationExchange.Examples.reply with received := .occurred ⟨date("2026-01-01"),0⟩ }
    (courtRequest.forward premature).established false ∧
    (({ courtRequest with sent := .unknown } : Outgoing).forward DirectorDisqualificationExchange.Examples.reply).established = false :=
  by decide

theorem section_nine_c_unrelated_and_still_needed_data_do_not_share_a_retention_result :
    let wrongFile := { noLongerNeeded with requestId := "Vorgang B" }
    let otherPurpose := { noLongerNeeded with neededForConducting := .yes }
    wrongFile.erasePromptly.established false ∧
    otherPurpose.erasePromptly.established false ∧ (otherPurpose.processing .conducting).established := by decide

theorem section_nine_c_ordinance_power_applies_before_individual_requests :
    let time : BGB.AvoidanceGrounds.Moment := ⟨date("2023-07-31"),86399⟩
    let made := BGB.AvoidanceGrounds.Observation.occurred ⟨date("2022-10-01"),0⟩
    let atTime := { ordinance.subject.ordinance with assessment := { review with asOf := time }, enacted := made }
    let subject := { ordinance.subject with ordinance := atTime }
    let proposal := { ordinance with subject := subject }
    proposal.authorised.established ∧ early.responsible.established false := by decide

#print axioms section_nine_c_a_verified_record_does_not_always_mean_disqualification
#print axioms section_nine_c_forwarding_requires_a_response_after_the_actual_query
#print axioms section_nine_c_unrelated_and_still_needed_data_do_not_share_a_retention_result
#print axioms section_nine_c_ordinance_power_applies_before_individual_requests

end DirectorDisqualificationExchange

section EuropeanAccessPoint

open EuropeanAccessPoint
open EuropeanAccessPoint.Examples

theorem section_nine_d_designation_does_not_accelerate_the_eu_submission_start :
    let stillWaiting := { accounts with esapReportingStartReached := .no }
    let unknownStart := { accounts with esapReportingStartReached := .unknown }
    stillWaiting.collectorResponsible.established ∧ stillWaiting.acceptsCurrentSubmission.established false ∧
    !(unknownStart.acceptsCurrentSubmission.established || unknownStart.acceptsCurrentSubmission.established false) := by decide

theorem section_nine_d_bundesrat_consent_cannot_replace_the_finance_ministry :
    let parliamentary := { missingAgreement with ordinance := { missingAgreement.ordinance with bundesratConsent := .yes } }
    parliamentary.authorised.established false ∧ ordinaryOrdinance.authorised.established := by decide

theorem section_nine_d_future_material_cannot_ground_a_current_ordinance :
    let otherMaterial := securities ⟨116,some 2,none⟩
    let regulation := { ordinaryOrdinance with filing := otherMaterial, detail := .authentication }
    regulation.authorised.established false ∧ regulation.technicalDetail.established false := by decide

#print axioms section_nine_d_designation_does_not_accelerate_the_eu_submission_start
#print axioms section_nine_d_bundesrat_consent_cannot_replace_the_finance_ministry
#print axioms section_nine_d_future_material_cannot_ground_a_current_ordinance

end EuropeanAccessPoint

section CommercialRegisterPublication

open CommercialRegisterPublication
open CommercialRegisterPublication.Examples

theorem section_ten_access_in_the_wrong_portal_cannot_displace_presumed_publication :
    let event := { certificate entry.entry earlierAccess .yes with systemId := "Unabhängiges Portal" }
    let wrongPortal := { ordinary with proof := .recorded event }
    wrongPortal.firstAvailability.established false ∧ wrongPortal.earlier.established false ∧
    isAt wrongPortal.legallyEstablishedAt dayEnd := by decide

theorem section_ten_effective_entry_date_is_distinct_from_initial_storage :
    let stored := CommercialRegisterEntry.Examples.storedAt
    let record := { ordinary with proof := .recorded (certificate entry.entry stored .yes) }
    record.firstAvailability.established false ∧ isAt record.legallyEstablishedAt dayEnd := by decide

theorem section_ten_proved_late_access_leaves_first_access_open_if_the_record_is_incomplete :
    let event := certificate entry.entry laterAccess .unknown
    let incompleteRecord := { ordinary with proof := .recorded event }
    !(incompleteRecord.later.established || incompleteRecord.later.established false) ∧
    !(incompleteRecord.presumedAtEnd.established || incompleteRecord.presumedAtEnd.established false) ∧
    incompleteRecord.legallyEstablishedAt.isNone := by decide

theorem section_ten_dirug_rule_cannot_establish_publication_before_its_effective_date :
    let old := BGB.AvoidanceGrounds.Moment.mk date("2022-07-31") 115
    let oldNotice := { courtNotice with issued := .occurred old }
    let record := { noticed with item := .notice oldNotice }
    record.presumedAtEnd.established false ∧ record.legallyEstablishedAt.isNone := by decide

#print axioms section_ten_access_in_the_wrong_portal_cannot_displace_presumed_publication
#print axioms section_ten_effective_entry_date_is_distinct_from_initial_storage
#print axioms section_ten_proved_late_access_leaves_first_access_open_if_the_record_is_incomplete
#print axioms section_ten_dirug_rule_cannot_establish_publication_before_its_effective_date

end CommercialRegisterPublication

section CommercialRegisterPrivacy

open CommercialRegisterPrivacy
open CommercialRegisterPrivacy.Examples

theorem section_ten_a_inspection_does_not_substitute_for_access_to_different_data :
    let incomplete := { inspection with coversRequestedData := .no }
    let uncertain := { inspection with coversRequestedData := .disputed }
    incomplete.accessFulfilled.established false ∧ incomplete.copyFulfilled.established false ∧
    !(uncertain.accessFulfilled.established || uncertain.accessFulfilled.established false) := by decide

theorem section_ten_a_specific_recipient_restriction_requires_an_actual_or_intended_disclosure :
    let neverShared := { recipientRequest with disclosed := .absent }
    let stillPossible := { neverShared with plannedDisclosure := .unknown }
    neverShared.excludesRecipientNotice.established false ∧
    !(stillPossible.excludesRecipientNotice.established || stillPossible.excludesRecipientNotice.established false) := by decide

theorem section_ten_a_correction_paths_apply_to_the_appropriate_register_material :
    let documentTypo := { obviousError with request := filedRequest }
    let substituteEntry := { replacement with request := request }
    let newEntry := { inadmissibleEntry with targetsSameData := .no }
    documentTypo.registerRouteAvailable.established false ∧
    substituteEntry.registerRouteAvailable.established false ∧ newEntry.registerRouteAvailable.established false := by decide

theorem section_ten_a_objection_exclusion_leaves_an_independent_erasure_claim_unanswered :
    let outsideScope := { filedObjection with targetsRegisterProcessing := .no }
    filedObjection.excluded.established ∧ differentRemedy.excluded.established false ∧
    outsideScope.excluded.established false ∧ separateErasure.registerRouteAvailable.established false := by decide

#print axioms section_ten_a_inspection_does_not_substitute_for_access_to_different_data
#print axioms section_ten_a_specific_recipient_restriction_requires_an_actual_or_intended_disclosure
#print axioms section_ten_a_correction_paths_apply_to_the_appropriate_register_material
#print axioms section_ten_a_objection_exclusion_leaves_an_independent_erasure_claim_unanswered

end CommercialRegisterPrivacy

section CommercialRegisterTranslation

open CommercialRegisterTranslation
open CommercialRegisterTranslation.Examples

theorem section_eleven_croatian_joins_the_language_list_on_the_accession_date :
    let dayBefore := BGB.AvoidanceGrounds.Moment.mk date("2013-06-30") 86399
    let firstDay := BGB.AvoidanceGrounds.Moment.mk date("2013-07-01") 0
    !officialEULanguage "hr" dayBefore ∧ officialEULanguage "hr" firstDay ∧
    officialEULanguage "en" filedAt := by decide

theorem section_eleven_a_suitable_portal_link_must_still_identify_the_register_subject :
    let wrongSheet := { correctNotice with registerLinked := .no, originalSuperseded := .yes, outdatedIndicated := .yes }
    let material := { translationMaterial with registerSheet := "HRA 10" }
    let wrongRequest := AccessRequest.inspect material ⟨.yes,.recorded ["HRA 10"]⟩
    wrongSheet.required.established ∧ wrongSheet.complies.established false ∧
    (english.correspondingAccess wrongRequest).established false := by decide

theorem section_eleven_proved_knowledge_is_not_the_same_as_a_right_to_oppose_the_translation :
    let otherParty := { withKnowledge with knowledge := .proof { known with personId := "Person C" } }
    let differentRegistrant := { withKnowledge with registrantMatchesOriginal := .no }
    withKnowledge.relianceExcluded.established ∧ withKnowledge.translationNotOpposable.established ∧
    otherParty.mayRely.established ∧ differentRegistrant.relianceExcluded.established false := by decide

#print axioms section_eleven_croatian_joins_the_language_list_on_the_accession_date
#print axioms section_eleven_a_suitable_portal_link_must_still_identify_the_register_subject
#print axioms section_eleven_proved_knowledge_is_not_the_same_as_a_right_to_oppose_the_translation

end CommercialRegisterTranslation

section CommercialRegisterFiling

open CommercialRegisterFiling
open CommercialRegisterFiling.Examples

theorem section_twelve_qes_does_not_replace_notarial_authentication_or_document_binding :
    let detached := { videoEvidence filing.item with
      certificate := { certificate filing.item with validDocumentLink := .no } }
    let invalid := { video with publicForm := .videoAuthentication detached }
    ordinarySignature.electronic.established ∧ ordinarySignature.authenticated.established false ∧
    invalid.videoAuthenticated.established false := by decide

theorem section_twelve_notarial_power_certificate_requires_its_own_scope :
    let certificateForOtherPower := { qualifiedAuthority with authorityId := "Vollmacht B" }
    let exceedsMandate := { authorityCertificate with authorisesThisOperation := .no }
    (authorityCertificate.byNotarialCertificate certificateForOtherPower).established false ∧
    (exceedsMandate.byNotarialCertificate qualifiedAuthority).established false := by decide

theorem section_twelve_online_notarial_execution_cannot_be_cured_by_later_filing :
    let futureExecution := { onlineNotarial with notarised := .occurred nextReview.asOf }
    (onlineIn2027.onlineNotarialInstrument beforeExpansion).established false ∧
    (onlineIn2027.onlineNotarialInstrument futureExecution).established false ∧
    (onlineIn2027.onlineNotarialInstrument onlineNotarial).established := by decide

theorem section_twelve_searchable_scans_preserve_the_separate_attestation_requirement :
    let notaryUnconfirmed := { certificate scan.filing.item with officialProofOfCapacity := .unknown }
    let document := { notarisedDocument with electronicCertificate := some notaryUnconfirmed }
    document.formatComplies.established ∧ document.electronicRecordSuffices.established false ∧
    !(document.simpleElectronicCertificateSuffices.established || document.simpleElectronicCertificateSuffices.established false) := by decide

#print axioms section_twelve_qes_does_not_replace_notarial_authentication_or_document_binding
#print axioms section_twelve_notarial_power_certificate_requires_its_own_scope
#print axioms section_twelve_online_notarial_execution_cannot_be_cured_by_later_filing
#print axioms section_twelve_searchable_scans_preserve_the_separate_attestation_requirement

end CommercialRegisterFiling

section DomesticBranchRegistration

open DomesticBranchRegistration
open DomesticBranchRegistration.Examples

theorem section_thirteen_company_seat_controls_even_when_the_head_office_court_differs :
    let wrongSeat := { tradingCompany with headOffice := some mainForum, companySeat := some branchForum }
    let elsewhere := { companyReport with branch := wrongSeat }
    elsewhere.reportable.established ∧ elsewhere.correctCourt.established false ∧
    companyReport.correctCourt.established := by decide

theorem section_thirteen_non_establishment_and_name_defects_are_distinct :
    unlawfulFirm.refuseForObviousNonEstablishment.established false ∧ unlawfulFirm.enter.established false ∧
    evidentNoOffice.refuseForObviousNonEstablishment.established := by decide

theorem section_thirteen_closure_keeps_the_primary_sheet_and_requires_effective_cessation :
    let wrongSheet := { closure with targetSheet := branchForum.registerSheet }
    let noAuthorisedFiling := { closure with report := { closure.report with submittedForOwner := .no } }
    wrongSheet.report.reportable.established ∧ wrongSheet.enter.established false ∧
    noAuthorisedFiling.enter.established false ∧ plannedClosure.enter.established false := by decide

#print axioms section_thirteen_company_seat_controls_even_when_the_head_office_court_differs
#print axioms section_thirteen_non_establishment_and_name_defects_are_distinct
#print axioms section_thirteen_closure_keeps_the_primary_sheet_and_requires_effective_cessation

end DomesticBranchRegistration

section EuropeanBranchRegistration

open EuropeanBranchRegistration
open EuropeanBranchRegistration.Examples

theorem section_thirteen_a_confirmed_receipt_does_not_authorise_recording_incomplete_data :
    let incomplete := { addressEntry with record := recordOpen }
    let badNumber := messageWithField (.registration "1234 B 12" ⟨"FR","","1234 B 12",none⟩)
    reply.complies.established ∧ !(incomplete.required.established || incomplete.required.established false) ∧
    badNumber.required.established false := by decide

theorem section_thirteen_a_earlier_delivery_cannot_perform_the_later_forwarding_duty :
    let earlier := { forwarding with notice := { incoming with received := .occurred registeredAt } }
    let erroneousReply := { reply with forwarding := earlier }
    earlier.required.established ∧ (earlier.atCourt forwardingSource).established false ∧
    erroneousReply.complies.established false := by decide

theorem section_thirteen_a_matching_field_must_still_belong_to_the_correct_branch_message :
    let replacementNotice := { incoming with namedBranch := "Zweigniederlassung B" }
    let fieldForAnotherBranch := { nameEntry with record := { record with forwarding := { forwarding with notice := replacementNotice } } }
    let beforeDirug := BGB.AvoidanceGrounds.Moment.mk date("2022-07-31") 86399
    let old := { forwarding with notice := { incoming with received := .occurred beforeDirug } }
    nameEntry.required.established ∧ fieldForAnotherBranch.required.established false ∧ old.required.established false := by decide

#print axioms section_thirteen_a_confirmed_receipt_does_not_authorise_recording_incomplete_data
#print axioms section_thirteen_a_earlier_delivery_cannot_perform_the_later_forwarding_duty
#print axioms section_thirteen_a_matching_field_must_still_belong_to_the_correct_branch_message

end EuropeanBranchRegistration

section ForeignCompanyBranchRegistration

open ForeignCompanyBranchRegistration
open ForeignCompanyBranchRegistration.Examples

theorem section_thirteen_d_special_company_rules_do_not_remove_the_domestic_venue :
    let capitalCompanyFiling := { companyFiling with branch := limitedLiability }
    let misfiled := { capitalCompanyFiling with actorCourt := "Gericht des ausländischen Sitzes" }
    limitedLiability.specialCapitalCompany.established ∧ limitedRules.applies.established false ∧
    capitalCompanyFiling.venue.established ∧ misfiled.venue.established false := by decide

theorem section_thirteen_d_foreign_law_deviation_has_no_effect_on_the_domestic_address :
    let wrongCountry := { otherCountryAddress with process := { entry with branch := company } }
    deviation.requiresDeviation.established ∧ deviation.process.venue.established ∧
    wrongCountry.locationAndAddress.established false := by decide

theorem section_thirteen_d_a_publication_is_distinct_from_an_establishment_entry :
    let asPublication := { info with process := { entry with operation := .publication } }
    publication.applies.established ∧ publication.process.venue.established false ∧
    asPublication.locationAndAddress.established false := by decide

#print axioms section_thirteen_d_special_company_rules_do_not_remove_the_domestic_venue
#print axioms section_thirteen_d_foreign_law_deviation_has_no_effect_on_the_domestic_address
#print axioms section_thirteen_d_a_publication_is_distinct_from_an_establishment_entry

end ForeignCompanyBranchRegistration

section ForeignCapitalCompanyBranch

open ForeignCapitalCompanyBranch
open ForeignCapitalCompanyBranch.Examples

theorem section_thirteen_e_an_unrelated_publication_cannot_establish_deletion :
    let unrelated := { exposedEarlier with sameDeletionEntry := .no }
    let prematureTime := BGB.AvoidanceGrounds.Moment.mk date("2026-10-13") 3601
    let premature := { exposedEarlier with deletion := .occurred prematureTime }
    exposedEarlier.publishedDeletion.established ∧ unrelated.publishedDeletion.established false ∧
    unrelated.continuesAgainstThirdParty.established ∧ premature.publishedDeletion.established false := by decide

theorem section_thirteen_e_service_routes_depend_on_their_own_registered_addresses :
    representativeService.allowed.established ∧ wrongAgentAddress.allowed.established false ∧
    agentService.allowed.established ∧ wrongRepresentativeAddress.allowed.established false := by decide

theorem section_thirteen_e_a_filing_between_the_two_receipts_can_satisfy_the_rule :
    let between := BGB.AvoidanceGrounds.Moment.mk date("2026-03-16") 4500
    let existing := { existingFiling with receivedApplication := .occurred between }
    let different := { existing with concernsSameChangedFacts := .no }
    existing.requestRequired.established false ∧ different.requestRequired.established ∧
    laterFiling.requestRequired.established := by decide

#print axioms section_thirteen_e_an_unrelated_publication_cannot_establish_deletion
#print axioms section_thirteen_e_service_routes_depend_on_their_own_registered_addresses
#print axioms section_thirteen_e_a_filing_between_the_two_receipts_can_satisfy_the_rule

end ForeignCapitalCompanyBranch

section ForeignStockCompanyBranch

open ForeignStockCompanyBranch
open ForeignStockCompanyBranch.Examples

theorem section_thirteen_f_leap_day_filing_boundary_uses_the_last_day_of_february :
    let leap := BGB.AvoidanceGrounds.Moment.mk date("2024-02-29") 0
    let atEnd := BGB.AvoidanceGrounds.Moment.mk date("2026-02-28") 86399
    let nextDay := BGB.AvoidanceGrounds.Moment.mk date("2026-03-01") 0
    let inside := { filing with homeRegistration := .occurred leap, filingReceived := .occurred atEnd }
    let outside := { inside with filingReceived := .occurred nextDay }
    inside.inFirstTwoYears.established ∧ outside.inFirstTwoYears.established false := by decide

theorem section_thirteen_f_a_central_reference_does_not_replace_certification_or_the_correct_company :
    let anotherCompany := { eu.branch with statutoryBranch := { eu.branch.statutoryBranch with ownerId := "Gesellschaft B" } }
    let wrongChoice := { centralChoice with branch := anotherCompany }
    let wrongRef := { centralReference with choice := wrongChoice }
    let wrong := { deposited with depositAtSelectedRegister := some wrongRef }
    deposited.copyComplies.established ∧ referencedButUncertified.copyComplies.established false ∧
    wrong.copyComplies.established false := by decide

theorem section_thirteen_f_the_assurance_exception_does_not_remove_other_board_filing_conditions :
    let noCopy := { euNewBoard with changeDocumentsAuthentic := .no }
    let newEeaBoard := { euNewBoard with filing := { filing with stock := eea } }
    noCopy.newBoardAssuranceException.established ∧ noCopy.boardChange.established false ∧
    newEeaBoard.newBoardAssuranceException.established ∧ newEeaBoard.boardChange.established := by decide

#print axioms section_thirteen_f_leap_day_filing_boundary_uses_the_last_day_of_february
#print axioms section_thirteen_f_a_central_reference_does_not_replace_certification_or_the_correct_company
#print axioms section_thirteen_f_the_assurance_exception_does_not_remove_other_board_filing_conditions

end ForeignStockCompanyBranch

section ForeignLimitedCompanyBranch

open ForeignLimitedCompanyBranch
open ForeignLimitedCompanyBranch.Examples

theorem section_thirteen_g_the_assurance_exception_does_not_replace_manager_legitimation :
    let euIncomplete := { missingAppointment with filing := filing }
    let eeaIncomplete := { euMissingPowers with filing := eeaFiling }
    euIncomplete.assuranceException.established ∧ euIncomplete.appointmentProof.established false ∧
    eeaIncomplete.assuranceException.established ∧ eeaIncomplete.addressAndPowers.established false := by decide

theorem section_thirteen_g_contribution_deadline_uses_the_matching_home_register_entry :
    let leap := BGB.AvoidanceGrounds.Moment.mk date("2024-02-29") 0
    let atEnd := BGB.AvoidanceGrounds.Moment.mk date("2026-02-28") 86399
    let nextDay := BGB.AvoidanceGrounds.Moment.mk date("2026-03-01") 0
    let timely := { filing with homeRegistration := .occurred leap, filingReceived := .occurred atEnd }
    let wrongRegister := { timely with homeRegisterFactMatchesCompany := .no }
    let late := { timely with filingReceived := .occurred nextDay }
    timely.inFirstTwoYears.established ∧ wrongRegister.inFirstTwoYears.established false ∧
    late.inFirstTwoYears.established false := by decide

theorem section_thirteen_g_proof_of_liquidator_appointment_is_specific_to_person_changes :
    let changeOfPerson := { liquidatorPowersOnly with matter := .laterLiquidatorChange }
    let initialAppointment := { liquidatorPowersOnly with matter := .firstLiquidators, organ := .managers }
    liquidatorPowersOnly.liquidatorChange.established ∧
    changeOfPerson.liquidatorChange.established false ∧ initialAppointment.liquidatorChange.established false := by decide

#print axioms section_thirteen_g_the_assurance_exception_does_not_replace_manager_legitimation
#print axioms section_thirteen_g_contribution_deadline_uses_the_matching_home_register_entry
#print axioms section_thirteen_g_proof_of_liquidator_appointment_is_specific_to_person_changes

end ForeignLimitedCompanyBranch

section DomesticSeatRelocation

open DomesticSeatRelocation
open DomesticSeatRelocation.Examples

theorem section_thirteen_h_a_formal_filing_defect_cannot_be_cured_by_a_valid_substantive_move :
    let prematureNotice := { forwarding with application := formerRepresentative }
    let otherwiseValid := { hearing with notice := prematureNotice }
    formerRepresentative.atPreviousCourt.established ∧ formerRepresentative.formallyValid.established false ∧
    prematureNotice.required.established false ∧ otherwiseValid.permitsEntry.established false := by decide

theorem section_thirteen_h_local_firm_conflicts_reach_other_registers_in_the_same_municipality :
    let sameMunicipality := { establishedCompany with town := "Ortsteil" }
    let localConflict := { hearing with names := { names with comparisons := [sameMunicipality] } }
    let unrelatedRegister := { sameMunicipality with registry := .other }
    let outsideRule := { localConflict with names := { names with comparisons := [unrelatedRegister] } }
    localConflict.permitsEntry.established false ∧ outsideRule.permitsEntry.established := by decide

theorem section_thirteen_h_notice_must_match_the_actual_entry_and_reach_the_old_register_first :
    let sentFromWrongCourt := { returned with sentBy := oldPlace.court }
    let wrongSheet := { oldUpdate with newSheetReferenced := "HRA 555" }
    let notArrived := { oldUpdate with notice := { returned with received := .absent } }
    oldUpdate.complies.established ∧ sentFromWrongCourt.complies.established false ∧
    wrongSheet.complies.established false ∧ notArrived.complies.established false := by decide

#print axioms section_thirteen_h_a_formal_filing_defect_cannot_be_cured_by_a_valid_substantive_move
#print axioms section_thirteen_h_local_firm_conflicts_reach_other_registers_in_the_same_municipality
#print axioms section_thirteen_h_notice_must_match_the_actual_entry_and_reach_the_old_register_first

end DomesticSeatRelocation

section CommercialRegisterCoercion

open CommercialRegisterCoercion
open CommercialRegisterCoercion.Examples

theorem section_fourteen_warning_must_address_the_same_person_and_filing_duty_as_the_order :
    let wrongDuty := { enforcement with orderedAgainstDuty := "Andere Registeranmeldung" }
    let substitutedDebtor := { enforcement with addressedPerson := "Zweiter Geschäftsführer" }
    enforcement.complies.established ∧ wrongDuty.complies.established false ∧
    substitutedDebtor.complies.established false := by decide

theorem section_fourteen_objection_at_deadline_requires_the_objection_route :
    let withoutReductionGrounds := { reduced with circumstancesJustifyReduction := .no }
    (unresolvedObjection.objection.timelyAgainst warning).established ∧
    unresolvedObjection.withoutTimelyObjection.established false ∧
    reduced.afterRejectedObjection.established ∧ withoutReductionGrounds.complies.established false := by decide

theorem section_fourteen_the_ceiling_applies_to_each_order_independently :
    enforcement.complies.established ∧ repeatOrder.complies.established ∧
    secondEnforcement.complies.established ∧ secondTooMuch.complies.established false ∧
    enforcement.imposedCents + secondEnforcement.imposedCents > maximumCents := by decide

#print axioms section_fourteen_warning_must_address_the_same_person_and_filing_duty_as_the_order
#print axioms section_fourteen_objection_at_deadline_requires_the_objection_route
#print axioms section_fourteen_the_ceiling_applies_to_each_order_independently

end CommercialRegisterCoercion

section CommercialRegisterPublicity

open CommercialRegisterPublicity
open CommercialRegisterPublicity.Examples

theorem section_fifteen_another_entries_publication_does_not_remove_negative_publicity :
    let unmatched := { register with entryId := "Andere Eintragung" }
    let absent := { correctDisclosure with register := unmatched }
    correctDisclosure.notOpposable.established false ∧ absent.notOpposable.established := by decide

theorem section_fifteen_the_presumed_midnight_and_proved_later_access_have_distinct_grace_deadlines :
    lastOfGrace.graceApplies.established ∧ firstAfterGrace.graceApplies.established false ∧
    becameAvailableLater.graceApplies.established := by decide

theorem section_fifteen_foreign_branch_information_exclusion_reaches_all_three_publicity_rules :
    omitted.notOpposable.established ∧ omittedButExcluded.notOpposable.established false ∧
    wellAfter.opposable.established ∧ correctButExcluded.opposable.established false ∧
    incorrect.mayInvoke.established ∧ incorrectButExcluded.mayInvoke.established false := by decide

theorem section_fifteen_attribution_and_actual_knowledge_control_independent_conditions :
    let knowinglyInvoked := { attributedError with knewError := .yes }
    attributedError.mayInvoke.established ∧ fabricatedApplication.mayInvoke.established false ∧
    knowinglyInvoked.knowledgeException.established ∧ knowinglyInvoked.mayInvoke.established false := by decide

#print axioms section_fifteen_another_entries_publication_does_not_remove_negative_publicity
#print axioms section_fifteen_the_presumed_midnight_and_proved_later_access_have_distinct_grace_deadlines
#print axioms section_fifteen_foreign_branch_information_exclusion_reaches_all_three_publicity_rules
#print axioms section_fifteen_attribution_and_actual_knowledge_control_independent_conditions

end CommercialRegisterPublicity

section PublicServiceOnCompanies

open PublicServiceOnCompanies
open PublicServiceOnCompanies.Examples

theorem section_fifteen_a_a_reachable_registered_agent_still_blocks_the_special_route :
    let withBoth := { agentReachable with alternativeAddresses := overseasAddress :: agentReachable.alternativeAddresses }
    let publishedAnyway := { notice with application := withBoth }
    overseasReachable.eligible.established ∧ withBoth.eligible.established false ∧
    publishedAnyway.correctlyPublished.established false := by decide

theorem section_fifteen_a_notices_removed_early_do_not_create_service_after_expiry :
    let removedBeforeEnd := { elapsed with removedAt := .occurred beforeExpiry }
    elapsed.correctlyPublished.established ∧ removedBeforeEnd.correctlyPublished.established ∧
    elapsed.deemedReceipt.established ∧ removedBeforeEnd.deemedReceipt.established false := by decide

theorem section_fifteen_a_unverified_jurisdiction_does_not_replace_the_general_service_route :
    let generalRoute := { otherCivilRoute with application := unidentifiedAddress }
    (unidentifiedAddress.venue districtCourt).established false ∧
    (generalRoute.independentPublicRoute .unknownWhereabouts .domicile).established ∧
    generalRoute.independentBailiffReceipt.established := by decide

#print axioms section_fifteen_a_a_reachable_registered_agent_still_blocks_the_special_route
#print axioms section_fifteen_a_notices_removed_early_do_not_create_service_after_expiry
#print axioms section_fifteen_a_unverified_jurisdiction_does_not_replace_the_general_service_route

end PublicServiceOnCompanies

section RegistrationByJudgment

open RegistrationByJudgment
open RegistrationByJudgment.Examples

theorem section_sixteen_the_reversed_title_still_explains_the_prior_entry :
    (revokedEntry.application.sufficesAt entryDate).established ∧
    revokedEntry.application.suffices.established false ∧
    correction.recordRequired.established ∧ originalNoteOmitted.recordRequired.established := by decide

theorem section_sixteen_only_the_missing_participation_is_replaced :
    let laterApplication := { application with applications := [filing "B" filingDate, filing "C" requestDate] }
    let duplicate := { application with applications := [filing "B" filingDate, filing "B" filingDate] }
    (laterApplication.substitutionAt entryDate).established ∧
    (laterApplication.sufficesAt entryDate).established false ∧ (duplicate.sufficesAt entryDate).established false := by decide

theorem section_sixteen_an_objection_cannot_expand_the_judgments_holding :
    let unrelatedTitle := { objection with judgment := { objection.judgment with subjectId := "Andere Gesellschaft" } }
    let noProhibition := { objection with judgment := { objection.judgment with content := .requiresParticipation } }
    objection.barsRegistration.established ∧ unrelatedTitle.barsRegistration.established false ∧
    noProhibition.barsRegistration.established false := by decide

#print axioms section_sixteen_the_reversed_title_still_explains_the_prior_entry
#print axioms section_sixteen_only_the_missing_participation_is_replaced
#print axioms section_sixteen_an_objection_cannot_expand_the_judgments_holding

end RegistrationByJudgment

end GermanLegalLean.HGB.Verification
