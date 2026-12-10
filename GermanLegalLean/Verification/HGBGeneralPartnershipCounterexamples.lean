import GermanLegalLean.Statutes.HGB.GeneralPartnershipCases
import GermanLegalLean.Statutes.HGB.GeneralPartnershipRegistrationCases
import GermanLegalLean.Statutes.HGB.OptionalPartnershipRegistrationCases
import GermanLegalLean.Statutes.HGB.PartnershipContractFreedomCases
import GermanLegalLean.Statutes.HGB.PartnershipResolutionsCases
import GermanLegalLean.Statutes.HGB.PartnershipResolutionDefectsCases
import GermanLegalLean.Statutes.HGB.PartnershipChallengeStandingCases
import GermanLegalLean.Statutes.HGB.PartnershipChallengeDeadlineCases
import GermanLegalLean.Statutes.HGB.PartnershipChallengeProcedureCases
import GermanLegalLean.Statutes.HGB.PartnershipNullityProcedureCases
import GermanLegalLean.Statutes.HGB.PartnershipCombinedDeclarationCases
import GermanLegalLean.Statutes.HGB.PartnershipManagementCases
import GermanLegalLean.Statutes.HGB.PartnershipCompetitionCases
import GermanLegalLean.Statutes.HGB.PartnershipCompetitionRemediesCases
import GermanLegalLean.Statutes.HGB.PartnershipInterestCases
import GermanLegalLean.Statutes.HGB.PartnershipAnnualAccountsCases
import GermanLegalLean.Statutes.HGB.PartnershipAccountsApprovalCases
import GermanLegalLean.Statutes.HGB.PartnershipProfitPayoutCases

namespace GermanLegalLean.HGB.Verification

open GeneralPartnership.Examples

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem section_one_hundred_five_unlimited_partner_liability_is_distinct_from_legal_form :
    corporatePartner.byCommercialPurpose.established ∧ limitedPartner.byCommercialPurpose.established false := by decide

theorem section_one_hundred_five_early_activity_cannot_replace_constitutive_registration :
    activeBeforeEntry.legalCapacity.established ∧ withoutEveryone.legalCapacity.established false ∧
    smallWithoutEntry.legalCapacity.established false ∧ smallWithEntry.legalCapacity.established := by decide

theorem section_one_hundred_five_bgb_rules_are_supplementary_and_applied_by_analogy :
    (supplemental.applies ohg).established ∧ (specialHgb.applies ohg).established false ∧
    (incompatible.applies ohg).established false := by decide

#print axioms section_one_hundred_five_unlimited_partner_liability_is_distinct_from_legal_form
#print axioms section_one_hundred_five_early_activity_cannot_replace_constitutive_registration
#print axioms section_one_hundred_five_bgb_rules_are_supplementary_and_applied_by_analogy

section Registration

open GeneralPartnershipRegistration.Examples

theorem section_one_hundred_six_referral_and_complete_data_are_independent_requirements :
    (transferred.readyInOrdinaryCase transferReview).established ∧
    (withoutReferral.readyInOrdinaryCase transferReview).established false ∧
    (incompleteStatus.referral transferReview).established ∧
    (incompleteStatus.readyInOrdinaryCase transferReview).established false := by decide

theorem section_one_hundred_six_finality_controls_refusal_notification :
    (refusalNotice.satisfies refusal transferred transferReview).established ∧
    (refusalNotice.satisfies notFinal transferred transferReview).established false := by decide

theorem section_one_hundred_six_company_alone_files_address_change_only :
    (addressFiling.byRequiredParticipants direct).established ∧
    (mixedFiling.byRequiredParticipants direct).established false ∧
    (mixedAll.byRequiredParticipants direct).established := by decide

#print axioms section_one_hundred_six_referral_and_complete_data_are_independent_requirements
#print axioms section_one_hundred_six_finality_controls_refusal_notification
#print axioms section_one_hundred_six_company_alone_files_address_change_only

end Registration

section OptionalRegistration

open OptionalPartnershipRegistration.Examples

theorem section_one_hundred_seven_optional_entry_differs_from_qualified_professional_status :
    professionalBeforeEntry.mayElectRegistration.established ∧ professionalBeforeEntry.ohgByProfession.established false ∧
    profession.ohgByProfession.established ∧ barredProfession.ohgByProfession.established false := by decide

theorem section_one_hundred_seven_trade_at_exit_can_prevent_status_change :
    exit.originMayRecord.established ∧ tradeGrew.originMayRecord.established false ∧
    deletion.originMayRecord.established false := by decide

theorem section_one_hundred_seven_later_register_entry_requires_conditional_notation :
    (exit.conditionNotationComplies civilEntry .yes).established ∧
    (exit.conditionNotationComplies civilEntry .no).established false := by decide

#print axioms section_one_hundred_seven_optional_entry_differs_from_qualified_professional_status
#print axioms section_one_hundred_seven_trade_at_exit_can_prevent_status_change
#print axioms section_one_hundred_seven_later_register_entry_requires_conditional_notation

end OptionalRegistration

section ContractFreedom

open PartnershipContractFreedom.Examples

theorem section_one_hundred_eight_agreement_is_limited_by_scope_and_mandatory_law :
    (management.appliesUnder108 company).established ∧
    (shortChallengePeriod.appliesUnder108 company).established false ∧
    (outsideTitle.appliesUnder108 company).established false := by decide

theorem section_one_hundred_eight_unclear_limit_cannot_settle_priority :
    !((legalLimitOpen.appliesUnder108 company).established || (legalLimitOpen.appliesUnder108 company).established false) := by decide

#print axioms section_one_hundred_eight_agreement_is_limited_by_scope_and_mandatory_law
#print axioms section_one_hundred_eight_unclear_limit_cannot_settle_priority

end ContractFreedom

section Resolutions

open PartnershipResolutions.Examples

theorem section_one_hundred_nine_timely_invitation_needs_purpose_as_well_as_delivery :
    regular.purposeAndReasonableNotice.established ∧ missingPurpose.invitedAllOthers.established ∧
    missingPurpose.purposeAndReasonableNotice.established false := by decide

theorem section_one_hundred_nine_quorum_is_not_a_vote_count :
    majority.majorityQuorum.established ∧ majority.unanimousConsent.established false ∧
    noQuorum.majorityQuorum.established false := by decide

theorem section_one_hundred_nine_circulation_needs_valid_departing_agreement :
    authorisedCirculation.permittedForm.established ∧ circulation.permittedForm.established false := by decide

#print axioms section_one_hundred_nine_timely_invitation_needs_purpose_as_well_as_delivery
#print axioms section_one_hundred_nine_quorum_is_not_a_vote_count
#print axioms section_one_hundred_nine_circulation_needs_valid_departing_agreement

end Resolutions

section ResolutionDefects

open PartnershipResolutionDefects.Examples

theorem section_one_hundred_ten_defect_in_procedure_differs_from_mandatory_content_violation :
    challengeable.canBeChallenged.established ∧ challengeable.nullByContent.established false ∧
    mandatoryDespiteOtherRegime.nullByContent.established := by decide

theorem section_one_hundred_ten_annulment_requires_final_judgment_for_same_resolution :
    annulled.nullFromAdoption.established ∧ nonfinal.nullByJudgment.established false ∧
    otherJudgment.nullByJudgment.established false := by decide

theorem section_one_hundred_ten_inherent_nullity_is_relevant_without_separate_action :
    (void.nullityCanBeRaisedOutsideDeclaratoryAction .yes).established ∧
    (challengeable.nullityCanBeRaisedOutsideDeclaratoryAction .yes).established false := by decide

#print axioms section_one_hundred_ten_defect_in_procedure_differs_from_mandatory_content_violation
#print axioms section_one_hundred_ten_annulment_requires_final_judgment_for_same_resolution
#print axioms section_one_hundred_ten_inherent_nullity_is_relevant_without_separate_action

end ResolutionDefects

section ChallengeStanding

open PartnershipChallengeStanding.Examples

theorem section_one_hundred_eleven_postadoption_admission_requires_succession :
    laterAdmission.currentPartnerMayChallenge.established false ∧ successor.currentPartnerMayChallenge.established ∧
    wrongCompany.currentPartnerMayChallenge.established false := by decide

theorem section_one_hundred_eleven_former_partner_has_separate_legitimate_interest :
    former.currentPartnerMayChallenge.established false ∧ former.entitledToProceed.established ∧
    formerNoInterest.entitledToProceed.established false ∧ leftBeforeVote.entitledToProceed.established false := by decide

#print axioms section_one_hundred_eleven_postadoption_admission_requires_succession
#print axioms section_one_hundred_eleven_former_partner_has_separate_legitimate_interest

end ChallengeStanding

section ChallengeDeadline

open PartnershipChallengeDeadline.Examples

theorem section_one_hundred_twelve_announcement_day_can_change_outcome :
    review.timely.established ∧ strict.timely.established false ∧
    !(unresolved.timely.established || unresolved.timely.established false) := by decide

theorem section_one_hundred_twelve_ineffective_short_clause_preserves_statutory_deadline :
    shortAgreement.shortAgreementInvalid.established ∧ shortAgreement.timely.established ∧
    oneMonth.shortAgreementInvalid.established false ∧ oneMonth.timely.established false := by decide

theorem section_one_hundred_twelve_settlement_floor_needs_qualified_and_timely_negotiation :
    floorCase.timely.established ∧ correctFloorEnd floorCase ∧
    withWrongNegotiation.timely.established false ∧ expiredBeforeNegotiations negotiationsAfterExpiry := by decide

#print axioms section_one_hundred_twelve_announcement_day_can_change_outcome
#print axioms section_one_hundred_twelve_ineffective_short_clause_preserves_statutory_deadline
#print axioms section_one_hundred_twelve_settlement_floor_needs_qualified_and_timely_negotiation

end ChallengeDeadline

section ChallengeProcedure

open PartnershipChallengeProcedure.Examples

theorem section_one_hundred_thirteen_company_remains_defendant_despite_unusual_representation :
    proceeding.correctDefendant.established ∧ proceeding.representedByOtherPartners.established ∧
    incompleteRepresentation.correctDefendant.established ∧ incompleteRepresentation.representedByOtherPartners.established false ∧
    wrongDefendant.correctDefendant.established false := by decide

theorem section_one_hundred_thirteen_late_notice_still_requires_truthful_court_report :
    (proceeding.allOtherPartnersInformed lateNotices).established false ∧
    (report.complies proceeding lateNotices).established ∧ (earlyReport.complies proceeding notices).established false := by decide

theorem section_one_hundred_thirteen_binding_effect_excludes_dismissal_and_nonfinal_annulment :
    (finalEffect.bindsPartner proceeding).established ∧ (dismissedEffect.bindsPartner proceeding).established false ∧
    (nonfinalEffect.bindsPartner proceeding).established false := by decide

#print axioms section_one_hundred_thirteen_company_remains_defendant_despite_unusual_representation
#print axioms section_one_hundred_thirteen_late_notice_still_requires_truthful_court_report
#print axioms section_one_hundred_thirteen_binding_effect_excludes_dismissal_and_nonfinal_annulment

end ChallengeProcedure

section NullityProcedure

open PartnershipNullityProcedure.Examples

theorem section_one_hundred_fourteen_deadline_does_not_transfer_but_standing_does :
    afterChallengeDeadline.canProceedUnderCorrespondingRules.established ∧
    contrastingChallenge.timely.established false ∧ noInterest.standing.established false := by decide

theorem section_one_hundred_fourteen_joinder_requires_same_dispute_not_same_kind_of_action :
    (mixedProceedings.complies claim).established ∧
    (twoNullityActions.complies claim).established ∧ (twoDifferentResolutions.required claim).established false := by decide

theorem section_one_hundred_fourteen_declaration_must_be_final_and_resolve_same_resolution :
    (judgment.bindsPartner claim).established ∧ (wrongJudgment.bindsPartner claim).established false ∧
    (pendingJudgment.bindsPartner claim).established false := by decide

#print axioms section_one_hundred_fourteen_deadline_does_not_transfer_but_standing_does
#print axioms section_one_hundred_fourteen_joinder_requires_same_dispute_not_same_kind_of_action
#print axioms section_one_hundred_fourteen_declaration_must_be_final_and_resolve_same_resolution

end NullityProcedure

section CombinedDeclaration

open PartnershipCombinedDeclaration.Examples

theorem section_one_hundred_fifteen_proposal_requires_both_requests_and_identical_content :
    review.mayJoin.established ∧ noDeclaration.mayJoin.established false ∧
    isolatedDeclaration.mayJoin.established false ∧ differentOutcome.mayJoin.established false := by decide

theorem section_one_hundred_fifteen_corresponding_application_retains_deadline_and_venue :
    review.canProceedUnderCorrespondingRules.established ∧
    late.canProceedUnderCorrespondingRules.established false ∧ wrongCourt.canProceedUnderCorrespondingRules.established false := by decide

#print axioms section_one_hundred_fifteen_proposal_requires_both_requests_and_identical_content
#print axioms section_one_hundred_fifteen_corresponding_application_retains_deadline_and_venue

end CombinedDeclaration

section Management

open PartnershipManagement.Examples

theorem section_one_hundred_sixteen_joint_managers_cannot_supply_extraordinary_resolution_alone :
    (extraordinary.jointOfficeAllows joint).established ∧
    (extraordinary.extraordinaryAuthorized joint).established false ∧
    (extraordinaryThree.extraordinaryAuthorized joint).established := by decide

theorem section_one_hundred_sixteen_procuration_revocation_does_not_need_grant_unanimity :
    (declined.mayGrantProcuration byLaw).established false ∧
    (declined.mayRevokeProcuration byLaw).established ∧
    (declined.mayRevokeProcuration unassignedRevoke).established false := by decide

theorem section_one_hundred_sixteen_effective_resignation_can_still_trigger_damages :
    (illTimed.effective byLaw).established ∧ (illTimed.owesDamages byLaw).established ∧
    (urgentResignation.owesDamages byLaw).established false := by decide

#print axioms section_one_hundred_sixteen_joint_managers_cannot_supply_extraordinary_resolution_alone
#print axioms section_one_hundred_sixteen_procuration_revocation_does_not_need_grant_unanimity
#print axioms section_one_hundred_sixteen_effective_resignation_can_still_trigger_damages

end Management

section Competition

open PartnershipCompetition.Examples

theorem section_one_hundred_seventeen_consent_applies_only_to_the_relevant_activity :
    (deals.prohibited agreedDeals).established false ∧ (deals.prohibited lateConsent).established ∧
    (newParticipation.prohibited agreedDeals).established := by decide

theorem section_one_hundred_seventeen_founders_knowledge_needs_same_existing_participation :
    (knownParticipation.deemedConsent situation).established ∧
    (changedStake.deemedConsent situation).established false ∧
    (abandoned.deemedConsent situation).established false := by decide

#print axioms section_one_hundred_seventeen_consent_applies_only_to_the_relevant_activity
#print axioms section_one_hundred_seventeen_founders_knowledge_needs_same_existing_participation

end Competition

section CompetitionRemedies

open PartnershipCompetitionRemedies.Examples

theorem section_one_hundred_eighteen_election_controls_remedy_for_each_kind_of_transaction :
    harmed.damages.established ∧ harmed.entry.established false ∧
    own.entry.established ∧ other.turnOver.established ∧ otherReceivable.assign.established := by decide

theorem section_one_hundred_eighteen_collective_decision_and_limitation_are_distinct :
    (decision.supportsAssertion harmed).established ∧
    (decisionByAll.supportsAssertion harmed).established false ∧
    (limits.shortExpired harmed).established := by decide

theorem section_one_hundred_eighteen_suspension_does_not_remove_other_partnership_rights :
    (paused.shortExpired afterRelativeDay).established false ∧
    (further.expulsionUnaffected afterRelativeDay).established ∧
    (noDissolution.dissolutionUnaffected afterRelativeDay).established false := by decide

#print axioms section_one_hundred_eighteen_election_controls_remedy_for_each_kind_of_transaction
#print axioms section_one_hundred_eighteen_collective_decision_and_limitation_are_distinct
#print axioms section_one_hundred_eighteen_suspension_does_not_remove_other_partnership_rights

end CompetitionRemedies

section PartnershipInterest

open PartnershipInterest.Examples

theorem section_one_hundred_nineteen_same_principal_has_different_interest_start_events :
    contribution.interestStart context = some (date("2026-03-20")) ∧
    receipts.interestStart context = some (date("2026-03-20")) ∧
    selfWithdrawal.interestStart context = some (date("2026-03-22")) ∧
    onTime.interestStart context = none := by decide

theorem section_one_hundred_nineteen_interest_does_not_replace_proven_extra_loss :
    (contribution.owesInterest context).established ∧ (contribution.furtherDamages context).established ∧
    (noAdditionalLoss.owesInterest context).established ∧ (noAdditionalLoss.furtherDamages context).established false := by decide

#print axioms section_one_hundred_nineteen_same_principal_has_different_interest_start_events
#print axioms section_one_hundred_nineteen_interest_does_not_replace_proven_extra_loss

end PartnershipInterest

section AnnualAccounts

open PartnershipAnnualAccounts.Examples

theorem section_one_hundred_twenty_agreed_shares_precede_contributions_and_equal_distribution :
    profit.shareCents governance year shares manager = some 7500 ∧
    profit.shareCents governance year contributionRatio manager = some 2000 ∧
    profit.shareCents governance year equal manager = some 5000 ∧
    profit.shareCents governance year unclear manager = none := by decide

theorem section_one_hundred_twenty_loss_decreases_capital_even_below_zero :
    account.afterAllocation loss governance year shares = some (-14500) ∧
    (account.adjustsInDirection loss governance year shares false).established ∧
    (account.adjustsInDirection zero governance year shares false).established false := by decide

#print axioms section_one_hundred_twenty_agreed_shares_precede_contributions_and_equal_distribution
#print axioms section_one_hundred_twenty_loss_decreases_capital_even_below_zero

end AnnualAccounts

section AccountsApproval

open PartnershipAccountsApproval.Examples

theorem section_one_hundred_twenty_one_quorum_alone_does_not_approve_annual_accounts :
    majority.meetsVotingRule.established ∧ majorityFails.meeting.majorityQuorum.established ∧
    majorityFails.meetsVotingRule.established false := by decide

theorem section_one_hundred_twenty_one_preparation_and_binding_approval_are_distinct :
    managerOnly.matchesPreparedAccounts.established ∧ managerOnly.bindsCompanyInternally.established false ∧
    pendingChallenge.bindsCompanyInternally.established ∧ annulled.bindsCompanyInternally.established false := by decide

#print axioms section_one_hundred_twenty_one_quorum_alone_does_not_approve_annual_accounts
#print axioms section_one_hundred_twenty_one_preparation_and_binding_approval_are_distinct

end AccountsApproval

section ProfitPayout

open PartnershipProfitPayout.Examples

theorem section_one_hundred_twenty_two_claim_and_maturity_depend_on_distinct_events :
    noDemand.accrues.established ∧ noDemand.due.established false ∧
    claim.due.established ∧ noApproval.accrues.established false := by decide

theorem section_one_hundred_twenty_two_only_due_contribution_restricts_the_same_harm_capped_amount :
    notDue.payableCents = some 7500 ∧ withholding.payableCents = some 6000 ∧
    combinedLimits.payableCents = some 4000 ∧ largerDueWithinLimits.payableCents = some 2500 := by decide

#print axioms section_one_hundred_twenty_two_claim_and_maturity_depend_on_distinct_events
#print axioms section_one_hundred_twenty_two_only_due_contribution_restricts_the_same_harm_capped_amount

end ProfitPayout

end GermanLegalLean.HGB.Verification
