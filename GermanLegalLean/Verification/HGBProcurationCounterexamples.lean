import GermanLegalLean.Statutes.HGB.ProcurationGrantCases
import GermanLegalLean.Statutes.HGB.ProcurationScopeCases
import GermanLegalLean.Statutes.HGB.ProcurationLimitsCases
import GermanLegalLean.Statutes.HGB.ProcuristSigningCases
import GermanLegalLean.Statutes.HGB.ProcurationLifecycleCases
import GermanLegalLean.Statutes.HGB.ProcurationRegistrationCases
import GermanLegalLean.Statutes.HGB.CommercialAuthorityCases
import GermanLegalLean.Statutes.HGB.FieldCommercialAuthorityCases
import GermanLegalLean.Statutes.HGB.ShopAuthorityCases
import GermanLegalLean.Statutes.HGB.CommercialAgentSigningCases
import GermanLegalLean.Statutes.HGB.CommercialAuthorityTransferCases

namespace GermanLegalLean.HGB.Verification

open ProcurationGrant
open ProcurationGrant.Examples

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem section_forty_eight_registration_alone_does_not_grant_procuration :
    direct.effective.established ∧ registrationOnly.effective.established false := by decide

theorem section_forty_eight_a_procurist_cannot_grant_procuration_merely_as_procurist :
    statutory.effective.established ∧ byProcurist.effective.established false := by decide

theorem section_forty_eight_collective_grant_does_not_establish_individual_procuration :
    collective.collectivelyGranted.established ∧
    (collective.appointsIndividually "Eva Brandt").established false := by decide

#print axioms section_forty_eight_registration_alone_does_not_grant_procuration
#print axioms section_forty_eight_a_procurist_cannot_grant_procuration_merely_as_procurist
#print axioms section_forty_eight_collective_grant_does_not_establish_individual_procuration

section ProcurationScope

open ProcurationScope
open ProcurationScope.Examples

theorem section_forty_nine_purchase_and_encumbrance_have_distinct_authority_requirements :
    ordinaryPurchase.authorised.established ∧ mortgage.authorised.established false ∧
    generalLandGrant.authorised.established := by decide

theorem section_forty_nine_a_grant_for_another_plot_does_not_authorise_this_sale :
    authorisedSale.authorised.established ∧ wrongPlot.authorised.established false := by decide

theorem section_forty_nine_third_party_plot_outcome_depends_on_governing_interpretation :
    thirdPartyLand.authorised.established false ∧ thirdPartyAlternative.authorised.established ∧
    unidentifiedPlot.authorised.established false := by decide

#print axioms section_forty_nine_purchase_and_encumbrance_have_distinct_authority_requirements
#print axioms section_forty_nine_a_grant_for_another_plot_does_not_authorise_this_sale
#print axioms section_forty_nine_third_party_plot_outcome_depends_on_governing_interpretation

end ProcurationScope

section ProcurationLimits

open ProcurationLimits.Examples

theorem section_fifty_internal_value_limit_cannot_replace_special_land_authority :
    (instructed .circumstances).externalAuthority.established ∧
    unauthorisedLand.externalAuthority.established false := by decide

theorem section_fifty_branch_identity_changes_the_result_only_if_firm_is_distinct :
    outside.externalAuthority.established false ∧ inside.externalAuthority.established ∧
    sameFirm.externalAuthority.established := by decide

theorem section_fifty_collusion_keeps_the_internal_limit_ineffective_but_bars_binding :
    collusive.ineffectiveAgainstThirdParty.established ∧ collusive.bindsPrincipal.established false := by decide

#print axioms section_fifty_internal_value_limit_cannot_replace_special_land_authority
#print axioms section_fifty_branch_identity_changes_the_result_only_if_firm_is_distinct
#print axioms section_fifty_collusion_keeps_the_internal_limit_ineffective_but_bars_binding

end ProcurationLimits

section ProcuristSigning

open ProcuristSigning.Examples

theorem section_fifty_one_omission_of_indicator_alone_does_not_defeat_representation :
    noSuffix.properlySigned.established false ∧ noSuffix.bindingDespiteSignatureDefect.established := by decide

theorem section_fifty_one_indicator_cannot_replace_missing_joint_authority :
    collective.properlySigned.established ∧ missingCoSigner.properlySigned.established false ∧
    missingCoSigner.bindingDespiteSignatureDefect.established false := by decide

#print axioms section_fifty_one_omission_of_indicator_alone_does_not_defeat_representation
#print axioms section_fifty_one_indicator_cannot_replace_missing_joint_authority

end ProcuristSigning

section ProcurationLifecycle

open ProcurationLifecycle.Examples

theorem section_fifty_two_remuneration_depends_on_contract_even_after_effective_revocation :
    noRemuneration.effectivelyRevoked.established ∧ noRemuneration.remunerationUnaffected.established false ∧
    despiteContract.remunerationUnaffected.established := by decide

theorem section_fifty_two_distinguishes_death_from_effective_revocation :
    holderDied.survivesHolderDeath.established ∧ noticeBeforeDeath.effectivelyRevoked.established ∧
    revokedByHeir.extinguished.established ∧ outsiderAfterDeath.extinguished.established false := by decide

theorem section_fifty_two_transfer_requires_procuration_at_attempt :
    (transfer.transferBarred active).established ∧ (transfer.transferBarred revoked).established false := by decide

#print axioms section_fifty_two_remuneration_depends_on_contract_even_after_effective_revocation
#print axioms section_fifty_two_distinguishes_death_from_effective_revocation
#print axioms section_fifty_two_transfer_requires_procuration_at_attempt

end ProcurationLifecycle

section ProcurationRegistration

open ProcurationRegistration.Examples

theorem section_fifty_three_valid_grant_does_not_depend_on_valid_filing :
    active.grantDuty.established ∧ (paper.reportsGrant active).established false ∧
    (byRepresentative.reportsGrant active).established ∧ (wrongHolder.reportsGrant active).established false := by decide

theorem section_fifty_three_collective_form_cannot_be_omitted_from_filing :
    collective.collectiveDuty.established ∧ (grantApplication.reportsCollectiveGrant collective).established false ∧
    (collectiveApplication.reportsCollectiveGrant collective).established := by decide

theorem section_fifty_three_filing_and_opposability_are_distinct_from_extinction :
    extinct.extinctionDuty.established ∧ (unsigned.reportsExtinction extinct).established false ∧
    (goodFaith.protected extinct).established ∧ (knew.protected extinct).established false := by decide

#print axioms section_fifty_three_valid_grant_does_not_depend_on_valid_filing
#print axioms section_fifty_three_collective_form_cannot_be_omitted_from_filing
#print axioms section_fifty_three_filing_and_opposability_are_distinct_from_extinction

end ProcurationRegistration

section CommercialAuthority

open CommercialAuthority.Examples

theorem section_fifty_four_transaction_type_and_ordinary_incidents_limit_authority :
    incidentalInKind.ordinaryExtent.established ∧ unrelatedMandate.ordinaryExtent.established false ∧
    incidentalToSingle.ordinaryExtent.established ∧ anotherSingle.ordinaryExtent.established false := by decide

theorem section_fifty_four_ordinary_transaction_cannot_replace_special_grant :
    loan.ordinaryExtent.established ∧ loan.authorisedTowardsThirdParty.established false ∧
    authorisedLoan.authorisedTowardsThirdParty.established ∧
    unlistedBorrowing.authorisedTowardsThirdParty.established false := by decide

theorem section_fifty_four_hidden_limit_does_not_bind_diligent_third_party :
    hiddenLimit.authorisedTowardsThirdParty.established ∧ chargeableLimit.authorisedTowardsThirdParty.established false ∧
    unrelatedLimit.authorisedTowardsThirdParty.established := by decide

#print axioms section_fifty_four_transaction_type_and_ordinary_incidents_limit_authority
#print axioms section_fifty_four_ordinary_transaction_cannot_replace_special_grant
#print axioms section_fifty_four_hidden_limit_does_not_bind_diligent_third_party

end CommercialAuthority

section FieldCommercialAuthority

open FieldCommercialAuthority.Examples

theorem section_fifty_five_closing_power_does_not_extend_existing_payment_period :
    paymentPeriod.closingPowerInsufficient.established ∧ paymentPeriod.mayAmend.established false ∧
    authorisedExtension.mayAmend.established := by decide

theorem section_fifty_five_defect_reception_does_not_imply_collection_power :
    goods.mayReceiveNotice.established ∧ collection.mayCollect.established false ∧
    authorisedCollection.mayCollect.established := by decide

theorem section_fifty_five_evidence_right_belongs_to_principal :
    preservation.mayPreserveEvidence.established ∧ noRight.mayPreserveEvidence.established false ∧
    someoneElsesContract.mayReceiveNotice.established false := by decide

#print axioms section_fifty_five_closing_power_does_not_extend_existing_payment_period
#print axioms section_fifty_five_defect_reception_does_not_imply_collection_power
#print axioms section_fifty_five_evidence_right_belongs_to_principal

end FieldCommercialAuthority

section ShopAuthority

open ShopAuthority.Examples

theorem section_fifty_six_shop_appearance_requires_owner_assent_and_usual_transaction :
    shop.apparentSaleAuthority.established ∧ withoutOwnerKnowledge.apparentSaleAuthority.established false ∧
    atypicalSale.apparentSaleAuthority.established false := by decide

theorem section_fifty_six_hidden_cash_limit_differs_from_visible_cashier_notice :
    hiddenLimit.apparentReceiptAuthority.established ∧ obviousCashierNotice.apparentReceiptAuthority.established false := by decide

#print axioms section_fifty_six_shop_appearance_requires_owner_assent_and_usual_transaction
#print axioms section_fifty_six_hidden_cash_limit_differs_from_visible_cashier_notice

end ShopAuthority

section CommercialAgentSigning

open CommercialAgentSigning.Examples

theorem section_fifty_seven_procuration_indicator_invalidates_proper_signing_only :
    bothIndicators.properlySigned.established false ∧ bothIndicators.attributableDespiteSigningDefect.established ∧
    noAuthority.attributableDespiteSigningDefect.established false := by decide

theorem section_fifty_seven_ordinary_indicator_is_required_even_without_procuration_indicator :
    plain.omitsProcurationIndicator.established ∧ plain.identifiesOrdinaryAuthority.established false ∧
    inVollmacht.properlySigned.established := by decide

#print axioms section_fifty_seven_procuration_indicator_invalidates_proper_signing_only
#print axioms section_fifty_seven_ordinary_indicator_is_required_even_without_procuration_indicator

end CommercialAgentSigning

section CommercialAuthorityTransfer

open CommercialAuthorityTransfer.Examples

theorem section_fifty_eight_holder_consent_is_specific_to_assignment :
    approved.canTransfer.established ∧ otherTransfer.canTransfer.established false ∧
    noHolderConsent.barredForLackOfConsent.established := by decide

theorem section_fifty_eight_later_approval_requires_underlying_authority :
    pending.canTransfer.established false ∧ ratified.canTransfer.established ∧ notAuthorised.canTransfer.established false := by decide

#print axioms section_fifty_eight_holder_consent_is_specific_to_assignment
#print axioms section_fifty_eight_later_approval_requires_underlying_authority

end CommercialAuthorityTransfer

end GermanLegalLean.HGB.Verification
