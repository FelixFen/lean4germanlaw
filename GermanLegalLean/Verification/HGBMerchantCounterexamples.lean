import GermanLegalLean.Statutes.HGB.PublicTradeRestrictions
import GermanLegalLean.Statutes.HGB.RegisteredFirmReliance

namespace GermanLegalLean.HGB.Verification

open RegisteredMerchant.Examples (registered entry application)

theorem section_one_status_does_not_depend_on_the_register_file :
    let a : RegisteredMerchant.Assessment := {
      operation := CommercialBusiness.Examples.establishedTrade
      register := .absent .yes }
    a.merchant.established ∧ a.commercialBusiness.established false := by decide

theorem section_two_preserves_entry_before_later_deletion_and_checks_application_time :
    let laterDeletion : RegisteredMerchant.Assessment :=
      { registered with register := .recorded { entry with deleted := .occurred ⟨date("2026-12-11"),0⟩ } }
    let applicationBeforeEntry : RegisteredMerchant.Assessment :=
      { registered with application := some { application with filed := .occurred ⟨date("2026-09-11"),0⟩ } }
    laterDeletion.commercialBusiness.established ∧
    applicationBeforeEntry.deletionAvailable.established false := by decide

theorem section_three_distinguishes_historical_entry_from_current_eligibility :
    let smaller := AgriculturalMerchants.Examples.downsizedFarm
    let routeUnresolved := { smaller with registeredUnderAgriculturalRoute := .unknown }
    smaller.registrationAvailable.established false ∧ smaller.generalDeletionRulesApply.established ∧
    !routeUnresolved.generalDeletionRulesApply.established ∧
    !routeUnresolved.generalDeletionRulesApply.established false := by decide

theorem section_five_does_not_apply_before_the_person_invokes_the_entry :
    let a := RegisteredFirmReliance.Examples.relied
    let invocation := RegisteredFirmReliance.Examples.invocation
    let later := { a with reliance := some { invocation with invokedAt := .occurred ⟨date("2026-12-11"),0⟩ } }
    a.denialPrecluded.established ∧ later.denialPrecluded.established false := by decide

theorem section_six_does_not_use_the_state_of_actual_trade_for_a_formkaufmann :
    let a := CommercialCompanies.Examples.qualified
    let operation := { a.operation with operatesTrade := .no, requiresCommercialOrganisation := .unknown }
    let inactive := { a with operation := operation }
    inactive.companyRules.established ∧ inactive.statutoryRightsAndDuties.established ∧
    operation.merchant.established false := by decide

theorem section_seven_requires_an_independent_merchant_basis :
    let a := PublicTradeRestrictions.Examples.conditional
    let operation := CommercialBusiness.Examples.establishedTrade
    let labeled := { a with basis := .otherStatutoryBasis operation "Bezeugte Rechtsgrundlage" .yes }
    let unidentified := { a with basis := .otherStatutoryBasis operation "" .yes }
    let unknown := { a with basis := .otherStatutoryBasis operation "Bezeugte Rechtsgrundlage" .unknown }
    labeled.merchantRulesRemainApplicable.established ∧ unidentified.merchantRulesRemainApplicable.established false ∧
    !unknown.merchantRulesRemainApplicable.established ∧ !unknown.merchantRulesRemainApplicable.established false := by decide

#print axioms section_one_status_does_not_depend_on_the_register_file
#print axioms section_two_preserves_entry_before_later_deletion_and_checks_application_time
#print axioms section_three_distinguishes_historical_entry_from_current_eligibility
#print axioms section_five_does_not_apply_before_the_person_invokes_the_entry
#print axioms section_six_does_not_use_the_state_of_actual_trade_for_a_formkaufmann
#print axioms section_seven_requires_an_independent_merchant_basis

end GermanLegalLean.HGB.Verification
