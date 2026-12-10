import GermanLegalLean.Statutes.HGB.CommercialSecurityFormCases

namespace GermanLegalLean.HGB.Verification

open CommercialSecurityForm.Examples

set_option maxHeartbeats 600000

theorem section_350_abstract_acknowledgement_waiver_does_not_satisfy_another_form :
    ({ abstractAcknowledgement with otherFormRequired := .yes } :
      CommercialSecurityForm.Review).acknowledgementFormWaived.established ∧
    ({ abstractAcknowledgement with otherFormRequired := .yes } :
      CommercialSecurityForm.Review).noBarrierUnderCheckedFormRules.established false := by decide

theorem section_350_fulfilment_of_another_form_resolves_a_dispute_about_its_applicability :
    ({ otherFormOpen with otherFormSatisfied := .yes } :
      CommercialSecurityForm.Review).noBarrierUnderCheckedFormRules.established ∧
    ({ privatePromise with otherFormSatisfied := .yes } :
      CommercialSecurityForm.Review).promiseFormWaived.established false := by decide

#print axioms section_350_abstract_acknowledgement_waiver_does_not_satisfy_another_form
#print axioms section_350_fulfilment_of_another_form_resolves_a_dispute_about_its_applicability

end GermanLegalLean.HGB.Verification
