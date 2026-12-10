import GermanLegalLean.Statutes.HGB.CompanyRegisterFineCases

namespace GermanLegalLean.HGB.Verification

open CompanyRegisterFine.Examples

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem section_one_hundred_four_a_separates_register_duty_from_personal_fault :
    simpleNegligence.transmissionViolation.established ∧ simpleNegligence.offence.established false ∧
    nonAgent.offence.established false ∧ agent.offence.established := by decide

theorem section_one_hundred_four_a_fine_ceiling_depends_on_fault_and_benefit :
    (omission.withinOrdinaryFineRange 20_000_000).established ∧
    (incomplete.withinOrdinaryFineRange 20_000_000).established false ∧
    (incomplete.regularCeilingMayBeExceeded (some 10_000_000)).established := by decide

theorem section_one_hundred_four_a_authority_does_not_depend_on_final_merits :
    bafin.competent.established ∧ federalOffice.competent.established false ∧
    !(faultDisputed.offence.established || faultDisputed.offence.established false) := by decide

#print axioms section_one_hundred_four_a_separates_register_duty_from_personal_fault
#print axioms section_one_hundred_four_a_fine_ceiling_depends_on_fault_and_benefit
#print axioms section_one_hundred_four_a_authority_does_not_depend_on_final_merits

end GermanLegalLean.HGB.Verification
