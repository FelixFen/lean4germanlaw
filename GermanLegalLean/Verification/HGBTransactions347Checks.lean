import GermanLegalLean.Statutes.HGB.CommercialCareStandardCases

namespace GermanLegalLean.HGB.Verification

open CommercialCareStandard.Examples

set_option maxHeartbeats 600000

theorem section_347_the_commercial_standard_does_not_create_its_own_duty :
    ({ base with owesCareFromDeal := .no, grossNegligence := .yes } :
      CommercialCareStandard.Review).breachesCareStandard.established false ∧
    ({ grossBreach with creditor := grossBreach.debtor.id } :
      CommercialCareStandard.Review).breachesCareStandard.established false := by decide

theorem section_347_own_care_privilege_keeps_gross_negligence_even_if_own_care_is_unclear :
    ({ ownCareGrossBreach with fellShortOfOwnCare := .unknown } :
      CommercialCareStandard.Review).breachesCareStandard.established ∧
    !(breachOpen.breachesCareStandard.established || breachOpen.breachesCareStandard.established false) := by decide

#print axioms section_347_the_commercial_standard_does_not_create_its_own_duty
#print axioms section_347_own_care_privilege_keeps_gross_negligence_even_if_own_care_is_unclear

end GermanLegalLean.HGB.Verification
