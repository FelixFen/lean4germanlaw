import GermanLegalLean.Statutes.HGB.CommercialTraineeCovenantCases

namespace GermanLegalLean.HGB.Verification
open CommercialTraineeCovenant CommercialTraineeCovenant.Examples

theorem employee82a_bbig_entitlement_survives_unknown_contract_pay :
    let t := { withinBBiG with remunerationAgreed := .unknown }
    t.payUnderBBiG26.established ∧ t.volunteer.established false := by decide

theorem employee82a_unknown_pay_does_not_authorize_form_referral :
    !(openPay.ruleApplies writing).established ∧ !(openPay.ruleApplies writing).established false ∧
    (openPay.ruleApplies earningsBenchmark).established false := by decide

#print axioms employee82a_bbig_entitlement_survives_unknown_contract_pay
#print axioms employee82a_unknown_pay_does_not_authorize_form_referral

end GermanLegalLean.HGB.Verification
