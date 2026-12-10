import GermanLegalLean.Statutes.HGB.CommercialInterestRateCases

namespace GermanLegalLean.HGB.Verification

open CommercialInterestRate CommercialInterestRate.Examples

set_option maxHeartbeats 600000

theorem section_352_a_promise_does_not_replace_the_bilateral_requirement :
    ({ promised with debtor := unilateral.debtor }).basisPoints = none ∧
    ({ promised with interestOwed := .no }).basisPoints = none := by decide

theorem section_352_the_hgb_residual_rate_needs_no_recognized_deal_for_either_party :
    ({ unilateralCode with creditor := unilateral.debtor }).basisPoints = some 500 ∧
    ({ unilateralCode with interestOwed := .no }).basisPoints = none := by decide

#print axioms section_352_a_promise_does_not_replace_the_bilateral_requirement
#print axioms section_352_the_hgb_residual_rate_needs_no_recognized_deal_for_either_party

end GermanLegalLean.HGB.Verification
