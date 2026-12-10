import GermanLegalLean.Statutes.HGB.EmployeeMediationAuthorityCases

namespace GermanLegalLean.HGB.Verification

open EmployeeMediationAuthority EmployeeMediationAuthority.Examples

set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem employee_75g_restrictions_do_not_expand_mediators_powers :
    noClosing.effectiveTowardsThirdParty.established false ∧ noProofRight.effectiveTowardsThirdParty.established false := by decide

#print axioms employee_75g_restrictions_do_not_expand_mediators_powers

theorem employee_75g_irrelevant_restriction_and_negligence :
    differentRestriction.effectiveTowardsThirdParty.established ∧ negligent.effectiveTowardsThirdParty.established false := by decide

#print axioms employee_75g_irrelevant_restriction_and_negligence

end GermanLegalLean.HGB.Verification
