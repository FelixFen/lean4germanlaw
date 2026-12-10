import GermanLegalLean.Statutes.HGB.Commission383Cases

namespace GermanLegalLean.HGB.Verification

open Commission383 Commission383.Examples

theorem commission383_registered_trade_does_not_invalidate_commission :
    registered.qualifies.established ∧ registered.smallUnregistered.established false ∧
    (registered.generalRulesApply "346").established false ∧ (small.generalRulesApply "346").established := by decide

theorem commission383_disclosed_principal_must_still_be_distinguished_from_direct_agency :
    contract.qualifies.established ∧ agentForAnother.qualifies.established false ∧
    ({ contract with principal := contract.agent } : Contract).qualifies.established false := by decide

#print axioms commission383_registered_trade_does_not_invalidate_commission
#print axioms commission383_disclosed_principal_must_still_be_distinguished_from_direct_agency

end GermanLegalLean.HGB.Verification
