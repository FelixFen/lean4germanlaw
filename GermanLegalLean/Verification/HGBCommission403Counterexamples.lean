import GermanLegalLean.Statutes.HGB.Commission403Cases

namespace GermanLegalLean.HGB.Verification

open Commission403.Examples

theorem section_403_provision_remains_even_if_separate_cost_exceeds_limit :
    excessCost.ordinaryCommission.established ∧ excessCost.regularCosts.established false := by decide

theorem section_403_self_entry_as_buyer_cannot_satisfy_purchase_order :
    let wrongDirection := { ownSale with execution := .takesAsBuyer }
    wrongDirection.ordinaryCommission.established false ∧ wrongDirection.regularCosts.established false := by decide

#print axioms section_403_provision_remains_even_if_separate_cost_exceeds_limit
#print axioms section_403_self_entry_as_buyer_cannot_satisfy_purchase_order

end GermanLegalLean.HGB.Verification
