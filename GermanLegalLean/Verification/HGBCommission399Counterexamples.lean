import GermanLegalLean.Statutes.HGB.Commission399Cases

namespace GermanLegalLean.HGB.Verification

open Commission399 Commission399.Examples

theorem section_399_applies_without_control_over_goods_but_needs_receivable :
    let released := { Commission397.Examples.principalGoods with possession := .no }
    let fabricated := { beforePrincipal with receivable := { executionReceivable with debtor := contract.principal } }
    released.lien.established false ∧ beforePrincipal.priority.established ∧ fabricated.priority.established false := by decide

theorem section_399_running_account_evidence_does_not_replace_maturity :
    let unripe := { runningAccount with securedClaimDue := .unknown }
    runningAccount.priority.established ∧ !(unripe.priority.established || unripe.priority.established false) := by decide

#print axioms section_399_applies_without_control_over_goods_but_needs_receivable
#print axioms section_399_running_account_evidence_does_not_replace_maturity

end GermanLegalLean.HGB.Verification
