import GermanLegalLean.Statutes.HGB.Commission394Cases

namespace GermanLegalLean.HGB.Verification

open Commission394 Commission394.Examples

private def customaryNoExecution : Guarantee := { customary with effectiveExecutionForPrincipal := .no }
private def momentOfMaturity : Guarantee := { undertaken with matures := .occurred commission.assessment.asOf }

theorem commission_394_custom_does_not_supply_an_underlying_execution_contract :
    customaryNoExecution.applies.established false ∧ customaryNoExecution.directPerformance.established false ∧
    customary.directPerformance.established := by decide

theorem commission_394_the_maturity_boundary_does_not_change_the_remuneration_ground :
    momentOfMaturity.directPerformance.established ∧ momentOfMaturity.remuneration.established ∧
    later.directPerformance.established false ∧ later.remuneration.established := by decide

#print axioms commission_394_custom_does_not_supply_an_underlying_execution_contract
#print axioms commission_394_the_maturity_boundary_does_not_change_the_remuneration_ground

end GermanLegalLean.HGB.Verification
