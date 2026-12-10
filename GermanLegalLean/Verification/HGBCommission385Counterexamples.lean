import GermanLegalLean.Statutes.HGB.Commission385Cases

namespace GermanLegalLean.HGB.Verification

open Commission385 Commission385.Examples

theorem commission385_expectation_does_not_excuse_available_consultation :
    noWaiting.authorisedUnder665.established false ∧ noWaiting.liable.established ∧ dangerousDelay.liable.established false := by decide

theorem commission385_loss_and_rejection_are_independent :
    noLoss.liable.established false ∧ noLoss.mayRejectForNonpriceDeviation.established ∧ onlyPrice.mayRejectForNonpriceDeviation.established false := by decide

#print axioms commission385_expectation_does_not_excuse_available_consultation
#print axioms commission385_loss_and_rejection_are_independent

end GermanLegalLean.HGB.Verification
