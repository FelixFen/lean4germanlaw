import GermanLegalLean.Statutes.HGB.Commission389Cases

namespace GermanLegalLean.HGB.Verification

open Commission389 Commission389.Examples

private def outsideWarningException : Sale := { urgentAuction with imminentDanger := .no }
private def wrongSeller : Sale := { negotiatedSale with method := .privateSale .yes .no .yes }

theorem commission_389_each_warning_exception_requires_its_own_facts :
    (outsideWarningException.allowed omission).established false ∧
    ({ outsideWarningException with warningImpracticable := .yes : Sale }.allowed omission).established := by decide

theorem commission_389_merchant_authority_cannot_substitute_for_principal_omission :
    (wrongSeller.allowed omission).established false ∧
    (negotiatedSale.allowed complied).established false ∧ (complied.canDeposit .yes).established false := by decide

#print axioms commission_389_each_warning_exception_requires_its_own_facts
#print axioms commission_389_merchant_authority_cannot_substitute_for_principal_omission

end GermanLegalLean.HGB.Verification
