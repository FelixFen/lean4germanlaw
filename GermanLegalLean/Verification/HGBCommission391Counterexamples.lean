import GermanLegalLean.Statutes.HGB.Commission391Cases

namespace GermanLegalLean.HGB.Verification

open Commission391 Commission391.Examples

private def concealedLate : Defect := { lateAfterDiscovery with fraudulentlyConcealedByAgent := .yes }
private def anotherSupplier : SellerClaim := { supplierClaim with seller := "Anderer Lieferant" }

theorem commission_391_late_notice_leaves_actual_supplier_rights_intact :
    (lateAfterDiscovery.deemedApproved purchase).established ∧
    (supplierClaim.assignmentProtected purchase).established ∧
    (anotherSupplier.assignmentProtected purchase).established false := by decide

theorem commission_391_concealment_blocks_fiction_not_the_need_for_custody :
    (concealedLate.deemedApproved purchase).established false ∧
    (noUrgency.custodyRequired purchase).established ∧ (noUrgency.salePermitted purchase).established false := by decide

#print axioms commission_391_late_notice_leaves_actual_supplier_rights_intact
#print axioms commission_391_concealment_blocks_fiction_not_the_need_for_custody

end GermanLegalLean.HGB.Verification
