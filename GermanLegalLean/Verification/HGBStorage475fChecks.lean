import GermanLegalLean.Statutes.HGB.WarehouseReceiptDefensesCases

namespace GermanLegalLean.HGB.Verification

open WarehouseReceiptDefenses WarehouseReceiptDefenses.Examples

theorem section_475f_reference_cannot_create_content_but_personal_right_stands :
    directlyApplicable.excludesMerelyReferencedTerm.established ∧
    directlyApplicable.fromReceiptContent.established false ∧ directlyApplicable.mayRaise.established ∧
    ({ directlyApplicable with directlyAgainstClaimant := .no }).mayRaise.established false := by decide

theorem section_475f_validity_objection_does_not_require_written_defence_term :
    documentValidity.fromReceiptContent.established false ∧ documentValidity.mayRaise.established ∧
    ({ documentValidity with concernsValidityOfReceiptStatements := .no }).mayRaise.established false := by decide

#print axioms section_475f_reference_cannot_create_content_but_personal_right_stands
#print axioms section_475f_validity_objection_does_not_require_written_defence_term

end GermanLegalLean.HGB.Verification
