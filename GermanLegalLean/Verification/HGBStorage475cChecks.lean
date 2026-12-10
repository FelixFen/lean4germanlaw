import GermanLegalLean.Statutes.HGB.WarehouseReceiptIssueCases

namespace GermanLegalLean.HGB.Verification

open WarehouseReceiptIssue WarehouseReceiptIssue.Examples

theorem section_475c_sollangaben_and_authentic_form_are_distinct :
    (issue.qualifyingReceipt handwritten).established ∧
    missingDetails.storageIdentification.established false ∧
    missingDetails.quantityIdentification.established false ∧
    (issue.qualifyingReceipt (.paper .handwritten .no)).established false := by decide

theorem section_475c_integrity_alone_neither_proves_equivalence_nor_rulemaking_authority :
    (ElectronicRecord.equivalent { electronic with sameFunctions := .no }).established false ∧
    ({ verifiable with byJusticeMinistry := .no }).authorizedWithoutBundesratApproval.established false := by decide

#print axioms section_475c_sollangaben_and_authentic_form_are_distinct
#print axioms section_475c_integrity_alone_neither_proves_equivalence_nor_rulemaking_authority

end GermanLegalLean.HGB.Verification
