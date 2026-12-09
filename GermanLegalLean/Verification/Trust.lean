import GermanLegalLean.Verification.MVP
import GermanLegalLean.Statutes.BGB.Inventory
import GermanLegalLean.Statutes.BGB.InventoryRanges
import GermanLegalLean.Statutes.BGB.Package

open GermanLegalLean Verification Examples

#print axioms Guard.established_iff
#print axioms mem_supported_iff
#print axioms candidate_supported
#print axioms candidate_exists_iff
#print axioms grounded_iff
#print axioms grounded_exclusive
#print axioms effective_iff
#print axioms displaced_iff
#print axioms conflict_iff
#print axioms conflict_has_two_grounded_supports
#print axioms ageCasesChecked
#print axioms consentCasesChecked
#print axioms approvalCasesChecked
#print axioms withdrawalCasesChecked
#print axioms fundsCasesChecked
#print axioms unilateralCasesChecked
#print axioms authorityCasesChecked
#print axioms dailyCasesChecked
#print axioms boundaryCasesChecked
#print axioms mutationWitness
#print axioms baseAndCorrection
#print axioms priorityCycleReported
#print axioms profilesDiffer
#print axioms timingAndScope
#print axioms approvalEffectDates
#print axioms exceptionNoConflict
#print axioms finiteSearchChecked
#print axioms noConflictInEnumeration
#print axioms enterpriseWithdrawalNeedsCourt
#print axioms enterpriseLaterWithdrawalPreservesEarlierCapacity
#print axioms enterpriseCourtNeedRemainsOpen
#print axioms employmentCourtExceptionAppliesToContract
#print axioms employmentWithdrawalOrRestriction
#print axioms employmentDutyAndDecision
#print axioms employmentPresumptionIsForEntry
#print axioms inconsistentAuthorityDatesRemainVisible
#print axioms GermanLegalLean.BGB.Inventory.fullRepealNotClassedAsText
#print axioms GermanLegalLean.BGB.Inventory.headingPreservesBook
#print axioms GermanLegalLean.BGB.Inventory.memNumericInterval
#print axioms GermanLegalLean.BGB.Inventory.numericRangeExpanded
#print axioms GermanLegalLean.BGB.Inventory.letterRangeExpanded
#print axioms GermanLegalLean.BGB.Inventory.numberingGapRejected
#print axioms GermanLegalLean.BGB.Inventory.numberingOverlapRejected
#print axioms GermanLegalLean.BGB.Branch.supported_iff
#print axioms GermanLegalLean.BGB.mem_supportedBranches_iff
