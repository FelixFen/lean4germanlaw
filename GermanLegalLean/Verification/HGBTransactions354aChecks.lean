import GermanLegalLean.Statutes.HGB.CommercialClaimAssignmentCases

namespace GermanLegalLean.HGB.Verification

open CommercialClaimAssignment.Examples

set_option maxHeartbeats 600000

theorem section_354a_a_public_debtor_cannot_bypass_the_credit_institution_exception :
    let publicLoan := { publicUnilateral with loanClaim := .yes, creditorIsCreditInstitution := .yes }
    publicLoan.loanExcluded.established ∧ publicLoan.validDespiteProhibition.established false ∧
    publicLoan.dischargedToAssignor.established false ∧ publicLoan.deviationInvalid.established false := by
  decide

theorem section_354a_a_later_waiver_does_not_validate_a_separate_general_deviation :
    let laterWaiver := { base with knowingSpecificWaiverAfterAssignment := .yes }
    laterWaiver.validDespiteProhibition.established ∧ laterWaiver.deviationInvalid.established ∧
    laterWaiver.dischargedToAssignor.established false := by
  decide

#print axioms section_354a_a_public_debtor_cannot_bypass_the_credit_institution_exception
#print axioms section_354a_a_later_waiver_does_not_validate_a_separate_general_deviation

end GermanLegalLean.HGB.Verification
