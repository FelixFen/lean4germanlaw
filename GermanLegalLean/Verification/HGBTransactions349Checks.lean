import GermanLegalLean.Statutes.HGB.CommercialGuaranteeDefenceCases

namespace GermanLegalLean.HGB.Verification

open CommercialGuaranteeDefence.Examples

set_option maxHeartbeats 600000

theorem section_349_lack_of_an_existing_obligation_defeats_both_findings :
    ({ creditOrder with guaranteeObligationExists := .no } :
      CommercialGuaranteeDefence.Review).creditOrderDefenceExcluded.established false ∧
    ({ creditOrder with guaranteeObligationExists := .no } :
      CommercialGuaranteeDefence.Review).mayRaiseDefence.established false := by decide

theorem section_349_open_commercial_character_matters_only_after_the_aktg_exception :
    ({ aktgGuarantee with guarantor := CommercialTransaction.Examples.unclearRelationship } :
      CommercialGuaranteeDefence.Review).mayRaiseDefence.established ∧
    !(({ base with guarantor := CommercialTransaction.Examples.unclearRelationship } :
      CommercialGuaranteeDefence.Review).mayRaiseDefence.established ||
      ({ base with guarantor := CommercialTransaction.Examples.unclearRelationship } :
      CommercialGuaranteeDefence.Review).mayRaiseDefence.established false) := by decide

#print axioms section_349_lack_of_an_existing_obligation_defeats_both_findings
#print axioms section_349_open_commercial_character_matters_only_after_the_aktg_exception

end GermanLegalLean.HGB.Verification
