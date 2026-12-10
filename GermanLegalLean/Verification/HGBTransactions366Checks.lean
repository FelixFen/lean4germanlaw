import GermanLegalLean.Statutes.HGB.CommercialGoodFaithCases

namespace GermanLegalLean.HGB.Verification

open CommercialGoodFaith.Examples

set_option maxHeartbeats 800000

theorem section_366_authority_reliance_does_not_replace_rules_on_prior_rights :
    ({ base with otherBgbThirdRightConditionsMet := .no } :
      CommercialGoodFaith.TransferReview).protectsRelianceOnAuthority.established ∧
    ({ base with otherBgbThirdRightConditionsMet := .no } :
      CommercialGoodFaith.TransferReview).protectsRelianceOnFreeDisposition.established false := by decide

theorem section_366_cross_contract_exception_is_separate_from_good_faith :
    ({ unrelatedGoods with protectedGoodFaith := .unknown } :
      CommercialGoodFaith.StatutoryLienReview).outsideContractExcluded.established ∧
    ({ unrelatedGoods with protectedGoodFaith := .unknown } :
      CommercialGoodFaith.StatutoryLienReview).protectedLikeContractualPledge.established false := by decide

#print axioms section_366_authority_reliance_does_not_replace_rules_on_prior_rights
#print axioms section_366_cross_contract_exception_is_separate_from_good_faith

end GermanLegalLean.HGB.Verification
