import GermanLegalLean.Statutes.HGB.TradeUsageCases

namespace GermanLegalLean.HGB.Verification

open TradeUsage.Examples

set_option maxHeartbeats 600000

theorem section_346_practice_must_cover_the_conduct_in_the_relevant_period :
    base.takesAccountOfUsage.established ∧
    ({ base with usage := { base.usage with establishedAtRelevantTime := .no } } :
      TradeUsage.Review).takesAccountOfUsage.established false ∧
    ({ base with usage := { base.usage with appliesToComparableConduct := .no } } :
      TradeUsage.Review).takesAccountOfUsage.established false := by decide

theorem section_346_established_practice_cannot_settle_disputed_precedence :
    ({ base with contraryAgreement := .disputed } : TradeUsage.Review).appliesToConduct.established ∧
    !(({ base with contraryAgreement := .disputed } : TradeUsage.Review).takesAccountOfUsage.established ||
      ({ base with contraryAgreement := .disputed } : TradeUsage.Review).takesAccountOfUsage.established false) := by decide

#print axioms section_346_practice_must_cover_the_conduct_in_the_relevant_period
#print axioms section_346_established_practice_cannot_settle_disputed_precedence

end GermanLegalLean.HGB.Verification
