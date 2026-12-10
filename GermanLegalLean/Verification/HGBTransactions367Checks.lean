import GermanLegalLean.Statutes.HGB.LostBearerInstrumentsCases

namespace GermanLegalLean.HGB.Verification

open LostBearerInstruments.Examples

set_option maxHeartbeats 800000

theorem section_367_expiry_occurs_at_the_end_of_the_calendar_year_after_publication :
    historic.goodFaithExcludedByPublication.established ∧
    ({ historic with deal := { historic.deal with made := .occurred ⟨date("2008-01-01"),0⟩ } } :
      LostBearerInstruments.Review).goodFaithExcludedByPublication.established false := by decide

theorem section_367_paper_exception_only_removes_the_exclusion_by_publication :
    ({ interestDue with grosslyNegligentUnawareness := .yes } :
      LostBearerInstruments.Review).goodFaithExcludedByPublication.established false ∧
    ({ bearerOnDemand with specialCircumstancesPreventedKnowledge := .unknown } :
      LostBearerInstruments.Review).goodFaithExcludedByPublication.established false := by decide

theorem section_367_a_sale_on_the_publication_day_before_publication_is_too_early :
    ({ base with publication := { base.publication with issued := .occurred ⟨date("2026-03-10"),1⟩ } } :
      LostBearerInstruments.Review).goodFaithExcludedByPublication.established false ∧
    ({ base with publication := { base.publication with issued := .absent } } :
      LostBearerInstruments.Review).goodFaithExcludedByPublication.established false := by decide

#print axioms section_367_expiry_occurs_at_the_end_of_the_calendar_year_after_publication
#print axioms section_367_paper_exception_only_removes_the_exclusion_by_publication
#print axioms section_367_a_sale_on_the_publication_day_before_publication_is_too_early

end GermanLegalLean.HGB.Verification
