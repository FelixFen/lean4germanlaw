import GermanLegalLean.Statutes.HGB.CommercialPledgeSalePeriodCases

namespace GermanLegalLean.HGB.Verification

open CommercialPledgeSalePeriod.Examples

set_option maxHeartbeats 800000

theorem section_368_the_counterpartys_commercial_status_does_not_replace_the_carriers_status :
    ({ oneSideCarrier with
        pledgee := CommercialTransaction.Examples.privateMerchant
        otherParty := CommercialTransaction.Examples.secondMerchant } :
      CommercialPledgeSalePeriod.Review).weekApplies.established false ∧
    oneSideCarrier.weekApplies.established := by decide

theorem section_368_the_warning_route_does_not_run_from_an_earlier_separate_event :
    ({ bilateral with saleAt := impracticable.saleAt } :
      CommercialPledgeSalePeriod.Review).saleAfterWeek.established false ∧
    impracticable.saleAfterWeek.established := by decide

theorem section_368_equal_time_marks_need_independent_proof_of_event_order :
    !(({ bilateral with saleWarned := bilateral.rightToSellArose } :
      CommercialPledgeSalePeriod.Review).saleAfterWeek.established ||
      ({ bilateral with saleWarned := bilateral.rightToSellArose } :
      CommercialPledgeSalePeriod.Review).saleAfterWeek.established false) ∧
    ({ bilateral with saleWarned := bilateral.rightToSellArose, warningFollowsAuthorityAtSameTime := .yes } :
      CommercialPledgeSalePeriod.Review).saleAfterWeek.established := by decide

#print axioms section_368_the_counterpartys_commercial_status_does_not_replace_the_carriers_status
#print axioms section_368_the_warning_route_does_not_run_from_an_earlier_separate_event
#print axioms section_368_equal_time_marks_need_independent_proof_of_event_order

end GermanLegalLean.HGB.Verification
