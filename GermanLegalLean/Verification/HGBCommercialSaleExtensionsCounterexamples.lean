import GermanLegalLean.Statutes.HGB.CommercialSaleExtensionsCases
import GermanLegalLean.Statutes.HGB.WeightPricingCases
import GermanLegalLean.Statutes.HGB.RejectedGoodsCareCases

namespace GermanLegalLean.HGB.Verification

open CommercialSaleExtensions.Examples

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem section_three_eighty_one_a_sale_and_an_issued_security_are_both_necessary :
    (electronics.coveredFor .section377).established ∧ (invalidElectronic.coveredFor .section377).established false ∧
    (pledge.coveredFor .section377).established false ∧
    !((electronicOpen.coveredFor .section377).established ||
      (electronicOpen.coveredFor .section377).established false) := by decide

theorem section_three_eighty_one_extended_subject_matter_does_not_establish_a_weight_price :
    (securities.coveredFor .section380).established ∧
    ({WeightPricing.Examples.byPieces with sale := securities.trade}).exactTare.established false := by decide

theorem section_three_eighty_one_manufacture_extension_does_not_establish_urgent_disposal :
    (manufactured.coveredFor .section379).established ∧
    (RejectedGoodsCare.Examples.saleCanWait.permitted
      {RejectedGoodsCare.Examples.review with trade := manufactured.trade}).established false ∧
    (assetToInstall.coveredFor .section379).established ∧ (mainlyInstallation.coveredFor .section379).established false := by decide

#print axioms section_three_eighty_one_a_sale_and_an_issued_security_are_both_necessary
#print axioms section_three_eighty_one_extended_subject_matter_does_not_establish_a_weight_price
#print axioms section_three_eighty_one_manufacture_extension_does_not_establish_urgent_disposal

end GermanLegalLean.HGB.Verification
