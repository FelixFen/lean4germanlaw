import GermanLegalLean.Statutes.HGB.CommercialGenericQualityCases

namespace GermanLegalLean.HGB.Verification

open CommercialGenericQuality.Examples

set_option maxHeartbeats 600000

theorem section_360_even_conforming_goods_do_not_bring_a_nonmerchant_debtor_within_the_rule :
    (consumerDebtor.offeredGoodsMeetStandard satisfactory).established false := by decide

theorem section_360_proven_quality_does_not_establish_disputed_kind :
    let disputed := { satisfactory with meetsAverageKind := .disputed }
    let finding := generic.offeredGoodsMeetStandard disputed
    !(finding.established || finding.established false) := by decide

#print axioms section_360_even_conforming_goods_do_not_bring_a_nonmerchant_debtor_within_the_rule
#print axioms section_360_proven_quality_does_not_establish_disputed_kind

end GermanLegalLean.HGB.Verification
