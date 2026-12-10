import GermanLegalLean.Statutes.HGB.CommercialBusinessHoursCases

namespace GermanLegalLean.HGB.Verification

open CommercialBusinessHours.Examples

set_option maxHeartbeats 600000

theorem section_358_also_applies_to_the_nonmerchant_in_a_one_sided_transaction :
    creditorIsMerchant.demandWithinBusinessHours.established ∧
    ({ creditorIsMerchant with withinUsualBusinessHours := .no }).renderingWithinBusinessHours.established false := by decide

theorem section_358_a_disputed_override_does_not_establish_the_ordinary_hours_rule :
    let r := { ordinary with displacedByApplicableTerms := .disputed }
    !(r.demandWithinBusinessHours.established || r.demandWithinBusinessHours.established false) := by decide

#print axioms section_358_also_applies_to_the_nonmerchant_in_a_one_sided_transaction
#print axioms section_358_a_disputed_override_does_not_establish_the_ordinary_hours_rule

end GermanLegalLean.HGB.Verification
