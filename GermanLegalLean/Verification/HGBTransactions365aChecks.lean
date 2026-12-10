import GermanLegalLean.Statutes.HGB.ElectronicTransportPolicyCases
import GermanLegalLean.Statutes.HGB.OrderInstrumentEffectsCases

namespace GermanLegalLean.HGB.Verification

open ElectronicTransportPolicy.Examples

theorem section_three_hundred_sixty_five_a_order_does_not_substitute_for_equivalence :
    ({ record with legitimationFunction := .no }.transferable).established false ∧
    ({ record with authenticityAssured := .no }.equivalent).established false ∧
    noOrder.equivalent.established ∧
    noOrder.transferable.established false := by decide

theorem section_three_hundred_sixty_five_a_regulatory_powers_are_enumerated :
    ({ regulation with kind := .subsequentEntry }.withoutBundesratConsent).established ∧
    ({ regulation with kind := .other }.withoutBundesratConsent).established false ∧
    ({ regulation with agreementInteriorMinistry := .no }.withoutBundesratConsent).established false ∧
    ({ regulation with assessment := preEnactment.assessment }.authorized).established false := by decide

private def fragileReview := { OrderInstrumentEffects.Examples.review with instrument := damagedIntegrity.asInstrument }

theorem section_three_hundred_sixty_five_a_equivalence_carries_to_downstream_rights :
    ({ OrderInstrumentEffects.Examples.review with instrument := record.asInstrument }.rightsPass).established ∧
    fragileReview.rightsPass.established false := by decide

#print axioms section_three_hundred_sixty_five_a_equivalence_carries_to_downstream_rights
#print axioms section_three_hundred_sixty_five_a_order_does_not_substitute_for_equivalence
#print axioms section_three_hundred_sixty_five_a_regulatory_powers_are_enumerated

end GermanLegalLean.HGB.Verification
