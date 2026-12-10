import GermanLegalLean.Statutes.HGB.CommercialOrderInstrumentCases

namespace GermanLegalLean.HGB.Verification

open CommercialOrderInstrument.Examples

theorem section_three_hundred_sixty_three_addressee_and_issuer_are_role_specific :
    ({ direction with addresseeMerchant := .yes, issuerMerchant := .no }.transferable).established ∧
    ({ undertaking with addresseeMerchant := .yes, issuerMerchant := .no }.transferable).established false := by decide

theorem section_three_hundred_sixty_three_absent_order_excludes_both_document_routes :
    ({ undertaking with toOrder := .no, subject := .otherFungible }.transferable).established false ∧
    ({ shippingDocument with kind := .warehouseWarrant, toOrder := .no }.transferable).established false := by decide

theorem section_three_hundred_sixty_three_electronic_record_needs_equivalence :
    ({ shippingDocument with medium := .electronic .top }.transferable).established ∧
    ({ shippingDocument with medium := .electronic .bottom }.transferable).established false := by decide

#print axioms section_three_hundred_sixty_three_electronic_record_needs_equivalence
#print axioms section_three_hundred_sixty_three_addressee_and_issuer_are_role_specific
#print axioms section_three_hundred_sixty_three_absent_order_excludes_both_document_routes

end GermanLegalLean.HGB.Verification
