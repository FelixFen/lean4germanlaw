import GermanLegalLean.Statutes.UStG.Package

namespace GermanLegalLean.Verification.Tax.UStG

open GermanLegalLean.UStG

theorem ordinary_sale_and_fee_for_advice :
    (taxable shopSale).established = true ∧ (goods shopSale).established = true ∧
    (service shopSale).established false = true ∧
    (taxable {shopSale with disposition := .no}).established = true ∧
    (service {shopSale with disposition := .no}).established = true := by decide

theorem private_sale_outside_the_business :
    (entrepreneur {shopSale with inEnterprise := .no}).established = true ∧
    (taxable {shopSale with inEnterprise := .no}).established false = true := by decide

theorem order_does_not_replace_execution :
    (taxable {shopSale with ordered := .yes, performed := .no}).established false = true ∧
    (taxable {shopSale with ordered := .yes, performed := .no, deemedPerformed := .yes}).established = true := by decide

theorem unresolved_domestic_place :
    let g := taxable {shopSale with domestic := .unknown}
    g.established = false ∧ g.established false = false := by decide

theorem disputed_classification_does_not_block_known_performance :
    let f := {shopSale with disposition := .disputed}
    (goods f).established = false ∧ (goods f).established false = false ∧
    (service f).established = false ∧ (service f).established false = false ∧
    (taxable f).established = true := by decide

#print axioms GermanLegalLean.UStG.commercialActivity_iff
#print axioms GermanLegalLean.UStG.entrepreneur_iff
#print axioms GermanLegalLean.UStG.execution_iff
#print axioms GermanLegalLean.UStG.goods_iff
#print axioms GermanLegalLean.UStG.service_iff
#print axioms GermanLegalLean.UStG.taxable_iff
#print axioms GermanLegalLean.UStG.taxable_independent_of_order
#print axioms GermanLegalLean.Verification.Tax.UStG.ordinary_sale_and_fee_for_advice
#print axioms GermanLegalLean.Verification.Tax.UStG.private_sale_outside_the_business
#print axioms GermanLegalLean.Verification.Tax.UStG.order_does_not_replace_execution
#print axioms GermanLegalLean.Verification.Tax.UStG.unresolved_domestic_place
#print axioms GermanLegalLean.Verification.Tax.UStG.disputed_classification_does_not_block_known_performance

end GermanLegalLean.Verification.Tax.UStG
