import GermanLegalLean.Statutes.HGB.Commission406Cases

namespace GermanLegalLean.HGB.Verification

open Commission406.Examples

theorem section_406_incidental_merchant_can_transact_but_own_account_is_excluded :
    incidentalSale.incidentalCommissionOfMerchant.established ∧
    ownAccount.incidentalCommissionOfMerchant.established false ∧
    !(merchantUnknown.incidentalCommissionOfMerchant.established ||
      merchantUnknown.incidentalCommissionOfMerchant.established false) := by decide

theorem section_406_individual_production_does_not_suffice_without_material_procurement :
    customProduct.equivalentToPurchaseOrSaleCommission.established ∧
    suppliedMaterials.equivalentToPurchaseOrSaleCommission.established false := by decide

#print axioms section_406_incidental_merchant_can_transact_but_own_account_is_excluded
#print axioms section_406_individual_production_does_not_suffice_without_material_procurement

end GermanLegalLean.HGB.Verification
