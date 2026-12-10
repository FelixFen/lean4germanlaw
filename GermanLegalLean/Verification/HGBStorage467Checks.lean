import GermanLegalLean.Statutes.HGB.StorageContractCases

namespace GermanLegalLean.HGB.Verification

open StorageContract
open StorageContract.Examples

theorem private_custody_is_outside_commercial_storage_even_for_a_merchant :
    privateStorage.warehouse.merchant.established ∧ privateStorage.applies.established false ∧
    privateStorage.mustStore.established false := by decide

theorem unregistered_small_business_has_only_the_specified_supplementary_route :
    (smallTrade.extendsProvision "372").established ∧ (smallTrade.extendsProvision "373").established false ∧
    (smallTrade.excludedFromExtension "348").established ∧ (smallTrade.excludedFromExtension "349").established ∧
    (smallTrade.excludedFromExtension "350").established ∧
    registeredSmallTrade.mustStore.established ∧ (registeredSmallTrade.extendsProvision "347").established false := by decide

#print axioms private_custody_is_outside_commercial_storage_even_for_a_merchant
#print axioms unregistered_small_business_has_only_the_specified_supplementary_route

end GermanLegalLean.HGB.Verification
