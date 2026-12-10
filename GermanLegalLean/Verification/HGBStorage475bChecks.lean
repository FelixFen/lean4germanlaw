import GermanLegalLean.Statutes.HGB.StorageLienCases

namespace GermanLegalLean.HGB.Verification.Storage475b

open StorageLien.Examples

set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem third_party_consent_only_secures_current_contract :
    consented.securesCurrentClaim.established ∧ thirdPartyFreight.securesOtherClaim.established false ∧
    freight.securesOtherClaim.established := by decide

theorem a_title_without_control_does_not_preserve_lien :
    holdsTitle.lienPersists.established ∧ bareTitle.lienPersists.established false ∧
    (lostPossession.lienReachesAccessory insurance).established false := by decide

#print axioms third_party_consent_only_secures_current_contract
#print axioms a_title_without_control_does_not_preserve_lien

end GermanLegalLean.HGB.Verification.Storage475b
