import GermanLegalLean.Statutes.HGB.Commission397Cases

namespace GermanLegalLean.HGB.Verification

open Commission397 Commission397.Examples

theorem section_397_each_statutory_category_can_be_connected_to_the_goods :
    let types : List ClaimKind := [.costs,.commission,.advance,.loan,.bill,.otherObligation]
    (types.all fun kind => ({ thirdPartyGoods with claim := { linkedClaim with kind } } : Review).lien.established) ∧
    (types.all fun kind => ({ thirdPartyGoods with claim := { linkedClaim with kind, relatedGoodsId := "Fremdes Los" } }
      : Review).lien.established false) := by decide

theorem section_397_control_still_matters_for_every_running_account_claim :
    let released := { runningOnPrincipalGoods with possession := .no }
    let expired := { released with dispositionViaTitle := .billOfLading .no }
    let document := { expired with dispositionViaTitle := .loadingNote .yes }
    expired.runningAccountLien.established false ∧ document.runningAccountLien.established := by decide

#print axioms section_397_each_statutory_category_can_be_connected_to_the_goods
#print axioms section_397_control_still_matters_for_every_running_account_claim

end GermanLegalLean.HGB.Verification
