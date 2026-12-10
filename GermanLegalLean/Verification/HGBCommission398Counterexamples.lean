import GermanLegalLean.Statutes.HGB.Commission398Cases

namespace GermanLegalLean.HGB.Verification

open Commission398 Commission398.Examples

theorem section_398_ownership_does_not_supply_an_unrelated_creditor :
    let foreign := { owned.security.claim with creditor := "Fremder Kreditgeber" }
    let unrelated := { owned with security := { owned.security with claim := foreign } }
    owned.agentOwnedSecurity.established ∧ unrelated.satisfaction.established false := by decide

theorem section_398_documentary_control_can_replace_possession_despite_own_property :
    let byDocument := { noControl with security := { noControl.security with dispositionViaTitle := .warehouseReceipt .yes } }
    noControl.satisfaction.established false ∧ byDocument.satisfaction.established ∧
    byDocument.security.lien.established false := by decide

#print axioms section_398_ownership_does_not_supply_an_unrelated_creditor
#print axioms section_398_documentary_control_can_replace_possession_despite_own_property

end GermanLegalLean.HGB.Verification
