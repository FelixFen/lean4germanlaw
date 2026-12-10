import GermanLegalLean.Statutes.HGB.Commission404Cases

namespace GermanLegalLean.HGB.Verification

open Commission404.Examples

theorem section_404_ownership_allows_satisfaction_but_not_pledge :
    agentOwned.satisfaction.established ∧ agentOwned.lien.established false := by decide

theorem section_404_self_entry_cannot_repair_missing_third_party_consent :
    let security := { principalOwned with owner := .consentingThirdParty .no }
    let concrete : Commission404.Review := ⟨⟨security,.yes⟩,.yes⟩
    concrete.lien.established false ∧ concrete.satisfaction.established false := by decide

#print axioms section_404_ownership_allows_satisfaction_but_not_pledge
#print axioms section_404_self_entry_cannot_repair_missing_third_party_consent

end GermanLegalLean.HGB.Verification
