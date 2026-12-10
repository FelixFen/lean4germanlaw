import GermanLegalLean.Statutes.BGB.PartnershipExitAccountingCases

namespace GermanLegalLean.Verification.IndependentPartnershipExitAccounting

open BGB.PartnershipExitAccounting
open BGB.PartnershipExitAccountingCases (release security deficit compensation asset liability)
open BGB.PartnershipMembershipTerminationCases.Fixtures (matter)

set_option maxRecDepth 19000
set_option maxHeartbeats 2200000

theorem personal_release_security_and_the_needed_valuation_have_distinct_requirements :
    let mismatchedSecurity := {security with claim.scope := "Anderer Leistungsumfang der titulierten Forderung"}
    let estimateWithoutNeed := {compensation with valuation.method := .estimate "Gesonderte Schätzakte" ⟨260,"EUR"⟩ .no .yes}
    (release.duty matter).established = true ∧
    (security.provided release matter).established = true ∧
    (mismatchedSecurity.provided release matter).established false = true ∧
    (compensation.amount matter).isSome = true ∧ (estimateWithoutNeed.amount matter).isNone = true := by decide +kernel

theorem deficit_share_uses_the_actual_balance_and_distinguishes_a_foreign_position_and_a_duplicate :
    let foreignAccounting := {deficit with balance.existingLiabilities := [{liability with account.departed := "Anderer Austritt"}]}
    let repeatedPosition := {deficit with balance.existingLiabilities := [liability,{liability with legalPosition := asset.legalPosition}]}
    (foreignAccounting.obligation matter).established false = true ∧
    (repeatedPosition.obligation matter).established = false ∧
    (repeatedPosition.obligation matter).premises.any (fun p => p.evidence == Evidence.disputed) = true ∧
    (deficit.withDebt matter (fun a => Guard.check "100 EUR" (a.units == 100 && a.currency == "EUR"))).established = true := by decide +kernel

end GermanLegalLean.Verification.IndependentPartnershipExitAccounting

#print axioms GermanLegalLean.Verification.IndependentPartnershipExitAccounting.personal_release_security_and_the_needed_valuation_have_distinct_requirements
#print axioms GermanLegalLean.Verification.IndependentPartnershipExitAccounting.deficit_share_uses_the_actual_balance_and_distinguishes_a_foreign_position_and_a_duplicate
