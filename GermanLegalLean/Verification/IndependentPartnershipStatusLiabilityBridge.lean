import GermanLegalLean.Statutes.BGB.PartnershipSubsequentLiabilityCases

namespace GermanLegalLean.Verification.IndependentPartnershipStatusLiabilityBridge

open BGB.PartnershipSubsequentLiability
open BGB.PartnershipSubsequentLiabilityCases.StatusChangeFixture
open BGB.PartnershipMembershipTerminationCases.Fixtures (event)

set_option maxRecDepth 19000
set_option maxHeartbeats 2200000

private def debtAfterPersonalEntry : Assessment :=
  let a := statusBound
  let born := event "Neue Schuld nach persönlicher Handelsregistereintragung" (personalRegistration.act.atTime + 1)
  let late := {a.debt with createdPosition.recognized := born, continuanceAtCreation := .stillExists society born.atTime .yes}
  let additional := {earlierLiability with created := born}
  {a with debt := late, passage := .statusChange partner additional claimKey.account.membership .yes}

private def unassociatedCreditor : Assessment :=
  let other := {earlierLiability with key.creditor := "Andere Gläubigerin derselben Gesellschaft"}
  {statusBound with passage := .statusChange partner other claimKey.account.membership .yes}

private def foreignPersonalRegistration : Assessment :=
  let other := {partner with entry.companyNumber := "Anderes HRA-Blatt 8"}
  {statusBound with passage := .statusChange other earlierLiability claimKey.account.membership .yes}

theorem change_of_role_binds_the_personal_entry_the_debt_and_the_exact_creditor :
    (statusBound.continues civilFile).established = true ∧
    (debtAfterPersonalEntry.continues civilFile).established false = true ∧
    (unassociatedCreditor.continues civilFile).established false = true ∧
    (foreignPersonalRegistration.continues civilFile).established false = true := by decide +kernel

#print axioms change_of_role_binds_the_personal_entry_the_debt_and_the_exact_creditor

end GermanLegalLean.Verification.IndependentPartnershipStatusLiabilityBridge
