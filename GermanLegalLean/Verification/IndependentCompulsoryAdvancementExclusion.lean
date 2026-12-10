import GermanLegalLean.Verification.IndependentCompulsoryShareEqualization
import GermanLegalLean.Statutes.BGB.CompulsoryShareClaimSuccession

namespace GermanLegalLean.Independent2316ExcludedAdvancement

open GermanLegalLean GermanLegalLean.BGB
open IndependentCompulsoryShare2316
open Independent2316Fixtures
open Std.Internal (mkRat)

private def recipientCase : CompulsoryShareEqualization.Review :=
  let recipient := claimant second
  let compared := {advancementExclusion with claim := recipient.key}
  {review (.gifts (gifts second 500000)) recipient with testatorsExclusion := some compared}

private def otherCase : CompulsoryShareEqualization.Review :=
  {review with testatorsExclusion := some advancementExclusion}

private def otherHeir : CompulsoryShareBasics.LiableHeir := ⟨(claimant second).key.estate,first,.yes⟩

set_option maxRecDepth 49000
set_option maxHeartbeats 120000000

theorem an_effective_exclusion_benefiting_the_recipient_computes_without_the_concrete_gift :
    let own := recipientCase
    let applicable := {advancementExclusion with claim := (claimant second).key}
    let rows := own.findings
    (applicable.matches (advancement second 500000) own).established ∧
    (applicable.adverseEffect own).established false ∧
    own.grossCompulsoryShare = some (mkRat 325000 1) ∧
    (own.selectedPlan.map (·.entries.length)) = some 0 ∧
    rows.any (fun f => f.id == "2316-compulsory-share-is-half-of-the-hypothetical-equalized-value" &&
      f.guard.established &&
      f.outcome == s!"Der im geprüften Verteilungsbestand maßgebliche Pflichtteilswert beträgt {mkRat 325000 1} kleinere Währungseinheiten (EUR).") := by decide +kernel

theorem a_detrimental_exclusion_keeps_the_same_gift_in_the_selected_ledger_for_the_other_child :
    let reviewed := otherCase
    (advancementExclusion.adverseEffect reviewed).established ∧
    (reviewed.selectedPlan.map (·.entries.length)) = some 1 ∧
    reviewed.grossCompulsoryShare = some (mkRat 450000 1) ∧
    remainingHeir.additional reviewed coheir = some (mkRat 100000 1) := by decide +kernel

theorem an_excluded_gift_can_neither_receive_half_credit_nor_support_a_surplus_from_the_equalization :
    let own := recipientCase
    let knownDirectCredit := credit (claimant second) 500000
    let retained := remainingHeir (claimant second) 100000
    let incomplete := {advancementExclusion with claim := (claimant second).key, evidence.directionHistory := {}}
    let openExclusion := {own with testatorsExclusion := some incomplete}
    knownDirectCredit.valuation.established ∧
    (own.overlap knownDirectCredit).established false ∧
    (own.halfCredit knownDirectCredit).isNone ∧
    (own.usesAnActualEqualizedPosition).established false ∧
    (retained.additional own otherHeir).isNone ∧ openExclusion.grossCompulsoryShare.isNone := by decide +kernel

theorem a_comparison_without_a_remaining_equalized_position_cannot_create_a_supplement_under_section_2317 :
    let app := claimant second
    let sought := remainingHeir app 100000
    let basis : CompulsoryShareClaimSuccession.Entitlement := .equalizedSupplement recipientCase sought
    let claim : CompulsoryShareClaimSuccession.Claim := ⟨app,otherHeir,
      ⟨"Geprüfte Ergänzungsforderung L34",basis.origin.getD "",first,second⟩,
      event "Eröffnung erster Erbfall L35" fallAt,basis⟩
    recipientCase.grossCompulsoryShare = some (mkRat 325000 1) ∧
    claim.arises.established false := by decide +kernel

#print axioms a_comparison_without_a_remaining_equalized_position_cannot_create_a_supplement_under_section_2317
#print axioms an_effective_exclusion_benefiting_the_recipient_computes_without_the_concrete_gift
#print axioms a_detrimental_exclusion_keeps_the_same_gift_in_the_selected_ledger_for_the_other_child
#print axioms an_excluded_gift_can_neither_receive_half_credit_nor_support_a_surplus_from_the_equalization

end GermanLegalLean.Independent2316ExcludedAdvancement
