import GermanLegalLean.Statutes.BGB.EarlyAccruedGainsCutoff
import GermanLegalLean.Statutes.BGB.AccruedGainsAssetOrder

namespace GermanLegalLean.Independent.EarlyAccruedGains

open GermanLegalLean.BGB
open EarlyAccruedGains EarlyAccruedGainsCutoff FamilySupport MaritalPropertyAdministration
open AccruedGainsValuation AccruedGainsAccounting AccruedGainsClaim AccruedGainsAssetOrder
open Std.Internal (mkRat)
open MarriageImpediments (Key)
open KinshipAndParentage (Event)

private def spouses : Key := ⟨"Ehe F38", "Nele Scholz", "Falk Adams"⟩
private def people : Couple := ⟨spouses, 105, 650, .yes, .yes, .no⟩
private def regime : Regime := ⟨people, 100, 105, .noEffectiveDifferentAgreement .yes⟩
private def context : EarlyAccruedGains.Context := ⟨regime, "Familienverfahren V16", spouses.first, spouses.second, 320, .yes, .yes⟩
private def apart : LongSeparation := ⟨spouses, .known 220, some 320, .yes, .yes⟩
private def threat : Jeopardy :=
  ⟨spouses,context.docket,"Bevorstehende uferlose Schenkung",spouses.first,.gratuitousTransfer,.yes,.yes,.yes,.no,.unknown⟩
private def duties : EconomicNeglect :=
  ⟨spouses,spouses.second,"Gemeinsam geschuldete Haushaltskosten",.yes,.yes,.yes⟩
private def unwilling : PersistentRefusal :=
  ⟨spouses,spouses.first,spouses.second,context.docket,.no,.unknown,
    some ⟨"Antrag zum Vermögensbestand",.known 300,.yes⟩,.yes,.no⟩
private def filing : Filing :=
  ⟨spouses,context.docket,"Antrag F5",spouses.first,.equalizationUponEarlyDissolution, .known 320,.yes⟩
private def final : FinalOrder :=
  ⟨spouses,filing.application,"Aufhebung B78",.known 440,.known 500,.yes⟩
private def review (grounds : List Ground) : Review := ⟨context,grounds,.yes⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 20000
set_option maxHeartbeats 25000000

theorem precisely_three_years_satisfy_the_branch_with_a_qualified_continuous_separation :
    (apart.applies context).established ∧
    (apart.applies {context with currentAssessment := 319}).established false ∧
    ({apart with legallyStillApartSinceStartingPoint := .no}.applies context).established false ∧
    openGuard ({apart with threeYearBoundaryLegallyCalculated := .unknown}.applies context) := by
  decide

theorem related_threat_needs_a_specific_qualifying_anticipated_act_and_causation :
    (threat.applies context).established ∧
    ({threat with actLegallyOfThisKind := .no}.applies context).established false ∧
    ({threat with actIsReasonablyFeared := .no}.applies context).established false ∧
    ({threat with fulfillmentSeriouslyEndangeredByThisAct := .no}.applies context).established false ∧
    ({threat with proceeding := "Anderes Verfahren"}.applies context).established false ∧
    ({threat with actHasAlreadyTakenPlaceByReview := .yes}.applies context).established false := by
  decide

theorem long_culpable_neglect_requires_a_separate_negative_prospect :
    (duties.applies context).established ∧
    ({duties with culpable := .no}.applies context).established false ∧
    ({duties with unlikelyToFulfillLater := .no}.applies context).established false ∧
    openGuard ({duties with unlikelyToFulfillLater := .unknown}.applies context) := by
  decide

theorem past_refusal_in_a_valid_documented_timeline_is_distinct_from_current_refusal :
    (unwilling.now context).established false ∧
    (unwilling.untilRequest context).established ∧
    ({unwilling with sufficientReasonForPriorRefusal := .yes}.untilRequest context).established false ∧
    openGuard ({unwilling with earlierRequest := none}.untilRequest context) ∧
    ({unwilling with refusalNowPersistent := .yes,sufficientReasonForCurrentRefusal := .no,earlierRequest := none}.now
      context).established := by
  decide

theorem early_dissolution_does_not_require_the_same_creditor_role_as_early_payment :
    let proof := review [.separation apart]
    let withoutClaimant := {proof with context.prospectiveEqualizationCreditor := .no}
    (proof.earlySettlement).established ∧
    (withoutClaimant.earlySettlement).established false ∧
    withoutClaimant.earlyDissolution.established ∧
    openGuard ({proof with grounds := [], applicableGroundsFullyReviewed := .unknown}.earlyDissolution) ∧
    ({proof with grounds := []}.earlyDissolution).established false := by
  decide

theorem legally_final_ending_of_this_regime_is_the_property_separation_event :
    (final.rule filing context).supported ∧
    (final.rule filing context).eventAt = some 500 ∧
    !({final with final := ⟨.no, none⟩}.rule filing context).supported ∧
    !({final with application := "Ein anderer Antrag"}.rule filing context).supported ∧
    !({final with final := .known 430}.rule filing context).supported := by
  decide

theorem dates_before_marriage_do_not_satisfy_separation_or_prior_disclosure_refusal :
    ({apart with began := .known 90}.applies context).established false ∧
    ({unwilling with earlierRequest := some ⟨"Antrag vor Eheschließung",.known 97,.yes⟩}.untilRequest context).established false := by
  decide

theorem a_threat_to_the_other_spouses_claim_is_open_without_the_separate_analogy_assessment :
    let set := review [.danger {threat with affectedParty := spouses.second}]
    let reviewed := {set with grounds := [.danger {threat with
      affectedParty := spouses.second,correspondingApplicationForOtherCreditorConfirmed := .yes}]}
    set.earlySettlement.established false ∧ openGuard set.earlyDissolution ∧
    reviewed.earlyDissolution.established ∧ reviewed.earlySettlement.established false := by
  decide

private def endRecord : EndOfRegime := ⟨spouses,final.order,.known 500,.yes⟩

private def schedule (who : String) : Schedule :=
  ⟨⟨spouses,who,"Vergleichseuro"⟩,regime,endRecord,100,.yes,.unknown⟩

private def earlyCutoff : CutoffReview := ⟨review [.separation apart], filing, final,.unknown⟩

private def ledger (s : Schedule) (label : String) (atTime value : Nat) : Ledger :=
  let amount : Amount := ⟨atTime,"Vergleichseuro",some value,.yes⟩
  ⟨s.scope,label,[⟨s.scope,label ++ " – Position",.asset (.ordinary amount),.yes⟩],.yes⟩

private def account (s : Schedule) (when first last : Nat) : GainFile :=
  ⟨s,ledger s "Anfangsguthaben" 100 first,[],.yes,ledger s "Schlussguthaben" when last,[],.yes,none⟩

private def afterFiling : Option ClaimReview := do
  let payer ← earlyCutoff.effectiveSchedule (schedule spouses.first)
  let payee ← earlyCutoff.effectiveSchedule (schedule spouses.second)
  return ⟨"Aktbezogener Ausgleich U6",account payer 320 100 520,account payee 320 150 250,
    .terminationWhileBothLiving ⟨endRecord,.yes⟩,.clearCasesOnly⟩

private def afterEnding : ClaimReview := ⟨"Aktbezogener Ausgleich U6",
  account {schedule spouses.first with cutoff := .termination .yes} 500 100 800,
  account {schedule spouses.second with cutoff := .termination .yes} 500 150 250,
  .terminationWhileBothLiving ⟨endRecord,.yes⟩,.clearCasesOnly⟩

theorem governing_application_changes_amount_without_moving_claim_accrual_or_the_property_regime :
    (schedule spouses.first).closingAt = none ∧
    (afterFiling.bind (·.debtor.schedule.closingAt)) = some 320 ∧
    (afterFiling.bind ClaimReview.payable) = some (mkRat 160 1) ∧
    afterEnding.payable = some (mkRat 300 1) ∧
    afterFiling.any (fun c => c.rules.any (fun r =>
      r.id == "entstehung-der-ausgleichsforderung" && r.eventAt == some 500 && r.supported)) ∧
    (final.rule filing context).eventAt = some 500 := by
  decide

theorem assessed_evidence_and_mutually_inconsistent_closing_modes_are_kept_distinct :
    let neutral := schedule spouses.first
    let divorce : DivorceCutoff := ⟨spouses,"Anderer Antrag, Ehescheidung",endRecord.docket,.known 365,.known 500,.yes⟩
    let soon := {earlyCutoff with
      filing.kind := .earlyDissolutionOnly
      basis.context.prospectiveEqualizationCreditor := .no}
    (soon.effectiveSchedule neutral).any (fun s => s.closingAt == some 320) ∧
    ({earlyCutoff with filing.docket := "Unverbundene Gerichtsakte"}.stichtag neutral gainCutoffSource).established false ∧
    openGuard ({earlyCutoff with decision.final := ⟨.unknown,none⟩}.stichtag neutral gainCutoffSource) ∧
    (earlyCutoff.effectiveSchedule neutral).any (fun s => (divorce.applies s).gaps.any (·.evidence == .disputed)) ∧
    (divorce.effectiveSchedule neutral).any (fun s => (earlyCutoff.stichtag s gainCutoffSource).gaps.any (·.evidence == .disputed)) := by
  decide

theorem a_binding_determination_can_select_the_earlier_filing_when_the_merits_are_assessed_later :
    let earlyGround := {earlyCutoff with basis.grounds := [
      .separation {apart with threeYearsCompleteSince := some 325}]}
    let afterGround := {earlyGround with basis.context.currentAssessment := 450}
    let binding := {afterGround with bindingDeterminationOfThisFilingAsRelevant := .yes}
    let s := schedule spouses.first
    afterGround.basis.earlySettlement.established ∧
    (final.rule filing context).supported ∧
    openGuard (earlyGround.stichtag s gainCutoffSource) ∧
    openGuard (afterGround.stichtag s gainCutoffSource) ∧
    (binding.effectiveSchedule s).any (fun result => result.closingAt == some 320) ∧
    ({binding with decision.application := "Urteil zu einem anderen Antrag"}.stichtag s gainCutoffSource).established false := by
  decide

#print axioms precisely_three_years_satisfy_the_branch_with_a_qualified_continuous_separation
#print axioms related_threat_needs_a_specific_qualifying_anticipated_act_and_causation
#print axioms long_culpable_neglect_requires_a_separate_negative_prospect
#print axioms past_refusal_in_a_valid_documented_timeline_is_distinct_from_current_refusal
#print axioms early_dissolution_does_not_require_the_same_creditor_role_as_early_payment
#print axioms legally_final_ending_of_this_regime_is_the_property_separation_event
#print axioms dates_before_marriage_do_not_satisfy_separation_or_prior_disclosure_refusal
#print axioms a_threat_to_the_other_spouses_claim_is_open_without_the_separate_analogy_assessment
#print axioms governing_application_changes_amount_without_moving_claim_accrual_or_the_property_regime
#print axioms assessed_evidence_and_mutually_inconsistent_closing_modes_are_kept_distinct
#print axioms a_binding_determination_can_select_the_earlier_filing_when_the_merits_are_assessed_later

end GermanLegalLean.Independent.EarlyAccruedGains
