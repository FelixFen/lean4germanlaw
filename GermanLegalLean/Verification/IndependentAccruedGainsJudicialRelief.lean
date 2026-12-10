import GermanLegalLean.Statutes.BGB.AccruedGainsAssetOrder

namespace GermanLegalLean.Independent.AccruedGainsJudicialRelief

open GermanLegalLean.BGB
open FamilySupport MaritalPropertyAdministration AccruedGainsValuation AccruedGainsAccounting
open AccruedGainsClaim AccruedGainsJudicialRelief AccruedGainsAssetOrder
open MarriageImpediments (Key)
open KinshipAndParentage (Event)
open Std.Internal (mkRat)

set_option maxRecDepth 26000
set_option maxHeartbeats 33000000

private def spouses : Key := ⟨"Schöpf/Klee E33", "Alma Klee", "Mert Schöpf"⟩
private def couple : Couple := ⟨spouses, 150, 700, .yes, .yes, .no⟩
private def regime : Regime := ⟨couple, 120, 150, .noEffectiveDifferentAgreement .yes⟩
private def ended : EndOfRegime := ⟨spouses, "Akte Scheidung E33", .known 500, .yes⟩
private def schedule (who : String) : Schedule :=
  ⟨⟨spouses, who, "Vergleichseuro"⟩, regime, ended, 120, .yes, .termination .yes⟩
private def account (s : Schedule) (id : String) (t value : Nat) : Ledger :=
  let price : Amount := ⟨t, s.scope.comparisonUnit, some value, .yes⟩
  ⟨s.scope, id, [⟨s.scope, id ++ " – Geldbestand", .asset (.ordinary price), .yes⟩], .yes⟩
private def report (s : Schedule) (close : Tick) (total : Nat) : GainFile :=
  ⟨s, account s "Anfangswert" 120 100, [], .yes, account s "Schlusswert" close total, [], .yes, none⟩
private def underlying : ClaimReview :=
  ⟨"Ausgleich E33", report (schedule spouses.first) 500 500, report (schedule spouses.second) 500 320,
    .terminationWhileBothLiving ⟨ended,.yes⟩, .clearCasesOnly⟩
private def claim : ClaimBase := .basic underlying
private def portion : Portion := ⟨underlying.id, "Teil 55", mkRat 55 1,.yes⟩
private def fairness : GrossInequity := ⟨{portion with amount := mkRat 35 1}, spouses.first, .unknown, .yes, .yes⟩
private def debtorMotion : Motion :=
  ⟨portion,"Stundungsantrag B42",spouses.first,"Forderungsprozess F13",.known 530,.yes⟩
private def showCause : ChildReview := ⟨"A. Schöpf",.yes,.otherLivingConditions "Kontinuität der Pflegeeinrichtung" .yes⟩
private def pending := Litigation.pending portion.claim portion.label debtorMotion.procedure (.known 524) .yes
private def request := StayReview.mk debtorMotion pending .yes .yes .no [showCause] .yes
private def stay : StayOrder := ⟨portion,"Beschluss S9",.known 570,"Familiengericht",.yes,.yes⟩
private def security : SecurityMotion :=
  ⟨{debtorMotion with id := "Sicherung M1", applicant := spouses.second, filed := .known 600},stay.id,.yes⟩
private def variation : ChangedCircumstances :=
  ⟨stay.id,.known 600,{debtorMotion with id := "Neuantrag D2",filed := .known 660},.known 640,.yes,.yes⟩
private def asset : TransferAsset := ⟨"Werkbank W91",spouses.first,.yes⟩
private def another : TransferAsset := ⟨"Grundstück T2",spouses.first,.no⟩
private def assetMotion : TransferMotion :=
  ⟨{debtorMotion with id := "Übertragungsantrag U91", applicant := spouses.second},
    [asset,another],.yes,pending,.yes,.yes⟩
private def transfer : TransferOrder :=
  ⟨assetMotion.motion.id, "Gerichtlicher Beschluss G99", .known 599, [asset.id], some (mkRat 35 1),
    .yes,.yes,.yes,.yes⟩
private def divorce : DivorceCutoff := ⟨spouses,"Scheidungsantrag A33",ended.docket,.known 360,.known 500,.yes⟩
private def cutoff (who : String) : Schedule := {schedule who with cutoff := .divorceProceeding 360 .yes}
private def row (rs : List (Branch String)) (id : String) (t : Option Tick) : Bool :=
  rs.any (fun r => r.id == id && r.eventAt == t && r.supported)
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

private def disputedGuard (g : Guard) : Bool :=
  openGuard g && g.gaps.any (·.evidence == .disputed)

theorem refusal_has_a_bounded_extent_and_neglect_does_not_decide_the_overall_assessment :
    claim.amount = some (mkRat 90 1) ∧
    (fairness.indication claim).established ∧
    openGuard (fairness.refusal claim) ∧
    ({fairness with grosslyUnfairInThisExtent := .yes}.refusal claim).established ∧
    ({fairness with grosslyUnfairInThisExtent := .yes, portion.amount := mkRat 91 1}.refusal claim).established false ∧
    ({fairness with neglectWasCulpable := .no}.indication claim).established false ∧
    ({fairness with debtor := "Andere Person"}.indication claim).established false := by
  decide

theorem acknowledged_scope_and_lasting_harm_independently_gate_the_mandatory_stay :
    (request.available claim).established ∧
    ({request with undisputedByDebtorToThisExtent := .no}.available claim).established false ∧
    ({request with children := [{showCause with jointChildOfBothSpouses := .no}]}.available claim).established false ∧
    ({request with children := [{showCause with harm := .housing .yes}]}.available claim).established ∧
    ({request with children := [{showCause with harm := .housing .no}]}.available claim).established false ∧
    openGuard ({request with children := [{showCause with harm := .housing .unknown}]}.available claim) ∧
    ({request with children := [],paymentOtherwiseUntimely := .yes}.available claim).established := by
  decide

theorem procedure_branches_keep_claim_party_and_proceeding_separate :
    (pending.procedureFits debtorMotion litigationSource).established ∧
    (pending.procedureFits {debtorMotion with procedure := "Unverbundener Prozess"} litigationSource).established false ∧
    openGuard ((Litigation.pending "Falsche Forderung" portion.label debtorMotion.procedure (.known 524) .yes)
      |>.procedureFits debtorMotion litigationSource) ∧
    ((Litigation.pending portion.claim portion.label debtorMotion.procedure (.known 524) .no)
      |>.procedureFits {debtorMotion with procedure := "Eigene Akte",filed := .known 521}
        litigationSource).established ∧
    ({assetMotion with assets := [asset], motion.procedure := "Falsche Akte"}.authorized claim).established false := by
  decide

theorem the_interest_duty_follows_effective_stay_and_security_needs_its_own_assigned_motion :
    row (stay.rules claim) "gestundete-forderung-zu-verzinsen" (some 570) ∧
    row (stay.rules claim) "familiengericht-bestimmt-zins-und-faelligkeit" (some 570) ∧
    !row ({stay with legallyEffectiveDefermentOfThisPortion := .no}.rules claim)
      "gestundete-forderung-zu-verzinsen" (some 570) ∧
    row (security.rules stay claim) "familiengericht-kann-sicherheit-fuer-stundung-anordnen" (some 600) ∧
    row (security.rules stay claim) "familiengericht-bestimmt-art-und-umfang-der-sicherheit" (some 600) ∧
    ({security with applicantLegallyEligibleForThisMotion := .no}.available stay claim).established false ∧
    ({security with stayOrder := "Anderer Beschluss"}.available stay claim).established false := by
  decide

theorem material_change_needs_a_matching_final_decision_and_a_later_changed_circumstance :
    (variation.available stay claim).established ∧
    ({variation with change := .known 568}.available stay claim).established false ∧
    ({variation with originatingOrder := "Fremde Entscheidung"}.available stay claim).established false ∧
    ({variation with materiallyDifferentFollowingDecision := .no}.available stay claim).established false ∧
    openGuard ({variation with priorFinal := ⟨.unknown, none⟩}.available stay claim) := by
  decide

theorem the_property_order_can_select_a_proper_subset_and_the_amount_is_a_distinct_finding :
    (assetMotion.identifies claim).established ∧
    (assetMotion.authorized claim).established false ∧
    ({assetMotion with assets := [asset]}.authorized claim).established ∧
    ({assetMotion with assets := [asset], motion.applicant := spouses.first}.identifies claim).established false ∧
    ({assetMotion with assets := [asset], canReasonablyBeExpectedOfDebtor := .no}.authorized claim).established false ∧
    (transfer.issued assetMotion claim).established ∧
    (transfer.credit assetMotion claim).established ∧
    openGuard ({transfer with amountCredited := none}.credit assetMotion claim) ∧
    ({transfer with specificAssets := ["Nicht beantragtes Motorrad"]}.credit assetMotion claim).established false ∧
    row (transfer.rules assetMotion claim) "wirksame-anordnung-verpflichtet-zur-gegenstandsuebertragung" (some 599) := by
  decide

theorem creditor_and_debtor_gain_use_pending_date_with_amount_but_claim_arises_at_actual_end :
    let payer := cutoff spouses.first
    let payee := cutoff spouses.second
    let file := {underlying with debtor := report payer 360 400, creditor := report payee 360 260}
    (divorce.applies payer).established ∧
    (divorce.applies payee).established ∧
    disputedGuard ({divorce with pending := .known 349}.applies payer) ∧
    ({divorce with divorce := .known 510}.applies payer).established false ∧
    file.debtor.gain = some 300 ∧ file.creditor.gain = some 160 ∧
    file.payable = some (mkRat 70 1) ∧
    {file with debtor.closing := account payer "Falsche Schlussbilanz" 500 900}.payable = none ∧
    row file.rules "entstehung-der-ausgleichsforderung" (some 500) := by
  decide

private def blank (who : String) : Schedule := {schedule who with cutoff := .unknown}

private def calculationFromDivorceFacts : Option ClaimReview := do
  let payer ← divorce.effectiveSchedule (blank spouses.first)
  let payee ← divorce.effectiveSchedule (blank spouses.second)
  return {underlying with debtor := report payer 360 400, creditor := report payee 360 260}

theorem source_events_determine_the_previously_unknown_cutoff_and_the_evaluated_amount :
    (blank spouses.first).closingAt = none ∧
    (divorce.applies (blank spouses.first)).established ∧
    (calculationFromDivorceFacts.bind (·.debtor.schedule.closingAt)) = some 360 ∧
    (calculationFromDivorceFacts.bind ClaimReview.availableNet) = some 400 ∧
    (calculationFromDivorceFacts.bind ClaimReview.payable) = some (mkRat 70 1) ∧
    calculationFromDivorceFacts.any (fun f => row f.rules "entstehung-der-ausgleichsforderung" (some 500)) ∧
    ({divorce with pending := .known 109}.applies (blank spouses.first)).established false ∧
    openGuard ({divorce with pending := ⟨.unknown, none⟩}.applies (blank spouses.first)) ∧
    ({divorce with pending := ⟨.unknown, none⟩}.effectiveSchedule (blank spouses.first)).isNone ∧
    ({divorce with terminationFile := "Andere Eheakte"}.applies (blank spouses.first)).established false ∧
    disputedGuard (divorce.applies (schedule spouses.first)) := by
  decide

theorem inconsistent_or_disputed_pending_dates_are_visible_and_block_the_mandatory_stay :
    let outside := {debtorMotion with procedure := "Separater Antrag",filed := .known 530}
    let contradictory := Litigation.pending portion.claim portion.label debtorMotion.procedure (.known 544) .yes
    let unconfirmed := Litigation.pending portion.claim portion.label debtorMotion.procedure ⟨.disputed,some 544⟩ .unknown
    disputedGuard (contradictory.procedureFits outside litigationSource) ∧
    disputedGuard (unconfirmed.procedureFits outside litigationSource) ∧
    disputedGuard ({request with motion := outside, litigation := contradictory}.available claim) ∧
    disputedGuard ({assetMotion with assets := [asset],litigation := contradictory}.authorized claim) := by
  decide

theorem an_identified_final_refusal_or_financial_condition_can_be_reconsidered_on_a_new_change :
    let earlier : PriorDecision := ⟨portion,stay.id,stay.decided,stay.court,.deferment false,.yes⟩
    (variation.availableDecision earlier claim).established ∧
    (variation.availableDecision {earlier with kind := .interest} claim).established ∧
    (variation.availableDecision {earlier with kind := .security} claim).established ∧
    (variation.availableDecision {earlier with legallyIssuedForThisPartUnder1382 := .no} claim).established false ∧
    ({variation with change := .known 560}.availableDecision earlier claim).established false := by
  decide

theorem the_child_ground_survives_missing_general_review_but_other_reasons_alone_need_it :
    let report := {request with creditorInterestsConsidered := .unknown}
    (report.childGround claim).established ∧
    (report.available claim).established ∧
    openGuard ({report with children := [],paymentOtherwiseUntimely := .yes}.available claim) := by
  decide

#print axioms refusal_has_a_bounded_extent_and_neglect_does_not_decide_the_overall_assessment
#print axioms acknowledged_scope_and_lasting_harm_independently_gate_the_mandatory_stay
#print axioms procedure_branches_keep_claim_party_and_proceeding_separate
#print axioms the_interest_duty_follows_effective_stay_and_security_needs_its_own_assigned_motion
#print axioms material_change_needs_a_matching_final_decision_and_a_later_changed_circumstance
#print axioms the_property_order_can_select_a_proper_subset_and_the_amount_is_a_distinct_finding
#print axioms creditor_and_debtor_gain_use_pending_date_with_amount_but_claim_arises_at_actual_end
#print axioms source_events_determine_the_previously_unknown_cutoff_and_the_evaluated_amount
#print axioms inconsistent_or_disputed_pending_dates_are_visible_and_block_the_mandatory_stay
#print axioms an_identified_final_refusal_or_financial_condition_can_be_reconsidered_on_a_new_change
#print axioms the_child_ground_survives_missing_general_review_but_other_reasons_alone_need_it

end GermanLegalLean.Independent.AccruedGainsJudicialRelief
