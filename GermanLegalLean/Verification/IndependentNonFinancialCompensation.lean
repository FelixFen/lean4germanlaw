import GermanLegalLean.Statutes.BGB.NonFinancialWithdrawalCompensation

namespace GermanLegalLean.Verification.IndependentNonFinancialCompensation

open GermanLegalLean GermanLegalLean.BGB
open NonFinancialWithdrawalCompensation
open WithdrawalCompensationBasis (PreciseCents Identifiers)
open PerformanceBreach (Occurrence)

private def event (name : String) (when : Tick) : Occurrence := ⟨name, when, .yes⟩
private def contract : ConsumerContractScope.Contract :=
  ⟨"Vertrag G33", "Gabriel Köster", "Ried GmbH", 100, .yes, .yes, .given .yes, .given .yes, .yes⟩
private def signed := event "Ursprüngliche Erklärung GS-2" 100
private def notice := event "Abgegebener Widerruf Z-87" 550
private def identified : Identifiers := ⟨contract.id, contract.customer, contract.business⟩
private def conclusionOverInternet : ConsumerContractScope.SalesHistory := {
  faceAtConclusion := ⟨none,.yes⟩,
  distanceAtConclusion := ⟨some ⟨signed,.business,.email,.yes⟩,.yes⟩,
  consumerOffer := ⟨none,.yes⟩, precedingApproach := ⟨none,.yes⟩, trip := ⟨none,.yes⟩,
  negotiationsExhaustive := .yes, organisedDistanceSalesOrService := .yes }
private def qualifyingUse (effective : Tick := 600) : WithdrawalCompensationBasis.ExternalExercise :=
  ⟨identified,signed.name,notice,"§ 312g Abs. 1 BGB",.yes,.found effective⟩
private def file (c : WithdrawalCompensationBasis.ExternalExercise) : WithdrawalCompensationBasis.Context :=
  ⟨⟨contract,1000,signed,.yes⟩,conclusionOverInternet,.externallyAssessed c⟩
private def distance : NonFinancialWithdrawalCompensation.Case :=
  ⟨file (qualifyingUse 600),.direct .outside .yes⟩

private def disclosure : Instruction :=
  ⟨identified,"Information G33",event "Übermittelte Information G-9" 80,.yes,.yes,.yes,.unknown⟩
private def grinder : GoodsLoss := ⟨
  identified, "Rührgerät 778", event "Empfang Rührgerät G-5" 150, event "Behandlung G-5x" 280,
  .yes,.yes,.yes,disclosure,.found 16000,.found 14500,.yes⟩
private def teachName := "Unterricht G33 Einzelpaket"
private def request : WithdrawalCompensationBasis.ConsumerMessage := {
  contract := identified, subject := teachName, declared := event "Frühzeitiger Wunsch H-5" 180,
  correctPartiesAndContent := .yes, medium := {
    declarationOnMedium := .yes, personallyAddressed := .yes,
    sufficientlyAccessibleRetention := .yes, unchangedReproduction := .yes } }
private def service : RenderedService := ⟨
  ⟨identified,teachName,event "Beginn G33 Einzelpaket" 220,event "Erbrachter Teil G33" 430,.yes,.unknown⟩,
  .service .yes,request,disclosure,.yes⟩
private def quote : Appraisal :=
  ⟨⟨identified,teachName,.found 2,.found 5,.yes⟩,.found 503,.no,.found 180,.yes⟩
private def content : NonphysicalContent := ⟨identified,"Download G33 Datei",.yes⟩
private def opened (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 22000
set_option maxHeartbeats 48000000

theorem separate_goods_conditions_and_attributable_amount_are_respected :
    (grinder.owed distance).established &&
    (grinder.amount distance).2 == some (PreciseCents.ofNat 1500) &&
    ({grinder with handlingExceededNecessaryInspection := .no}.owed distance).established false &&
    ({grinder with marketValueLostBecauseOfThisHandling := .no}.owed distance).established false &&
    ({grinder with instruction.withdrawalRequiredByArticle246a := .no}.owed distance).established false &&
    ({grinder with bothAmountsIsolateThisLoss := .no}.owed distance).established &&
    ({grinder with bothAmountsIsolateThisLoss := .no}.amount distance).2 == none := by decide +kernel

theorem service_advice_request_and_basis_have_positive_and_negative_controls :
    (service.owed distance).established &&
    ({service with instruction.compensationRequiredByArticle246a := .no}.owed distance).established false &&
    ({service with delivery.lastRendered.atTime := 700}.owed distance).established false &&
    opened ({service with request.declared.atTime := 220}.owed distance) &&
    ({service with request.declared.atTime := 220, request.earlierAtSharedTick := .yes}.owed distance).established &&
    (quote.agreed service distance).2 == some ⟨1006,5⟩ &&
    ({quote with totalIsDisproportionatelyHigh := .yes}.agreed service distance).2 == none &&
    ({quote with totalIsDisproportionatelyHigh := .yes}.market service distance).2 == some (PreciseCents.ofNat 180) &&
    ({quote with totalIsDisproportionatelyHigh := .yes, share.subject := "Fremdes Paket"}.market service distance).2 == none :=
  by decide +kernel

theorem absence_of_digital_compensation_is_bound_to_the_actual_content_and_reviewed_route :
    (content.noCompensation distance).established &&
    ({content with contract.contract := "Fremdvertrag"}.noCompensation distance).established false &&
    opened ({content with provisionOfDigitalContentWithoutPhysicalMedium := .unknown}.noCompensation distance) &&
    (content.noCompensation
      {distance with route := .section357bParagraph2Sentence2 .yes}).established false &&
    opened (content.noCompensation
      {distance with route := .unexaminedCorrespondence "Anderer offener Anschluss"}) :=
  by decide +kernel

theorem an_isolated_zero_loss_disputes_both_the_causal_finding_and_the_amount :
    let noLoss := {grinder with valueAfterHandlingCents := .found 16000}
    (noLoss.bothAmountsIsolateThisLoss == .yes) &&
    disputed (noLoss.amount distance).1 && disputed (noLoss.owed distance) &&
    disputed (noLoss.excessHandling distance) && opened (noLoss.owed distance) &&
    ({noLoss with bothAmountsIsolateThisLoss := .no}.owed distance).established := by decide +kernel

theorem precontractual_disclosure_is_separate_and_unsupported_timing_is_not_assumed :
    let late := {disclosure with delivered.atTime := 680}
    let timely := {service with
      instruction.delivered.atTime := 100
      instruction.timelyBeforeDeclarationAtSharedTick := .yes}
    600 < late.delivered.atTime ∧
    disputed ({grinder with instruction := late}.owed distance) = true ∧
    disputed ({service with instruction := late}.owed distance) = true ∧
    opened ({service with instruction.delivered.atTime := 100}.owed distance) = true ∧
    (timely.owed distance).established = true := by decide +kernel

theorem the_same_occurrence_does_not_prove_it_preceded_itself :
    let aliased := {service with request.declared := service.delivery.started, request.earlierAtSharedTick := .yes}
    (aliased.request.declared.name == aliased.delivery.started.name) &&
    disputed (aliased.owed distance) && opened (aliased.owed distance) := by decide +kernel

theorem a_shared_withdrawal_marker_needs_evidence_that_performance_was_complete_for_that_part :
    let boundary := {service with delivery.lastRendered.atTime := 600}
    opened (boundary.owed distance) &&
    (quote.agreed boundary distance).2 == none &&
    (quote.agreed {boundary with delivery.renderedByEffectiveWithdrawalAtSharedTick := .yes} distance).2 ==
      some ⟨1006,5⟩ &&
    ({boundary with delivery.renderedByEffectiveWithdrawalAtSharedTick := .no}.owed distance).established false := by decide +kernel

theorem both_legal_consequences_refuse_a_known_impossible_effect_time_but_allow_an_unknown_time :
    let contradictory : NonFinancialWithdrawalCompensation.Case := ⟨file (qualifyingUse 500),distance.route⟩
    let undecided := {qualifyingUse 600 with legallyRelevantEffectTime := .unknown}
    let noTime := {distance with context := file undecided}
    disputed (contradictory.context.effectTime digitalSource).1 &&
    disputed (content.noCompensation contradictory) && disputed (grinder.owed contradictory) &&
    (content.noCompensation noTime).established && (grinder.owed noTime).established := by decide +kernel

theorem statutory_correspondence_to_357b_cannot_expand_its_scope_to_paragraph_three :
    let restricted : NonFinancialWithdrawalCompensation.Case :=
      {distance with route := .section357bParagraph2Sentence2 .yes}
    (content.noCompensation restricted).established false && (grinder.owed restricted).established &&
    (service.owed restricted).established := by decide +kernel

theorem a_confirmed_zero_agreed_price_has_no_positive_excessive_price_fallback :
    let impossible := {quote with agreedTotalCents := .found 0, totalIsDisproportionatelyHigh := .yes}
    disputed (impossible.market service distance).1 && (impossible.market service distance).2 == none := by decide +kernel

#print axioms separate_goods_conditions_and_attributable_amount_are_respected
#print axioms service_advice_request_and_basis_have_positive_and_negative_controls
#print axioms absence_of_digital_compensation_is_bound_to_the_actual_content_and_reviewed_route
#print axioms an_isolated_zero_loss_disputes_both_the_causal_finding_and_the_amount
#print axioms precontractual_disclosure_is_separate_and_unsupported_timing_is_not_assumed
#print axioms the_same_occurrence_does_not_prove_it_preceded_itself
#print axioms a_shared_withdrawal_marker_needs_evidence_that_performance_was_complete_for_that_part
#print axioms both_legal_consequences_refuse_a_known_impossible_effect_time_but_allow_an_unknown_time
#print axioms statutory_correspondence_to_357b_cannot_expand_its_scope_to_paragraph_three
#print axioms a_confirmed_zero_agreed_price_has_no_positive_excessive_price_fallback

end GermanLegalLean.Verification.IndependentNonFinancialCompensation
