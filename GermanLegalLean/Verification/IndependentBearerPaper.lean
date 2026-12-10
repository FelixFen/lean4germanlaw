import GermanLegalLean.Statutes.BGB.BearerDebtPerformance

namespace GermanLegalLean.Verification.IndependentBearerPaper

open GermanLegalLean.BGB

open BearerDebtInstruments BearerDebtPerformance

set_option maxRecDepth 32000
set_option maxHeartbeats 40000000

private def key : BearerDebtInstruments.Key := ⟨"Inhaberpapier LH29","Wiebke Hoffrichter","Auszahlung aus LH29"⟩
private def bearer := "Bastian Leonhardt"
private def paper : Instrument :=
  ⟨key,⟨"Ausfertigung A9",92,.yes⟩,.mechanicalName .yes,.ordinary .yes,.money "EUR",.found 111,.yes,.yes,.yes,.yes⟩
private def issued : Circulation := ⟨key,⟨"In den Umlauf gelangt H2",105,.yes⟩,.withWill .yes,.yes,.unknown⟩
private def voluntaryClassificationPending : Circulation := {issued with route := .unknown}
private def stolen : Circulation := {
  issued with
  route := .withoutWill .theft ⟨"Entziehung F19",99,.yes⟩ .yes .unknown
}
private def death : IssuerEvent :=
  ⟨key,key.issuer,.death,⟨"Tod nach Unterzeichnung",101,.yes⟩,.yes,.unknown,.unknown⟩
private def holdings (asOf : Tick) : Holding := ⟨key,bearer,asOf,.yes,.yes⟩
private def unauthorized (asOf : Tick) : Holding := {holdings asOf with authorizedToDispose := .no}
private def preparedPayment : Redemption :=
  ⟨key,key.issuer,unauthorized 118,⟨"Kontozahlung 771",118,.yes⟩,.money "EUR",.found 42000,.found 75000,.yes,.yes,.unknown⟩
private def handoff : Redelivery :=
  ⟨key,holdings 116,key.issuer,⟨"Angebot U63",116,.yes⟩,.tender,.yes,.yes,.yes,.unknown⟩
private def exactPhysical : Redelivery := {
  handoff with
  kind := .actual
  act := ⟨"Original tatsächlich überreicht",118,.yes⟩
  deliveredFrom := unauthorized 118
}
private def openIssue (g : Guard) : Bool := !g.established && !g.established false

theorem the_current_holder_can_demand_only_the_promised_due_performance_when_entitled_to_dispose :
    ((holdings 115).mayClaim paper issued 115).established ∧
    ((holdings 110).mayClaim paper issued 110).established false ∧
    ((unauthorized 115).mayClaim paper issued 115).established false ∧
    openIssue ({holdings 115 with authorizedToDispose := .unknown}.mayClaim paper issued 115) ∧
    openIssue ((holdings 114).mayClaim paper issued 115) := by decide

theorem paying_the_verified_bearer_is_different_from_the_bearers_legal_claim_or_the_proved_amount :
    (preparedPayment.despiteLackOfDisposal paper issued 125).established ∧
    (preparedPayment.dischargedAmount paper issued 125).2 = some 42000 ∧
    ({preparedPayment with outstandingBeforeThisPayment := .found 40000}.dischargedAmount paper issued 125).2 = some 40000 ∧
    ({preparedPayment with amount := .unknown}.despiteLackOfDisposal paper issued 125).established ∧
    openIssue ({preparedPayment with amount := .unknown}.dischargedAmount paper issued 125).1 ∧
    ({preparedPayment with payee.possessesOriginal := .no}.despiteLackOfDisposal paper issued 125).established false ∧
    ({preparedPayment with applicableOtherBarriersRuledOut := .no}.despiteLackOfDisposal paper issued 125).established false := by decide

private def signatureCondition : RequiredSignature :=
  ⟨key,"Nach der Urkunde nur eigens qualifizierter Namenszug",.yes,.no⟩


theorem printed_name_is_adequate_under_the_ordinary_rule_while_a_specific_clause_can_change_it :
    (paper.printedFormSuffices 125).established ∧
    (SignatureRegime.specialRequirement (.special signatureCondition) key).established ∧
    ({paper with signatureRules := .special signatureCondition}.issued 125 holderClaimSource).established false ∧
    ({paper with signatureRules := .special {signatureCondition with prescribedSignatureCompliedWith := .yes}}.issued 125 holderClaimSource).established ∧
    ({paper with signature := .differentMethod .yes}.issued 125 holderClaimSource).established false := by decide

theorem a_foreign_or_failed_scope_review_of_a_special_clause_does_not_refute_the_current_paper :
    let wrong := {signatureCondition with key.document := "Andere Urkunde"}
    openIssue (wrong.applicable key) ∧
    openIssue ({paper with signatureRules := .special wrong}.issued 125 holderClaimSource) ∧
    openIssue ({paper with signatureRules := .special {signatureCondition with imposedByThisInstrument := .no}}.issued 125 holderClaimSource) :=
  by decide

theorem involuntary_circulation_is_bound_to_the_actual_issued_document_and_its_cause :
    (stolen.binds paper 125).established ∧
    ({stolen with route := .withoutWill .loss ⟨"Verlust V9",98,.yes⟩ .yes .unknown}.involuntary paper 125).established ∧
    ({stolen with route := .withoutWill .otherWithoutWill ⟨"Anderer Vorgang V10",98,.yes⟩ .yes .unknown}.involuntary paper 125).established ∧
    ({stolen with actuallyPutIntoCirculation := .no}.binds paper 125).established false ∧
    openIssue ({stolen with key.document := "Anderes Papier"}.binds paper 125) := by decide

theorem the_separate_death_result_holds_even_when_the_legal_route_is_open :
    (death.noExclusionFromLaterEvent paper issued 125).established ∧
    (death.noExclusionFromLaterEvent paper voluntaryClassificationPending 125).established ∧
    openIssue (voluntaryClassificationPending.binds paper 125) ∧
    ({death with change := .lossOfCapacity}.noExclusionFromLaterEvent paper issued 125).established ∧
    ({death with act.atTime := 91}.noExclusionFromLaterEvent paper issued 125).established false ∧
    openIssue ({death with issuer := "Unbeteiligter anderer Emittent"}.noExclusionFromLaterEvent paper issued 125) := by decide

theorem an_unrelated_voluntary_issue_remains_open_as_to_this_paper :
    openIssue ({issued with key.document := "Andere Urkunde"}.involuntary paper 125) := by decide

theorem objections_about_the_specific_paper_and_current_holder_can_be_examined_even_before_validity_is_decided :
    let otherwise := {paper with issuerCapableAndEffectiveWhenSigned := .no}
    (otherwise.issued 125 holderClaimSource).established false ∧
    ((Objection.issueValidity otherwise.signedAt.name .yes).available otherwise issued (holdings 125) 125).established ∧
    ((Objection.instrumentTerms key .yes).available paper issued (holdings 125) 125).established ∧
    ((Objection.immediateAgainstHolder key key.issuer bearer "Gegenrecht gegen Bastian" .yes).available paper issued (holdings 125) 125).established ∧
    openIssue ((Objection.immediateAgainstHolder key key.issuer "Vormaliger Inhaber" "Andere Rechtssache" .yes).available paper issued (holdings 125) 125) ∧
    ((Objection.onlyAbsentVoluntaryRelease .yes).available paper stolen (holdings 125) 125).established false := by decide

theorem the_absent_will_defence_is_excluded_by_proved_voluntary_or_proved_involuntary_issuance :
    (issued.binds paper 125).established ∧
    ((Objection.onlyAbsentVoluntaryRelease .yes).available paper issued (holdings 125) 125).established false ∧
    ((Objection.onlyAbsentVoluntaryRelease .yes).available paper stolen (holdings 125) 125).established false ∧
    openIssue ((Objection.onlyAbsentVoluntaryRelease .yes).available paper voluntaryClassificationPending (holdings 125) 125) :=
  by decide

theorem only_actual_receipt_of_the_document_gives_issuer_title_and_a_concurrent_offer_can_support_performance :
    (handoff.claimAgainstSurrender paper issued 125).established ∧
    (handoff.issuerAcquiresOwnership paper issued 125).established false ∧
    (exactPhysical.issuerAcquiresOwnership paper issued 125).established ∧
    (exactPhysical.acquiresDespiteLackOfDisposal paper issued 125).established ∧
    (exactPhysical.claimAgainstSurrender paper issued 125).established false ∧
    ({handoff with remainsAssignedToThisDemandAtAssessment := .no}.claimAgainstSurrender paper issued 125).established false ∧
    openIssue ({exactPhysical with receiver := "Andere Person"}.issuerAcquiresOwnership paper issued 125) := by decide

#print axioms the_current_holder_can_demand_only_the_promised_due_performance_when_entitled_to_dispose
#print axioms paying_the_verified_bearer_is_different_from_the_bearers_legal_claim_or_the_proved_amount
#print axioms printed_name_is_adequate_under_the_ordinary_rule_while_a_specific_clause_can_change_it
#print axioms a_foreign_or_failed_scope_review_of_a_special_clause_does_not_refute_the_current_paper
#print axioms involuntary_circulation_is_bound_to_the_actual_issued_document_and_its_cause
#print axioms the_separate_death_result_holds_even_when_the_legal_route_is_open
#print axioms an_unrelated_voluntary_issue_remains_open_as_to_this_paper
#print axioms objections_about_the_specific_paper_and_current_holder_can_be_examined_even_before_validity_is_decided
#print axioms the_absent_will_defence_is_excluded_by_proved_voluntary_or_proved_involuntary_issuance
#print axioms only_actual_receipt_of_the_document_gives_issuer_title_and_a_concurrent_offer_can_support_performance

theorem failure_to_exclude_a_special_signature_requirement_leaves_the_actual_issuance_open :
    openIssue ({paper with signatureRules := .ordinary .no}.issued 125 holderClaimSource) ∧
    openIssue ({paper with signatureRules := .ordinary .unknown}.issued 125 holderClaimSource) ∧
    (({paper with signatureRules := .ordinary .disputed}.issued 125 holderClaimSource).gaps.any (fun premise : Premise => premise.evidence == Evidence.disputed)) ∧
    (paper.issued 125 holderClaimSource).established := by decide

#print axioms failure_to_exclude_a_special_signature_requirement_leaves_the_actual_issuance_open

end GermanLegalLean.Verification.IndependentBearerPaper
