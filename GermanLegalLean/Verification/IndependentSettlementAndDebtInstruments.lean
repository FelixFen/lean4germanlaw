import GermanLegalLean.Statutes.BGB.DebtInstruments

namespace GermanLegalLean.Verification.IndependentSettlementAndDebtInstruments

open GermanLegalLean.BGB

open SettlementAgreements DebtInstruments
open PerformanceBreach (Occurrence)

set_option maxRecDepth 32000
set_option maxHeartbeats 40000000

private def creditor := "Ursula Buchholz"
private def debtor := "Harald Engler"
private def disputeId := "Vergleich Z19"
private def actName := "Urkunde I73"
private def matter : Relation := ⟨"Auftrag zur Dachreparatur 39",debtor,creditor⟩
private def otherwise : Relation := ⟨"Anderer Auftrag 67",debtor,creditor⟩

private def settlement : Bargain :=
  ⟨disputeId,matter,⟨"Vertragsschluss Z19",177,.yes⟩,.insecureRealization matter "Werklohnforderung 39/1" .yes,
    ⟨disputeId,debtor,creditor,"Feste Ratenzahlung statt streitiger Tilgungsdauer",.yes⟩,
    ⟨disputeId,creditor,debtor,"Abschlag von 40 Prozent",.yes⟩,.yes,.yes⟩

private def falseFoundation : BasisFact := ⟨disputeId,"Erlös einer bereits erfolgten Veräußerung",177,.fixedByAgreement .yes,.yes,.yes⟩
private def evidenceFile : FactFile := ⟨[falseFoundation],.yes⟩
private def openIssue (g : Guard) : Bool := !g.established && !g.established false
private def hasDispute (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

private def key : DebtInstruments.Key := ⟨"Schuldvertrag TZ1",⟨"Werklohnforderung 39/1",matter.subject,creditor,debtor⟩⟩
private def debtContract : Instrument := {
  key := key
  classification := .independentPromise .yes
  issue := ⟨actName,174,.yes⟩
  recipient := creditor
  acceptance := ⟨"Annahme beim Abschluss TZ1",177,.yes⟩
  received := some (.assessed ⟨actName,creditor,⟨174,175,.yes,.yes⟩,.yes⟩)
  medium := .onlyOral .yes
  operativeIssueFromDebtor := .yes
  agreementOnThisInstrument := .yes
  versionApplies := .yes
}
private def reviewed : Review :=
  ⟨debtContract,.nonCommercial key .yes,⟨none,none,.yes,.yes⟩,.ordinary .yes,190⟩
private def electronic : Review := {reviewed with instrument.medium := .electronic .yes}
private def signedDeclaration : Form.DeclarationFacts := {actualDocument := .yes, handwrittenNameSignature := .yes}
private def acknowledged : Review := {reviewed with instrument.classification := .acknowledgment .yes}
private def deed : SpecialForm :=
  ⟨key,actName,"§ 311b Abs. 1 BGB für das anerkannte Schuldverhältnis",.creationOfAcknowledgedDebt key.debt,
    .notarial,.yes,.yes,{declarations := .bilateral {} {},jointNotarialRecording := .yes}⟩

private def account : Accounting := ⟨"Abrechnung AW29",matter,⟨"Billigung der Abrechnung AW29",169,.yes⟩,.yes,.unknown⟩
private def bargainBasis : SettlementBasis := ⟨settlement,⟨[],.yes⟩,.yes,.yes⟩

theorem uncertainty_of_realization_and_actual_concessions_support_only_the_identified_bargain :
    (settlement.isSettlement 190).established ∧
    (({settlement with originalPosition := .insecureRealization matter "Werklohnforderung 39/1" .no}).isSettlement 190).established false ∧
    openIssue (({settlement with originalPosition := .insecureRealization otherwise "Entgelt aus einem anderen Auftrag" .yes}).isSettlement 190) ∧
    (({settlement with secondContribution.legallyConcededToResolveThisMatter := .no}).isSettlement 190).established false ∧
    (({settlement with agreedToRemoveThisDispute := .no}).isSettlement 190).established false := by decide

theorem falsity_makes_the_bargain_ineffective_only_with_a_fixed_basis_and_the_dispute_counterfactual :
    (evidenceFile.invalidUnder779 settlement 190).established ∧
    ((FactFile.mk [{falseFoundation with role := .itselfDisputed .yes}] .yes).invalidUnder779 settlement 190).established false ∧
    ((FactFile.mk [{falseFoundation with differsFromRealityAtConclusion := .no}] .yes).invalidUnder779 settlement 190).established false ∧
    ((FactFile.mk [{falseFoundation with noDisputeOrUncertaintyHadThePartiesKnown := .no}] .yes).invalidUnder779 settlement 190).established false ∧
    openIssue ((FactFile.mk [{falseFoundation with noDisputeOrUncertaintyHadThePartiesKnown := .unknown}] .yes).invalidUnder779 settlement 190) := by decide

theorem a_real_collision_of_fixed_and_negated_legal_basis_stays_open :
    let contradictory := ⟨[falseFoundation,{falseFoundation with role := .itselfDisputed .yes}],.yes⟩
    hasDispute (FactFile.invalidUnder779 contradictory settlement 190) ∧
    openIssue (FactFile.invalidUnder779 contradictory settlement 190) := by decide

theorem partial_and_complementary_review_support_a_confirmed_material_basis_in_either_order :
    let incomplete := {falseFoundation with noDisputeOrUncertaintyHadThePartiesKnown := .unknown}
    let counterfactualOnly := {falseFoundation with role := .unknown,differsFromRealityAtConclusion := .unknown}
    let forward := (FactFile.mk [incomplete,counterfactualOnly] .yes).invalidUnder779 settlement 190
    let reversed := (FactFile.mk [counterfactualOnly,incomplete] .yes).invalidUnder779 settlement 190
    forward.established ∧ reversed.established ∧
    ((FactFile.mk [falseFoundation,incomplete] .yes).invalidUnder779 settlement 190).established ∧
    !((forward.premises ++ reversed.premises).any (·.evidence == .disputed)) := by decide

theorem historical_recipient_and_timing_belong_to_the_giving_of_the_promise :
    (reviewed.ordinaryWritingRequired .independentPromise).established ∧
    (reviewed.formDefect .independentPromise).established ∧
    ({reviewed with instrument.medium := .signed signedDeclaration}.formSatisfied .independentPromise).established ∧
    ({reviewed with instrument.classification := .other .yes}.ordinaryWritingRequired .independentPromise).established false ∧
    openIssue ({reviewed with instrument.received := some (.assessed ⟨actName,"Anderer Empfänger",⟨174,175,.yes,.yes⟩,.yes⟩)}.ordinaryWritingRequired .independentPromise) ∧
    hasDispute ({reviewed with instrument.received := some (.assessed ⟨actName,creditor,⟨173,175,.yes,.yes⟩,.yes⟩)}.ordinaryWritingRequired .independentPromise) := by decide

theorem the_statutory_electronic_bar_is_displaced_by_the_debtors_commercial_transaction :
    (electronic.electronicBar .independentPromise).established ∧
    (electronic.formDefect .independentPromise).established ∧
    ({electronic with commercial := .transactional key .yes}.formSatisfied .independentPromise).established ∧
    ({electronic with commercial := .transactional key .yes}.electronicBar .independentPromise).established false ∧
    openIssue ({electronic with commercial := .transactional {key with debt.debtor := "Anderer Kaufmann"} .yes}.formSatisfied .independentPromise) := by decide

theorem section_782_demands_the_very_accounting_or_the_very_operative_compromise :
    ({reviewed with basis.accounting := some account}.accountingExemption .independentPromise).established ∧
    ({reviewed with basis.accounting := some account}.formSatisfied .independentPromise).established ∧
    ({reviewed with basis.accounting := some {account with resultDecisiveForThisInstrument := .no}}.formDefect .independentPromise).established ∧
    openIssue ({reviewed with basis.accounting := some {account with relation := otherwise}}.formSatisfied .independentPromise) ∧
    ({reviewed with basis.settlement := some bargainBasis}.settlementExemption .independentPromise).established ∧
    ({reviewed with basis.settlement := some {bargainBasis with foundations := evidenceFile}}.formDefect .independentPromise).established := by decide

theorem commercial_emission_and_accounting_exemption_preserve_the_special_form_of_the_acknowledged_debt :
    let special := {acknowledged with
      commercial := .transactional key .yes
      basis.accounting := some account
      form := .special deed}
    (special.specialRequirement .acknowledgment).established ∧
    (special.accountingExemption .acknowledgment).established ∧
    hasDispute (special.formSatisfied .acknowledgment) ∧
    ({special with instrument.medium := .unknown}.formSatisfied .acknowledgment).established ∧
    openIssue ({special with form := .special {deed with prescribedFor := .creationOfAcknowledgedDebt {key.debt with obligation := "Fremde Forderung"}}}.formSatisfied .acknowledgment) := by decide

private def specialWriting : SpecialForm := {
  deed with
  kind := .written
  facts := {
    declarations := .bilateral signedDeclaration signedDeclaration
    samePaperDocument := .yes
    electronicReplacementExcluded := .yes
  }
}

private def electronicSignature : Form.DeclarationFacts :=
  {actualElectronicDocument := .yes,addedName := .yes,ownQualifiedSignature := .yes}
private def permittedElectronicWriting : SpecialForm := {
  specialWriting with
  facts := {
    declarations := .bilateral electronicSignature electronicSignature
    equalElectronicDocuments := .yes
    electronicReplacementExcluded := .no
  }
}

theorem an_exclusively_electronic_issue_can_match_an_allowed_equivalent_but_conflicts_with_proved_paper :
    let paper := {acknowledged with form := .special specialWriting, instrument.medium := .electronic .yes}
    let qes := {acknowledged with form := .special permittedElectronicWriting, instrument.medium := .electronic .yes}
    (paper.specialRequirement .acknowledgment).established ∧
    openIssue (paper.formSatisfied .acknowledgment) ∧ hasDispute (paper.formSatisfied .acknowledgment) ∧
    (qes.formSatisfied .acknowledgment).established ∧
    !((qes.formSatisfied .acknowledgment).premises.any (·.evidence == .disputed)) := by decide

#print axioms uncertainty_of_realization_and_actual_concessions_support_only_the_identified_bargain
#print axioms falsity_makes_the_bargain_ineffective_only_with_a_fixed_basis_and_the_dispute_counterfactual
#print axioms a_real_collision_of_fixed_and_negated_legal_basis_stays_open
#print axioms partial_and_complementary_review_support_a_confirmed_material_basis_in_either_order
#print axioms historical_recipient_and_timing_belong_to_the_giving_of_the_promise
#print axioms the_statutory_electronic_bar_is_displaced_by_the_debtors_commercial_transaction
#print axioms section_782_demands_the_very_accounting_or_the_very_operative_compromise
#print axioms commercial_emission_and_accounting_exemption_preserve_the_special_form_of_the_acknowledged_debt
#print axioms an_exclusively_electronic_issue_can_match_an_allowed_equivalent_but_conflicts_with_proved_paper

end GermanLegalLean.Verification.IndependentSettlementAndDebtInstruments
