import GermanLegalLean.Statutes.BGB.OrdinaryTestamentForms

namespace GermanLegalLean.BGB.IndependentOrdinaryTestament

open TestamentaryDesignations (Will)
open TestamentaryDesignations.Execution (Facts)
open TestamentaryCapacity (Assessment CognitiveAssessment)
open OrdinaryTestamentForms
open InheritanceAcceptance (Observed)

set_option maxRecDepth 46000
set_option maxHeartbeats 40000000

private def refuted (g : Guard) : Bool := g.established false
private def opened (g : Guard) : Bool := !g.established && !g.established false

private def testament : Will :=
  ⟨⟨"Nachlassakte E52","Feststellung der ordentlichen Errichtung",240,.yes⟩,
   "Testament N15","Rosa Albrecht",Observed.at 144⟩
private def declaration : Facts := ⟨testament,.yes,.personal testament.testator .yes⟩
private def lucid : CognitiveAssessment := ⟨.noCoveredCauseAfterReview,.no,.no,.no,.no⟩
private def incapacity : CognitiveAssessment := ⟨.impairedConsciousness .yes,.no,.no,.yes,.yes⟩
private def atAge (age : Nat) : Assessment := ⟨testament.id,testament.testator,144,some age,lucid⟩

theorem eligibility_and_consent_use_the_completed_age_at_the_act :
    ((atAge 15).ageBars testament).established ∧ refuted ((atAge 15).mayMakeWill testament) ∧
    ((atAge 16).mayMakeWill testament).established ∧ ((atAge 17).mayMakeWill testament).established ∧
    ((atAge 18).mayMakeWill testament).established ∧ ((atAge 16).consentUnnecessary testament).established ∧
    refuted ((atAge 18).consentUnnecessary testament) ∧
    refuted ({atAge 22 with atExecution := 149}.mayMakeWill testament) ∧
    opened ({atAge 22 with completedAge := none}.mayMakeWill testament) :=
  by decide +kernel

theorem an_act_specific_impairment_may_defeat_either_required_cognitive_ability :
    let absentInsight : CognitiveAssessment := ⟨.pathologicalMentalDisorder .yes,.yes,.yes,.unknown,.unknown⟩
    let diagnosisOnly : CognitiveAssessment := ⟨.pathologicalMentalDisorder .yes,.unknown,.unknown,.unknown,.unknown⟩
    let intactDespiteDiagnosis : CognitiveAssessment := ⟨.mentalWeakness .yes,.no,.unknown,.no,.unknown⟩
    ({atAge 40 with cognition := incapacity}.mentalExclusion testament).established ∧
    ({atAge 40 with cognition := absentInsight}.mentalExclusion testament).established ∧
    refuted ({atAge 40 with cognition := incapacity,atExecution := 150}.mentalExclusion testament) ∧
    opened ({atAge 40 with cognition := diagnosisOnly}.mayMakeWill testament) ∧
    ({atAge 40 with cognition := intactDespiteDiagnosis}.mayMakeWill testament).established ∧
    opened ({atAge 40 with cognition := {incapacity with inabilityToActFollowsFromThisCause := .unknown}}.mayMakeWill testament) :=
  by decide +kernel

private def date : Deadlines.Date := Std.Time.PlainDate.ofYearMonthDayClip 2026 2 2
private def written : HandwrittenTestament.Review :=
  ⟨declaration,atAge 40,.yes,.givenAndFamilyName .yes,.yes,
   ⟨.complete date,.unknown,.unknown,.unknown⟩,
   ⟨.complete "Oker",.unknown,.unknown,.unknown⟩⟩

theorem the_holographic_title_requires_handwriting_signature_and_the_specific_form_capacity :
    written.formSatisfied.established ∧
    refuted ({written with wholeDeclarationWrittenByTestatorByHand := .no}.formSatisfied) ∧
    refuted ({written with signature := .absent}.formSatisfied) ∧
    ({written with signature := .other .yes .yes .yes}.formSatisfied).established ∧
    refuted ({written with signature := .other .yes .yes .no}.formSatisfied) ∧
    opened ({written with signature := .other .yes .unknown .yes}.formSatisfied) ∧
    refuted ({written with capacity := atAge 16}.formSatisfied) ∧
    refuted ({written with canReadWrittenMatterAtExecution := .no}.formSatisfied) :=
  by decide +kernel

theorem only_the_doubt_caused_by_each_missing_indication_calls_for_the_respective_other_finding :
    let bothAbsent := {written with date := ⟨.omitted,.no,.unknown,.unknown⟩,place := ⟨.omitted,.no,.unknown,.unknown⟩}
    let doubts := {bothAbsent with date.doubtsAreDueToTheOmission := .yes,place.doubtsAreDueToTheOmission := .yes}
    let onlyDateSolved := {doubts with date.necessaryFactsCanBeEstablishedOtherwise := .yes}
    let bothSolved := {onlyDateSolved with place.necessaryFactsCanBeEstablishedOtherwise := .yes}
    bothAbsent.formSatisfied.established ∧ opened doubts.formSatisfied ∧ opened onlyDateSolved.formSatisfied ∧
    bothSolved.formSatisfied.established ∧
    refuted ({onlyDateSolved with place.necessaryFactsCanBeEstablishedOtherwise := .no}.formSatisfied) :=
  by decide +kernel

private def minutes : NotarialRecord :=
  ⟨testament.id,testament.testator,"Notar Lorenz Bach","Niederschrift R47",144,.yes,.yes,.yes,.yes,.yes,.signedRecord .yes,.paper,.yes⟩
private def reader : ReadingAssessment := ⟨testament.id,testament.testator,minutes.notary,144,.no,.no⟩
private def direct : NotarialAttempt := ⟨minutes,.direct .spoken .yes,reader⟩
private def handed (presentation : Presentation) : DeliveredWriting :=
  ⟨testament.id,"Schriftstück M32",testament.testator,minutes.notary,Observed.at 144,presentation,
   .anotherPerson "Volker Wedel",.yes,minutes.record,.yes⟩
private def openedSheet : NotarialAttempt := ⟨minutes,.delivered (handed .openWriting),reader⟩
private def closedSheet : NotarialAttempt := ⟨minutes,.delivered (handed .closedWriting),reader⟩
private def combined (attempt : NotarialAttempt) (age : Nat := 40) : Review :=
  ⟨declaration,atAge age,some attempt,none⟩

theorem the_public_route_distinguishes_personal_declaration_and_linked_delivery_with_the_required_record :
    let noRecord := {handed .openWriting with recordEstablishesActualHandover := .no}
    let laterDelivery := {handed .openWriting with delivery := Observed.at 150}
    let noAdoption := {handed .openWriting with accompaniesDeclarationThatWritingContainsLastWill := .no}
    (direct.directlyDeclared declaration).established ∧ refuted (direct.delivered declaration) ∧
    (openedSheet.thirdPartyText declaration).established ∧
    (combined openedSheet).publicForm.established ∧ (combined closedSheet).publicForm.established ∧
    refuted ((combined {openedSheet with mode := .delivered noRecord}).publicForm) ∧
    refuted ((combined {openedSheet with mode := .delivered laterDelivery}).publicForm) ∧
    refuted ((combined {openedSheet with mode := .delivered noAdoption}).publicForm) :=
  by decide +kernel

theorem sealed_delivery_and_inability_to_read_and_alternative_notarial_communication_remain_distinct :
    let byAccount := {openedSheet with reading.reportsBeingUnableToRead := .yes}
    let byConviction := {closedSheet with reading.notaryConvincedOfInabilityToRead := .yes}
    let ambiguous := {closedSheet with reading.notaryConvincedOfInabilityToRead := .unknown}
    let legalAlternative := {direct with
      mode := .direct (.otherLegallySufficient .yes) .yes
      reading.notaryConvincedOfInabilityToRead := .yes}
    (combined direct 16).capacityAndOrdinaryForm.established ∧
    (combined openedSheet 17).capacityAndOrdinaryForm.established ∧
    refuted ((combined closedSheet 17).publicForm) ∧ refuted ((combined direct 15).capacityAndOrdinaryForm) ∧
    (byAccount.reading.onlyDirect minutes).established ∧ (byConviction.reading.onlyDirect minutes).established ∧
    refuted ((combined byAccount).publicForm) ∧ refuted ((combined byConviction).publicForm) ∧
    opened ((combined ambiguous).publicForm) ∧ (combined legalAlternative).publicForm.established :=
  by decide +kernel

theorem the_signature_exception_and_the_electronic_medium_do_not_supply_other_form_requirements :
    let envelope := {openedSheet with record.signature := .signedEnvelope .yes .yes}
    let foreignEnvelope := {openedSheet with record.signature := .signedEnvelope .no .yes}
    let electronic := {openedSheet with record.medium := .electronic .yes}
    (combined envelope 17).publicForm.established ∧
    refuted ((combined foreignEnvelope).publicForm) ∧
    refuted ((combined {envelope with record.containsTheRequiredDeclarationsAndParticipants := .no}).publicForm) ∧
    opened ((combined {electronic with record.medium := .electronic .unknown}).publicForm) ∧
    (combined electronic).publicForm.established :=
  by decide +kernel

theorem a_proven_handover_remains_supported_despite_a_legally_barred_route :
    let minor := combined closedSheet 17
    let cannotRead := combined {openedSheet with reading.reportsBeingUnableToRead := .yes}
    let noMinutesFinding := combined {openedSheet with mode := .delivered {
      handed .openWriting with recordEstablishesActualHandover := .no }}
    refuted minor.publicForm ∧
    minor.findings.any (fun f => f.id == "2232-sealed-writing-actually-delivered" && f.guard.established) ∧
    refuted cannotRead.publicForm ∧
    cannotRead.findings.any (fun f => f.id == "2232-open-writing-actually-delivered" && f.guard.established) ∧
    refuted noMinutesFinding.publicForm ∧
    noMinutesFinding.findings.any (fun f =>
      f.id == "2232-open-writing-actually-delivered" && f.guard.established) :=
  by decide +kernel

theorem opposing_contemporaneous_capacity_assessments_leave_the_combined_result_disputed :
    let contradictory := {written with capacity.cognition := incapacity}
    let both : Review := ⟨declaration,atAge 40,none,some contradictory⟩
    let reverse : Review := ⟨declaration,{atAge 40 with cognition := incapacity},none,some written⟩
    (contradictory.capacity.mentalExclusion testament).established ∧
    (both.capacity.mayMakeWill testament).established ∧ both.privateForm.established ∧
    opened both.capacityAndOrdinaryForm ∧ both.capacityAndOrdinaryForm.gaps.any (·.evidence == .disputed) ∧
    reverse.privateForm.established ∧ opened reverse.capacityAndOrdinaryForm ∧
    reverse.capacityAndOrdinaryForm.gaps.any (·.evidence == .disputed) :=
  by decide +kernel

theorem a_relevant_minor_age_conflict_blocks_the_sealed_form_while_an_independent_route_can_hold :
    let minor := {written with capacity := atAge 17}
    let sealed : Review := {combined closedSheet 40 with holographic := some minor}
    let personal : Review := {sealed with notarial := some direct}
    (minor.capacity.isMinor testament).established ∧ refuted (sealed.capacity.isMinor testament) ∧
    opened sealed.publicForm ∧ sealed.publicForm.gaps.any (·.evidence == .disputed) ∧
    opened sealed.capacityAndOrdinaryForm ∧ personal.publicForm.established ∧
    personal.capacityAndOrdinaryForm.established :=
  by decide +kernel

theorem disputed_minimum_age_blocks_the_combined_result_even_after_an_independent_form :
    let belowMinimum := {written with capacity := atAge 15}
    let both : Review := {combined direct 40 with holographic := some belowMinimum}
    both.publicForm.established ∧ opened both.capacityAndOrdinaryForm ∧
    both.capacityAndOrdinaryForm.gaps.any (·.evidence == .disputed) :=
  by decide +kernel

#print axioms eligibility_and_consent_use_the_completed_age_at_the_act
#print axioms an_act_specific_impairment_may_defeat_either_required_cognitive_ability
#print axioms the_holographic_title_requires_handwriting_signature_and_the_specific_form_capacity
#print axioms only_the_doubt_caused_by_each_missing_indication_calls_for_the_respective_other_finding
#print axioms the_public_route_distinguishes_personal_declaration_and_linked_delivery_with_the_required_record
#print axioms sealed_delivery_and_inability_to_read_and_alternative_notarial_communication_remain_distinct
#print axioms the_signature_exception_and_the_electronic_medium_do_not_supply_other_form_requirements
#print axioms a_proven_handover_remains_supported_despite_a_legally_barred_route
#print axioms opposing_contemporaneous_capacity_assessments_leave_the_combined_result_disputed
#print axioms a_relevant_minor_age_conflict_blocks_the_sealed_form_while_an_independent_route_can_hold
#print axioms disputed_minimum_age_blocks_the_combined_result_even_after_an_independent_form

end GermanLegalLean.BGB.IndependentOrdinaryTestament
