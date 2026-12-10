import GermanLegalLean.Statutes.BGB.PostDivorceAgreement

namespace GermanLegalLean.Verification.IndependentPostDivorceAgreement

open GermanLegalLean.BGB

open MarriageImpediments (Key)

private def family : Key := ⟨"Ehe HW19", "Geschiedene Eheperson Beate Arndt", "Geschiedene Eheperson Tobias Umland"⟩
private def caseRecord : DivorceRequirements.Case := ⟨family,"Scheidungssache D71","Zuständiges Familiengericht",190,700,.unknown,.yes⟩
private def petition : DivorceRequirements.Petition := ⟨family,caseRecord.proceeding,"Antrag A38",family.first,.known 330,.yes,.yes⟩
private def ruling : DivorceRequirements.Decision := ⟨family,caseRecord.proceeding,caseRecord.familyCourt,petition.petition,
  "Scheidungsbeschluss GD7",.known 425,.known 470,.yes,.unknown,.unknown⟩

open PostDivorceAgreement

private def undisclosed (g : Guard) : Bool := !g.established && !g.established false
private def context : PostDivorceAgreement.Context := ⟨family,190,700,.yes⟩
private def agreementKey : AgreementKey := ⟨family,"Vertrag über künftige Unterhaltszahlungen A71","Exakt vereinbarte Unterhaltsforderung U117"⟩
private def concluded : Agreement := ⟨agreementKey,.known 424,.yes,.unknown,.unknown⟩
private def timing := DivorceTiming.confirmed caseRecord petition ruling
private def completeUnrecorded : FormReview := ⟨none,none,.yes⟩
private def closedAfter := {concluded with concludedAt := .known 510}
private def onFinality := {concluded with concludedAt := .known 470}
private def document : NotarialRecording := ⟨agreementKey,"NOT 6717",.known 424,.yes⟩
private def notarized : FormReview := ⟨some document,none,.yes⟩

theorem statutory_form_defect_is_proven_only_for_an_actual_pre_final_agreement_with_forms_closed :
    (concluded.formRequired context timing).established ∧
    (completeUnrecorded.defective concluded context timing).established ∧
    (notarized.adequate concluded context timing).established ∧
    (notarized.defective concluded context timing).established false ∧
    undisclosed (({completeUnrecorded with allApplicableFormRoutesAreCompletelyReviewed := .unknown} : FormReview).defective concluded context timing) ∧
    (closedAfter.formRequired context timing).established false ∧
    (completeUnrecorded.adequate closedAfter context timing).established ∧
    undisclosed (onFinality.formRequired context timing) ∧
    ({onFinality with concludedBeforeFinalityWithinSameTick := .yes}.formRequired context timing).established ∧
    ({onFinality with concludedBeforeFinalityWithinSameTick := .no}.formRequired context timing).established false :=
  by decide

private def record : CourtRecord := ⟨agreementKey,caseRecord.proceeding,caseRecord.familyCourt,"Protokoll N85 mit Anlage F8",
  .divorce,.known 424,.yes,.no,.yes,.yes,.unknown⟩
private def recordForm : FormReview := ⟨none,some record,.yes⟩
private def nonSettlement := {record with kind := .regularSettlement}
private def settlement := {nonSettlement with actualJudicialSettlement := .yes}

theorem qualified_procedure_and_a_proper_transcript_are_independent_of_settlement_formalities_in_matrimonial_cases :
    (record.replaces concluded context).established ∧
    (recordForm.adequate concluded context timing).established ∧
    (nonSettlement.replaces concluded context).established false ∧
    (settlement.replaces concluded context).established ∧
    ({record with kind := .maritalStatus}.replaces concluded context).established ∧
    ({record with kind := .unrelated}.replaces concluded context).established false ∧
    undisclosed ({record with key.portion := "Anderer Teil oder andere Abrede"}.replaces concluded context) ∧
    undisclosed ({record with properCourtAndProcedureForThisMatter := .unknown}.replaces concluded context) := by decide

private def preparedForMarriage := {concluded with concludedAt := .known 182}
private def earlyDocument := {document with recording := .known 182}
private def preMaritalForm : FormReview := ⟨some earlyDocument,none,.yes⟩

private def legallyBoundEarlier : Agreement := {preparedForMarriage with prospectivelyAndLawfullyAgreedForThisLaterMarriage := .yes}
private def earlierDeclared := {record with recorded := .known 419}

theorem a_legally_bound_prenuptial_contract_and_legally_adopted_earlier_transcripts_are_independently_testable :
    (preparedForMarriage.relates context).established ∧
    undisclosed (preparedForMarriage.scope context) ∧
    (legallyBoundEarlier.formRequired context timing).established ∧
    (preMaritalForm.adequate legallyBoundEarlier context timing).established ∧
    ({preparedForMarriage with prospectivelyAndLawfullyAgreedForThisLaterMarriage := .no}.scope context).established false ∧
    undisclosed (earlierDeclared.replaces concluded context) ∧
    ({earlierDeclared with earlierRecordedDeclarationsLegallyUsedUnchangedAtConclusion := .yes}.replaces concluded context).established ∧
    ({earlierDeclared with earlierRecordedDeclarationsLegallyUsedUnchangedAtConclusion := .no}.replaces concluded context).established false ∧
    ({earlierDeclared with recorded := .known 429}.replaces concluded context).established false :=
  by decide

#print axioms statutory_form_defect_is_proven_only_for_an_actual_pre_final_agreement_with_forms_closed
#print axioms qualified_procedure_and_a_proper_transcript_are_independent_of_settlement_formalities_in_matrimonial_cases
#print axioms a_legally_bound_prenuptial_contract_and_legally_adopted_earlier_transcripts_are_independently_testable

end GermanLegalLean.Verification.IndependentPostDivorceAgreement
