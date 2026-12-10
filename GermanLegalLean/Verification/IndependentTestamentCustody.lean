import GermanLegalLean.Statutes.BGB.TestamentCustodyAndReturn

namespace GermanLegalLean.Verification.IndependentTestamentCustody

open GermanLegalLean.BGB
open GermanLegalLean.BGB.TestamentaryDesignations (Will)
open GermanLegalLean.BGB.InheritanceAcceptance (Observed)
open GermanLegalLean.BGB.TestamentCustodyAndReturn

private def w : Will :=
  ⟨⟨"Verwahrungsakte N42","Rückgabe aus besonderer amtlicher Verwahrung",910,.yes⟩,
    "Einzeltestament O9","Anke Seitz",Observed.at 110⟩
private def handwritten : HandwrittenTestament.Review :=
  ⟨⟨w,.yes,.personal w.testator .yes⟩,
    ⟨w.id,w.testator,110,some 44,⟨.noCoveredCauseAfterReview,.no,.no,.no,.no⟩⟩,
    .yes,.givenAndFamilyName .yes,.yes,⟨.omitted,.no,.unknown,.unknown⟩,⟨.omitted,.no,.unknown,.unknown⟩⟩
private def court := "Amtsgericht Feldtal"
private def original := "Eigenhändige Urschrift N42-B"
private def filed : FilingRequest := ⟨w.review.caseId,w.id,w.testator,court,⟨"Verwahrungswunsch am Schalter",170,.yes⟩,.yes,.yes⟩
private def held : Storage := ⟨w,original,court,.holographic,.specialUnder2248,
  ⟨"Gerichtliche Aufnahme N42",240,.yes⟩,.yes,.yes,some ⟨filed.requested,.yes⟩⟩
private def notarised : Storage := {held with establishedForm := .notarial,basis := .otherOfficialCustody}
private def mayoral : Storage := {held with establishedForm := .mayorEmergency,basis := .otherOfficialCustody}
private def demanded : ReturnRequest := ⟨w.review.caseId,original,w.testator,court,
  ⟨"Rücknahmewunsch in Akte N42",290,.yes⟩,.yes,.yes⟩
private def givenBack : ActualReturn := ⟨w.review.caseId,original,court,.testatorPersonally w.testator .yes,
  ⟨"Persönliche Übergabe der Urschrift",350,.yes⟩,.yes,.yes⟩
private def notice : ReturnNotice :=
  ⟨court,original,givenBack.handedBack.name,.yes,.yes,.yes⟩

private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def showsDispute (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 22000
set_option maxHeartbeats 42000000

theorem filing_duty_requires_a_qualifying_personal_request_without_proving_completed_intake :
    let noIntake := {held with admitted.established := .no}
    let wrongApplicant := {filed with applicant := "Marie Struve"}
    (filed.owed handwritten).established ∧ (filed.completed handwritten held).established ∧
    (wrongApplicant.owed handwritten).established false ∧
    (filed.completed handwritten noIntake).established false :=
  by decide +kernel

theorem actual_personal_release_distinguishes_notarial_mayoral_and_holographic_effects :
    let proxy := {givenBack with recipient := .otherPerson "Bevollmächtigte Marie Struve"}
    let unknownPerson := {givenBack with recipient := .unknown}
    let privateStorage := {notarised with basis := .privateKeeping}
    let otherPaper := {givenBack with original := "Verwahrschein statt Urschrift"}
    (demanded.mayDemand held).established ∧ (demanded.mayDemand notarised).established ∧
    (givenBack.deemedRevocation notarised).established ∧ (givenBack.deemedRevocation mayoral).established ∧
    (givenBack.exemptFromRevocationEffect held).established ∧ (givenBack.deemedRevocation held).established false ∧
    (proxy.deemedRevocation notarised).established false ∧ openGuard (unknownPerson.deemedRevocation notarised) ∧
    (givenBack.deemedRevocation privateStorage).established false ∧
    (otherPaper.deemedRevocation notarised).established false :=
  by decide +kernel

theorem missing_warning_or_misassigned_note_does_not_change_the_statutory_fiction :
    let omitted := {notice with legalEffectWasExplained := .no}
    let unsigned := {notice with noticeWasMarkedOnTheOriginal := .no}
    let missingFile := {notice with bothActionsWereEnteredInTheFile := .no}
    let wrongNotice := {notice with original := "Anderes geerbtes Testament"}
    (givenBack.deemedRevocation notarised).established ∧ (givenBack.adviceOwed notarised).established ∧
    (notice.complied givenBack notarised).established ∧
    (omitted.complied givenBack notarised).established false ∧
    (unsigned.complied givenBack notarised).established false ∧
    (missingFile.complied givenBack notarised).established false ∧
    (wrongNotice.complied givenBack notarised).established false :=
  by decide +kernel

theorem the_right_to_request_return_exists_before_its_exercise :
    let noApplication := {demanded with received.established := .no}
    held.returnRulesApply.established ∧
    (noApplication.mayDemand held).established ∧
    (noApplication.finding held).guard.established ∧
    (noApplication.exercised held).established false ∧
    (demanded.exercised held).established :=
  by decide +kernel

theorem the_report_keeps_actual_handover_separate_from_the_specific_legal_return_rule :
    let witnessWill := {notarised with establishedForm := .witnesses}
    (givenBack.toTestator witnessWill).established ∧
    (givenBack.deemedRevocation witnessWill).established false ∧
    (givenBack.findings witnessWill).any (fun item =>
      item.id == "2256-stored-original-factually-handed-back-personally" && item.guard.established) ∧
    (givenBack.findings witnessWill).any (fun item =>
      item.id == "2256-personal-return-is-verified-under-the-applicable-return-rules" &&
        item.guard.established false) :=
  by decide +kernel

theorem opposed_legal_forms_stay_disputed_without_prejudging_the_actual_handover :
    let incompatible := {held with establishedForm := .notarial}
    showsDispute incompatible.specialHolographic ∧
    (incompatible.official revocationSource).established ∧ (givenBack.toTestator incompatible).established ∧
    openGuard (givenBack.deemedRevocation incompatible) ∧ showsDispute (givenBack.deemedRevocation incompatible) :=
  by decide +kernel

theorem two_positively_attested_events_with_the_same_identifier_report_conflict :
    let aliased := {givenBack with handedBack.name := held.admitted.name}
    let g := aliased.identified held personalSource
    openGuard g ∧ showsDispute g :=
  by decide +kernel

theorem the_specific_intake_needs_a_directly_bound_filing_request_record :
    let earlierRequest := {filed with requested := ⟨"Früheres weiteres Verwahrungsverlangen",160,.yes⟩}
    let noLink := {held with intakeLink := none}
    let mismatchedTime := {filed with requested.atTime := 183}
    openGuard (earlierRequest.completed handwritten held) ∧
    (filed.completed handwritten held).established ∧
    openGuard (filed.completed handwritten noLink) ∧
    showsDispute (mismatchedTime.completed handwritten held) :=
  by decide +kernel

#print axioms filing_duty_requires_a_qualifying_personal_request_without_proving_completed_intake
#print axioms actual_personal_release_distinguishes_notarial_mayoral_and_holographic_effects
#print axioms missing_warning_or_misassigned_note_does_not_change_the_statutory_fiction
#print axioms the_right_to_request_return_exists_before_its_exercise
#print axioms the_report_keeps_actual_handover_separate_from_the_specific_legal_return_rule
#print axioms opposed_legal_forms_stay_disputed_without_prejudging_the_actual_handover
#print axioms two_positively_attested_events_with_the_same_identifier_report_conflict
#print axioms the_specific_intake_needs_a_directly_bound_filing_request_record

end GermanLegalLean.Verification.IndependentTestamentCustody
