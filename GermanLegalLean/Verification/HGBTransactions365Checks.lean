import GermanLegalLean.Statutes.HGB.OrderInstrumentFormalitiesCases

namespace GermanLegalLean.HGB.Verification

open OrderInstrumentFormalities.Examples

theorem section_three_hundred_sixty_five_signature_evidence_not_debtor_review :
    ({ endorsement with signed := .no }.form document).established false ∧
    ({ holding with endorsements := [{ endorsement with signed := .no },successor] }.chainCheckRequired).established ∧
    ({ holding with endorsements := [{ endorsement with signed := .no },successor] }.signatureAuthenticationExcused).established ∧
    ({ holding with endorsements := [{ endorsement with signed := .no },successor] }.legitimated).established ∧
    ({ holding with endorsements := [{ endorsement with signatureApparent := .no },successor] }.legitimated).established false := by decide

theorem section_three_hundred_sixty_five_cancellation_eligible_without_provisional_payment :
    ({ proceeding with publicNoticeOpened := .no, casualty := .destroyed }.cancellable).established ∧
    ({ proceeding with publicNoticeOpened := .no, casualty := .destroyed }.provisionalPerformance).established false := by decide

private def struckBlank := { blankHolding with
  endorsements := [{ blank with crossedOut := true }], holder := "Mina" }

private def disconnectedBlank := { blankHolding with endorsements := [{ blank with maker := "Fremder" }] }

theorem section_three_hundred_sixty_five_blank_authority_requires_an_operating_appearance :
    (blankHolding.blankAction .fillOwnName).established ∧
    (struckBlank.blankAction .fillOwnName).established false ∧
    (disconnectedBlank.blankAction .deliverWithoutEndorsement).established false := by decide

#print axioms section_three_hundred_sixty_five_blank_authority_requires_an_operating_appearance
#print axioms section_three_hundred_sixty_five_signature_evidence_not_debtor_review
#print axioms section_three_hundred_sixty_five_cancellation_eligible_without_provisional_payment

end GermanLegalLean.HGB.Verification
