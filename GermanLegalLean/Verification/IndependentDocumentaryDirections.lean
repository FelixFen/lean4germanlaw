import GermanLegalLean.Statutes.BGB.DirectionPerformance

namespace GermanLegalLean.Verification.IndependentDocumentaryDirections

open GermanLegalLean.BGB

open DocumentaryDirections DirectionPerformance
open PerformanceBreach (Occurrence Record)

set_option maxRecDepth 32000
set_option maxHeartbeats 40000000

private def r := "Zahlungsempfängerin Nila Körner"
private def a := "Anweisender Manuel Küppers"
private def b := "Angewiesene Lena Ahrens"
private def k : Key := ⟨"Original 73/27",a,b,r⟩
private def hand : Handing := ⟨k.document,a,r,⟨"Aushändigung 73/27",340,.yes⟩,.yes⟩
private def money : Direction := ⟨k,.money "EUR",⟨"Ausfertigung 73/27",303,.yes⟩,hand,.yes,.yes,.yes,.yes⟩
private def goods : Direction := {money with property := .fungibles "genormte Messingbolzen M12" .yes}
private def securities : Direction := {money with property := .securities "Bezugschein S88"}
private def signedPaper : Form.DeclarationFacts :=
  {actualDocument := .yes,handwrittenNameSignature := .yes,certifiedPaperMark := .no}
private def endorsement : Acceptance :=
  ⟨k,b,r,⟨"Annahmevermerk V8",311,.yes⟩,signedPaper,
    .yes,.yes,.beforeHanding .unknown⟩
private def lateMark : Occurrence := ⟨"Späterer Vermerk V9",362,.yes⟩
private def late : Acceptance := {
  endorsement with
  placed := lateMark
  route := .afterHanding (.assessed ⟨lateMark.name,r,⟨362,368,.yes,.yes⟩,.yes⟩) .unknown
}
private def earlierOffer : SurrenderFile := .tender k.document r b ⟨"Frühere Zug-um-Zug-Offerte R1",351,.yes⟩ .yes .unknown .unknown
private def concurrentOffer : SurrenderFile := .tender k.document r b ⟨"Zug-um-Zug-Offerte R2",377,.yes⟩ .yes .unknown .yes
private def paid : ActualPerformance :=
  ⟨k,b,r,⟨"Leistung P11",385,.yes⟩,.money "EUR",.found 12400,.yes,.unknown⟩
private def drawDebt : DraweeDebt :=
  ⟨k,⟨"Werklohn B gegenüber A","BV82",a,b⟩,.money "EUR",.yes,.yes⟩
private def payerPurpose : IssuersPurpose := ⟨k,a,r,"Zuwendung an Nila M7; eigener Leistungszweck",.yes⟩
private def ledgers : ExtinguishmentLedger :=
  ⟨drawDebt.obligation,paid.performed.name,paid.performed.atTime,.money "EUR",.found 18750,.yes⟩
private def openIssue (g : Guard) : Bool := !g.established && !g.established false

theorem three_qualified_property_kinds_require_the_actual_delivery_of_the_same_document :
    (money.recipientAuthority 400).established ∧ (money.draweeAuthority 400).established ∧
    (securities.recipientAuthority 400).established ∧ (goods.draweeAuthority 400).established ∧
    ({money with property := .other .yes}.recipientAuthority 400).established false ∧
    openIssue ({money with delivered.receivedBy := "Andere Person"}.recipientAuthority 400) ∧
    openIssue ({money with delivered.isActualTransferOfOriginal := .unknown}.draweeAuthority 400) := by decide

theorem legal_acceptance_takes_effect_on_early_delivery_or_on_separately_proved_late_receipt :
    (endorsement.writtenNotation money 335).established ∧ (endorsement.effective money 335).2 = none ∧
    (endorsement.effective money 400).2 = some 340 ∧
    (late.effective money 365).2 = none ∧ (late.effective money 400).2 = some 368 ∧
    ({endorsement with acceptanceOnSameOriginal := .no}.writtenNotation money 400).established false ∧
    openIssue ({endorsement with placed.atTime := 340}.dutyToRecipient money 400) := by decide

theorem allowed_defences_cover_four_grounds_and_keep_a_real_invalidity_challenge_available :
    let ineffective := {endorsement with signature.handwrittenNameSignature := .no,signature.certifiedPaperMark := .no}
    ((DefenceReason.validityOfAcceptance ineffective.placed.name .yes).allowed ineffective money 400).established ∧
    (ineffective.dutyToRecipient money 400).established false ∧
    ((DefenceReason.textOfInstruction k.document .yes).allowed endorsement money 400).established ∧
    ((DefenceReason.textOfAcceptance endorsement.placed.name .yes).allowed endorsement money 400).established ∧
    ((DefenceReason.directAgainstRecipient b r "Unmittelbare Rechte gegen die Empfängerin" .yes).allowed endorsement money 400).established ∧
    ((DefenceReason.otherRelationship .yes).allowed endorsement money 400).established false ∧
    openIssue ((DefenceReason.textOfInstruction "Anderes Original" .yes).allowed endorsement money 400) := by decide

theorem a_future_alleged_acceptance_does_not_support_a_current_validity_objection :
    let future := {endorsement with placed.atTime := 430}
    (future.writtenNotation money 400).established false ∧
    ((DefenceReason.validityOfAcceptance future.placed.name .yes).allowed future money 400).established false := by decide

theorem actual_surrender_and_tender_of_the_same_instrument_are_two_separate_supported_ways :
    (concurrentOffer.forPerformance money late 400).established ∧
    ((SurrenderFile.actual k.document r b ⟨"Tatsächliche Rückgabe R3",378,.yes⟩ .yes .unknown .yes).forPerformance money late 400).established ∧
    ((SurrenderFile.incomplete .yes).forPerformance money late 400).established false ∧
    openIssue ((SurrenderFile.tender "Anderer Beleg" r b ⟨"Andere Offerte F7",377,.yes⟩ .yes .unknown .yes).forPerformance money late 400) := by decide

theorem an_earlier_offer_remains_open_without_proved_application_to_the_current_duty :
    (late.effective money 400).2 = some 368 ∧
    openIssue (earlierOffer.forPerformance money late 400) ∧
    ((SurrenderFile.tender k.document r b ⟨"Nicht fortgeltende Offerte R1",351,.yes⟩ .yes .unknown .no).forPerformance money late 400).established false ∧
    ((SurrenderFile.actual k.document r b ⟨"Bereits beim Schuldner befindliche Urkunde",352,.yes⟩ .yes .unknown .yes).forPerformance money late 400).established := by decide

theorem actual_performance_affects_two_distinct_relationships_without_or_before_acceptance :
    (ledgers.credited drawDebt paid money 400).2 = some 12400 ∧
    ({ledgers with priorOutstanding := .found 6000}.credited drawDebt paid money 400).2 = some 6000 ∧
    (payerPurpose.effect money ⟨some paid,.yes⟩ 400).2 = some 385 ∧
    (payerPurpose.effect money ⟨none,.yes⟩ 400).1.established false ∧
    (drawDebt.noDutyFromDebtAlone money 400).established ∧
    ({drawDebt with issuedByWayOfThisDebt := .no}.noDutyFromDebtAlone money 400).established ∧
    ({ledgers with debt := {drawDebt.obligation with obligation := "Fremde Deckungsschuld"}}.credited drawDebt paid money 400).2 = none ∧
    (ledgers.credited drawDebt {paid with measure := .money "USD"} money 400).2 = none := by decide

theorem proved_actual_performance_has_issuer_effect_even_while_the_extinguishment_amount_is_open :
    let unpriced := {paid with quantity := .unknown}
    (payerPurpose.effect money ⟨some paid,.yes⟩ 400).1.established ∧
    (payerPurpose.effect money ⟨some unpriced,.yes⟩ 400).1.established ∧
    (payerPurpose.effect money ⟨some unpriced,.yes⟩ 400).2 = some 385 ∧
    openIssue (ledgers.credited drawDebt unpriced money 400).1 ∧
    (ledgers.credited drawDebt unpriced money 400).2 = none ∧
    let zero := {paid with quantity := .found 0}
    openIssue (payerPurpose.effect money ⟨some zero,.yes⟩ 400).1 ∧
    ((payerPurpose.effect money ⟨some zero,.yes⟩ 400).1.gaps.any (·.evidence == .disputed)) := by decide

#print axioms three_qualified_property_kinds_require_the_actual_delivery_of_the_same_document
#print axioms legal_acceptance_takes_effect_on_early_delivery_or_on_separately_proved_late_receipt
#print axioms allowed_defences_cover_four_grounds_and_keep_a_real_invalidity_challenge_available
#print axioms a_future_alleged_acceptance_does_not_support_a_current_validity_objection
#print axioms actual_surrender_and_tender_of_the_same_instrument_are_two_separate_supported_ways
#print axioms an_earlier_offer_remains_open_without_proved_application_to_the_current_duty
#print axioms actual_performance_affects_two_distinct_relationships_without_or_before_acceptance
#print axioms proved_actual_performance_has_issuer_effect_even_while_the_extinguishment_amount_is_open

end GermanLegalLean.Verification.IndependentDocumentaryDirections
