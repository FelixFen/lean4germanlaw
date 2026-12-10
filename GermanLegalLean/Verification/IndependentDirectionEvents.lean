import GermanLegalLean.Statutes.BGB.DirectionTransfers

namespace GermanLegalLean.Verification.IndependentDirectionEvents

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

open DirectionEvents

private def refused : Trigger := ⟨k,b,⟨"Erklärte Ablehnung F81",372,.yes⟩,.yes,.unknown⟩
private def cannotCollect : Trigger := ⟨k,r,⟨"Eigene Verhinderung N29",371,.yes⟩,.yes,.unknown⟩
private def genuinelyEarly : ReportCause := .refusalToAccept refused (.found 380) .unknown
private def report : DirectionEvents.Communication :=
  ⟨k,r,a,⟨"Nachricht Q14",374,.yes⟩,.yes,some (.assessed ⟨"Nachricht Q14",a,⟨374,376,.yes,.yes⟩,.yes⟩)⟩
private def notice : Notice := ⟨report,refused.occurrence.name,.yes,.unknown,.unknown⟩
private def earlyMessage : DirectionEvents.Communication :=
  ⟨k,r,a,⟨"Frühe Nachricht Q13",355,.yes⟩,.yes,some (.assessed ⟨"Frühe Nachricht Q13",a,⟨355,376,.yes,.yes⟩,.yes⟩)⟩
private def revokeAt (time : Tick) : DirectionEvents.Communication :=
  ⟨k,a,b,⟨"Widerruf TZ09",316,.yes⟩,.yes,some (.assessed ⟨"Widerruf TZ09",b,⟨316,time,.yes,.yes⟩,.yes⟩)⟩
private def emptyHistory : BindingHistory := ⟨⟨none,.yes⟩,⟨none,.yes⟩,.unknown,.unknown,.unknown⟩
private def withAcceptance : BindingHistory := {emptyHistory with acceptances := ⟨some endorsement,.yes⟩}
private def withPerformance : BindingHistory :=
  {emptyHistory with performances := ⟨some paid,.yes⟩,performanceEffectiveForTheExaminedScope := .yes}
private def died : ParticipantEvent := ⟨k,a,.issuer,.death,⟨"Tod des Ausstellers",390,.yes⟩,.yes,.unknown,none⟩
private def obligationBreached : RecipientDuty := ⟨k,r,"Widerruf TZ09",.yes⟩

theorem notice_is_required_on_each_separate_reason_with_only_acceptance_refusal_measured_against_due_time :
    (genuinelyEarly.noticeObligation money 400).established ∧
    ((ReportCause.refusalToAccept refused (.found 369) .unknown).noticeObligation money 400).established false ∧
    openIssue ((ReportCause.refusalToAccept refused (.found 372) .unknown).noticeObligation money 400) ∧
    ((ReportCause.refusalToAccept refused (.found 372) .yes).noticeObligation money 400).established ∧
    ((ReportCause.refusalToPerform refused).noticeObligation money 400).established ∧
    ((ReportCause.cannotAssert cannotCollect).noticeObligation money 400).established ∧
    ((ReportCause.willNotAssert cannotCollect).noticeObligation money 400).established ∧
    openIssue ((ReportCause.refusalToPerform {refused with concernedActor := r}).noticeObligation money 400) := by decide

theorem notice_must_be_given_to_the_issuer_about_the_particular_trigger_and_promptly :
    (notice.dischargesDuty genuinelyEarly money 400).established ∧
    openIssue ({notice with reasonEvent := "Unverbundener Grund"}.dischargesDuty genuinelyEarly money 400) ∧
    openIssue ({notice with message.counterpart := "Anderer Empfänger"}.dischargesDuty genuinelyEarly money 400) ∧
    ({notice with promptlyGivenUnderTheLegalAssessment := .no}.dischargesDuty genuinelyEarly money 400).established false := by decide

theorem notice_arriving_after_an_event_is_not_enough_if_it_was_sent_before_the_event :
    earlyMessage.issued.atTime < refused.occurrence.atTime ∧
    ({notice with message := earlyMessage}.dischargesDuty genuinelyEarly money 400).established false := by decide

theorem revocation_is_received_by_the_drawee_and_requires_consistent_previous_acceptance_and_performance :
    ((revokeAt 320).revokes money withAcceptance 400).2 = some 320 ∧
    ((revokeAt 350).revokes money withAcceptance 400).1.established false ∧
    openIssue ((revokeAt 340).revokes money withAcceptance 400).1 ∧
    ((revokeAt 340).revokes money {withAcceptance with acceptanceAlreadyBindingIfAtSameTime := .yes} 400).1.established false ∧
    ((revokeAt 340).revokes money {withAcceptance with acceptanceAlreadyBindingIfAtSameTime := .no} 400).2 = some 340 ∧
    ((revokeAt 390).revokes money withPerformance 400).1.established false ∧
    openIssue ((revokeAt 320).revokes money {} 400).1 ∧
    (obligationBreached.revocationDespiteBreach money (revokeAt 320) withAcceptance 400).established := by decide

private def priorRevocation : Record RevocationCase := ⟨some ⟨revokeAt 320,withAcceptance⟩,.yes⟩

theorem a_valid_revocation_precludes_the_subsequent_authority_and_acceptance_in_operational_review :
    ((revokeAt 320).revokes money withAcceptance 400).2 = some 320 ∧
    (money.recipientAuthority 400).established ∧ (endorsement.effective money 400).2 = some 340 ∧
    (operativeAuthority money priorRevocation 400).established false ∧
    (operativeAcceptance endorsement money priorRevocation 400).established false ∧
    (operativeAuthority money ⟨some ⟨revokeAt 350,withAcceptance⟩,.yes⟩ 400).established ∧
    openIssue (operativeAcceptance endorsement money {} 400) := by decide

theorem the_specific_later_life_event_does_not_by_itself_extinguish_the_direction :
    (died.noExtinctionOnThisGround money 400).established ∧
    ({died with role := .drawee,party := b,change := .lacksCapacityFromNow}.noExtinctionOnThisGround money 400).established ∧
    openIssue ({died with party := "Unbeteiligte Person"}.noExtinctionOnThisGround money 400) ∧
    openIssue ({died with occurred.atTime := 315}.noExtinctionOnThisGround money 400) ∧
    ({died with occurred.atTime := 327, dispatchBeforeDelivery := some ⟨k,⟨"Nachgewiesene Abgabe",310,.yes⟩,.yes,.unknown,.unknown⟩}.noExtinctionOnThisGround money 400).established := by decide

#print axioms notice_is_required_on_each_separate_reason_with_only_acceptance_refusal_measured_against_due_time
#print axioms notice_must_be_given_to_the_issuer_about_the_particular_trigger_and_promptly
#print axioms notice_arriving_after_an_event_is_not_enough_if_it_was_sent_before_the_event
#print axioms revocation_is_received_by_the_drawee_and_requires_consistent_previous_acceptance_and_performance
#print axioms a_valid_revocation_precludes_the_subsequent_authority_and_acceptance_in_operational_review
#print axioms the_specific_later_life_event_does_not_by_itself_extinguish_the_direction

open DirectionTransfers

private def acquirer := "Erwerber Jonas Mahl"
private def transferKey : DirectionTransfers.TransferKey := ⟨k,"Übertragungsvertrag UV49",r,acquirer⟩
private def overhand : TransferHandover := ⟨transferKey,⟨"Übergabe Original zum UV49",357,.yes⟩,.yes,.unknown⟩
private def conveyance : DirectionTransfers.Transfer := {
  key := transferKey
  conclusion := ⟨"Vertragsschluss UV49",353,.yes⟩
  settledConveyanceAgreement := .yes
  formerHasRightToTransferAtCompletion := .yes
  operativeDeclaration := "Eigenhändig unterschriebene Übertragung 73"
  formEvidenceIsForThisDeclaration := .yes
  writing := {declarations := .single signedPaper}
  surrender := some overhand
  exclusion := ⟨none,.yes⟩
  revocations := ⟨none,.yes⟩
}
private def laterHistory : BindingHistory := {withAcceptance with acceptances := ⟨some late,.yes⟩}
private def exclusionMsg (receipt : Tick) : DirectionEvents.Communication :=
  ⟨k,a,b,⟨"Übertragungsausschluss A11",350,.yes⟩,.yes,some (.assessed ⟨"Übertragungsausschluss A11",b,⟨350,receipt,.yes,.yes⟩,.yes⟩)⟩
private def exception : Exclusion :=
  ⟨k,a,⟨"Übertragungsausschluss A11",350,.yes⟩,.yes,.no,
    some ⟨exclusionMsg 351,"Übertragungsausschluss A11",.yes,.unknown⟩,.unknown⟩
private def endorsementOfAcquirer : AcquirerAcceptance :=
  ⟨transferKey,⟨k,b,acquirer,⟨"Auf dem Original: Annahme für Jonas",355,.yes⟩,.yes,none⟩,
    .yes,signedPaper,.yes,.unknown⟩
private def formerDefence : FormerDefence :=
  ⟨transferKey,b,r,"Ersatzpflicht der früheren Empfängerin","Einwendung F87",.yes⟩
private def oldObjection : AssignmentConsequences.Defence :=
  ⟨⟨⟨⟨k.document,"Anweisung gemäß § 783 BGB",b,r⟩,.whole⟩,transferKey.contract,r,acquirer⟩,
    b,formerDefence.objectionId,.other,⟨"Rechtsgrund D20",349,.yes⟩,
    [⟨formerDefence.objectionId,r,357,.yes⟩],.yes,none⟩

private def noLegalForm : Form.Facts := {
  declarations := .single {actualDocument := .no, actualElectronicDocument := .no}
  electronicReplacementExcluded := .yes
  jointNotarialRecording := .no
  judicialSettlement := .no
}

theorem a_rightful_written_transfer_requires_the_original_and_can_precede_the_acceptance :
    (conveyance.effective money 400).2 = some 357 ∧
    (conveyance.evenBeforeAcceptance money laterHistory 400).established ∧
    (conveyance.evenBeforeAcceptance money withAcceptance 400).established false ∧
    openIssue ({conveyance with surrender := none}.effective money 400).1 ∧
    ({conveyance with surrender := some {overhand with legallyGivesOriginalToAcquirer := .no}}.effective money 400).1.established false ∧
    openIssue ({conveyance with writing.declarations := .single {signedPaper with actualDocument := .no}}.effective money 400).1 ∧
    ({conveyance with writing := noLegalForm}.effective money 400).1.established false ∧
    ({conveyance with revocations := priorRevocation}.effective money 400).1.established false ∧
    openIssue ({conveyance with revocations := {}}.effective money 400).1 := by decide

theorem operative_exclusion_and_the_two_ways_to_notify_the_drawee_have_separate_conditions :
    (exception.visibleToDrawee money 400).established false ∧
    ({exception with actuallyApparentFromThisDocument := .yes}.visibleToDrawee money 400).established ∧
    (exception.communicatedToDrawee money laterHistory 400).established ∧
    (exception.communicatedToDrawee money withAcceptance 400).established false ∧
    ({exception with communicated := some ⟨exclusionMsg 380,"Übertragungsausschluss A11",.yes,.unknown⟩}.communicatedToDrawee money laterHistory 400).established false ∧
    openIssue ({exception with communicated := some ⟨exclusionMsg 351,"Andere Erklärung",.yes,.unknown⟩}.communicatedToDrawee money laterHistory 400) ∧
    ({conveyance with exclusion := ⟨some exception,.yes⟩}.effective money 400).1.established false := by decide

theorem acceptance_only_to_the_acquirer_displaces_the_already_founded_old_relationship_defence :
    (endorsementOfAcquirer.effective conveyance money 400).established ∧
    (formerDefence.excludedAfterAcceptance conveyance money endorsementOfAcquirer 400).established ∧
    openIssue ({endorsementOfAcquirer with manifestation.counterpart := r}.effective conveyance money 400) ∧
    (formerDefence.mayBePreserved conveyance money oldObjection ⟨none,.yes⟩ 400).established ∧
    (formerDefence.mayBePreserved conveyance money oldObjection ⟨some endorsementOfAcquirer,.yes⟩ 400).established false ∧
    (formerDefence.mayBePreserved conveyance money {oldObjection with earliestLegalGround.atTime := 360} ⟨none,.yes⟩ 400).established false ∧
    openIssue (formerDefence.mayBePreserved conveyance money oldObjection {} 400) := by decide

#print axioms a_rightful_written_transfer_requires_the_original_and_can_precede_the_acceptance
#print axioms operative_exclusion_and_the_two_ways_to_notify_the_drawee_have_separate_conditions
#print axioms acceptance_only_to_the_acquirer_displaces_the_already_founded_old_relationship_defence

private def reportedTransfer : AssignmentNoticeAndCertificate.DirectNotice :=
  ⟨(conveyance.noticeMatter money 400).assignment,"Anzeige des Empfängers W83",r,b,
    ⟨"Zugang der bezeichneten Mitteilung",365,.yes⟩,.yes,.yes,.no⟩
private def allegedWithoutDocument : DirectionTransfers.Transfer :=
  {conveyance with surrender := some {overhand with legallyGivesOriginalToAcquirer := .no}}
private def allegedAfterPriorRevocation : DirectionTransfers.Transfer :=
  {conveyance with revocations := priorRevocation}

theorem an_analogous_notice_can_be_opposable_even_though_the_transfer_itself_has_failed :
    (allegedWithoutDocument.effective money 400).1.established false ∧
    (allegedWithoutDocument.noticeOpposable money (.direct reportedTransfer) ⟨none,.yes⟩ 400 .yes).established ∧
    openIssue (allegedWithoutDocument.noticeOpposable money (.direct {reportedTransfer with debtor := a}) ⟨none,.yes⟩ 400 .yes) ∧
    (allegedWithoutDocument.noticeOpposable money (.direct reportedTransfer) ⟨none,.yes⟩ 400 .no).established false := by decide

theorem prior_revocation_of_the_underlying_direction_blocks_an_otherwise_effective_notice :
    (operativeAuthority money priorRevocation 400).established false ∧
    (allegedAfterPriorRevocation.effective money 400).1.established false ∧
    (allegedAfterPriorRevocation.noticeOpposable money (.direct reportedTransfer) ⟨none,.yes⟩ 400 .yes).established false ∧
    openIssue ({allegedAfterPriorRevocation with revocations := {}}.noticeOpposable money (.direct reportedTransfer) ⟨none,.yes⟩ 400 .yes) :=
  by decide

#print axioms an_analogous_notice_can_be_opposable_even_though_the_transfer_itself_has_failed
#print axioms prior_revocation_of_the_underlying_direction_blocks_an_otherwise_effective_notice

end GermanLegalLean.Verification.IndependentDirectionEvents
