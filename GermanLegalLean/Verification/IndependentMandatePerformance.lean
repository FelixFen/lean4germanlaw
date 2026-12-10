import GermanLegalLean.Statutes.BGB.MandatePerformance

namespace GermanLegalLean.BGB.IndependentMandateRevision

open MandatePerformance
open PerformanceBreach (Occurrence Record)

private def r : Ref := ⟨"PA-3","Alice Reuter","Hagen Boll","Erwerb einer gebrauchten Popcornmaschine für die Vereinsfeier"⟩

private def p (id : String) (when : Tick) : Point := ⟨r,⟨id,when,.yes⟩⟩

private def fromPrincipal (id topic : String) (when : Tick) : Message :=
  ⟨p id when,r.principal,r.agent,topic,.yes⟩

private def fromAgent (id topic : String) (when : Tick) : Message :=
  ⟨p id when,r.agent,r.principal,topic,.yes⟩

private def o : Offer :=
  ⟨r,125,fromPrincipal "Antrag vom 2. Mai" r.business 20,.yes,.yes,.yes,.yes⟩

private def m : Mandate :=
  ⟨o,fromAgent "Annahme vom 4. Mai" o.request.point.event.name 23,.yes,.declarationToPrincipal⟩

private def refuted (g : Guard) : Bool := g.established false
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

theorem unentgeltliche_annahme_und_zeitgrenze :
    m.dutyArises.established ∧
    refuted ({m with offer.gratuitous := .no}.dutyArises) ∧
    refuted ({m with acceptance := fromAgent "Frühere Zusage" o.request.point.event.name 18}.dutyArises) ∧
    openGuard ({m with effectiveAcceptanceOfThisOffer := .unknown}.dutyArises) := by decide

theorem getrennte_rechtsgeschaeftliche_annahme_benoetigt_eigene_kennung :
    let same := {m with acceptance.point := o.request.point}
    (same.offer.request.sender != same.acceptance.sender) ∧
    same.offer.request.point.event.name = same.acceptance.point.event.name ∧
    openGuard same.dutyArises ∧ same.dutyArises.gaps.any (·.evidence == .disputed) := by decide

private def service : CoveredService := ⟨"Terminanfragen erwünscht",r,.yes,.no,.no,.yes⟩

private def declined : NonAcceptance :=
  ⟨o,service,⟨"Entscheidung zur Ablehnung",29,.yes⟩,.yes,
    ⟨some (fromAgent "Tatsächliche Ablehnungsanzeige" "Entscheidung zur Ablehnung" 30),.yes⟩,.yes⟩

theorem private_eigenofferte_und_antragsablehnung_haben_eigene_voraussetzungen :
    declined.privateDuty.established ∧
    refuted declined.publicDuty ∧
    declined.indicatedPromptly.established ∧
    refuted ({declined with indication := ⟨some (fromAgent "Vorabnachricht" declined.settledAt.name 22),.yes⟩}.indicatedPromptly) ∧
    refuted ({declined with coverage.offeredServiceCoversBusiness := .no}.privateDuty) ∧
    openGuard ({declined with definitiveNonAcceptance := .unknown}.privateDuty) := by decide

private def delegate : ThirdPerson :=
  ⟨r,"Gabriel Lu","Selbständiger Kauf für Vereinsfeier",39,.takesOverExecution,
    .doubtAfterInterpretation,.yes,.no,.no,.no,.no⟩

private def delegatedLawfully : ThirdPerson :=
  {delegate with transferFinding := .permissionEstablished,transferOccurred := .yes,ownFaultInThisTransfer := .no}

private def auxiliary : ThirdPerson :=
  {delegate with
    role := .assistsAgent
    act := "Nachbesserungsvorschlag vor Ort"
    assistanceActuallyUsed := .yes
    actualFaultAttributableAsOwnUnder278 := .yes}

private def claim : PerformanceClaim := ⟨r,"Anspruch auf Ausführung dieser konkreten Besorgung",44,.yes,.doubtAfterInterpretation⟩

theorem uebertragung_gehilfe_und_ausfuehrungsanspruch_sind_verschiedene_fragen :
    (delegate.personalByDefault m).established ∧
    (delegatedLawfully.authorizedTransfer m).established ∧
    refuted (delegatedLawfully.answersForTransferFault m) ∧
    (auxiliary.answersForAssistant m).established ∧
    refuted ({auxiliary with assistanceActuallyUsed := .no}.answersForAssistant m) ∧
    (claim.personalByDefault m).established := by decide

private def deviates : DirectionReview :=
  ⟨r,fromPrincipal "Order Festlegung F" r.business 29,"Abweichender Transport F1",58,.yes,.yes,.no,
    ⟨some (fromAgent "Vorwarnung Transportprobleme" "Abweichender Transport F1" 43),.yes⟩,
    ⟨some ⟨fromPrincipal "Antwort auf Vorwarnung" "Vorwarnung Transportprobleme" 49,.approves⟩,.yes⟩⟩

theorem gefahr_ersetzt_die_mutmassliche_billigung_nicht :
    (deviates.inferredApproval m).established ∧
    (deviates.noticeAndWaitingOwed m).established ∧
    (deviates.noticeAndWaitingSatisfied m).established ∧
    refuted ({deviates with hazardIfDelayed := .yes}.noticeAndWaitingOwed m) ∧
    refuted ({deviates with hazardIfDelayed := .yes, expectsApprovalOfInformedPrincipal := .no}.inferredApproval m) ∧
    refuted ({deviates with decision := ⟨some ⟨fromPrincipal "Antwort zu anderen Problemen" "Andere Nachricht" 49,.approves⟩,.yes⟩}.noticeAndWaitingSatisfied m) := by decide

theorem getrennte_antwort_benoetigt_eigene_kennung :
    let first := fromAgent "Gemeinsamer Vorgang" "Abweichender Transport F1" 43
    let same := fromPrincipal "Gemeinsamer Vorgang" "Gemeinsamer Vorgang" 43
    let d := {deviates with notice := ⟨some first,.yes⟩,decision := ⟨some ⟨same,.approves⟩,.yes⟩}
    first.point.event.name = same.point.event.name ∧
    first.sender != same.sender ∧ openGuard (d.noticeAndWaitingSatisfied m) ∧
    (d.noticeAndWaitingSatisfied m).gaps.any (·.evidence == .disputed) := by decide

private def statusRequest : Message := fromPrincipal "Sachstandsfrage" "Stand der Preisverhandlung" 60

private def status : InformationReview :=
  ⟨r,"Stand der Preisverhandlung",.progressRequest statusRequest,.yes,
    ⟨some (fromAgent "Bericht zum Stand" "Stand der Preisverhandlung" 63),.yes⟩,.yes⟩

private def finalAccount : InformationReview :=
  ⟨r,"Abschließende Abrechnung der An- und Auszahlungen",.executionCompleted (p "Ausführung abgeschlossen" 68),.yes,
    ⟨some (fromAgent "Abrechnung nach Abschluss" "Abschließende Abrechnung der An- und Auszahlungen" 85),.yes⟩,.yes⟩

theorem die_unterschiedlichen_ausloeser_nach_666_muessen_zeitlich_passend_sein :
    (status.owed m).established ∧ (status.suppliedInFull m).established ∧
    (finalAccount.owed m).established ∧ (finalAccount.suppliedInFull m).established ∧
    refuted ({finalAccount with supplied := ⟨some (fromAgent "Zwischenstand" finalAccount.report 62),.yes⟩}.suppliedInFull m) ∧
    refuted ({finalAccount with supplied := ⟨some {fromAgent "Fremder Empfang" finalAccount.report 85 with recipient := "Mitarbeiter am Empfang"},.yes⟩}.suppliedInFull m) := by decide

theorem auskunft_und_verlangen_benoetigen_getrennte_kennungen :
    let same := fromAgent statusRequest.point.event.name status.report statusRequest.point.event.atTime
    let i := {status with supplied := ⟨some same,.yes⟩}
    statusRequest.point.event.name = same.point.event.name ∧
    statusRequest.sender != same.sender ∧ openGuard (i.suppliedInFull m) ∧
    (i.suppliedInFull m).gaps.any (·.evidence == .disputed) := by decide

private def boughtItem : AssetReceipt := ⟨p "Erwerb P-7" 57,"Popcornmaschine, Seriennr. PA-7783",r.agent,.fromManagement,.unknown⟩

private def laterReturn : AssetReturn :=
  ⟨fromAgent "Nachgelagerte Übergabe an Alice" boughtItem.point.event.name 110,boughtItem.asset,.yes⟩

theorem versetzte_uebergabe_und_falsche_position_oder_qualitaet :
    (boughtItem.surrenderFrom m false).established ∧
    refuted (boughtItem.surrenderFrom m true) ∧ (laterReturn.fulfilled boughtItem m).established ∧
    refuted ({laterReturn with delivered.point.event.atTime := 56}.fulfilled boughtItem m) ∧
    refuted ({laterReturn with asset := "Gleichwertiges anderes Gerät"}.fulfilled boughtItem m) ∧
    refuted ({laterReturn with effectsReturnOfThisAsset := .no}.fulfilled boughtItem m) ∧
    openGuard ({laterReturn with effectsReturnOfThisAsset := .unknown}.fulfilled boughtItem m) := by decide

theorem erwerb_und_herausgabe_benoetigen_getrennte_kennungen :
    let same := {laterReturn with delivered.point := boughtItem.point}
    let moved := {same with delivered.point.event.atTime := 110}
    same.delivered.point.event.name = boughtItem.point.event.name ∧
    openGuard (same.fulfilled boughtItem m) ∧ (same.fulfilled boughtItem m).gaps.any (·.evidence == .disputed) ∧
    moved.delivered.point.event.name = boughtItem.point.event.name ∧
    openGuard (moved.fulfilled boughtItem m) ∧ (moved.fulfilled boughtItem m).gaps.any (·.evidence == .disputed) ∧
    ({laterReturn with delivered.point.event.atTime := 57}.fulfilled boughtItem m).established := by decide

private def refused (when : Tick) (topic : String := "Vorwarnung Transportprobleme") : Record DirectionDecision :=
  ⟨some ⟨fromPrincipal "Zugegangene Ablehnung" topic when,.refuses⟩,.yes⟩

theorem mutmassliche_billigung_vor_antwort_und_gepruefte_wirkung_der_ablehnung :
    let before := {deviates with deviationAt := 45,decision := refused 49}
    let after := {deviates with decision := refused 49}
    let sameTick := {deviates with deviationAt := 49,decision := refused 49}
    (before.inferredApproval m).established ∧
    refuted (before.noticeAndWaitingSatisfied m) ∧
    refuted (after.inferredApproval m) ∧
    (after.noticeAndWaitingSatisfied m).established ∧
    openGuard (sameTick.inferredApproval m) ∧
    openGuard (sameTick.noticeAndWaitingSatisfied m) := by decide

theorem fremde_antwort_und_offene_oder_streitige_stellungnahme :
    let elsewhere := {deviates with decision := refused 49 "Anfrage zu ganz anderer Abweichung"}
    let undecided := {deviates with decision := ⟨some ⟨fromPrincipal "Mehrdeutige Antwort" "Vorwarnung Transportprobleme" 49,.unknown⟩,.yes⟩}
    let disputed := {deviates with decision := ⟨some ⟨fromPrincipal "Widersprüchliche Antwort" "Vorwarnung Transportprobleme" 49,.disputed⟩,.yes⟩}
    (elsewhere.inferredApproval m).established ∧
    refuted (elsewhere.noticeAndWaitingSatisfied m) ∧
    openGuard (undecided.inferredApproval m) ∧
    openGuard (disputed.inferredApproval m) ∧ (disputed.inferredApproval m).gaps.any (·.evidence == .disputed) := by decide

private def withoutNotice (usage waiver : Evidence) (endAt : Tick) : Mandate :=
  {m with
    acceptance := ⟨p "Beginn der Auftragsausführung" 24,r.agent,"",o.request.point.event.name,.yes⟩
    route := .withoutDeclaration usage waiver ⟨some endAt,.yes,.no⟩}

theorem tatsaechliche_annahme_ohne_nachricht_hat_zwei_grundlagen_und_ein_fristende :
    (withoutNotice .yes .no 32).dutyArises.established ∧
    (withoutNotice .no .yes 32).dutyArises.established ∧
    refuted ((withoutNotice .no .no 32).dutyArises) ∧
    refuted ((withoutNotice .yes .no 24).dutyArises) ∧
    refuted ({withoutNotice .no .yes 32 with acceptance.contentEstablished := .no}.dutyArises) ∧
    openGuard ((withoutNotice .no .unknown 32).dutyArises) := by decide

theorem empfang_vor_annahme_und_einbeziehung_in_den_auftrag_sind_eigene_tatsachen :
    let early := {boughtItem with origin := .forExecution,point := p "Vorgängige Schlüsselübergabe" 21}
    let retained := {early with entrustedToMandateAfterEarlierReceipt := .yes}
    let alone := {early with entrustedToMandateAfterEarlierReceipt := .no}
    openGuard (early.surrender m) ∧
    (retained.surrender m).established ∧
    refuted (alone.surrender m) ∧
    ({laterReturn with delivered.relatesTo := early.point.event.name}.fulfilled retained m).established := by decide

#print axioms unentgeltliche_annahme_und_zeitgrenze
#print axioms getrennte_rechtsgeschaeftliche_annahme_benoetigt_eigene_kennung
#print axioms private_eigenofferte_und_antragsablehnung_haben_eigene_voraussetzungen
#print axioms uebertragung_gehilfe_und_ausfuehrungsanspruch_sind_verschiedene_fragen
#print axioms gefahr_ersetzt_die_mutmassliche_billigung_nicht
#print axioms getrennte_antwort_benoetigt_eigene_kennung
#print axioms die_unterschiedlichen_ausloeser_nach_666_muessen_zeitlich_passend_sein
#print axioms auskunft_und_verlangen_benoetigen_getrennte_kennungen
#print axioms versetzte_uebergabe_und_falsche_position_oder_qualitaet
#print axioms erwerb_und_herausgabe_benoetigen_getrennte_kennungen

#print axioms mutmassliche_billigung_vor_antwort_und_gepruefte_wirkung_der_ablehnung
#print axioms fremde_antwort_und_offene_oder_streitige_stellungnahme
#print axioms tatsaechliche_annahme_ohne_nachricht_hat_zwei_grundlagen_und_ein_fristende
#print axioms empfang_vor_annahme_und_einbeziehung_in_den_auftrag_sind_eigene_tatsachen

end GermanLegalLean.BGB.IndependentMandateRevision
