import GermanLegalLean.Statutes.BGB.MandatePerformance

namespace GermanLegalLean.BGB.MandatePerformanceCases

open MandatePerformance

namespace Examples

def reference : Ref := ⟨"AB-44","Emilia Karaca","Murat Schuster","Einholung von Kostenvoranschlägen für das Bürgerhaus"⟩

def point (id : String) (atTime : Tick) : Point := ⟨reference,⟨id,atTime,.yes⟩⟩

def outward (id relates : String) (atTime : Tick) : Message :=
  ⟨point id atTime,reference.principal,reference.agent,relates,.yes⟩

def inward (id relates : String) (atTime : Tick) : Message :=
  ⟨point id atTime,reference.agent,reference.principal,relates,.yes⟩

def offer : Offer := ⟨reference,60,outward "Angebot A-1" reference.business 10,.yes,.yes,.yes,.yes⟩

def accepted : Mandate := ⟨offer,inward "Annahme A-2" "Angebot A-1" 12,.yes,.declarationToPrincipal⟩

private def byConduct : Mandate := {accepted with
  acceptance := ⟨point "Tatsächliche Aufnahme der Geschäftsbesorgung A-5" 12,reference.agent,"","Angebot A-1",.yes⟩,
  route := .withoutDeclaration .no .yes ⟨some 24,.yes,.no⟩}

private def unresolved (g : Guard) : Bool := !g.established && !g.established false

private def publicAppointment : CoveredService := ⟨"Bestellung B-12",reference,.yes,.yes,.no,.no⟩

private def declined : NonAcceptance :=
  ⟨offer,publicAppointment,⟨"Belegte Ablehnung A-3",14,.yes⟩,.yes,
    ⟨some (inward "Ablehnungsanzeige A-4" "Belegte Ablehnung A-3" 14),.yes⟩,.yes⟩

private def takesOver : ThirdPerson :=
  ⟨reference,"Diana König","Selbständige Übernahme der Kostenermittlung",17,.takesOverExecution,
    .doubtAfterInterpretation,.yes,.no,.no,.no,.no⟩

private def authorized : ThirdPerson :=
  {takesOver with transferFinding := .permissionEstablished,transferOccurred := .yes,ownFaultInThisTransfer := .yes}

private def helper : ThirdPerson :=
  {takesOver with
    act := "Auswertung der Angebote unter Leitung des Beauftragten"
    role := .assistsAgent
    assistanceActuallyUsed := .yes
    actualFaultAttributableAsOwnUnder278 := .yes }

private def performanceClaim : PerformanceClaim :=
  ⟨reference,"Ausführung des Auftrags",30,.yes,.doubtAfterInterpretation⟩

private def deviation : DirectionReview :=
  ⟨reference,outward "Weisung W-1" reference.business 16,"Anfrage bei anderer Firma",28,.yes,.yes,.no,
    ⟨some (inward "Vorabhinweis W-2" "Anfrage bei anderer Firma" 20),.yes⟩,
    ⟨some ⟨outward "Entscheidung W-3" "Vorabhinweis W-2" 24,.approves⟩,.yes⟩⟩

private def information : InformationReview :=
  ⟨reference,"Erforderlicher Hinweis auf ablaufende Frist",.necessaryUpdate .yes,.yes,⟨none,.yes⟩,.unknown⟩

private def progress : InformationReview :=
  ⟨reference,"Auskunft über offene Anfragen",.progressRequest (outward "Verlangen I-1" "Auskunft über offene Anfragen" 29),
    .yes,⟨some (inward "Auskunft I-2" "Auskunft über offene Anfragen" 31),.yes⟩,.yes⟩

private def accounting : InformationReview :=
  ⟨reference,"Rechenschaft über die eingeholten Angebote",.executionCompleted (point "Ausführung beendet I-3" 34),
    .yes,⟨none,.yes⟩,.unknown⟩

def suppliedAsset : AssetReceipt := ⟨point "Übergabe B-1" 15,"Planunterlagen B-44",reference.agent,.forExecution,.unknown⟩

def obtainedAsset : AssetReceipt := ⟨point "Erlangtes Angebot B-2" 32,"Originalangebot O-17",reference.agent,.fromManagement,.unknown⟩

private def earlierAsset : AssetReceipt :=
  {suppliedAsset with point := point "Vorab erhaltene Unterlagen B-5" 9,entrustedToMandateAfterEarlierReceipt := .yes}

private def returnAsset : AssetReturn :=
  ⟨inward "Rückgabe B-3" "Übergabe B-1" 45,suppliedAsset.asset,.yes⟩

theorem actual_matching_acceptance_creates_the_gratuitous_duty :
    accepted.dutyArises.established = true ∧
    ({accepted with offer.gratuitous := .no}.dutyArises).established false = true ∧
    ({accepted with acceptance.relatesTo := "Anderes Angebot"}.dutyArises).established false = true ∧
    unresolved ({accepted with effectiveAcceptanceOfThisOffer := .unknown}.dutyArises) = true := by decide

theorem distinct_offer_and_acceptance_need_no_recipient_under_the_section_151_route :
    byConduct.dutyArises.established = true ∧
    ({byConduct with route := .withoutDeclaration .yes .no ⟨some 24,.yes,.no⟩}.dutyArises).established = true ∧
    ({byConduct with route := .withoutDeclaration .no .no ⟨some 24,.yes,.no⟩}.dutyArises).established false = true ∧
    ({byConduct with route := .withoutDeclaration .no .yes ⟨some 12,.yes,.no⟩}.dutyArises).established false = true ∧
    ({byConduct with acceptance.contentEstablished := .no}.dutyArises).established false = true ∧
    unresolved ({accepted with acceptance.point.event.name := "Angebot A-1"}.dutyArises) = true := by decide

theorem public_and_personal_rejection_duties_do_not_supply_acceptance :
    declined.publicDuty.established = true ∧ declined.privateDuty.established false = true ∧
    ({declined with coverage := {publicAppointment with publicAppointment := .no,publicOffer := .yes}}.publicDuty).established = true ∧
    ({declined with coverage := {publicAppointment with publicAppointment := .no,personallyOfferedToPrincipal := .yes}}.privateDuty).established = true ∧
    ({declined with coverage.offeredServiceCoversBusiness := .no}.publicDuty).established false = true ∧
    unresolved ({declined with definitiveNonAcceptance := .unknown}.publicDuty) = true ∧
    ({accepted with acceptance.point.event.established := .no}.dutyArises).established false = true := by decide

theorem the_notice_is_separate_from_the_duty_and_matches_the_refusal :
    declined.indicatedPromptly.established = true ∧
    ({declined with indication := ⟨none,.yes⟩}.indicatedPromptly).established false = true ∧
    ({declined with indication := ⟨some (inward "Ältere Nachricht" "Belegte Ablehnung A-3" 12),.yes⟩}.indicatedPromptly).established false = true ∧
    ({declined with immediateWithoutCulpableDelay := .no}.indicatedPromptly).established false = true ∧
    ({declined with immediateWithoutCulpableDelay := .no}.publicDuty).established = true := by decide

theorem delegation_selection_fault_and_assistance_do_not_collapse :
    (takesOver.personalByDefault accepted).established = true ∧
    (authorized.personalByDefault accepted).established false = true ∧
    unresolved ({takesOver with transferFinding := .unknown}.personalByDefault accepted) = true ∧
    (authorized.authorizedTransfer accepted).established = true ∧
    (authorized.answersForTransferFault accepted).established = true ∧
    ({authorized with ownFaultInThisTransfer := .no}.answersForTransferFault accepted).established false = true ∧
    (authorized.answersForAssistant accepted).established false = true ∧
    (helper.answersForAssistant accepted).established = true ∧
    ({helper with actualFaultAttributableAsOwnUnder278 := .no}.answersForAssistant accepted).established false = true ∧
    (helper.personalByDefault accepted).established false = true := by decide

theorem the_execution_claim_is_a_different_object_from_delegating_the_work :
    (performanceClaim.personalByDefault accepted).established = true ∧
    (authorized.authorizedTransfer accepted).established = true ∧
    ({performanceClaim with transferFinding := .permissionEstablished}.personalByDefault accepted).established false = true ∧
    ({performanceClaim with ref.id := "Anderer Auftrag"}.personalByDefault accepted).established false = true := by decide

theorem danger_addresses_waiting_without_supplanting_the_approval_test :
    (deviation.inferredApproval accepted).established = true ∧
    (deviation.noticeAndWaitingOwed accepted).established = true ∧
    (deviation.noticeAndWaitingSatisfied accepted).established = true ∧
    ({deviation with hazardIfDelayed := .yes,expectsApprovalOfInformedPrincipal := .no}.inferredApproval accepted).established false = true ∧
    ({deviation with hazardIfDelayed := .yes}.noticeAndWaitingOwed accepted).established false = true ∧
    ({deviation with decision := ⟨some ⟨outward "Entscheidung" "Fremder Hinweis" 24,.approves⟩,.yes⟩}.noticeAndWaitingSatisfied accepted).established false = true ∧
    ({deviation with decision := ⟨some ⟨outward "Entscheidung" "Vorabhinweis W-2" 29,.approves⟩,.yes⟩}.noticeAndWaitingSatisfied accepted).established false = true := by decide

theorem refusal_is_checked_with_its_own_content_and_time :
    let before := {deviation with decision := ⟨some ⟨outward "Entscheidung W-5" "Vorabhinweis W-2" 24,.refuses⟩,.yes⟩}
    (before.noticeAndWaitingSatisfied accepted).established = true ∧
    (before.inferredApproval accepted).established false = true ∧
    ({deviation with decision := ⟨some ⟨outward "Spätere Ablehnung" "Vorabhinweis W-2" 31,.refuses⟩,.yes⟩}.inferredApproval accepted).established = true ∧
    unresolved ({deviation with decision := ⟨some ⟨outward "Zeitgleiche Ablehnung" "Vorabhinweis W-2" 28,.refuses⟩,.yes⟩}.inferredApproval accepted) = true ∧
    unresolved ({deviation with decision := ⟨some ⟨outward "Entscheidung W-6" "Vorabhinweis W-2" 24,.unknown⟩,.yes⟩}.inferredApproval accepted) = true ∧
    unresolved ({deviation with decision := ⟨some ⟨outward "Vorabhinweis W-2" "Vorabhinweis W-2" 20,.approves⟩,.yes⟩}.noticeAndWaitingSatisfied accepted) = true := by decide

theorem update_request_and_completion_trigger_distinct_information_duties :
    (information.owed accepted).established = true ∧ (information.suppliedInFull accepted).established false = true ∧
    (progress.owed accepted).established = true ∧ (progress.suppliedInFull accepted).established = true ∧
    unresolved ({progress with supplied := ⟨some (inward "Verlangen I-1" progress.report 30),.yes⟩}.suppliedInFull accepted) = true ∧
    ({progress with ground := .progressRequest (outward "Verlangen I-1" "Fremde Auskunft" 29)}.owed accepted).established false = true ∧
    (accounting.owed accepted).established = true ∧
    ({accounting with ground := .executionCompleted (point "Noch nicht beendet" 70)}.owed accepted).established false = true ∧
    ({accounting with supplied := ⟨some (inward "Vorläufige Nachricht" accounting.report 31),.yes⟩,fulfilledContent := .yes}.suppliedInFull accepted).established false = true := by decide

theorem both_acquisition_routes_require_the_same_asset_and_do_not_prove_its_actual_return :
    (suppliedAsset.surrenderFrom accepted true).established = true ∧
    (obtainedAsset.surrenderFrom accepted false).established = true ∧
    ({obtainedAsset with origin := .unrelated}.surrender accepted).established false = true ∧
    unresolved (({obtainedAsset with origin := .unknown}).surrender accepted) = true ∧
    (returnAsset.fulfilled suppliedAsset accepted).established = true ∧
    (earlierAsset.surrenderFrom accepted true).established = true ∧
    unresolved ({earlierAsset with entrustedToMandateAfterEarlierReceipt := .unknown}.surrenderFrom accepted true) = true ∧
    unresolved ({returnAsset with delivered.point.event.name := "Übergabe B-1"}.fulfilled suppliedAsset accepted) = true ∧
    ({returnAsset with asset := "Anderer Gegenstand"}.fulfilled suppliedAsset accepted).established false = true := by decide

private def row (id : String) (sources : List String) (subject result : String) (guard : Guard)
    (atTime : Option Tick := none) : Branch String :=
  ⟨id,sources,subject,result,guard,atTime⟩

private def exampleCase (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"mandate-" ++ id,description,findings,some 60,[],[]⟩

private def formationCase (id description : String) (m : Mandate) : PackageCase :=
  exampleCase id description [row "formation" [acceptanceSource] m.ref.business
    "Die wirksame Annahme begründet die Pflicht zur unentgeltlichen Besorgung dieses Geschäfts."
    m.dutyArises (some m.acceptance.point.event.atTime)]

private def rejectedCase (id description : String) (n : NonAcceptance) : PackageCase :=
  exampleCase id description [
    row "public-rejection-notice" [publicRejectionSource] n.offer.ref.business
      "Nach Nichtannahme ist die Ablehnung wegen öffentlicher Bestellung oder öffentlichen Erbietens unverzüglich anzuzeigen."
      n.publicDuty (some n.settledAt.atTime),
    row "private-rejection-notice" [privateRejectionSource] n.offer.ref.business
      "Nach Nichtannahme ist die Ablehnung wegen des Erbietens gegenüber diesem Auftraggeber unverzüglich anzuzeigen."
      n.privateDuty (some n.settledAt.atTime),
    row "indicated" [publicRejectionSource,privateRejectionSource] n.offer.ref.business
      "Die unverzügliche Anzeige dieser konkreten Nichtannahme ist belegt." n.indicatedPromptly]

private def thirdCase (id description : String) (a : ThirdPerson) (p : PerformanceClaim := performanceClaim) : PackageCase :=
  exampleCase id description [
    row "execution-personal" [delegationSource] a.act "Im festgestellten Zweifelsfall darf die Auftragsausführung nicht übertragen werden."
      (a.personalByDefault accepted),
    row "responsibility-scope" [choiceFaultSource] a.act
      "Bei dieser gestatteten Übertragung ist die Verantwortung aus diesem Übertragungsweg auf eigenes Verschulden bei der Übertragung begrenzt."
      (a.authorizedTransfer accepted),
    row "transfer-fault" [choiceFaultSource] a.act "Eigener Übertragungsfehler im bezeichneten gestatteten Vorgang ist festgestellt."
      (a.answersForTransferFault accepted),
    row "assistant-liability" [assistantSource,PerformanceStandards.otherFaultSource] a.act
      "Das Verschulden des Gehilfen bei dieser Auftragsausführung ist nach § 278 zuzurechnen."
      (a.answersForAssistant accepted),
    row "claim-personal" [assignmentSource] p.claimId "Im festgestellten Zweifelsfall ist der Anspruch auf Auftragsausführung nicht übertragbar."
      (p.personalByDefault accepted)]

private def directiveCase (id description : String) (d : DirectionReview) : PackageCase :=
  exampleCase id description [
    row "deviation-ground" [deviationSource] d.deviationId "Die zu erwartende Billigung des informierten Auftraggebers trägt diese Abweichung."
      (d.inferredApproval accepted) (some d.deviationAt),
    row "deviation-notice-precondition" [noticeSource] d.deviationId "Vor der Abweichung ist Anzeige und Abwarten geboten."
      (d.noticeAndWaitingOwed accepted) (some d.deviationAt),
    row "deviation-compliance" [noticeSource] d.deviationId "Die konkrete Anzeige und das Abwarten der Entscheidung sind belegt."
      (d.noticeAndWaitingSatisfied accepted)]

private def informationCase (id description : String) (i : InformationReview) : PackageCase :=
  exampleCase id description [
    row "information-duty" [i.ground.source] i.report "Die bezeichnete Nachricht, Auskunft oder Rechenschaft wird geschuldet."
      (i.owed accepted),
    row "information-performed" [i.ground.source] i.report "Die ordnungsgemäße Erfüllung gerade dieser Informationspflicht ist belegt."
      (i.suppliedInFull accepted)]

private def assetCase (id description : String) (a : AssetReceipt) (givenBack : AssetReturn := returnAsset) : PackageCase :=
  exampleCase id description [
    row "asset-entrusted" [entrustedSource] a.asset "Die Herausgabepflicht erfasst den zur Auftragsausführung empfangenen Gegenstand."
      (a.surrenderFrom accepted true) (some a.point.event.atTime),
    row "asset-acquired" [acquiredSource] a.asset "Die Herausgabepflicht erfasst den aus der Geschäftsbesorgung erlangten Gegenstand."
      (a.surrenderFrom accepted false) (some a.point.event.atTime),
    row "asset-actually-returned" [entrustedSource,acquiredSource] a.asset "Tatsächliche Herausgabe dieses Gegenstands ist belegt."
      (givenBack.fulfilled a accepted) (some givenBack.delivered.point.event.atTime)]

def cases : List PackageCase :=
  [formationCase "accepted" "Der Auftrag ist unentgeltlich und der Beauftragte nimmt genau dieses Angebot an." accepted,
   formationCase "paid" "Der geprüfte Vertrag sieht Vergütung für die Geschäftsbesorgung vor." {accepted with offer.gratuitous := .no},
   formationCase "acceptance-open" "Eine Antwort liegt vor, ihre Wirkung für das bezeichnete Angebot bleibt offen."
     {accepted with effectiveAcceptanceOfThisOffer := .unknown},
   formationCase "acceptance-without-recipient" "Der Antragende verzichtet auf eine ihm gegenüber erklärte Annahme. Der Beauftragte nimmt den Auftrag rechtzeitig durch eine belegte Handlung an." byConduct,
   formationCase "acceptance-event-duplicate" "Angebot und Annahme sind als getrennte Vorgänge beschrieben, tragen jedoch dieselbe Ereigniskennung."
     {accepted with acceptance.point.event.name := "Angebot A-1"},
   rejectedCase "public-appointment" "Der öffentlich für diese Geschäfte Bestellte nimmt nicht an und zeigt die Ablehnung an." declined,
   rejectedCase "public-offer" "Der Beauftragte hatte sich öffentlich angeboten. Die Nichtannahme ist belegt, die Anzeige erfolgte verspätet."
     {declined with
       coverage := {publicAppointment with publicAppointment := .no,publicOffer := .yes}
       immediateWithoutCulpableDelay := .no},
   rejectedCase "personal-offer" "Die Adressatin des konkreten früheren Erbietens hat dem Beauftragten diesen Auftrag angeboten. Seine Nichtannahme steht fest."
     {declined with coverage := {publicAppointment with publicAppointment := .no,personallyOfferedToPrincipal := .yes}},
   rejectedCase "offer-silent" "Auf ein Angebot ging keine Antwort ein. Die definitive Nichtannahme ist ungeklärt."
     {declined with settledAt.established := .unknown,definitiveNonAcceptance := .unknown,indication := {}},
   rejectedCase "no-relevant-offering" "Die bestellte Tätigkeit deckt dieses Geschäft ausdrücklich nicht ab."
     {declined with coverage.offeredServiceCoversBusiness := .no},
   thirdCase "delegate-doubt" "Nach Prüfung der Abrede bleibt die Übertragung der Ausführung zweifelhaft." takesOver,
   thirdCase "authorization-open" "Die maßgebliche Abrede ist noch nicht ausgelegt." {takesOver with transferFinding := .unknown},
   thirdCase "delegate-allowed" "Eine konkrete Übertragung war gestattet und der Beauftragte trifft bei ihr eigenes Verschulden." authorized,
   thirdCase "delegate-without-own-fault" "Bei gestatteter Übertragung ist eigenes Übertragungsverschulden ausgeschlossen."
     {authorized with ownFaultInThisTransfer := .no} {performanceClaim with transferFinding := .permissionEstablished},
   thirdCase "assistant" "Die dritte Person ist bei der Auftragsausführung Gehilfe und ihr konkretes Verschulden ist zuzurechnen." helper,
   thirdCase "assistant-no-fault" "Die Person wirkt als Gehilfe mit, zurechenbares Verschulden ist für diesen Vorgang verneint."
     {helper with actualFaultAttributableAsOwnUnder278 := .no},
   directiveCase "deviation" "Der Beauftragte darf die Billigung erwarten. Auf die Anzeige erhält er eine Entscheidung vor der Abweichung." deviation,
   directiveCase "danger" "Warten wäre gefährlich. Billigung durch den informierten Auftraggeber durfte erwartet werden."
     {deviation with hazardIfDelayed := .yes},
   directiveCase "danger-no-approval" "Trotz Gefahr beim Warten durfte der Beauftragte die Billigung für diese Abweichung nicht erwarten."
     {deviation with hazardIfDelayed := .yes,expectsApprovalOfInformedPrincipal := .no},
   directiveCase "deviation-no-recipient-decision" "Die vorhandene Entscheidung betrifft eine andere Anzeige."
     {deviation with decision := ⟨some ⟨outward "Beschluss W-9" "Fremde Anzeige" 22,.approves⟩,.yes⟩},
   directiveCase "deviation-prior-refusal" "Nach einer anfänglichen positiven Prognose lehnt die informierte Auftraggeberin die Abweichung vor deren Vornahme ab."
     {deviation with decision := ⟨some ⟨outward "Ablehnung W-10" "Vorabhinweis W-2" 23,.refuses⟩,.yes⟩},
   directiveCase "deviation-refusal-simultaneous" "Ablehnung und Abweichung sind mit gleicher Zeitmarke angegeben. Die Reihenfolge bleibt ungeklärt."
     {deviation with decision := ⟨some ⟨outward "Ablehnung W-11" "Vorabhinweis W-2" 28,.refuses⟩,.yes⟩},
   directiveCase "deviation-event-duplicate" "Die Voranzeige und die behauptete Antwort verwenden dieselbe Ereigniskennung."
     {deviation with decision := ⟨some ⟨outward "Vorabhinweis W-2" "Vorabhinweis W-2" 20,.approves⟩,.yes⟩},
   informationCase "necessary-news" "Die Nachricht ist erforderlich. Die festgestellte Akte weist keine Erfüllung aus." information,
   informationCase "news-not-required" "Der Hinweis ist für die Geschäftsbesorgung ausdrücklich nicht erforderlich."
     {information with ground := .necessaryUpdate .no},
   informationCase "requested-status" "Der Auftraggeber verlangt Auskunft und erhält sie anschließend." progress,
   informationCase "status-event-duplicate" "Verlangen und behauptete Auskunft haben dieselbe Ereigniskennung."
     {progress with supplied := ⟨some (inward "Verlangen I-1" progress.report 30),.yes⟩},
   informationCase "unrelated-status-request" "Ein vorgelegtes Verlangen betrifft eine andere Auskunft."
     {progress with ground := .progressRequest (outward "Verlangen I-4" "Andere Auskunft" 29)},
   informationCase "account-after-execution" "Die Ausführung ist beendet. Die geschuldete Rechenschaft steht aus." accounting,
   informationCase "account-before-execution" "Die tatsächliche Ausführung liegt erst nach dem Bewertungszeitpunkt."
     {accounting with ground := .executionCompleted (point "Voraussichtliche Ausführung" 70)},
   assetCase "received-for-business" "Der Beauftragte erhielt die Planunterlagen zur Ausführung und gab sie danach zurück." suppliedAsset,
   assetCase "obtained-from-business" "Das Originalangebot ist bei der Geschäftsbesorgung erlangt." obtainedAsset,
   assetCase "asset-earlier-receipt" "Die vor Annahme erhaltenen Unterlagen sind nach Annahme dem konkreten Auftrag zugeordnet." earlierAsset,
   assetCase "asset-earlier-receipt-open" "Ob der früher erlangte Gegenstand nach Annahme in diesen Auftrag einbezogen wurde, ist offen."
     {earlierAsset with entrustedToMandateAfterEarlierReceipt := .unknown},
   assetCase "return-event-duplicate" "Erwerb und behauptete Herausgabe tragen dieselbe Ereigniskennung." suppliedAsset
     {returnAsset with delivered.point.event.name := "Übergabe B-1"},
   assetCase "unrelated-proceeds" "Das Originalangebot wurde bei einem anderen Geschäft erlangt." {obtainedAsset with origin := .unrelated},
   assetCase "origin-disputed" "Die Zuordnung des tatsächlich erlangten Originals zum Auftrag ist streitig."
     {obtainedAsset with origin := .disputed}]

end Examples

def package : Package :=
  ⟨"mandate-performance","Annahme, persönliche Ausführung, Weisung, Information und Herausgabe (§§ 662–667 BGB)",Examples.cases⟩

end GermanLegalLean.BGB.MandatePerformanceCases
