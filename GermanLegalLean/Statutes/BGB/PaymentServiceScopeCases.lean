import GermanLegalLean.Statutes.BGB.PaymentServiceScope

namespace GermanLegalLean.BGB.PaymentServiceScopeCases

open PaymentServiceScope
open PaidBusinessManagement (MandateProvision SpecialProvision)
open PerformanceBreach (Occurrence)
open MandatePerformance (Offer NonAcceptance)

private def event (id : String) (time : Tick) : Occurrence := ⟨id,time,.yes⟩
private def unsettled (g : Guard) : Bool := !(g.established || g.established false)
private def now : Tick := 1100
private def remit : Reference := ⟨"Zahlungsdienstvertrag V62","Nutzer P62","Dienstleister D88","Regelmäßige Zahlungsübermittlung"⟩
private def payment : PaymentTerms := ⟨remit,.paymentWithoutCredit,.yes,.yes,.no⟩
private def signed : Contract :=
  ⟨remit,event "Der konkrete Zahlungsdienstvertrag wird geschlossen" 160,now,.yes,.yes,.yes,.paymentService payment⟩
private def limited := {signed with basis := .paymentService {payment with excludedUnderSection2Zag := .yes}}
private def undetermined := {signed with basis := .paymentService {payment with excludedUnderSection2Zag := .unknown}}
private def lookup := {remit with component := "Konsolidierter Online-Kontobericht"}
private def details : AccountInformation := ⟨lookup,["Kontoführender Dienst K8","Anderer Kontodienst K9"],.yes,.yes⟩
private def lookupTerms : PaymentTerms := ⟨lookup,.accountInformation details,.yes,.yes,.no⟩
private def account := {signed with ref := lookup,basis := .paymentService lookupTerms}
private def unrelatedReport := {lookupTerms with services := .accountInformation {details with scope := remit}}
private def unresolvedMandateAccount := {account with
  basis := .paymentService {lookupTerms with correspondingBusinessManagementContract := .unknown}}
private def wallet := {remit with contract := "E-Geld-Vertrag H62",component := "Ausgabe und Nutzung des Werts V55"}
private def value : ElectronicValue := ⟨wallet,"Rechtlich zugeordnetes E-Geld V55",.magnetic,.yes,.yes,.yes,.no,.no,.yes⟩
private def walletContract := {signed with ref := wallet,basis := .electronicMoney value}
private def exclusiveNetwork := {walletContract with basis := .electronicMoney {value with usesExcludedInstrumentUnderSection2No10 := .yes}}
private def communicationsOnly := {walletContract with basis := .electronicMoney {value with usedOnlyForTransactionsUnderSection2No11 := .yes}}
private def foreignInstrument := {walletContract with basis := .electronicMoney {
  value with
  scope := remit
  usesExcludedInstrumentUnderSection2No10 := .yes}}
private def incompleteValue := {walletContract with basis := .electronicMoney {value with acceptedByOthersBesidesIssuer := .unknown}}

private def targets : List MandateProvision :=
  [.rejectionNotice,.instructionDeviation,.information,.surrender,.interest,.advance,.expenses,.principalDeath,.agentDeath,.relianceOnContinuance]
private def corresponding (which : MandateProvision) : ReferenceReview := ⟨remit,which,.noneInScope .yes⟩
private def ownedBySubtitle : ReferenceReview := {corresponding .expenses with
  special := .identified (.payment675 'f') "Für die synthetische Preisposition geprüfter Sonderumfang" .yes .yes}
private def otherSubtitle : ReferenceReview := {corresponding .expenses with
  special := .identified (.businessManagement .general) "Abs. 1" .yes .yes}
private def infoReference : ReferenceReview := ⟨lookup,.information,.noneInScope .yes⟩
private def crr : CrrProvider := ⟨remit,.yes,.yes,.yes⟩

private def offered : MandatePerformance.Ref := ⟨remit.contract,remit.user,remit.serviceProvider,remit.component⟩
private def request : Offer := ⟨offered,now,
  ⟨⟨offered,event "Nutzer beantragt den bezeichneten Zahlungsdienst" 130⟩,
    offered.principal,offered.agent,offered.business,.yes⟩,.yes,.yes,.no,.yes⟩
private def turnedDown : NonAcceptance := ⟨request,
  ⟨"Öffentlich für solche Zahlungsdienste erboten",offered,.yes,.no,.yes,.no⟩,
  event "Dienstleister lehnt den Antrag ab" 155,.yes,
  ⟨some ⟨⟨offered,event "Ablehnungsmitteilung erreicht den Nutzer" 165⟩,offered.agent,offered.principal,
      "Dienstleister lehnt den Antrag ab",.yes⟩,.yes⟩,.yes⟩
private def deniedPayment : RejectedServiceOffer := ⟨remit,payment,turnedDown,.noneInScope .yes,.unknown,.unknown⟩

set_option maxRecDepth 16500
set_option maxHeartbeats 48000000

theorem the_matched_payment_contract_incorporates_only_the_specified_mandate_provisions :
    signed.paymentService.established ∧
    (targets.all (fun rule => ((corresponding rule).corresponds signed).established)) ∧
    ((corresponding .terminationProtection).corresponds signed).established false ∧
    ((corresponding .expenses).corresponds walletContract).established false ∧
    ((corresponding .expenses).corresponds limited).established false ∧
    unsettled ((corresponding .expenses).corresponds undetermined) ∧
    deniedPayment.mustReportRejection.established ∧ deniedPayment.reportedPromptly.established ∧
    unsettled ({deniedPayment with terms.correspondingBusinessManagementContract := .unknown}.mustReportRejection) ∧
    ({deniedPayment with request.definitiveNonAcceptance := .no}.mustReportRejection).established false :=
  by decide +kernel

theorem special_priority_uses_the_exact_payment_subtitle :
    (ownedBySubtitle.preempted signed).established ∧
    (ownedBySubtitle.corresponds signed).established false ∧
    (otherSubtitle.preempted signed).established false ∧
    (otherSubtitle.corresponds signed).established ∧
    unsettled ({ownedBySubtitle with special := .unknown}.corresponds signed) :=
  by decide +kernel

theorem qualifying_e_money_extends_scope_but_specific_exclusions_or_missing_acceptance_do_not :
    walletContract.electronicMoney.established ∧
    (walletContract.subtitleApplies .remainingPaymentSubtitle).established ∧
    (exclusiveNetwork.subtitleApplies .remainingPaymentSubtitle).established false ∧
    communicationsOnly.electronicMoney.established false ∧
    unsettled foreignInstrument.electronicMoney ∧
    unsettled incompleteValue.electronicMoney ∧
    ({walletContract with basis := .electronicMoney {value with acceptedByOthersBesidesIssuer := .no}}.electronicMoney).established false :=
  by decide +kernel

theorem account_information_admits_only_the_two_express_provisions_in_its_component :
    account.paymentService.established ∧ account.accountInformation.established ∧
    (account.subtitleApplies .accountInformationNotice).established ∧
    (account.subtitleApplies .informationBurden).established ∧
    (unresolvedMandateAccount.subtitleApplies .informationBurden).established ∧
    unresolvedMandateAccount.accountExcludedFromRemainder.established ∧
    account.accountExcludedFromRemainder.established ∧
    (account.subtitleApplies .remainingPaymentSubtitle).established false ∧
    (infoReference.corresponds account).established false ∧
    (signed.subtitleApplies .remainingPaymentSubtitle).established ∧
    unsettled ({account with basis := .paymentService unrelatedReport}.accountInformation) ∧
    unsettled ({account with reviewedComponentIsIdentified := .unknown}.subtitleApplies .remainingPaymentSubtitle) :=
  by decide +kernel

theorem the_relevant_regulatory_definitions_and_the_independent_crr_role_are_checked :
    (signed.definitionsApply .paymentServicesSupervisionAct).established ∧
    (signed.definitionsApply .bankingAct).established ∧
    (account.definitionsApply .paymentServicesSupervisionAct).established ∧
    (crr.qualifies signed).established ∧
    (crr.qualifies {signed with basis := .paymentService {payment with correspondingBusinessManagementContract := .unknown}}).established ∧
    (crr.qualifies {signed with conclusionLegallyEstablished := .unknown}).established ∧
    ({crr with legallyAdmittedToRelevantDomesticOperations := .no}.qualifies signed).established false ∧
    unsettled ({crr with isCrrCreditInstitutionUnderSection1Paragraph3dKwg := .unknown}.qualifies signed) ∧
    ({crr with scope := lookup}.qualifies signed).established false :=
  by decide +kernel

private def finding (id : String) (sources : List String) (r : Reference) (outcome : String) (g : Guard) : Branch String :=
  ⟨id,sources,r.contract ++ " / " ++ r.component,outcome,g,none⟩
private def exhibit (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id,description,findings,some now,[],[]⟩

def cases : List PackageCase := [
  exhibit "675c-ZAHLUNGSDIENST-AUFTRAGSRECHT" "Die Parteien schließen einen Geschäftsbesorgungsvertrag über eine abgegrenzte Zahlungsdienstleistung." [
    finding "aufwendungen" [mandateSource] remit "Die Regel über erforderliche Aufwendungen ist entsprechend anwendbar"
      ((corresponding .expenses).corresponds signed),
    finding "kuendigungsfolge" [mandateSource] remit "§ 671 Abs. 2 ist nach § 675c Abs. 1 entsprechend anwendbar"
      ((corresponding .terminationProtection).corresponds signed)],
  exhibit "675c-NICHTANNAHME-ZAHLUNGSDIENST" "Der öffentlich zur Erbringung auftretende Dienstleister nimmt den bezeichneten Auftrag nicht an und teilt dies tatsächlich mit." [
    finding "pflicht" [mandateSource,MandatePerformance.publicRejectionSource] remit "Nichtannahme ist dem Antragsteller anzuzeigen"
      deniedPayment.mustReportRejection,
    finding "erfuellt" [mandateSource,MandatePerformance.publicRejectionSource] remit "Mitteilung über die Nichtannahme ist unverzüglich erfolgt"
      deniedPayment.reportedPromptly],
  exhibit "675c-VORRANG-ZAHLUNGSDIENSTE" "Verglichen werden eine für die Prüfposition bejahte Sonderregel des Zahlungsdiensteuntertitels und eine im anderen Untertitel." [
    finding "vorrang" [exceptionSource] remit "Die konkret zugeordnete abweichende Vorschrift des Zahlungsdiensteuntertitels verdrängt die Verweisung"
      (ownedBySubtitle.preempted signed),
    finding "nicht-derselbe-untertitel" [exceptionSource] remit "Die Vorschrift eines anderen Untertitels verdrängt über § 675c Abs. 1 die Verweisung"
      (otherSubtitle.preempted signed),
    finding "offen" [exceptionSource] remit "Bei unbekannter Sonderregel ist die Verweisung bereits belegt"
      ({ownedBySubtitle with special := .unknown}.corresponds signed)],
  exhibit "675c-KWG-UND-ZAG-BEGRIFFE" "Die Begriffsverwendung in KWG und ZAG ist der geprüften Zahlungsdienstleistung zugeordnet. Eine behauptete CRR-Einstufung wird daneben für den konkreten Anbieter geprüft." [
    finding "zag" [definitionsSource] remit "Die Begriffsbestimmungen des ZAG werden angewendet"
      (signed.definitionsApply .paymentServicesSupervisionAct),
    finding "kwg" [definitionsSource] remit "Die Begriffsbestimmungen des KWG werden angewendet"
      (signed.definitionsApply .bankingAct),
    finding "crr" [definitionsSource] remit "Anbieter ist ein für diese Geschäfte inländisch zugelassenes und tatsächlich tätiges CRR-Kreditinstitut"
      (crr.qualifies signed),
    finding "crr-bei-offener-geschaeftsbesorgung" [definitionsSource] remit "Die belegt tätige Institution erfüllt die Rollenmerkmale auch bei offener weiterer Vertragseinordnung"
      (crr.qualifies {signed with basis := .paymentService {payment with correspondingBusinessManagementContract := .unknown}}),
    finding "ausnahme" [mandateSource,definitionsSource] remit "Entsprechende Auftragspflichten bei einer im ZAG ausgeschlossenen Leistung"
      ((corresponding .expenses).corresponds limited)],
  exhibit "675c-E-GELD-AUSGABE-NUTZUNG" "Der Vertrag erfasst einen gegen Zahlung ausgegebenen magnetisch gespeicherten, bei Dritten akzeptierten Geldwert als Forderung gegen den Emittenten." [
    finding "anwendung" [moneySource] wallet "Der Zahlungsdiensteuntertitel findet auf Ausgabe und Nutzung des bezeichneten E-Gelds Anwendung"
      (walletContract.subtitleApplies .remainingPaymentSubtitle),
    finding "ausnahme-instrument" [moneySource] wallet "Der einschlägig ausgenommene Wert eines begrenzten Netzes ist als E-Geld erfasst"
      (exclusiveNetwork.electronicMoney),
    finding "ausnahme-kommunikation" [moneySource] wallet "Ein Wert ausschließlich für die festgestellten ausgenommenen Telekommunikationsvorgänge ist als E-Geld erfasst"
      (communicationsOnly.electronicMoney),
    finding "fremde-ausnahme" [moneySource] wallet "Ein für einen anderen Vertragsbestandteil beurteiltes Instrument entscheidet die Qualifikation des geprüften Geldwerts"
      foreignInstrument.electronicMoney,
    finding "drittakzeptanz-offen" [moneySource] wallet "Auch ohne derzeitigen Beleg zur Drittakzeptanz ist der bezeichnete Wert E-Geld"
      incompleteValue.electronicMoney],
  exhibit "675c-NUR-KONTOINFORMATION" "Ein abgegrenzter Online-Dienst stellt konsolidierte Informationen über Zahlungskonten des Nutzers bei anderen Zahlungsdienstleistern bereit." [
    finding "unterrichtung" [accountNoticeSource] lookup "§ 675d Abs. 2 Satz 2 bleibt anwendbar"
      (account.subtitleApplies .accountInformationNotice),
    finding "beweislast" [accountProofSource] lookup "§ 675d Abs. 3 bleibt auch bei offener Einordnung als Geschäftsbesorgung anwendbar"
      (unresolvedMandateAccount.subtitleApplies .informationBurden),
    finding "ausgenommen" [accountExclusionSource] lookup "Die übrigen Vorschriften des Untertitels sind für diese Leistung ausgeschlossen"
      account.accountExcludedFromRemainder,
    finding "rest" [accountExclusionSource] lookup "Die übrigen Vorschriften greifen auch für die isoliert ausgeübte Kontoinformation"
      (account.subtitleApplies .remainingPaymentSubtitle)],
  exhibit "675c-GEMISCHT-UND-SACHLICH-OFFEN" "Derselbe Vertrag hat daneben einen unabhängig eingeordneten Zahlungsbestandteil. Im dritten Fall bleibt seine Aufteilung ungeklärt." [
    finding "pflicht-im-zahlungsdienst" [mandateSource] remit "Die Aufwendungsregel betrifft den gesondert geprüften Zahlungsdienst"
      ((corresponding .expenses).corresponds signed),
    finding "keine-pflicht-im-kontobericht" [accountExclusionSource] lookup "Die entsprechende Auftragsnorm greift auch für den Kontobericht allein"
      (infoReference.corresponds account),
    finding "offene-aufteilung" [accountExclusionSource] lookup "Ein nicht sachlich abgegrenzter Teil lässt den übrigen Untertitel bereits anwendbar werden"
      ({account with reviewedComponentIsIdentified := .unknown}.subtitleApplies .remainingPaymentSubtitle)]]

def package : Package := ⟨"payment-service-scope","Anwendungsbereich des Zahlungsdiensterechts nach § 675c BGB",cases⟩

end GermanLegalLean.BGB.PaymentServiceScopeCases
