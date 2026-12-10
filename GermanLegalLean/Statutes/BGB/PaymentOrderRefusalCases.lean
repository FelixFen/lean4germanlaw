import GermanLegalLean.Statutes.BGB.PaymentOrderRefusal
import GermanLegalLean.Statutes.BGB.PaymentOrderAccessCases
import GermanLegalLean.Statutes.BGB.SmallValuePaymentInstrumentsCases

namespace GermanLegalLean.BGB.PaymentOrderRefusalCases

open PaymentOrderRefusal
open PaymentOrderAccessCases (receipt order transfer caseData issuer payer)
open PaymentServiceAgreements (Fee)
open PaymentServiceAgreementsCases (date dateEvent asOf scope framework conclusion unsettled)
open SmallValuePaymentInstrumentsCases (card small)

private def declined := dateEvent "Ausführungsablehnung A-615 beim Zahlungsdienstleister des Zahlers" (date 2026 10 12 36000)
private def refusal : Refusal := ⟨scope,order.id,"Ablehnung A-615",issuer,.execution,declined,.yes,.unknown,.unknown⟩
private def unauthorized : AuthorizationProof := .expresslyReviewed scope order.id .no
private def authorized : AuthorizationProof := .expresslyReviewed scope order.id .yes
private def lawful : ExecutionReview := ⟨scope,order.id,unauthorized,.no,.yes,.yes⟩
private def allSatisfied : ExecutionReview := {lawful with
  authorization := authorized
  agreedExecutionConditionsTotal := .yes
  legallyEstablishedGroundOfLawfulRefusal := .no}
private def noDeparture : NoticeRule := .ordinary .yes
private def dispatch := dateEvent "Die Ablehnungsmitteilung wird wirklich empfangen" (date 2026 10 12 36120)
private def information : RefusalNotice := ⟨scope,order.id,refusal.id,issuer,payer,dispatch,
  .asFarAsPossible .yes,.yes,.yes,.yes,.yes,.unknown⟩
private def deadline : NoticeTimeLimit := .derivedFromExecutionPeriod
  ⟨scope,order.id,refusal.id,.found (date 2026 10 12 86399),.yes⟩
private def restricted := {information with
  reasons := .legallyRestricted "§ 47 Abs. 1 Nr. 1 GwG, genau rechtlich geschützter Teil zur Verdachtsmeldung" .yes .yes}
private def noLongerTimely := {information with reached := dateEvent "Mitteilung nach Ablauf der Ausführungsfrist" (date 2026 10 13)}
private def noCorrection := {information with correctionFeasible := .no,allPossibleCorrectionOptionsStated := .no}
private def assessedFee : Fee := ⟨scope,order.id,conclusion.event,.ancillary .unknown,.found 80,.found 95,.yes,.yes,.yes⟩

private def initiator := "Auslösedienst D-515"
private def via : PaymentOrderAccess.OrderCase := {caseData with order := {order with route := .throughInitiation initiator .yes}}
private def declinedInitiation : Refusal := {refusal with
  id := "Tatsächliche Ablehnung vor Weiterleitung an Bank"
  provider := initiator
  kind := .paymentInitiation
  refused := dateEvent "Auslösedienst verweigert vor dem Bankzugang" (date 2026 10 9 48000)}
private def fromInitiator : RefusalNotice := {information with
  refusal := declinedInitiation.id
  sender := initiator
  reached := dateEvent "Auslösedienst informiert eigenen Nutzer" (date 2026 10 9 48100)}
private def noExecutionLimit : NoticeTimeLimit := .noExecutionPeriodApplies order.id .yes

private def payeeBank := "Händlerbank E-41"
private def payeeRelationship : PaymentServiceAgreements.Context :=
  let ref := {scope with
    contract := "Händlervertrag R-41"
    user := transfer.payee
    serviceProvider := payeeBank
    component := "Lastschrifteinzug des Händlers"}
  {framework with
    contract := {framework.contract with
      ref := ref
      basis := .paymentService ⟨ref,.paymentWithoutCredit,.yes,.yes,.no⟩
      concluded := (dateEvent "Händler schließt eigenen Zahlungsdienstevertrag" (date 2026 10 8 46000)).event}
    role := .payee}
private def byMerchant : PaymentOrderAccess.OrderCase := {caseData with order := {order with route := .throughPayee transfer.payee}}
private def bankDeclined : Refusal := {refusal with
  id := "Händlerbank lehnt Ausführung eines fehlerhaften Einzugs ab"
  kind := .payeesProvider payeeRelationship
  provider := payeeBank}
private def noticeToMerchant : RefusalNotice := {information with
  refusal := bankDeclined.id
  sender := payeeBank
  customer := transfer.payee}
private def recipientContractLater := {payeeRelationship with contract := {payeeRelationship.contract with
  concluded := (dateEvent "Händlervertrag ist erst nach der geprüften Ablehnung entstanden" (date 2026 10 15 36000)).event}}
private def merchantUnbound := {bankDeclined with kind := .payeesProvider recipientContractLater}

private def smallException : SmallValuePaymentInstruments.Deviation := ⟨card.ref,order.id,.refusalNotice,
  conclusion.event,declined.event,.yes,.unknown,
  .refusal ⟨card.ref,order.id,declined.event,.yes,.yes⟩,.unknown,.unknown⟩
private def merchantCard := {card with
  ref := {card.ref with scope := payeeRelationship.scope}
  agreement := payeeRelationship.contract.concluded}
private def merchantSmall := {small with instrument := merchantCard}
private def merchantException := {smallException with
  instrument := merchantCard.ref
  agreed := payeeRelationship.contract.concluded
  basis := .refusal ⟨merchantCard.ref,order.id,declined.event,.yes,.yes⟩}

set_option maxRecDepth 22000
set_option maxHeartbeats 79000000

theorem authorized_order_conditions_and_law_constrain_the_actual_refusal :
    (allSatisfied.forbidden refusal caseData).established ∧
    (allSatisfied.lawfulExecutionRefusal refusal caseData).established false ∧
    (lawful.forbidden refusal caseData).established false ∧
    (lawful.lawfulExecutionRefusal refusal caseData).established ∧
    unsettled ({allSatisfied with authorization := .unknown}.forbidden refusal caseData) := by decide +kernel

theorem notice_deadline_reasons_and_correction_are_separate_from_lawfulness :
    (refusal.noticeOwed caseData noDeparture).established ∧
    (information.satisfied refusal caseData noDeparture deadline).established ∧
    (restricted.satisfied refusal caseData noDeparture deadline).established ∧
    (noCorrection.satisfied refusal caseData noDeparture deadline).established ∧
    ({information with allPossibleCorrectionOptionsStated := .no}.satisfied refusal caseData noDeparture deadline).established false ∧
    (noLongerTimely.satisfied refusal caseData noDeparture deadline).established false ∧
    (refusal.noticeOwed caseData (.underSmallInstrument small smallException)).established false := by decide +kernel

theorem the_originating_or_recipient_provider_informs_its_own_affected_customer :
    (fromInitiator.satisfied declinedInitiation via noDeparture noExecutionLimit).established ∧
    (noticeToMerchant.satisfied bankDeclined byMerchant noDeparture noExecutionLimit).established ∧
    ({noticeToMerchant with customer := payer}.satisfied bankDeclined byMerchant noDeparture noExecutionLimit).established false ∧
    (merchantUnbound.noticeOwed byMerchant noDeparture).established false ∧
    (bankDeclined.noticeOwed byMerchant (.underSmallInstrument merchantSmall merchantException)).established false ∧
    unsettled (bankDeclined.noticeOwed byMerchant (.underSmallInstrument small smallException)) ∧
    (bankDeclined.feeAgreementAllowed lawful byMerchant).established false ∧
    (declinedInitiation.feeAgreementAllowed lawful via).established false := by decide +kernel

theorem fee_and_scoped_receipt_fiction_require_lawful_execution_refusal :
    (refusal.feeOwed lawful caseData assessedFee).2 = some 80 ∧
    (refusal.feeOwed allSatisfied caseData assessedFee).2 = none ∧
    (receipt.observed caseData).established ∧
    (refusal.consideredNotReceived lawful caseData .execution675s).established ∧
    (refusal.consideredNotReceived lawful caseData .nonPerformance675y).established ∧
    (refusal.consideredNotReceived lawful caseData .damages675z).established ∧
    (refusal.consideredNotReceived lawful caseData .anotherLegalQuestion).established false ∧
    (refusal.consideredNotReceived allSatisfied caseData .execution675s).established false := by decide +kernel

private def finding (id : String) (sources : List String) (outcome : String) (g : Guard) : Branch String :=
  ⟨id,sources,order.id,outcome,g,none⟩
private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id,description,findings,asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "675o-AUTORISIERT-UND-AUSFUEHRBAR" "Der Zahlungsdienstleister des Zahlers lehnt einen erfassten Auftrag tatsächlich ab. Autorisierung, Bedingungen und gesetzliche Zulässigkeit werden getrennt geprüft." [
    finding "verbot" [prohibitedSource] "Ablehnung eines autorisierten, die Ausführungsbedingungen erfüllenden und im Übrigen gesetzeskonformen Auftrags ist verboten"
      (allSatisfied.forbidden refusal caseData),
    finding "nicht-vollstaendig-geklaert" [prohibitedSource] "Ablehnungsverbot ist trotz fehlender Erkenntnisse über die Autorisierung festgestellt"
      ({allSatisfied with authorization := .unknown}.forbidden refusal caseData)],
  demo "675o-MITTEILUNG-ZEIT-UND-GRUENDE" "Nutzer erhält eine konkrete Benachrichtigung. Rechtzeitigkeit, Inhalte und das begrenzte gesetzliche Offenlegungsverbot werden einzeln betrachtet." [
    finding "frist" [notifySource,reasonsSource] "Tatsächliche Ablehnungsmitteilung erfolgt zulässig innerhalb der rechtlich maßgeblichen Frist"
      (information.satisfied refusal caseData noDeparture deadline),
    finding "ausnahme" [secrecySource] "Nur der rechtlich geschützte Grund darf bei weiter erteilter Information fehlen"
      (restricted.satisfied refusal caseData noDeparture deadline),
    finding "fristende-ueberschritten" [notifySource] "Mitteilung nach dem rechtlich bestimmten Fristende ist fristgerecht"
      (noLongerTimely.satisfied refusal caseData noDeparture deadline),
    finding "fehlende-korrektur" [reasonsSource] "Trotz möglicher und nicht genannter Fehlerberichtigung ist die Unterrichtung vollständig"
      ({information with allPossibleCorrectionOptionsStated := .no}.satisfied refusal caseData noDeparture deadline)],
  demo "675o-AUSLOESER-UND-EMPFAENGERBANK" "Auslösedienst und Empfängerbank können jeweils vor Zugang bei der Zahlerbank ablehnen. Jeder erreicht den Nutzer seines konkret zugeordneten Dienstes." [
    finding "ausloesedienst" [notifySource] "Ablehnung der Auslösung ist dem Nutzer unverzüglich mitgeteilt"
      (fromInitiator.satisfied declinedInitiation via noDeparture noExecutionLimit),
    finding "empfaengerbank" [notifySource] "Die Händlerbank unterrichtet ihren Zahlungsempfänger über die tatsächlich zugeordnete Ablehnung"
      (noticeToMerchant.satisfied bankDeclined byMerchant noDeparture noExecutionLimit),
    finding "empfaenger-instrument" [notifySource] "Ablehnungsunterrichtung bleibt trotz wirksam vereinbarter Kleinbetragsausnahme des Empfängers geschuldet"
      (bankDeclined.noticeOwed byMerchant (.underSmallInstrument merchantSmall merchantException)),
    finding "fremdes-instrument" [notifySource] "Die Kleinbetragsabrede im Zahlungsdienstverhältnis des Zahlers entscheidet über den Empfängeranspruch"
      (bankDeclined.noticeOwed byMerchant (.underSmallInstrument small smallException)),
    finding "falscher-mitteilungsempfaenger" [notifySource] "Dieselbe Mitteilung an den Zahler erfüllt schon die Pflicht der Händlerbank gegenüber dem Händler"
      ({noticeToMerchant with customer := payer}.satisfied bankDeclined byMerchant noDeparture noExecutionLimit)],
  demo "675o-GEBUEHR-UND-ZUGANGSFIKTION" "Der Auftrag ist tatsächlich zugegangen. Bei berechtigt abgelehnter Ausführung bleiben Gebührentatbestand und gesetzlich beschränkte Nichtzugangsfiktion getrennt." [
    finding "berechtigte-ablehnung" [feeSource] "Wirksam vereinbarte und kostenangemessene Gebühr für den berechtigten Ablehnungsvorgang ist geschuldet"
      (refusal.feeOwed lawful caseData assessedFee).1,
    finding "keine-gebuehr-ohne-befugnis" [feeSource] "Dasselbe Entgelt ist trotz rechtswidriger Ablehnung geschuldet"
      (refusal.feeOwed allSatisfied caseData assessedFee).1,
    finding "fristzweck" [fictionSource] "Nur für die erfasste Ausführungsfrist gilt der Auftrag als nicht zugegangen"
      (refusal.consideredNotReceived lawful caseData .execution675s),
    finding "fremder-rechtszweck" [fictionSource] "Nichtzugang gilt auch für eine andere rechtliche Frage außerhalb der drei genannten Normen"
      (refusal.consideredNotReceived lawful caseData .anotherLegalQuestion)]]

def package : Package := ⟨"payment-order-refusal","Zahlungsauftragsablehnung, Mitteilung und Zugangsfiktion nach § 675o BGB",cases⟩

end GermanLegalLean.BGB.PaymentOrderRefusalCases
