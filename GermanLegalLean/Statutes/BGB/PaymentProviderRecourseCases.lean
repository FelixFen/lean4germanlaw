import GermanLegalLean.Statutes.BGB.PaymentProviderRecourse
import GermanLegalLean.Statutes.BGB.PaymentExecutionProofCases
import GermanLegalLean.Statutes.BGB.PaymentAuthorizationProofCases

namespace GermanLegalLean.BGB.PaymentProviderRecourseCases

open PaymentProviderRecourse
open PaymentServiceAgreementsCases (asOf date dateEvent framework account unsettled)
open PaymentOrderAccessCases (order transfer issuer payer receipt calendar)
open PaymentTransferAmountsCases (domestic subject)
open PaymentExecutionProofCases (events)
open PaymentAuthorizationProofCases (initiated serviceName used)

def linked : PaymentTransferContext.Context := {domestic with order := {domestic.order with order := initiated.payment.subject.order}}
def noExecution := {linked with order := {linked.order with payment := {transfer with movementOccurred := .no}}}
def actualPerformance := dateEvent "Kontoführer erfüllt die Rückerstattungsforderung des Zahlers" (date 2026 10 14 45000)
def restoredPosition : UnderlyingPosition := .section675u "Rückerstattung genau dieser ausgeführten Zahlung"
def fulfilment : Fulfilment := ⟨subject,order.id,.payerProvider,framework,payer,restoredPosition,actualPerformance,.yes,.yes,.unknown⟩
def responsibility : Responsibility := ⟨subject,issuer,serviceName,"Hamburg",.initiationProvider,restoredPosition,.yes⟩
def injury : LossFromPerformance := ⟨subject,restoredPosition,issuer,
  dateEvent "Aus der konkreten Nutzerleistung entsteht ein eigener Verlust" (date 2026 10 14 46000),.found 3000,.yes,.unknown⟩
def amount (n actual : Nat) : Guard := .check "Nur der tatsächlich belegte eigene Regressschaden" (actual == n)
def parties : InterProviderDispute := ⟨subject,order.id,issuer,serviceName,account,.yes⟩
def authorization : AuthorizationDispute := ⟨parties,initiated.payment,.yes⟩
def performance : ExecutionDispute := ⟨parties,.yes⟩
def technical := {events with producer := serviceName, booking := .found none}
def authenticator := {used with producer := serviceName, role := .paymentInitiationProvider}
def differentRoute := {authorization with payment := {authorization.payment with
  subject := {authorization.payment.subject with order := order}}}
def changedSubject := {authorization with payment := {authorization.payment with
  subject := {authorization.payment.subject with transaction := {transfer with payee := "Fremder Empfänger"}}}}

set_option maxRecDepth 24000
set_option maxHeartbeats 85000000

theorem actual_discharge_and_not_a_pending_debt_carries_quantified_internal_recourse :
    (recourseAmount linked fulfilment responsibility injury (amount 3000)).established ∧
    (recourseAmount linked {fulfilment with actualPerformanceLegallyDischargedPreciselyThisUserClaim := .no}
      responsibility injury (amount 3000)).established false ∧
    (recourseAmount linked fulfilment {responsibility with legallyResponsibleActor := "Unbeteiligter Auslösedienst"}
      injury (amount 3000)).established false ∧
    unsettled (recourseAmount linked fulfilment responsibility {injury with actualLossCents := .unknown} (amount 3000)) := by decide +kernel

theorem authentication_recording_and_disruption_for_the_exact_executed_payment :
    (authorization.burden linked).established ∧
    (authorization.authenticationProved linked authenticator).established ∧
    (authorization.authenticationProved linked used).established false ∧
    (authorization.recordingProved linked technical).established ∧
    (authorization.noDisruptionProved linked technical).established ∧
    unsettled (differentRoute.burden linked) ∧
    (changedSubject.burden linked).established false := by decide +kernel

theorem dispute_about_execution_uses_real_legal_receipt_but_needs_no_cleared_payment :
    (performance.proofSatisfied noExecution receipt calendar technical).established ∧
    (performance.receiptProved noExecution {receipt with provider := serviceName} calendar).established false ∧
    (performance.recordingProved noExecution technical).established ∧
    unsettled (performance.noDisruptionProved noExecution {technical with noRelevantTechnicalDisruption := .unknown}) := by decide +kernel

private def result (id label : String) (sources : List String) (g : Guard) : Branch String := ⟨id,sources,order.id,label,g,none⟩
private def demo (id desc : String) (findings : List (Branch String)) : PackageCase := ⟨id,desc,findings,asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "676a-INNENAUSGLEICH-NACH-ERFÜLLUNG" "Die Kontobank hat dem Nutzer aus dem konkreten Auftrag erstattet. Die Ursache in der Sphäre des Auslösers und die Höhe des eigenen Schadens werden geprüft." [
    result "rückgriff" "Der tatsächlich leistende Anbieter kann 30 Euro eigenen Verlust vom verantwortlichen Auslöser verlangen" [recourseSource]
      (recourseAmount linked fulfilment responsibility injury (amount 3000)),
    result "noch-nicht-erfüllt" "Ein noch nicht erfüllter Nutzeranspruch allein trägt den Innenausgleich nicht" [recourseSource]
      (recourseAmount linked {fulfilment with actualPerformanceLegallyDischargedPreciselyThisUserClaim := .no} responsibility injury (amount 3000))],
  demo "676a-STREIT-ÜBER-AUTORISIERUNG" "Kontobank und konkret beteiligter Auslöser streiten über die Autorisierung der tatsächlich ausgeführten Zahlung." [
    result "authentifizierung" "Auslösedienst hat die konkrete Authentifizierung im eigenen Bereich nachgewiesen" [authorizationSource]
      (authorization.authenticationProved linked authenticator),
    result "korrektes-protokoll" "Auslösedienst hat die Aufzeichnung des tatsächlich ausgeführten Vorgangs nachgewiesen" [recordingAuthSource]
      (authorization.recordingProved linked technical),
    result "störungsfreiheit" "Der Nachweis zur fehlenden eigenen technischen Beeinträchtigung ist gelungen" [undisturbedAuthSource]
      (authorization.noDisruptionProved linked technical),
    result "widerspruch-auslösung" "Dieselbe Zahlungsakte bezeichnet gleichzeitig eine unmittelbare und eine durch den Auslösedienst initiierte Ausführung" [authorizationSource]
      (differentRoute.burden linked)],
  demo "676a-STREIT-ÜBER-DURCHFÜHRUNG" "Der Auftrag wurde nicht ausgeführt. Der Auslöser muss im Innenstreit die richtigen Zugangs- und technischen Belege zu genau diesem Vorgang vorlegen." [
    result "zugang-kontobank" "Der Zahlungsauftrag ist beim richtigen Kontoführer gemäß § 675n zugegangen" [receiptSource]
      (performance.receiptProved noExecution receipt calendar),
    result "zugang-beim-mittler" "Zugang beim Auslösedienst allein genügt nicht" [receiptSource]
      (performance.receiptProved noExecution {receipt with provider := serviceName} calendar),
    result "aufzeichnung" "Der Auslöser hat seine technische Protokollierung nachgewiesen" [recordingExecutionSource]
      (performance.recordingProved noExecution technical),
    result "keine-störung" "Der Auslöser hat nachgewiesen, dass sein Bereich den Vorgang technisch nicht beeinträchtigt hat" [undisturbedExecutionSource]
      (performance.noDisruptionProved noExecution technical)]]

def package : Package := ⟨"payment-provider-recourse","Innenausgleich und Nachweise des Auslösedienstleisters nach § 676a BGB",cases⟩

end GermanLegalLean.BGB.PaymentProviderRecourseCases
