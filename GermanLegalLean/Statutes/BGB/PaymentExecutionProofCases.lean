import GermanLegalLean.Statutes.BGB.PaymentExecutionProof
import GermanLegalLean.Statutes.BGB.PaymentTransferAmountsCases
import GermanLegalLean.Statutes.BGB.SmallValuePaymentInstrumentsCases

namespace GermanLegalLean.BGB.PaymentExecutionProofCases

open PaymentExecutionProof
open PaymentTransferAmountsCases (domestic subject recipientAgreement)
open PaymentServiceAgreementsCases (framework date dateEvent asOf unsettled)
open PaymentOrderAccessCases (payer order transfer issuer)
open SmallValuePaymentInstrumentsCases (small exam card)

def dispute : Dispute := ⟨subject,order.id,.payerProvider,framework,payer,issuer,.yes⟩
def duty : BurdenRule := .statutory .yes
def events : TechnicalRecords := ⟨subject,order.id,issuer,
  dateEvent "Nachweis der konkreten technischen Protokollierung" (date 2026 10 13 35020),
  .found (some (dateEvent "Der bezeichnete Zahlungsvorgang wurde korrekt verbucht" (date 2026 10 13 35050))),.yes,.yes,.yes,.yes,.unknown,.unknown⟩
def notExecuted := {domestic with order := {domestic.order with payment := {transfer with movementOccurred := .no}}}
def noBooking := {events with booking := .found none}
def falseClock := {events with booking := .found (some (dateEvent events.recording.event.name (date 2026 10 13 35050)))}
def otherReview := {dispute with relationship := recipientAgreement}
def noUserAttribution : SmallValuePaymentInstruments.TechnicalAbility := ⟨card.ref,.yes,.yes,.no,.no⟩
def specificInstrumentDeparture := {(exam .proofOfExecution (.noAttribution noUserAttribution)) with
  caseId := transfer.id, affected := order.issued}
def wrongBook := {events with properBooking := .no}

set_option maxRecDepth 24000
set_option maxHeartbeats 65000000

theorem the_specific_provider_bears_the_proof_burden_without_proved_execution :
    (dispute.providerHasBurden domestic duty).established ∧
    (dispute.providerHasBurden notExecuted duty).established ∧
    (otherReview.providerHasBurden domestic duty).established false ∧
    unsettled ({dispute with disputesProperExecution := .unknown}.providerHasBurden domestic duty) ∧
    (dispute.providerHasBurden domestic (.smallInstrument small specificInstrumentDeparture .yes)).established false := by decide +kernel

theorem technical_record_booking_and_absence_of_disruption_are_separate_checks :
    (events.satisfies dispute domestic duty).established ∧
    (noBooking.provesRecording notExecuted issuer recordingSource).established ∧
    (noBooking.provesBooking notExecuted issuer bookingSource).established false ∧
    (wrongBook.satisfies dispute domestic duty).established false ∧
    unsettled ({events with noRelevantTechnicalDisruption := .unknown}.satisfies dispute domestic duty) ∧
    unsettled (falseClock.satisfies dispute domestic duty) ∧
    ({events with producer := "Fremde Bank"}.satisfies dispute domestic duty).established false := by decide +kernel

private def result (id label : String) (sources : List String) (g : Guard) : Branch String := ⟨id,sources,order.id,label,g,none⟩
private def demo (id desc : String) (findings : List (Branch String)) : PackageCase := ⟨id,desc,findings,asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "676-STREIT-OHNE-AUSFÜHRUNG" "Ein konkret erteilter Auftrag ist nachweislich nicht ausgeführt. Nutzer und Anbieter streiten über die ordnungsgemäße Durchführung." [
    result "last" "Der eigene Dienstleister trägt die technische Nachweislast auch ohne ausgeführten Auftrag" [burdenSource]
      (dispute.providerHasBurden notExecuted duty),
    result "andere-bank" "Das fremde Vertragsverhältnis genügt nicht für die Nachweispflicht des bezeichneten Anbieters" [burdenSource]
      (otherReview.providerHasBurden domestic duty),
    result "kleinbetragsabrede" "Wirksam vereinbarte Kleinbetragsabweichung kann diese konkrete Nachweispflicht ausschließen" [burdenSource]
      (Guard.deny (dispute.providerHasBurden domestic (.smallInstrument small specificInstrumentDeparture .yes)))],
  demo "676-BUCHUNG-UND-TECHNIK" "Technische Belege der eigenen Bank liegen in getrennten Aufzeichnungen vor. Die Varianten ändern Buchungsinhalt, Zeitidentität oder Nachweis einer Störung." [
    result "aufzeichnung" "Aufzeichnung des bezeichneten Auftrags ist eigenständig nachgewiesen" [recordingSource]
      (events.provesRecording domestic issuer recordingSource),
    result "verbuchung" "Ordnungsgemäße Verbuchung des bezeichneten Auftrags ist belegt" [bookingSource]
      (events.provesBooking domestic issuer bookingSource),
    result "ohne-störung" "Keine technische Beeinträchtigung dieses Vorgangs ist nachgewiesen" [disturbanceSource]
      (events.provesNoDisruption domestic issuer disturbanceSource),
    result "falsch-verbucht" "Die tatsächlich falsch zugeordnete Buchung erfüllt den Gesamtnachweis nicht" [bookingSource]
      (wrongBook.satisfies dispute domestic duty),
    result "doppelte-zeit" "Die identische Kennung von Protokoll und Buchung hat zwei belegte verschiedene Zeitmarken" [bookingSource,recordingSource]
      (falseClock.satisfies dispute domestic duty)]]

def package : Package := ⟨"payment-execution-proof","Nachweis ordnungsgemäßer technischer Ausführung nach § 676 BGB",cases⟩

end GermanLegalLean.BGB.PaymentExecutionProofCases
