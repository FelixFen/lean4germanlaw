import GermanLegalLean.Statutes.BGB.PaymentUnauthorizedRefund
import GermanLegalLean.Statutes.BGB.PaymentOrderAccessCases

namespace GermanLegalLean.BGB.PaymentUnauthorizedRefundCases

open PaymentUnauthorizedRefund
open PaymentOrderAccessCases (order transfer issuer payer calendar day12)
open PaymentServiceAgreementsCases (date dateEvent asOf scope framework account unsettled)
open PaymentOrderAccess (lastMoment)
open Obligations (Datum)

def movement := dateEvent "Bank führt die konkret nicht autorisierte Zahlung aus" (date 2026 10 9 59000)
def subject : PaymentAuthorization.Subject := ⟨scope,transfer,order,.found (some movement.event),.found none,.yes,.unknown⟩
def disputedPayment : Case := ⟨framework,subject,movement,.identifiedLack .yes,.found 3000,.yes⟩
def taken := dateEvent "Zahlungskonto wird mit dem Betrag vor Weitertransport belastet" (date 2026 10 9 58700)
def debit : AffectedDebit := ⟨scope,transfer.id,account,taken,.found (date 2026 10 9 58700),.yes⟩
def standard : Rules := .statutory .yes
def defendant : ServicingReview := ⟨scope,transfer.id,issuer,.yes⟩
def claim : ClaimScope := ⟨transfer.id,.yes⟩
def learned : Awareness := ⟨scope,transfer.id,issuer,dateEvent "Die Bank bemerkt die fehlende Autorisierung am Samstag" (date 2026 10 10 41000),
  .independentlyLearned,.yes,.unknown⟩
def complain : Awareness := ⟨scope,transfer.id,issuer,dateEvent "Der Zahler meldet sich erst am Montag bei seiner Bank" (date 2026 10 12 40100),
  .notification,.yes,.unknown⟩
def reportFile : AwarenessFile := ⟨.found (some complain),.found (some learned),.yes⟩
def noFraudReport : ReviewFile := .noQualifyingReport .yes
def normalRefund : ActualRefund := ⟨scope,transfer.id,issuer,payer,
  dateEvent "Bank zahlt dem Zahler den zugeordneten Betrag zurück" (date 2026 10 12 45000),
  .found 3000,.yes,.yes,.yes,.unknown⟩
def normalRestoration : RestoringEntry := ⟨scope,transfer.id,account.id,
  dateEvent "Konto wird nach Maßgabe der tatsächlichen Zwischenbuchungen korrigiert" (date 2026 10 12 45050),
  .found (date 2026 10 9 58700),.yes,.unknown,.yes⟩
def wrongValuation := {normalRestoration with valueActuallyUsed := .found (date 2026 10 20)}
def improperAssertedDebit := {debit with interestDateWithoutTheSpecificDebit := .found (date 2026 10 20)}

def suspicion : FraudSuspicion := ⟨scope,transfer.id,issuer,payer,"Zuständige Aufsichtsbehörde A",
  dateEvent "Konkrete begründete Verdachtsgründe gehen der Behörde schriftlich zu" (date 2026 10 12 48000),.yes,.yes,.unknown⟩
def lateSuspicion := {suspicion with
  submitted := dateEvent "Begründete Verdachtsmitteilung erreicht die Behörde erst nach der Höchstfrist" (date 2026 10 13 48000)}
def checked : SuspicionFinding := ⟨scope,transfer.id,suspicion.submitted.event.name,
  dateEvent "Plausibilität des Verdachts ist geprüft, er bestätigt sich nicht" (date 2026 10 13 54300),.yes,.yes,.unknown⟩
def afterInquiry := {normalRefund with refunded := dateEvent "Bank erstattet unverzüglich nach Verdachtsausräumung" (date 2026 10 13 54400)}
def restoredAfterInquiry := {normalRestoration with
  correction := dateEvent "Kontoberichtigung ist nach der Ausräumung unverzüglich erfolgt" (date 2026 10 13 54430)}
def throughThird : Case := {disputedPayment with
  subject := {subject with order := {order with route := .throughInitiation "Anderer Auslösedienst" .yes}}}
def toInitiatorOnly : AwarenessFile := ⟨.found (some {complain with provider := "Anderer Auslösedienst"}),.found none,.yes⟩
def longRelationship :=
  let old := date 2017 4 14 36000
  {framework with
    contract := {framework.contract with concluded := (dateEvent "Bankrahmenvertrag 2017" old).event}
    temporal := .underArticle229Section45 (.found old) .yes
      (.thisPayment transfer.id (.found (date 2026 10 9 46500)) .yes)}
def performedUnderOlderContract := {disputedPayment with relationship := longRelationship}
def deadlineIs (c : Case) (a : AwarenessFile) (r : ReviewFile) (target : AvoidanceGrounds.Moment) : Guard :=
  c.withStandardDeadline standard defendant claim a calendar r fun ending =>
    .check "Gesetzliches Höchstfristende ist bei dieser Akte derselbe Zeitpunkt" (ending.tick? == target.tick?)

set_option maxRecDepth 27000
set_option maxHeartbeats 112000000

theorem unauthorized_expense_refund_and_pre_transfer_debit_restoration_are_distinct :
    (disputedPayment.expensesBarred standard).established ∧
    (disputedPayment.refundEntitlement standard defendant claim).established ∧
    (disputedPayment.restorationEntitlement standard defendant claim (.found (some debit))).established ∧
    (disputedPayment.restorationEntitlement standard defendant claim (.found none)).established false ∧
    (normalRestoration.fulfilled debit disputedPayment defendant).established ∧
    (wrongValuation.fulfilled debit disputedPayment defendant).established false ∧
    unsettled (wrongValuation.fulfilled improperAssertedDebit disputedPayment defendant) ∧
    unsettled ({disputedPayment with legalReview := .unknown}.refundEntitlement standard defendant claim) ∧
    (performedUnderOlderContract.refundEntitlement standard defendant claim).established :=
  by decide +kernel

theorem earlier_bank_knowledge_controls_the_deadline_and_both_cash_and_ledger_timing :
    (deadlineIs disputedPayment reportFile noFraudReport (lastMoment day12)).established ∧
    (normalRefund.ordinaryTimely disputedPayment standard defendant claim reportFile calendar noFraudReport).established ∧
    (normalRestoration.ordinaryTimely debit disputedPayment standard defendant claim reportFile calendar noFraudReport).established ∧
    (afterInquiry.ordinaryTimely disputedPayment standard defendant claim reportFile calendar noFraudReport).established false ∧
    unsettled (deadlineIs throughThird toInitiatorOnly noFraudReport (lastMoment day12)) :=
  by decide +kernel

theorem justified_written_suspicion_changes_clock_only_if_timely_and_prompts_follow_up :
    (disputedPayment.promptReviewOwed standard defendant claim reportFile calendar suspicion).established ∧
    (deadlineIs disputedPayment reportFile (.report suspicion) (lastMoment day12)).established false ∧
    (deadlineIs disputedPayment reportFile (.report lateSuspicion) (lastMoment day12)).established ∧
    (checked.reviewFulfilled disputedPayment standard defendant claim reportFile calendar suspicion).established ∧
    (checked.performanceOwedAfterReview disputedPayment standard defendant claim reportFile calendar suspicion).established ∧
    (afterInquiry.timelyAfterReview disputedPayment standard defendant claim reportFile calendar suspicion checked).established ∧
    (restoredAfterInquiry.timelyAfterReview debit disputedPayment standard defendant claim reportFile calendar suspicion checked).established ∧
    (normalRefund.timelyAfterReview disputedPayment standard defendant claim reportFile calendar suspicion checked).established false :=
  by decide +kernel

theorem initiation_service_is_not_the_refund_and_correction_debtor :
    (throughThird.refundEntitlement standard defendant claim).established ∧
    (throughThird.restorationEntitlement standard defendant claim (.found (some debit))).established ∧
    (throughThird.refundEntitlement standard {defendant with namedDebtor := "Anderer Auslösedienst"} claim).established false :=
  by decide +kernel

private def finding (id : String) (sources : List String) (outcome : String) (g : Guard) : Branch String :=
  ⟨id,sources,order.id,outcome,g,none⟩
private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id,description,findings,asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "675u-NICHT-AUTORISIERT-UND-KONTO" "Ein tatsächlich ausgeführter Vorgang über 30 Euro war nicht autorisiert. Der Betrag belastete das Konto bereits kurz vor dem Weitertransport." [
    finding "aufwendungen" [expenseSource] "Der Zahlungsdienstleister kann dem Zahler für den unautorisierten Vorgang keine Aufwendungen auferlegen"
      (disputedPayment.expensesBarred standard),
    finding "rueckzahlung" [refundSource] "Dem Zahler steht der Erstattungsanspruch aus der konkret fehlenden Autorisierung zu"
      (disputedPayment.refundEntitlement standard defendant claim),
    finding "kontoposition" [restoreSource] "Die zwischenzeitlich fortgeführte Kontoposition wurde konkret ohne die betreffende Belastung wiederhergestellt"
      (normalRestoration.fulfilled debit disputedPayment defendant),
    finding "spaete-valuta" [restoreSource] "Erst Tage später gesetzte Rückvaluta stellt die gesetzlich erforderliche Kontoposition vollständig wieder her"
      (wrongValuation.fulfilled debit disputedPayment defendant)],
  demo "675u-KENNTNIS-NACHSTGESCHAEFTSTAG" "Die Bank erlangt am Samstag eigenständige Kenntnis. Die spätere Anzeige am Montag eröffnet keine neue Höchstfrist." [
    finding "hoechstfrist" [clockSource] "Der bestätigte Geschäftstag nach dem früheren Auslöser endet am Montag"
      (deadlineIs disputedPayment reportFile noFraudReport (lastMoment day12)),
    finding "unverzueglich-und-rechtzeitig" [clockSource,refundSource] "Die konkrete Erstattung hält sowohl die Unverzüglichkeit als auch die Höchstfrist ein"
      (normalRefund.ordinaryTimely disputedPayment standard defendant claim reportFile calendar noFraudReport),
    finding "zu-spaet" [clockSource] "Die am Dienstag eingegangene Erstattung wahrt die gesetzliche Höchstfrist"
      (afterInquiry.ordinaryTimely disputedPayment standard defendant claim reportFile calendar noFraudReport)],
  demo "675u-VERDACHT-UND-PRUEFUNGSENDE" "Berechtigte Gründe gegen den konkreten Zahler wurden vor Fristablauf mitgeteilt. Die Behörde erhält ein zugeordnetes Schreiben und der Verdacht bestätigt sich später nicht." [
    finding "pflicht-zur-pruefung" [suspicionSource] "Die hinreichende rechtzeitige Meldung führt zum unverzüglichen Prüfpfad"
      (disputedPayment.promptReviewOwed standard defendant claim reportFile calendar suspicion),
    finding "spaete-meldung" [clockSource,suspicionSource] "Erst spätere Meldung lässt die bis Montag maßgebliche Höchstfrist bestehen"
      (deadlineIs disputedPayment reportFile (.report lateSuspicion) (lastMoment day12)),
    finding "ausgeraeumt" [clearanceSource,refundSource] "Sofortige vollständige Rückzahlung nach nicht bestätigtem Betrugsverdacht ist nachgewiesen"
      (afterInquiry.timelyAfterReview disputedPayment standard defendant claim reportFile calendar suspicion checked),
    finding "kontokorrektur" [clearanceSource,restoreSource] "Auch die konkret erforderliche Wiederherstellung nach negativem Prüfergebnis ist nachgewiesen"
      (restoredAfterInquiry.timelyAfterReview debit disputedPayment standard defendant claim reportFile calendar suspicion checked)],
  demo "675u-DRITTAUSLOESUNG-UND-RICHTIGE-BANK" "Ein Zahlungsdienst löst den konkret bezeichneten Vorgang über einen anderen Anbieter aus. Der Erstattungsanspruch richtet sich an die kontoführende Bank." [
    finding "kontofuehrender" [servicingProviderSource,refundSource] "Die kontoführende Bank bleibt der erstattungspflichtige Anbieter desselben Rechtsverhältnisses"
      (throughThird.refundEntitlement standard defendant claim),
    finding "nur-ausloeser-informiert" [servicingProviderSource,clockSource] "Die Anzeige allein beim anderen Auslösedienst legt ohne zusätzliche Zurechnung die Bankfrist fest"
      (deadlineIs throughThird toInitiatorOnly noFraudReport (lastMoment day12))]]

def package : Package := ⟨"payment-unauthorized-refund","Erstattung, Kontowiederherstellung und Betrugsverdacht nach § 675u BGB",cases⟩

end GermanLegalLean.BGB.PaymentUnauthorizedRefundCases
