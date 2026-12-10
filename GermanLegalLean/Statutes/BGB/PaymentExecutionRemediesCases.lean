import GermanLegalLean.Statutes.BGB.PaymentRecoveryAndTrace
import GermanLegalLean.Statutes.BGB.PaymentExecutionDeadlinesCases
import GermanLegalLean.Statutes.BGB.PaymentCustomerIdentifiersCases

namespace GermanLegalLean.BGB.PaymentExecutionRemediesCases

open PaymentExecutionRemedies PaymentRecoveryAndTrace
open PaymentTransferAmountsCases (domestic dollars mixed outside recipientAgreement subject payeeBank)
open PaymentExecutionDeadlinesCases (viaPayee plan fullInTime mondayEnd delivered lateForSettlement agreements debit)
open PaymentServiceAgreementsCases (asOf date dateEvent scope account conclusion unsettled)
open PaymentOrderAccessCases (order transfer payer issuer)
open PaymentCustomerIdentifiersCases (supplied scheme executed matching)
open PaymentServiceAgreements (Fee)
open Obligations (Datum)

def push : Dossier := ⟨domestic,.found 10000,.yes,.yes,.noLawfulExecutionRefusal .yes,.yes⟩
def throughInitiator : Dossier := {push with
  component := {domestic with order := {domestic.order with order := {order with route := .throughInitiation "Auslösedienst K-70" .yes}}}}
def pull : Dossier := {push with component := viaPayee domestic}
def nonPerformance : ExecutionProblem := .notPerformed .yes .yes
def defect : ExecutionProblem := .defective
  (dateEvent "Ein anderer Ausführungsfehler als bloße Verspätung ist tatsächlich eingetreten" (date 2026 10 12 37000)) .yes .unknown
def fallback : IdentifierDefense := .noDefectiveUserIdentifier .yes
def only700Refused : IdentifierDefense := .wrong ⟨subject,order.id,payer,.yes,.found 700,.yes⟩
def codeFromOtherUser : IdentifierDefense := .wrong ⟨subject,order.id,transfer.payee,.yes,.found 700,.yes⟩
def successor := fun expected : Nat => fun principal : PrincipalRemedy =>
  Guard.check "Der Anspruch hat den geprüften konkreten Empfänger, Schuldner und Betrag"
    (principal.amountMinorUnits == expected && principal.claimant == payer && principal.provider == issuer)

def bankProved : ReceiptProof := ⟨subject,issuer,fullInTime,
  dateEvent "Anbieter weist den konkreten ungekürzten Geldeingang nach" (date 2026 10 14 51000),.yes,.yes,.unknown⟩
def moneyPaidLate := {fullInTime with
  posted := dateEvent "Ungekürzter Zahlungseingang beim Empfängerdienstleister am Dienstag" (date 2026 10 13 43700)}
def afterTime := {bankProved with funds := moneyPaidLate}
def alongOtherFailure := {afterTime with noOtherDefectBeyondDelay := .no}
def noTimelyEvidence : LateArrivalReview := ⟨alongOtherFailure,plan,.found none⟩
def despiteTimelyEvidence := {noTimelyEvidence with
  actualArrival := afterTime
  timelyArrivalProved := .found (some bankProved)}
def reusesIdenticalArrival := {noTimelyEvidence with
  timelyArrivalProved := .found (some {bankProved with funds := {fullInTime with
    posted := dateEvent moneyPaidLate.posted.event.name mondayEnd}})}
def reusesForeignArrival := {noTimelyEvidence with
  timelyArrivalProved := .found (some {bankProved with funds := {fullInTime with
    posted := dateEvent moneyPaidLate.posted.event.name mondayEnd
    recipientProvider := "Fremde Empfängerbank"}})}
def accountEntry : PayerAccountEntry := ⟨subject,account,dateEvent "Der betroffene Betrag wird dem Konto des Zahlers belastet"
  (date 2026 10 9 58700),.yes⟩
def correction : AccountCorrection := ⟨subject,account.id,
  dateEvent "Anbieter stellt Kontostand einschließlich Zinsfolgen wieder her" (date 2026 10 14 48000),.yes,.yes,.unknown⟩
def principalPayment : PrincipalRepayment := ⟨subject,issuer,payer,
  dateEvent "Zahler erhält Erstattungszahlung auf die konkrete Forderung" (date 2026 10 14 48010),
  .found 10000,.yes,.yes,.yes⟩
def removed : UnlawfulFee := ⟨subject,"Verminderte Überweisung F-250",
  dateEvent "Ein betroffenes Entgelt wird vom zu übermittelnden Betrag tatsächlich abgezogen" (date 2026 10 9 63500),
  .section675qParagraphOne,.found 250,.yes,.yes,.unknown⟩
def ownFee := {removed with normPosition := .section675qParagraphTwo,recipientTermsOfDeduction := .found (.statutory .yes)}
def recipient : PayeeRole := ⟨recipientAgreement⟩
def provenPayee : PayeePerformance := ⟨recipient,subject,
  dateEvent "Empfängerdienstleister belegt die Erfüllung seiner konkret zugeordneten Pflichten" (date 2026 10 14 48020),.yes,.yes⟩
def rightTime : ForwardingProof := ⟨subject,agreements,delivered,.found (some debit),.yes⟩
def lateForwarding := {rightTime with sent := lateForSettlement}
def code : WrongCodeExecution := ⟨subject,supplied,scheme,executed,.found matching,
  .found (.paymentAccount "Beabsichtigtes Konto P-19" transfer.payee),"Empfängerbank für Konto E-902",.yes,.yes⟩
def seek : EffortNotice := ⟨subject,payer,issuer,
  dateEvent "Zahler bittet den eigenen Anbieter um Wiederbeschaffung" (date 2026 10 13 45000),.yes,.unknown⟩
def effort : RecoveryEfforts := ⟨subject,payer,issuer,
  dateEvent "Zahlerdienstleister führt die konkret möglichen Wiederbeschaffungsmaßnahmen aus" (date 2026 10 14 45000),.yes,.unknown⟩
def cooperation : RecipientCooperation := ⟨subject,code.payeeProviderOfErroneouslyPaidRecipient,issuer,
  dateEvent "Betroffene tatsächliche Empfängerbank stellt die für die Wiederbeschaffung erforderlichen Angaben bereit"
    (date 2026 10 14 45100),.yes,.unknown⟩
def failed : UnsuccessfulRecovery := ⟨subject,
  dateEvent "Wiederbeschaffung war auch unter Berücksichtigung der konkreten Auskünfte nicht möglich" (date 2026 10 15 46000),
  .yes,.unknown,.unknown⟩
def written : WrittenInformationRequest := ⟨subject,payer,issuer,
  dateEvent "Schriftlicher Antrag auf alle verfügbaren Informationen zum Erstattungsanspruch" (date 2026 10 16 35000),
  .yes,.yes,.unknown⟩
def informed : InformationToPayer := ⟨subject,written.reached.event.name,issuer,payer,
  dateEvent "Zahlerbank unterrichtet den konkret antragstellenden Zahler vollständig" (date 2026 10 16 35500),.yes,.unknown⟩
def contractualFee : Fee := ⟨scope,transfer.id,conclusion.event,.ancillary .unknown,.found 45,.found 60,.yes,.yes,.yes⟩
def charge : IncidentCost := ⟨subject,.payer,payer,issuer,.interest,.invoiced,
  dateEvent "Zahlerbank berechnet auf den konkreten Fehler bezogene Zinsen" (date 2026 10 14 47800),.found none,.found 125,.yes⟩
def requestedTrace : TraceRequest := ⟨subject,.payer,payer,issuer,
  dateEvent "Zahler verlangt bei seiner Bank die Nachforschung" (date 2026 10 15 37000),.yes,.unknown⟩
def traceAnswer : TracingOutcome := ⟨subject,
  dateEvent "Ergebnis des Nachvollzugs des konkreten Auftrags ist dokumentiert" (date 2026 10 16 39000),
  dateEvent "Zahler erfährt das individuell ermittelte Ergebnis" (date 2026 10 16 39500),issuer,payer,.yes,.yes,.unknown,.unknown⟩
def amountMatches (want : Nat) (actual : Nat) : Guard := .check "Konkreter Betrag stimmt mit der erwarteten Zahlungseinheit überein" (actual == want)

set_option maxRecDepth 30000
set_option maxHeartbeats 150000000

theorem push_amount_account_and_receipt_proof_are_independent_consequences :
    (pushAmountOwed push nonPerformance (.found none) fallback (successor 10000)).established ∧
    (pushAmountOwed push nonPerformance (.found none) only700Refused (successor 9300)).established ∧
    (pushAmountOwed push nonPerformance (.found none) codeFromOtherUser (successor 10000)).established ∧
    (pushAmountOwed push defect (.found (some bankProved)) fallback (successor 10000)).established false ∧
    unsettled (pushAmountOwed push (.properlyPerformed .no) (.found none) fallback (successor 10000)) ∧
    (pushServicingProviderOwes throughInitiator nonPerformance (.found none) fallback issuer).established ∧
    (pushServicingProviderOwes throughInitiator nonPerformance (.found none) fallback "Auslösedienst K-70").established false ∧
    (withAccountRestoration push (pushAmountOwed push defect (.found none) fallback (fun _ => .top))
      (.found (some accountEntry)) (fun entry => correction.fulfilled entry push)).established :=
  by decide +kernel

theorem fees_only_follow_an_actual_contravention_and_the_matching_push_or_pull_relation :
    (pushFeeToPayee push removed (.found none) (amountMatches 250)).established ∧
    (pushFeeToPayee push ownFee (.found none) (amountMatches 250)).established false ∧
    (pullFeeToPayee pull ownFee recipient (amountMatches 250)).established ∧
    (pushFeeToPayee {push with component := dollars} removed (.found none) (amountMatches 250)).established false ∧
    (pushAmountOwed {push with component := dollars} nonPerformance (.found none) fallback (successor 10000)).established ∧
    ({push with component := mixed}.mixedInside).established ∧
    (pushAmountOwed {push with component := mixed} nonPerformance (.found none) fallback (successor 10000)).established false :=
  by decide +kernel

theorem late_full_receipt_and_late_forwarding_entail_distinct_measures :
    (noTimelyEvidence.payerCanRequireAssertion push).established ∧
    (noTimelyEvidence.payerBankCanClaimCredit push recipient).established ∧
    (noTimelyEvidence.servicingMustAssert throughInitiator).established ∧
    (despiteTimelyEvidence.timelyProofEndsLiability push).established ∧
    (despiteTimelyEvidence.payerCanRequireAssertion push).established false ∧
    unsettled (reusesIdenticalArrival.payerCanRequireAssertion push) ∧
    (reusesForeignArrival.payerCanRequireAssertion push).established ∧
    (pullCreditAfterLateForwarding pull lateForwarding).established ∧
    (pullRefundAfterTimelyForwarding pull rightTime nonPerformance (.found none) plan
     (.solelyRestitutionIncorporated .yes) (successor 10000)).established ∧
    (pullRefundAfterTimelyForwarding pull rightTime nonPerformance (.found (some afterTime)) plan
     (.solelyRestitutionIncorporated .yes) (successor 10000)).established false ∧
    (pullRecipientCreditAfterMerelyLateReceipt pull rightTime afterTime plan).established :=
  by decide +kernel

theorem wrong_identifier_recovery_cooperation_written_disclosure_and_valid_fee :
    (code.bound push).established ∧
    (effort.fulfilled push code seek).established ∧
    (cooperation.fulfilled push code).established ∧
    (written.informationOwed push code seek effort cooperation failed).established ∧
    ({written with submittedInLegalWrittenForm := .no}.informationOwed push code seek effort cooperation failed).established false ∧
    (informed.fulfilled written push (written.informationOwed push code seek effort cooperation failed)).established ∧
    (recoveryFeeOwed push code (.efforts seek effort) contractualFee .yes (amountMatches 45)).established :=
  by decide +kernel

private def nonPaymentCosts : IncidentCost :=
  let nonPaymentAccount := {account with paymentAccountWithinTerms := .no}
  {charge with action := .debitedToPaymentAccount, paymentAccountForCharge := .found (some nonPaymentAccount)}

theorem demand_to_trace_and_ancillary_costs_do_not_require_successful_principal_refund :
    (charge.withRepayment push defect (amountMatches 125)).established ∧
    (nonPaymentCosts.withRepayment push defect (amountMatches 125)).established false ∧
    (pushAmountOwed push defect (.found none)
      ({code with paymentExecuted := {executed with processedCode := "Bank-Code-Statt-Eingabe"}}.reviewForAmount push (.found 700) .yes)
      (successor 10000)).established ∧
    (traceAnswer.fulfilled requestedTrace push defect).established ∧
    ({traceAnswer with addressee := transfer.payee}.fulfilled requestedTrace push defect).established false ∧
    (pullOrderTransmissionOwed pull defect recipient).established ∧
    (pullAmountOwed pull defect provenPayee fallback (successor 10000)).established :=
  by decide +kernel

private def finding (id : String) (sources : List String) (outcome : String) (g : Guard) : Branch String :=
  ⟨id,sources,order.id,outcome,g,none⟩
private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id,description,findings,asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "675y-PUSH-HAUPTANSPRUCH-UND-KONTO" "Der autorisierte Zahlungsauftrag wird nicht oder fehlerhaft ausgeführt. Bei Einschaltung eines Auslösedienstes bleibt die kontoführende Bank Adressatin." [
    finding "gepruefter-vollbetrag" [pushRefundSource] "Der autorisierten, nicht ausgeführten Zahlung entspricht eine vollständige positive Erstattung"
      (pushAmountOwed push nonPerformance (.found none) fallback (fun claim => principalPayment.fulfilled push claim pushRefundSource)),
    finding "konto" [pushRestorationSource] "Das konkret belastete Konto wird einschließlich der Zinsfolgen wiederhergestellt"
      (withAccountRestoration push (pushAmountOwed push defect (.found none) fallback (fun _ => .top))
        (.found (some accountEntry)) (fun entry => correction.fulfilled entry push)),
    finding "pisp-zustaendigkeit" [pushPispSource] "Erstattung und mögliche Kontoberichtigung richten sich nach Drittauslösung an den kontoführenden Zahlungsdienstleister"
      (pushServicingProviderOwes throughInitiator nonPerformance (.found none) fallback issuer),
    finding "voller-eingang-belegt" [pushReceiptSource] "Ungekürzter Eingang beim richtigen Empfängerdienstleister schließt diesen Erstattungsweg aus"
      (bankProved.full push pushReceiptSource),
    finding "teil-kennung" [wrongCodeSource,pushRefundSource] "Dem ausdrücklich zurechenbaren Kennungsanteil von 7 Euro steht ein Restanspruch von 93 Euro gegenüber"
      (pushAmountOwed push nonPerformance (.found none) only700Refused (successor 9300))],
  demo "675y-PULL-UND-ABZUEGE" "Die Empfängerbank hat einen Auftrag weiterzuleiten. Rechtswidrige unterschiedliche Entgeltabzüge bleiben auf genau den gesetzlichen Absatz bezogen." [
    finding "weiterleitung" [pullForwardSource] "Empfängerdienstleister schuldet bei nachgewiesener Fehlausführung die konkrete Weiterleitung"
      (pullOrderTransmissionOwed pull defect recipient),
    finding "rest-leistung" [pullRefundSource] "Rechtlich belegte Erfüllung des Empfängerdienstleisters und bestehender Erstattungsgrund führen zur Zahlererstattung"
      (pullAmountOwed pull defect provenPayee fallback (successor 10000)),
    finding "push-abzug" [pushFeeSource] "Zahlerdienstleister schuldet den konkret nach § 675q Abs. 1 unzulässig abgezogenen Zahlungsanteil dem Empfänger"
      (pushFeeToPayee push removed (.found none) (amountMatches 250)),
    finding "pull-abzug" [pullFeeSource] "Empfängerdienstleister schuldet Verfügbarkeit des ihm rechtlich zugeordneten unzulässigen Abzugs"
      (pullFeeToPayee pull ownFee recipient (amountMatches 250)),
    finding "gebiet-abs8" [externalPartSource] "Absätze 1 bis 4 sind für den tatsächlich bezeichneten EWR-Innenteil einer gemischten Zahlung ausgenommen"
      (({push with component := mixed} : Dossier).mixedInside)],
  demo "675y-VERSPAETUNG-UND-VALUTA" "Verspäteter Zahlungseingang und verspätete Weiterleitung sind verschiedene Vorgänge. Fehlender Empfang wird nicht als bloße Verspätung bewertet." [
    finding "antrag-push" [pushDemandSource] "Bei belegter verspäteter Ausführung kann der Zahler Veranlassung der Korrektur verlangen"
      (noTimelyEvidence.payerCanRequireAssertion push),
    finding "bank-bank" [pushCreditSource] "Zahlerbank kann die Gutschrift mit zutreffender hypothetischer Wertstellung beim Empfängerdienstleister geltend machen"
      (noTimelyEvidence.payerBankCanClaimCredit push recipient),
    finding "pisp-weitergabe" [latePispSource] "Bei Einschaltung des Auslösedienstes trägt der kontoführende Anbieter den Korrekturweg"
      (noTimelyEvidence.servicingMustAssert throughInitiator),
    finding "rechtzeitiger-eingang" [timelyReceiptSource] "Rechtzeitiger Eingang beim Empfängerdienstleister ist für diesen Korrekturanspruch positiv nachgewiesen"
      (despiteTimelyEvidence.timelyProofEndsLiability push),
    finding "verspaeteter-auftrag" [pullCreditSource] "Bei tatsächlich verspäteter Empfängerweiterleitung besteht Empfängeranspruch auf korrigierte Gutschrift"
      (pullCreditAfterLateForwarding pull lateForwarding),
    finding "fehlender-geldeingang" [timelyForwardRefundSource] "Nach rechtzeitiger Weiterleitung trägt bestätigte Nichtausführung den geprüften Erstattungsweg"
      (pullRefundAfterTimelyForwarding pull rightTime nonPerformance (.found none) plan (.solelyRestitutionIncorporated .yes) (successor 10000)),
    finding "lediglich-verspaetet" [merelyLateSource] "Vollständiger tatsächlich nachgewiesener lediglich verspäteter Zahlungseingang ist der gesonderte Einwand"
      (pullOnlyLateReceiptExcepts pull (.found (some afterTime)) plan),
    finding "korrigierte-valuta" [merelyLateCreditSource] "Die Empfängerbank schuldet bei lediglich verspätetem Zahlungseingang die Gutschrift wie bei ordnungsgemäßer Ausführung"
      (pullRecipientCreditAfterMerelyLateReceipt pull rightTime afterTime plan)],
  demo "675y-FEHLKENNUNG-UND-WIEDERBESCHAFFUNG" "Korrekt verarbeitete fehlerhafte Kundenkennung weist auf einen anderen Empfänger. Wiederbeschaffung, Kooperation und spätere schriftlich erbetene Information werden einzeln geprüft." [
    finding "bemuehungen" [recoverySource] "Auf konkretes Verlangen unternahm der Zahlerdienstleister die nachgewiesenen verfügbaren Bemühungen"
      (effort.fulfilled push code seek),
    finding "zusammenarbeit" [cooperationSource] "Tatsächlich empfangende Bank hat der Zahlerbank die erforderlichen Wiederbeschaffungsinformationen genannt"
      (cooperation.fulfilled push code),
    finding "schriftlich" [recoveryInformationSource] "Nach unmöglicher Wiederbeschaffung erhielt der Zahler auf schriftlichen Antrag die verfügbaren Informationen"
      (informed.fulfilled written push (written.informationOwed push code seek effort cooperation failed)),
    finding "vertragliches-entgelt" [recoveryFeeSource] "Fallbezogenes nach der Rahmenvereinbarung geschuldetes Entgelt für nachgewiesene Wiederbeschaffungstätigkeit"
      (recoveryFeeOwed push code (.efforts seek effort) contractualFee .yes (amountMatches 45))],
  demo "675y-NEBENKOSTEN-UND-NACHFORSCHUNG" "Neben der möglichen Haupterstattung wurden aufgrund des konkreten Ausführungsfehlers Zinsen berechnet. Ein Nachforschungsverlangen ging ein." [
    finding "zinsen" [chargesSource] "Konkret berechnete Zinsen für den geprüften Ausführungsfehler sind zu erstatten"
      (charge.withRepayment push defect (amountMatches 125)),
    finding "nachforschung" [traceSource] "Der Anbieter weist Nachforschung zum konkret verlangten Auftrag und tatsächliche Mitteilung des Ergebnisses nach"
      (traceAnswer.fulfilled requestedTrace push defect)]]

def package : Package := ⟨"payment-execution-remedies","Erstattung, Rückvaluta, Wiederbeschaffung und Nachforschung nach § 675y BGB",cases⟩

end GermanLegalLean.BGB.PaymentExecutionRemediesCases
