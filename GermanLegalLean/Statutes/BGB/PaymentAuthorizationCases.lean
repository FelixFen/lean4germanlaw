import GermanLegalLean.Statutes.BGB.PaymentAuthorization
import GermanLegalLean.Statutes.BGB.SmallValuePaymentInstrumentsCases

namespace GermanLegalLean.BGB.PaymentAuthorizationCases

open PaymentAuthorization
open PaymentInstrument (Instrument)
open PaymentServiceAgreements (Transaction Order)
open PaymentServiceAgreementsCases (date dateEvent asOf scope framework conclusion unsettled)
open SmallValuePaymentInstrumentsCases (card small)
open PaymentFrameworkChangeCases (statutory)
open PerformanceBreach (Occurrence)

def adjudicatedTransfer : Transaction := ⟨"Geldvorgang 811",scope.user,"Empfänger V13",.transmits,.yes,.unknown,.yes⟩
def issued := dateEvent "Technische Auftragserfassung Z811" (date 2026 10 5 36000)
def confirmedPaymentOrder : Order := ⟨scope,"Auftrag 811",adjudicatedTransfer.id,scope.user,scope.serviceProvider,
  issued.event,.direct scope.serviceProvider,.yes,.yes⟩
def execution := dateEvent "Betrag tatsächlich an V13 übermittelt" (date 2026 10 10 36000)
def subject : PaymentAuthorization.Subject := ⟨scope,adjudicatedTransfer,confirmedPaymentOrder,.found (some execution.event),.found none,.yes,.unknown⟩
def asSeries : PaymentAuthorization.Subject := {subject with belongsToSeries := .found (some "Mandat M-9")}
def statements : MethodAgreement := ⟨scope,conclusion.event,.instrument card.ref,.yes⟩
def consent := dateEvent "Zahler erklärt Zustimmung" (date 2026 10 5 39000)
def grant : Grant := ⟨scope,"Eindeutige Einwilligung Z811",.singleOrder confirmedPaymentOrder.id,scope.user,consent.event,
  .instrument card .yes,statements,.priorConsent .unknown,.yes,.unknown,.unknown⟩

private def sWithoutAuthorizedOrder : PaymentAuthorization.Subject := {subject with order := {confirmedPaymentOrder with issuer := "Unbefugter Dritter"}}
private def positiveLateOrder : PaymentAuthorization.Subject := {subject with
  order := {confirmedPaymentOrder with issued := (dateEvent "Auftrag erst nach der zugeordneten Ausführung" (date 2026 10 11 36000)).event}}
private def closedFile : File := ⟨scope,confirmedPaymentOrder.id,.found (some grant),[],.yes⟩
private def rOnlyAuthenticated : Grant := {grant with actualAndLegalPayerConsentIsProven := .unknown}
private def unknownForm : Grant := {grant with method := {statements with channel := .unknown}}
private def wrongMethod : Grant := {grant with method := {statements with channel := .procedure "Individuell vereinbarter Schalterauftrag"}}
private def methodsAct := dateEvent "Gemeinsames Ereignis für bestätigte Karten- und Methodenklausel" (date 2026 7 4 36000)
private def instrumentAct := dateEvent methodsAct.event.name (date 2026 7 3 36000)
private def incompatibleMethods : Grant := {grant with
  channel := .instrument {card with agreement := instrumentAct.event} .yes
  method := {statements with agreement := methodsAct.event}}
private def identicalMethods : Grant := {incompatibleMethods with
  channel := .instrument {card with agreement := methodsAct.event} .yes}
private def separateMethods : Grant := {incompatibleMethods with
  method := {statements with agreement := {methodsAct.event with name := "Eigenständige Methodenklausel"}}}
private def laterMatched := dateEvent "Zahler genehmigt tatsächlich nach Ausführung" (date 2026 10 12 36000)
private def approvalBasis : ApprovalAgreement := ⟨scope,grant.extent,conclusion.event,.yes,.unknown,.unknown⟩
private def lateApprovalBasis : ApprovalAgreement := {approvalBasis with
  agreement := (dateEvent "Genehmigungsmöglichkeit erst nach Ausführung vereinbart" (date 2026 10 11 36000)).event}
private def subsequent (a : ApprovalAgreement) (profile : ApprovalProfile) : Grant := {grant with
  made := laterMatched.event
  timing := .subsequentApproval a .unknown profile}

private def withdrawalReceived := dateEvent "Widerruf am maßgeblichen Tag zugegangen" (date 2026 10 9 36000)
private def withdraw : Withdrawal := ⟨scope,"Widerruf W-67",scope.user,scope.serviceProvider,grant.extent,withdrawalReceived.event,
  .yes,.unknown,.unknown,.decidedUnderSection675p confirmedPaymentOrder.id .yes,statutory⟩
private def seriesGrant : Grant := {grant with extent := .series "Mandat M-9"}
private def seriesWithdraw : Withdrawal := {withdraw with target := seriesGrant.extent,revocable := .unknown}
private def seriesFile : File := {closedFile with selectedConsent := .found (some seriesGrant),withdrawals := [seriesWithdraw]}
private def earlierSeries := {asSeries with executed := .found (some (dateEvent "Frühere Serienzahlung" (date 2026 10 8 36000)).event)}
private def specialException : SmallValuePaymentInstruments.Deviation := ⟨card.ref,confirmedPaymentOrder.id,
  .revocation,conclusion.event,withdrawalReceived.event,.yes,.unknown,
  .revocation ⟨card.ref,confirmedPaymentOrder.id,withdrawalReceived.event,scope.user,
    .found (some issued.event),.found none,.yes,.unknown,.unknown⟩,.unknown,.unknown⟩
private def withException := {withdraw with revocable := .withSmallInstrument confirmedPaymentOrder.id .yes specialException small}

set_option maxRecDepth 22000
set_option maxHeartbeats 78000000

theorem executed_payment_needs_exact_legal_consent_even_when_the_instrument_was_used :
    (closedFile.paymentAuthorized subject framework).established ∧
    (closedFile.paymentAuthorized {subject with executed := .found none} framework).established false ∧
    (closedFile.paymentAuthorized positiveLateOrder framework).established false ∧
    ({closedFile with selectedConsent := .found none}.paymentAuthorized sWithoutAuthorizedOrder framework).established false ∧
    unsettled ({closedFile with selectedConsent := .unknown}.paymentAuthorized sWithoutAuthorizedOrder framework) ∧
    unsettled ({closedFile with selectedConsent := .found (some rOnlyAuthenticated)}.paymentAuthorized subject framework) ∧
    (grant.methodSatisfied framework).established ∧
    unsettled (incompatibleMethods.authorizesAtExecution subject framework) ∧
    (identicalMethods.authorizesAtExecution subject framework).established ∧
    (separateMethods.authorizesAtExecution subject framework).established ∧
    (wrongMethod.authorizesAtExecution subject framework).established false ∧
    unsettled (unknownForm.authorizesAtExecution subject framework) :=
  by decide +kernel

theorem later_authorization_uses_its_own_date_and_lawful_prearrangement :
    ((subsequent approvalBasis .legallyOpenIfDifferent).authorizesAtExecution subject framework).established ∧
    ((subsequent {approvalBasis with allowsSubsequentApprovalForThesePayments := .no} .priorToApproval)
      |>.authorizesAtExecution subject framework).established false ∧
    ((subsequent lateApprovalBasis .priorToApproval).authorizesAtExecution subject framework).established ∧
    ((subsequent lateApprovalBasis .priorToExecution).authorizesAtExecution subject framework).established false ∧
    unsettled ((subsequent lateApprovalBasis .legallyOpenIfDifferent).authorizesAtExecution subject framework) := by decide +kernel

theorem individual_revocation_and_the_instrument_exception_refer_to_one_payment_order :
    (withdraw.revokesIndividual grant subject framework).established ∧
    ({closedFile with withdrawals := [withdraw]}.paymentAuthorized subject framework).established false ∧
    ({withdraw with receiver := "Anderer Anbieter"}.revokesIndividual grant subject framework).established false ∧
    (withException.revokesIndividual grant subject framework).established false ∧
    unsettled ({withdraw with revocable := .unknown}.revokesIndividual grant subject framework) := by decide +kernel

theorem series_withdrawal_does_not_remove_earlier_or_unrelated_consent :
    (seriesWithdraw.seriesRemovesAuthorization seriesGrant asSeries framework).established ∧
    (seriesFile.paymentAuthorized asSeries framework).established false ∧
    (seriesFile.paymentAuthorized earlierSeries framework).established ∧
    ({closedFile with withdrawals := [seriesWithdraw]}.paymentAuthorized asSeries framework).established := by decide +kernel

private def finding (id : String) (sources : List String) (subject outcome : String) (g : Guard) :
    Branch String := ⟨id,sources,subject,outcome,g,none⟩
private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id,description,findings,asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "675j-KEIN-SCHLUSS-AUS-INSTRUMENT" "Ausführung, echte Zustimmung und Nutzung eines konkret vereinbarten Zahlungsinstruments sind separat erfasst." [
    finding "vorherige-einwilligung" [effectSource,previousSource,formSource,instrumentSource] confirmedPaymentOrder.id
      "Der tatsächliche Zahlungsvorgang ist durch ausdrücklich belegte Zustimmung in der konkret vereinbarten Instrumentenform autorisiert"
      (closedFile.paymentAuthorized subject framework),
    finding "kein-beleg" [effectSource] confirmedPaymentOrder.id "Feststehender Einsatz des Instruments trägt bei unbelegter Zustimmung bereits die Autorisierung"
      ({closedFile with selectedConsent := .found (some rOnlyAuthenticated)}.paymentAuthorized subject framework),
    finding "ausgeschlossen" [effectSource] confirmedPaymentOrder.id "Bei belegtem Fehlen eigener Zustimmung trägt die technisch erfasste Zahlung eine Autorisierung"
      ({closedFile with selectedConsent := .found none}.paymentAuthorized sWithoutAuthorizedOrder framework),
    finding "widersprechender-ausfuehrungszeitpunkt" [effectSource] confirmedPaymentOrder.id "Die für eine frühere Ausführung positiv eingetragene spätere erstmalige Auftragserteilung trägt die konkrete Rechtsfolge"
      (closedFile.paymentAuthorized positiveLateOrder framework),
    finding "widersprechende-klauselzeit" [formSource,instrumentSource] confirmedPaymentOrder.id "Dieselbe Abrede mit widersprechenden Zeitpunkten trägt eine sichere Autorisierung"
      (incompatibleMethods.authorizesAtExecution subject framework),
    finding "unvereinbarte-form" [formSource,instrumentSource] confirmedPaymentOrder.id "Einwilligung über eine positiv als nicht vereinbart erkannte Methode erfüllt die Anforderungen"
      (wrongMethod.authorizesAtExecution subject framework)],
  demo "675j-SPAETERE-GENEHMIGUNG" "Genehmigung erfolgt nach der tatsächlichen Ausführung. Die vereinbarte Möglichkeit zur späteren Genehmigung liegt in einem Vergleich erst zwischen diesen Ereignissen." [
    finding "vorab-vereinbart" [approvalSource] confirmedPaymentOrder.id "Die nachträgliche Zahlungsgenehmigung ist bei von Anfang an einschlägiger Möglichkeit belegt"
      ((subsequent approvalBasis .legallyOpenIfDifferent).authorizesAtExecution subject framework),
    finding "zeitprofil-genehmigung" [approvalSource] confirmedPaymentOrder.id "Im dokumentierten Wortlautprofil genügt Vereinbarung schon vor Genehmigung"
      ((subsequent lateApprovalBasis .priorToApproval).authorizesAtExecution subject framework),
    finding "zeitprofil-ausfuehrung" [approvalSource] confirmedPaymentOrder.id "Im strengeren Zeitprofil reicht dieselbe Vereinbarung erst nach Ausführung"
      ((subsequent lateApprovalBasis .priorToExecution).authorizesAtExecution subject framework),
    finding "abhaengigkeit-offen" [approvalSource] confirmedPaymentOrder.id "Das offen gehaltene Standardprofil trägt die Genehmigung trotz unterschiedlicher Resultate"
      ((subsequent lateApprovalBasis .legallyOpenIfDifferent).authorizesAtExecution subject framework)],
  demo "675j-WIDERRUF-EINZELAUFTRAG" "Einzelwiderruf ist bei Widerruflichkeit gegenüber dem eigenen Dienstleister erklärt. Eine angepasste Kleinbetragsabrede wird separat untersucht." [
    finding "widerruf" [revocationSource] confirmedPaymentOrder.id "Zustimmung ist für genau diesen Zahlungsauftrag widerrufen"
      (withdraw.revokesIndividual grant subject framework),
    finding "nicht-widerruflich" [revocationSource] confirmedPaymentOrder.id "Kleinbetragsausnahme lässt den Widerruf nach erfolgter Übermittlung trotz ihr zu"
      (withException.revokesIndividual grant subject framework)],
  demo "675j-WIDERRUF-SERIE" "Ein Widerruf betrifft eine bestimmte Serie. Früher ausgeführte Zahlung und eine eigenständig autorisierte Zahlung bleiben unterscheidbar." [
    finding "spätere-zahlung" [seriesSource] confirmedPaymentOrder.id "Widerruf nimmt der folgenden Serienzahlung die frühere Autorisierungsgrundlage"
      (seriesWithdraw.seriesRemovesAuthorization seriesGrant asSeries framework),
    finding "frühere-zahlung" [effectSource,seriesSource] confirmedPaymentOrder.id "Die vorher abgewickelte Serienzahlung bleibt von der früheren Zustimmung getragen"
      (seriesFile.paymentAuthorized earlierSeries framework)]]

def package : Package := ⟨"payment-authorization","Zustimmung, Genehmigung und Widerruf für Zahlungen nach § 675j BGB",cases⟩

end GermanLegalLean.BGB.PaymentAuthorizationCases
