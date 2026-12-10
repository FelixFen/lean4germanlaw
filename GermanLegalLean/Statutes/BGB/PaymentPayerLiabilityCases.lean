import GermanLegalLean.Statutes.BGB.PaymentPayerLiability
import GermanLegalLean.Statutes.BGB.PaymentUnauthorizedRefundCases
import GermanLegalLean.Statutes.BGB.SmallValuePaymentInstrumentsCases

namespace GermanLegalLean.BGB.PaymentPayerLiabilityCases

open PaymentPayerLiability
open PaymentUnauthorizedRefundCases (disputedPayment)
open PaymentOrderAccessCases (order transfer issuer payer)
open PaymentServiceAgreementsCases (date dateEvent asOf scope unsettled)
open SmallValuePaymentInstrumentsCases (card)

def loss : Damage := ⟨scope,transfer.id,issuer,"EUR-Verlust am geprüften Kartenvorgang",
  dateEvent "Korrespondierender und nachgewiesener Schaden entsteht" (date 2026 10 9 59100),
  .found 12000,.yes,.unknown⟩
def lossEvent := (dateEvent "Zahlungsinstrument geht durch Diebstahl abhanden" (date 2026 10 9 50000)).event
def unauthorizedUse : InstrumentUse := ⟨scope,transfer.id,card,"Vorfall V-203",.stolen,lossEvent,
  (dateEvent "Gestohlene Karte wird ursächlich für den konkreten Vorgang eingesetzt" (date 2026 10 9 57500)).event,
  .yes,.unknown,.unknown,.unknown⟩
def noFraud : FraudAssessment := ⟨scope,transfer.id,payer,loss.id,.found none,.no⟩
def madeDemand : DemandReview := ⟨scope,transfer.id,issuer,.no⟩
def regular : Assessment := ⟨.statutory .yes,.found (some unauthorizedUse),.found none,.found none,noFraud,
  .found none,madeDemand,.found none,.found none,.found none⟩
def interveningCause : ProviderLossCause := ⟨transfer.id,card.ref,unauthorizedUse.incident,"Tatsächlich beteiligte Filiale",issuer,
  .branch,.yes,.yes⟩
def impossible : Detectability := ⟨transfer.id,card.ref,unauthorizedUse.incident,.yes⟩
def payerFraud := {noFraud with
  conduct := .found (some (dateEvent "Zahler kolludiert nach dem abgeschlossenen Zahlungsvorgang bewusst" (date 2026 11 3 41000)))
  fraudulentIntentPertainsToThisPaymentAndDamage := .yes}
def provided : PaymentUserInstrumentDuties.Receipt := ⟨card.ref,payer,
  (dateEvent "Instrument wurde dem genau bestimmten Nutzer überlassen" (date 2026 10 8 45000)).event,.yes,.unknown,.unknown⟩
def negligent : Breach := ⟨scope,transfer.id,loss.id,payer,card,.securityOfInstrument provided,
  (dateEvent "Sicherheitsvorkehrung zum Instrument wird fachlich festgestellt grob fahrlässig verletzt" (date 2026 10 9 54000)).event,
  .yes,.yes,.grosslyNegligent,.unknown,.unknown⟩
def usageTerm : PaymentUserInstrumentDuties.Condition := ⟨card.ref,"Bedingung X2","genau der geprüfte Kartenteil",
  (dateEvent "Verhältnismäßige vertragliche Instrumentennutzungsbedingung" (date 2026 10 8 35000)).event,.yes,.yes,.yes,.yes⟩
def infringesUsage := {negligent with applicableRule := .agreedInstrumentCondition usageTerm .unknown}
def notDemanding := {madeDemand with noStrongProcedureWasRequiredForThisPayment := .yes}
def passingMethod : Method := ⟨scope,transfer.id,"Zugeordnete Authentifizierungsprüfung HK1", [.knowledge,.possession],.yes,.yes,.yes⟩
def refusedMethod : NoAcceptance := ⟨scope,transfer.id,.payee,transfer.payee,
  dateEvent "Konkrete Händlerin nimmt die einschlägige starke Authentifizierung nicht an" (date 2026 10 9 58500),
  passingMethod,.yes,.unknown⟩
def seeksRecourse : Recourse := ⟨scope,transfer.id,issuer,transfer.payee,loss.id,.found 9600,.yes,.yes⟩
def identifiedIncident : PaymentUserInstrumentDuties.Incident := ⟨card.ref,unauthorizedUse.incident,.stolen,
  .found lossEvent,.unknown,.yes,.unknown,.unknown,.unknown⟩
def lossNotice : PaymentUserInstrumentDuties.LossNotice := ⟨card.ref,unauthorizedUse.incident,payer,issuer,
  (dateEvent "Rechtlich geeignete Verlustanzeige erreicht den Anbieter" (date 2026 10 9 55000)).event,
  .provider,.yes,.unknown,.yes,.unknown,.unknown⟩
def laterProtection : ReportProtection := ⟨lossNotice,identifiedIncident,.unknown,.unknown⟩
def earlyUse := {unauthorizedUse with used := (dateEvent "Karte wurde vor der erst folgenden Anzeige benutzt" (date 2026 10 9 54800)).event}
def inconsistentIncident := {identifiedIncident with event := .found ((dateEvent lossEvent.name (date 2026 10 9 55500)).event)}
def lenderIssued : PaymentInstrumentIssuerDuties.Issuance := ⟨card.ref,issuer,provided.receipt,.yes,.unknown⟩
def channelsAtAttempt : PaymentInstrumentIssuerDuties.Channels := ⟨card.ref,
  (dateEvent "Vor der Nutzung war die konkrete Verlustmeldung beim Anbieter nicht möglich" (date 2026 10 9 53500)).event,.no,.yes,.yes⟩
def unavailableMeans : ProviderMeansReview := ⟨card.ref,lenderIssued,channelsAtAttempt,.reviewedNoEffectiveDeparture .yes,.yes⟩
def matching (expected : Nat) (amount : Nat) : Guard := .check "Konkrete Ersatzsumme entspricht dem geprüften erwarteten Centbetrag" (expected == amount)

set_option maxRecDepth 28000
set_option maxHeartbeats 120000000

theorem capped_amount_at_fifty_and_two_independent_limited_exceptions :
    (regular.withLimitedAmount disputedPayment loss (matching 5000)).established ∧
    (regular.withLimitedAmount disputedPayment {loss with euroCents := .found 4999} (matching 4999)).established ∧
    (regular.withLimitedAmount disputedPayment {loss with euroCents := .found 5000} (matching 5000)).established ∧
    (regular.withLimitedAmount disputedPayment {loss with euroCents := .found 5001} (matching 5001)).established false ∧
    ({regular with detectable := .found (some impossible)}.withLimitedAmount disputedPayment loss (matching 5000)).established false ∧
    ({regular with providerLoss := .found (some interveningCause)}.withLimitedAmount disputedPayment loss (matching 5000)).established false :=
  by decide +kernel

theorem fraud_and_causally_relevant_gross_fault_can_entail_full_damages :
    ({regular with fraud := payerFraud}.withFullAmount disputedPayment loss (matching 12000)).established ∧
    ({regular with breached := .found (some negligent)}.withFullAmount disputedPayment loss (matching 12000)).established ∧
    ({regular with breached := .found (some infringesUsage)}.withFullAmount disputedPayment loss (matching 12000)).established ∧
    ({regular with breached := .found (some {negligent with fault := .ordinary})}.withFullAmount disputedPayment loss (matching 12000)).established false ∧
    ({regular with breached := .found (some {negligent with causedTheConcreteDamage := .no})}.withFullAmount disputedPayment loss (matching 12000)).established false :=
  by decide +kernel

theorem lack_of_authentication_removes_normally_full_payer_claim_but_not_fraud_and_has_own_recourse :
    ({regular with didNotRequire := notDemanding,breached := .found (some negligent)}.authenticationException disputedPayment loss).established ∧
    ({regular with didNotRequire := notDemanding,breached := .found (some negligent)}.withFullAmount disputedPayment loss (matching 12000)).established false ∧
    ({regular with failureToAccept := .found (some refusedMethod)}.authenticationException disputedPayment loss).established ∧
    ({passingMethod with factors := [.knowledge,.knowledge]}.strong disputedPayment).established false ∧
    ({regular with didNotRequire := notDemanding,fraud := payerFraud}.withFullAmount disputedPayment loss (matching 12000)).established ∧
    (seeksRecourse.withAmount disputedPayment {regular with failureToAccept := .found (some refusedMethod)} loss (matching 9600)).established ∧
    (seeksRecourse.withAmount disputedPayment {regular with didNotRequire := notDemanding} loss (matching 9600)).established false :=
  by decide +kernel

theorem use_after_notice_and_prior_unavailable_channels_preserve_different_protections :
    ({regular with report := .found (some laterProtection)}.protectionAfterReport disputedPayment loss).established ∧
    ({regular with report := .found (some laterProtection),misuse := .found (some earlyUse)}.protectionAfterReport disputedPayment loss).established false ∧
    unsettled ({regular with report := .found (some {laterProtection with relatedIncident := inconsistentIncident})}.protectionAfterReport disputedPayment loss) ∧
    ({regular with missingMeans := .found (some unavailableMeans)}.protectionMissingMeans unauthorizedUse disputedPayment loss).established ∧
    ({regular with missingMeans := .found (some unavailableMeans)}.withLimitedAmount disputedPayment loss (matching 5000)).established false ∧
    ({regular with missingMeans := .found (some unavailableMeans),breached := .found (some negligent)}.withFullAmount disputedPayment loss (matching 12000)).established ∧
    ({regular with report := .found (some laterProtection),fraud := payerFraud}.withFullAmount disputedPayment loss (matching 12000)).established :=
  by decide +kernel

private def finding (id : String) (sources : List String) (outcome : String) (g : Guard) : Branch String :=
  ⟨id,sources,order.id,outcome,g,none⟩
private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id,description,findings,asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "675v-HOECHSTBETRAG-UND-VERLUSTURSACHE" "Ein genau geprüftes Instrument wurde gestohlen und in der konkret nicht autorisierten Zahlung ursächlich verwendet." [
    finding "hoehe" [limitSource] "Ein Anspruch in Höhe von höchstens 50 Euro bleibt für 120 Euro Schaden im belegten Regelfall"
      (regular.withLimitedAmount disputedPayment loss (matching 5000)),
    finding "unbemerkbar" [unavoidableSource] "Bewiesene Unbemerkbarkeit schließt die beschränkte Haftung aus"
      ({regular with detectable := .found (some impossible)}.limitedException unauthorizedUse disputedPayment),
    finding "dienstleister-sphaere" [providerCauseSource] "Die individuell belegte verursachende Niederlassung schließt die beschränkte Haftung aus"
      ({regular with providerLoss := .found (some interveningCause)}.limitedException unauthorizedUse disputedPayment)],
  demo "675v-BETRUG-UND-PFLICHTVERSTOSS" "Gesamtverlust kann aus nachgewiesenem Betrug, einer konkreten gesetzlichen Nutzerpflicht oder wirksam vereinbarten Nutzungsbedingung resultieren." [
    finding "betrugsabsicht" [fullSource,fraudSource] "Belegter Betrug des Zahlers zum erstattungsbezogenen Vorgang macht ihn für den ganzen Schaden ersatzpflichtig"
      ({regular with fraud := payerFraud}.withFullAmount disputedPayment loss (matching 12000)),
    finding "gesetzliche-schutzpflicht" [fullSource,culpableSource,dutySource] "Grob fahrlässige kausale Verletzung der geprüften Pflicht nach § 675l führt zum Vollschaden"
      ({regular with breached := .found (some negligent)}.withFullAmount disputedPayment loss (matching 12000)),
    finding "vertragsbedingung" [culpableSource,contractualSource] "Konkrete wirksame Instrumentenbedingung wurde grob fahrlässig und für den Schaden ursächlich verletzt"
      ({regular with breached := .found (some infringesUsage)}.withFullAmount disputedPayment loss (matching 12000)),
    finding "einfacher-fehler" [culpableSource] "Ein gewöhnlicher Fehler trägt denselben Vollschaden"
      ({regular with breached := .found (some {negligent with fault := .ordinary})}.withFullAmount disputedPayment loss (matching 12000))],
  demo "675v-AUTHENTIFIZIERUNG-UND-REGRESS" "Die unterbliebene Anforderung durch den Dienstleister des Zahlers und fehlende Annahme durch die Empfängerseite wirken getrennt." [
    finding "nicht-verlangt" [noRequiredSource] "Fehlendes Verlangen starker Authentifizierung schützt den konkret geprüften Zahler vor Haftung"
      ({regular with didNotRequire := notDemanding}.authenticationException disputedPayment loss),
    finding "nicht-akzeptiert" [noAcceptanceSource] "Empfänger hat das für die Zahlung zugeordnete starke Verfahren nicht akzeptiert und die Zahlerausnahme greift"
      ({regular with failureToAccept := .found (some refusedMethod)}.authenticationException disputedPayment loss),
    finding "anwendung-bei-betrug" [authFraudSource,fraudSource] "Tatsächlich festgestellter Betrug des Zahlers lässt den Vollschaden trotz fehlender Authentifizierungsanforderung bestehen"
      ({regular with didNotRequire := notDemanding,fraud := payerFraud}.withFullAmount disputedPayment loss (matching 12000)),
    finding "regress" [recourseSource] "Der für die Nichtakzeptanz kausal belegte Schaden in Höhe von 96 Euro ist gerade gegen den nichtakzeptierenden Empfänger regressfähig"
      (seeksRecourse.withAmount disputedPayment {regular with failureToAccept := .found (some refusedMethod)} loss (matching 9600))],
  demo "675v-ANZEIGE-UND-MELDEMITTEL" "Eine Anzeige vor Instrumentennutzung und die vor Nutzung tatsächlich fehlende gesetzliche Meldegelegenheit werden gesondert überprüft." [
    finding "nach-anzeige" [postReportSource] "Nach der formell einschlägigen Anzeige verwendetes Instrument führt zur gesetzlichen Schutzausnahme"
      ({regular with report := .found (some laterProtection)}.protectionAfterReport disputedPayment loss),
    finding "vor-anzeige" [postReportSource] "Schon vor der Anzeige benutztes Instrument begründet den besonderen Schutz nach Anzeige"
      ({regular with report := .found (some laterProtection),misuse := .found (some earlyUse)}.protectionAfterReport disputedPayment loss),
    finding "ausgefallener-kanal" [channelsSource] "Der zeitlich frühere konkret relevante Ausfall der vorgesehenen Mittel verdrängt die beschränkte Haftung"
      ({regular with missingMeans := .found (some unavailableMeans)}.protectionMissingMeans unauthorizedUse disputedPayment loss),
    finding "betrug-ausnahme" [reportFraudSource,fullSource] "Bewiesene betrügerische Absicht trägt die vollumfängliche Haftung trotz der vorherigen Verlustanzeige"
      ({regular with report := .found (some laterProtection),fraud := payerFraud}.withFullAmount disputedPayment loss (matching 12000))]]

def package : Package := ⟨"payment-payer-liability","Beschränkte und volle Zahlerhaftung und Ausnahmen nach § 675v BGB",cases⟩

end GermanLegalLean.BGB.PaymentPayerLiabilityCases
