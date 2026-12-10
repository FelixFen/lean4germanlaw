import GermanLegalLean.Statutes.BGB.PaymentAuthorizedRefundHandling
import GermanLegalLean.Statutes.BGB.PaymentTransferAmountsCases

namespace GermanLegalLean.BGB.PaymentAuthorizedRefundCases

open PaymentAuthorizedRefund PaymentAuthorizedRefundHandling
open PaymentTransferAmountsCases (domestic dollars mixed outside subject)
open PaymentOrderAccessCases (order transfer issuer payer calendar day9)
open PaymentServiceAgreementsCases (date dateEvent asOf account unsettled)
open PaymentOrderAccess (Calendar BusinessDayFact lastMoment)

def pull (c : PaymentTransferContext.Context) : PaymentTransferContext.Context := {c with
  order := {c.order with order := {c.order.order with route := .throughPayee transfer.payee}}}
def caseData := pull domestic
def charge : Charge := ⟨subject,.assessed subject payer .yes,
  dateEvent "Autorisierte Pull-Zahlung wird konkret ausgeführt" (date 2026 10 9 58000),
  dateEvent "Tatsächliche Belastung des Zahlers mit 195 Euro" (date 2026 10 9 57000),.found 19500,.found (some account),
  .yes,.unknown⟩
def current : ScopeReview := .ordinary .yes
def expected : Expectation := ⟨subject,.yes,.found 12500,.yes,.yes,.yes,.notRelevant .yes,.yes⟩
def conditionalOnly : Rights := ⟨current,current,current,expected,.other,.found none⟩
def coreSepa := {conditionalOnly with
  expectation := {expected with exactAmountMissingWhenAuthorizing := .no}
  scheme := .core .yes}
def b2bSepa := {coreSepa with scheme := .businessToBusiness .yes}
def sourceCurrencyRelevance := {conditionalOnly with expectation := {expected with
  currency := .conversion .yes (.found 19500)}}
def noAgreedRate := {conditionalOnly with expectation := {expected with
  currency := .conversion .no .unknown}}
def priorNotice : AdvanceNotice := ⟨subject,payer,transfer.payee,
  dateEvent "Empfänger informiert den Zahler über genau den anstehenden Betrag" (date 2026 9 11 34500),.yes,.unknown⟩
def waiver : Waiver := ⟨subject,payer,issuer,
  dateEvent "Zahlerbank und Zahler vereinbaren den konkreten Erstattungsverzicht" (date 2026 9 1 36000),
  dateEvent "Zahler erteilt der eigenen Bank unmittelbar die Zustimmung" (date 2026 10 8 43300),
  .yes,.yes,.due (.found day9) (.found (some priorNotice)),.unknown,.unknown,.unknown⟩
def noticeTooShort := {priorNotice with
  reached := dateEvent "Nur 27 Tage vorher unterrichtet der Zahlungsempfänger den Zahler" (date 2026 9 12 34500)}
def aliasedNotice := {priorNotice with
  reached := dateEvent waiver.agreed.event.name (date 2026 9 11 34500)}
def waivedConditional := {conditionalOnly with waiver := .found (some waiver)}
def waivedSepa := {coreSepa with waiver := .found (some waiver)}

def asked : Request := ⟨subject,"Erstattungsverlangen E-99",payer,issuer,
  dateEvent "Erstattungsantrag ist beim verpflichteten Dienstleister eingegangen" (date 2026 10 10 49000),.yes,.unknown,.both⟩
def eighthWeek := {asked with
  reached := dateEvent "Antrag geht am letzten gewöhnlichen Tag ein" (date 2026 12 4 86399)}
def thereafter := {asked with
  reached := dateEvent "Antrag erreicht Anbieter erst Montag" (date 2026 12 7 36000)}
def afterExtended := {asked with
  reached := dateEvent "Antrag erreicht Anbieter erst Dienstag" (date 2026 12 8 36000)}
def assertion : AssertionPeriod := ⟨subject,current,.legallyNoPostponement .yes⟩
def holidayShift := {assertion with adjustment := .workdayRule "Zugangsort" [
  ⟨(date 2026 12 4).day,"Zugangsort",.yes⟩,
  ⟨(date 2026 12 7).day,"Zugangsort",.no⟩]}

def officeDays : List BusinessDayFact := [
  ⟨(date 2026 10 11).day,.no⟩,⟨(date 2026 10 12).day,.yes⟩,⟨(date 2026 10 13).day,.yes⟩,
  ⟨(date 2026 10 14).day,.yes⟩,⟨(date 2026 10 15).day,.yes⟩,⟨(date 2026 10 16).day,.yes⟩,
  ⟨(date 2026 10 17).day,.no⟩,⟨(date 2026 10 18).day,.no⟩,⟨(date 2026 10 19).day,.yes⟩,
  ⟨(date 2026 10 20).day,.yes⟩,⟨(date 2026 10 21).day,.yes⟩,⟨(date 2026 10 22).day,.yes⟩,
  ⟨(date 2026 10 23).day,.yes⟩]
def reaction : ResponsePeriod := ⟨subject,current,{calendar with days := officeDays}⟩
def payBack : PaymentBack := ⟨subject,asked.id,issuer,payer,
  dateEvent "Bank erstattet den vollständigen Zahlungsbetrag am Ende des zehnten Geschäftstags" (lastMoment (date 2026 10 23).day),
  .found 19500,.yes,.yes,.unknown⟩
def tooLate := {payBack with performed := dateEvent "Bank zahlt erst nach Ablauf der objektiven Frist" (date 2026 10 24)}
def askForProof : ProviderDemand := ⟨subject,asked.id,issuer,payer,
  dateEvent "Bank verlangt ausdrücklich die Nachweise zur konkreten Belastung" (date 2026 10 22 35400),.yes,.unknown⟩
def evidenceForBoth : PayerProof := ⟨subject,asked.id,askForProof.reached.event.name,payer,
  dateEvent "Zahler übermittelt den Nachweis beider Voraussetzungen rechtswirksam" (date 2026 10 23 35000),.yes,.yes,.unknown⟩
def corrected : AccountCredit := ⟨subject,asked.id,account.id,payBack.performed,.found day9,.yes,.unknown⟩
def refusal : RefusalLetter := ⟨subject,asked.id,issuer,payer,
  dateEvent "Zuständiger Anbieter teilt Gründe und beide Rechtsbehelfswege tatsächlich mit" (date 2026 10 23 58000),
  .yes,.yes,.yes,.yes,.unknown⟩
def refundExactly (g : Rights) (target : Nat) : Guard :=
  refundOwed g charge caseData assertion asked fun size =>
    .check "Anspruch umfasst den vollständigen tatsächlich belasteten Betrag" (size == target)

set_option maxRecDepth 31000
set_option maxHeartbeats 128000000

theorem separate_full_refund_bases_and_currency_exception_are_realized :
    (refundExactly conditionalOnly 19500).established ∧
    (refundExactly conditionalOnly 7000).established false ∧
    (sourceCurrencyRelevance.conditional charge caseData).established false ∧
    (noAgreedRate.conditional charge caseData).established ∧
    (coreSepa.conditional charge caseData).established false ∧
    (refundExactly coreSepa 19500).established ∧
    (refundExactly b2bSepa 19500).established :=
  by decide +kernel

theorem waiver_needs_direct_consent_and_four_weeks_only_if_notice_agreed :
    (waiver.applies charge caseData current).established ∧
    (waivedConditional.conditional charge caseData).established false ∧
    (waivedSepa.unconditionalSepa charge caseData).established false ∧
    ({waiver with notice := .noAdvanceNoticeAgreed .yes}.applies charge caseData current).established ∧
    unsettled ({waiver with notice := .due (.found day9) (.found (some aliasedNotice))}.applies charge caseData current) ∧
    ({waiver with directConsentBindsPreciselyThisAuthorizedPayment := .no}.applies charge caseData current).established false ∧
    ({waiver with notice := .due (.found day9) (.found (some noticeTooShort))}.applies charge caseData current).established false :=
  by decide +kernel

theorem last_day_of_eight_week_assertion_includes_all_legal_time_and_can_move_for_holidays :
    (assertion.timely charge caseData eighthWeek).established ∧
    (assertion.timely charge caseData thereafter).established false ∧
    (holidayShift.timely charge caseData thereafter).established ∧
    (holidayShift.timely charge caseData afterExtended).established false ∧
    ({assertion with adjustment := .unknown}.timely charge caseData eighthWeek).established ∧
    unsettled ({assertion with adjustment := .unknown}.timely charge caseData thereafter) :=
  by decide +kernel

theorem ten_business_days_unchanged_by_evidence_demand_and_sepa_refusal_barred :
    (payBack.timelyFulfilled charge caseData asked reaction).established ∧
    (tooLate.timelyFulfilled charge caseData asked reaction).established false ∧
    (evidenceForBoth.provided askForProof charge caseData conditionalOnly asked).established ∧
    (askForProof.proofOwedForBasisOne charge caseData coreSepa {asked with consideredBasis := .sepa}).established false ∧
    (refusal.reasonsInTime charge caseData asked reaction).established ∧
    (refusal.guidanceProvided charge caseData asked reaction).established ∧
    ({refusal with actualArbitrationInformationUnderUklag := .no}.guidanceProvided charge caseData asked reaction).established false ∧
    (sepaRefusalForbidden coreSepa charge caseData assertion asked reaction).established ∧
    (sepaRefusalForbidden waivedSepa charge caseData assertion asked reaction).established false ∧
    (corrected.correctlyValueDated charge caseData asked conditionalOnly assertion calendar).established :=
  by decide +kernel

theorem exactly_mixed_eea_component_excludes_conditional_route_and_allows_targeted_variation :
    (conditionalExcludedInside (pull mixed)).established ∧ (mayDepartInside (pull mixed)).established ∧
    (conditionalOnly.conditional charge (pull mixed)).established false ∧
    (conditionalExcludedInside (pull dollars)).established false ∧
    (conditionalExcludedInside (pull outside)).established false :=
  by decide +kernel

private def finding (id : String) (sources : List String) (outcome : String) (g : Guard) : Branch String :=
  ⟨id,sources,order.id,outcome,g,none⟩
private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id,description,findings,asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "675x-ERWARTUNG-UND-SEPA" "195 Euro belastet, 125 Euro erwartet. Genaue Betragsangabe, Referenzumrechnung, Art der Lastschrift und Erstattung des Gesamtbetrags werden geprüft." [
    finding "betrag-nicht-genannt" [amountSource] "Bei wirksamer Autorisierung wurde die genaue Betragshöhe für diese Zahlung nicht angegeben" (expected.noExactAmount caseData),
    finding "urspruenglicher-betrag" [conditionalSource,surpriseSource] "Der bedingte Erstattungsanspruch erfasst den vollständigen Betrag von 195 Euro" (refundExactly conditionalOnly 19500),
    finding "wechselkursgruende" [conversionSource] "Im individuell geprüften Fall entfällt die Überschreitung, wenn Referenzkursgründe gesetzlich ausgeklammert werden"
      (.deny (sourceCurrencyRelevance.expectation.exceeded caseData charge)),
    finding "sepa-basis" [sepaSource] "Autorisierte SEPA-Basislastschrift führt unabhängig vom weiteren Erwartungsbefund zum Erstattungsanspruch" (refundExactly coreSepa 19500),
    finding "sepa-firma" [sepaSource] "Gesetzliche Ausgangsposition einer SEPA-Firmenlastschrift trägt bei den konkret angegebenen Vertragsbedingungen" (refundExactly b2bSepa 19500)],
  demo "675x-VERZICHT-UND-VORABINFORMATION" "Zahler und Dienstleister vereinbaren konkret einen Erstattungsverzicht. Direkte Zustimmung und vereinbarter Hinweis werden jeweils belegt." [
    finding "genau-vier-wochen" [agreementSource] "Direkte Zustimmung und rechtzeitige vereinbarte Unterrichtung begründen wirksamen Ausschluss"
      (waiver.applies charge caseData current),
    finding "spaete-vorabinfo" [agreementSource] "Der Verzicht wirkt bereits bei Nichtbeachtung der vertraglich vorausgesetzten Vierwochenunterrichtung"
      ({waiver with notice := .due (.found day9) (.found (some noticeTooShort))}.applies charge caseData current)],
  demo "675x-ACHTWOCHENFRIST-UND-WERTSTELLUNG" "Genauer Zugang am gesetzlichen letzten Kalendertag und bei nachgewiesenem Feiertag beurteilter verlängerter Ablauf. Die tatsächliche Zurückbuchung hat einen eigenen Zinsbezug." [
    finding "acht-wochen" [assertionSource] "Geltendmachung am gewöhnlichen letzten Tag der Achtwochenfrist ist rechtzeitig"
      (assertion.timely charge caseData eighthWeek),
    finding "feiertag" [assertionSource] "Am belegten Feiertag verlängert die konkret einschlägige Regel den Ablauf bis Montag"
      (holidayShift.timely charge caseData thereafter),
    finding "valuta" [valueDateSource] "Wertstellung der tatsächlichen Gutschrift ist der Geschäftstag der früheren Belastung"
      (corrected.correctlyValueDated charge caseData asked conditionalOnly assertion calendar)],
  demo "675x-ZEHN-GESCHAEFTSTAGE-BEWEIS-UND-RECHTSBEHELFE" "Erstattungsverlangen erreicht die Bank Samstag. Die eigene Beweisanforderung verändert das ermittelte gesetzliche Fristende nicht." [
    finding "vollstaendig-am-letzten-tag" [responseSource] "Vollständige Erstattung hält die Zehn-Geschäftstage-Frist am letzten Tag ein"
      (payBack.timelyFulfilled charge caseData asked reaction),
    finding "zu-spaet" [responseSource] "Nach dem letzten Geschäftstag zurückgezahlter Betrag wahrt die Antwortfrist"
      (tooLate.timelyFulfilled charge caseData asked reaction),
    finding "beide-belege" [payerProofSource] "Der Zahler hat auf tatsächliches Verlangen beide konkreten anspruchsbegründenden Tatsachen belegt"
      (evidenceForBoth.provided askForProof charge caseData conditionalOnly asked),
    finding "beschwerde" [complaintSource] "Tatsächliche Ablehnung unterrichtet zutreffend über die einschlägigen Beschwerde- und Schlichtungsmöglichkeiten"
      (refusal.guidanceProvided charge caseData asked reaction),
    finding "sepa-ablehnung" [sepaNoRefusalSource] "Die rechtzeitig geltend gemachte bedingungslose Erstattung darf mangels konkreter Ausschlussvereinbarung nicht abgelehnt werden"
      (sepaRefusalForbidden coreSepa charge caseData assertion asked reaction)],
  demo "675x-EWR-TEIL" "Für den genau bezeichneten Zahlungsteil liegt eine gemischte Beteiligung mit einem Dienstleister außerhalb des EWR oder ein Vergleichsfall mit bloßer Drittstaatenwährung vor." [
    finding "bedingter-anspruch-ausgeschlossen" [conditionalExcludedSource] "Der bedingte Anspruch entfällt für den einschlägigen EWR-Innenteil des Mischfalls"
      (conditionalExcludedInside (pull mixed)),
    finding "abweichung-moeglich" [possibleDepartureSource] "Für Absätze 2 bis 5 kann im konkret betroffenen Mischfall wirksam abgewichen werden"
      (mayDepartInside (pull mixed)),
    finding "nur-waehrung" [conditionalExcludedSource] "Bloße Drittstaatenwährung bei zwei EWR-Endanbietern schließt denselben Anspruch bereits nach Absatz 6 aus"
      (conditionalExcludedInside (pull dollars))]]

def package : Package := ⟨"payment-authorized-refunds","Erstattungsansprüche nach autorisierten Empfängerzahlungen gemäß § 675x BGB",cases⟩

end GermanLegalLean.BGB.PaymentAuthorizedRefundCases
