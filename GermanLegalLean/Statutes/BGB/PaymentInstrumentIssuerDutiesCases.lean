import GermanLegalLean.Statutes.BGB.PaymentCardAvailabilityInformation
import GermanLegalLean.Statutes.BGB.PaymentUserInstrumentDutiesCases

namespace GermanLegalLean.BGB.PaymentInstrumentIssuerDutiesCases

open PaymentInstrumentIssuerDuties
open PaymentServiceAgreementsCases (date dateEvent asOf scope framework conclusion account unsettled)
open SmallValuePaymentInstrumentsCases (card small)
open PaymentUserInstrumentDutiesCases (incident notice)
open PaymentUserInstrumentDuties (Incident LossNotice)
open PaymentCardAvailabilityInformation (IssuerInquiry Answer PayerDemand Disclosure)

def issuance : Issuance := ⟨card.ref,scope.serviceProvider,
  (dateEvent "Ausgabe des genau bezeichneten Instruments" (date 2026 8 1 36000)).event,.yes,.unknown⟩
private def mandatory : RuleReview := .reviewedNoEffectiveDeparture .yes
private def security : SecurityAccess := ⟨card.ref,"Personalisierte Sicherheitsmerkmale für diese Karte",.yes,.yes⟩
private def dispatch : Dispatch := ⟨card.ref,scope.serviceProvider,scope.user,.instrument,
  (dateEvent "Neues Instrument wird unangekündigt versandt" (date 2026 8 2 36000)).event,.yes,.no,.found none⟩
private def prior : PriorIssue := ⟨{card.ref with tool := "Früher ausgegebene Karte ALT-1"},
  (dateEvent "Altes Instrument bereits zuvor ausgegeben" (date 2026 7 10 36000)).event,.yes,.yes,.unknown⟩
private def replacedDispatch : Dispatch := {dispatch with knownReplacement := .found (some prior)}
private def channels : Channels := ⟨card.ref,(dateEvent "Prüfzeitpunkt der tatsächlich verfügbaren Kanäle" (date 2026 10 2 36000)).event,
  .yes,.yes,.yes⟩
private def charge : CostOfReporting := ⟨card.ref,channels.assessed,.found 0,.yes,.yes⟩
private def channelDeviation : SmallValuePaymentInstruments.Deviation := ⟨card.ref,channels.assessed.name,
  .providerReportingMeans,conclusion.event,channels.assessed,.yes,.unknown,
  .loss ⟨card.ref,.no,.no,.unknown,.unknown⟩,.unknown,.unknown⟩
private def preventUse : UsagePrevention := ⟨card.ref,incident.id,
  (dateEvent "Sperre für dieses Instrument tatsächlich aktiv" (date 2026 10 9 36110)).event,.yes,.yes⟩

private def oldConclusion := dateEvent "Rahmen seit 2025 klar datiert" (date 2025 3 7 36000)
private def oldFramework : PaymentServiceAgreements.Context := {framework with
  contract := {framework.contract with concluded := oldConclusion.event}}
private def oldCard := {card with agreement := oldConclusion.event}
private def oldIssue : Issuance := {issuance with issued :=
  (dateEvent "Rechtlich zugeordnete alte Karte wird ausgegeben" (date 2025 3 10 36000)).event}
private def oldReport := dateEvent "Kartenverlust beim Anbieter angezeigt" (date 2025 6 8 35000)
private def oldIncident : Incident := {incident with
  id := "Vorfall vor 18 Monaten"
  knowledge := .unknown
  exactlyThisIncidentAndUserKnowledge := .unknown
  event := .found (dateEvent "Alter Verlust eingetreten" (date 2025 6 8 32000)).event}
private def oldNotice : LossNotice := {notice with incident := oldIncident.id,reached := oldReport.event}
private def lastMoment := dateEvent "Anfrage am letzten Tag der 18 Monate" (date 2026 12 8 86399)
private def lateAsk := dateEvent "Anfrage nach regulärer 18-Monats-Zeit" (date 2026 12 9)
private def proofRequest : ProofRequest := ⟨card.ref,oldIncident.id,scope.user,scope.serviceProvider,oldReport,lastMoment,.unknown,.yes⟩
private def proofProvision : ProofProvision := ⟨card.ref,oldIncident.id,
  (dateEvent "Bestätigung wird nach Eingang der Anfrage zugestellt" (date 2026 12 9 37000)).event,scope.user,.yes,.unknown⟩

private def issuer := "Eigenständiger Kartenausgeber I-90"
private def inquiry : IssuerInquiry := ⟨scope,⟨{scope with serviceProvider := issuer,component := "Kartenausgabe I90"}, "Karte I90"⟩,
  "Kartenanfrage B674",issuer,account,"Kartenzahlung V-440",.found 9000,
  (dateEvent "Ersuchen um Bestätigung der Betragsverfügbarkeit" (date 2026 11 1 36000)).event,
  .yes,.yes,.yes,.unknown⟩
private def confirmed : Answer := ⟨scope,inquiry.id,issuer,
  (dateEvent "Kontoführer hat die Geldverfügbarkeit verneint" (date 2026 11 2 36000)).event,.no,.yes,.unknown⟩
private def claimant : PayerDemand := ⟨scope,inquiry.id,account.id,scope.user,scope.serviceProvider,
  (dateEvent "Auskunftsverlangen des konkreten Zahlers" (date 2026 11 8 36000)).event,.unknown,.yes,.yes⟩
private def reply : Disclosure := ⟨scope,inquiry.id,scope.serviceProvider,scope.user,
  (dateEvent "Antwort des Kontoführers mit Daten des Kartenanbieters" (date 2026 11 10 36000)).event,.yes,.no,.unknown,.unknown⟩
private def selfInquiry : IssuerInquiry := {inquiry with
  cardIssuer := scope.serviceProvider
  instrument := {inquiry.instrument with scope.serviceProvider := scope.serviceProvider}}

set_option maxRecDepth 22000
set_option maxHeartbeats 80000000

theorem issuer_restricts_features_and_sends_unsolicited_replacements_only_after_prior_issue :
    (security.duty issuance card framework).established ∧
    (security.satisfied issuance card framework).established ∧
    ({security with onlyAvailableToAuthorizedPerson := .no}.satisfied issuance card framework).established false ∧
    (dispatch.unsolicitedProhibited card framework).established ∧
    (replacedDispatch.replacementException framework).established ∧
    (replacedDispatch.unsolicitedProhibited card framework).established false ∧
    ({replacedDispatch with knownReplacement := .found (some {prior with legallyNeedsReplacement := .no})}
      |>.unsolicitedProhibited card framework).established := by decide +kernel

theorem distinct_messaging_channels_and_free_notice_are_independent_requirements :
    (channels.reportingOffered issuance card framework mandatory).established ∧
    (channels.releaseRequestOffered issuance card framework mandatory).established ∧
    ({channels with meansForRequestingReleaseAvailableAllTheTime := .no}
      |>.releaseRequestOffered issuance card framework mandatory).established false ∧
    (channels.reportingOffered issuance card framework (.smallInstrument small channelDeviation)).established false ∧
    (charge.freeNoticeOwed issuance card framework).established ∧
    (charge.complies issuance card framework).established ∧
    ({charge with reportingCostCents := .found 1}.complies issuance card framework).established false := by decide +kernel

theorem actual_notice_triggers_prevention_with_scope_and_exact_timing :
    (preventUse.owed notice incident issuance card framework mandatory).established ∧
    (preventUse.fulfilled notice incident issuance card framework mandatory).established ∧
    ({preventUse with protectedSince := (dateEvent "Sperre erst nach Zugang" (date 2026 10 9 36111)).event}
      |>.fulfilled notice incident issuance card framework mandatory).established false ∧
    ({notice with deliveredTo := "Unbeteiligter Dritter"}.received incident card framework).established false :=
  by decide +kernel

theorem request_on_last_minimum_day_gets_the_right_and_dispatch_always_assigns_appropriate_risk :
    (proofRequest.owed oldNotice oldIncident oldIssue oldCard oldFramework mandatory).established ∧
    (proofProvision.delivered proofRequest oldNotice oldIncident oldIssue oldCard oldFramework mandatory).established ∧
    ({proofRequest with reached := lateAsk}.owed oldNotice oldIncident oldIssue oldCard oldFramework mandatory).established false ∧
    (dispatch.allocatedRisk card framework).established ∧
    ({dispatch with item := .securityFeatures}.allocatedRisk card framework).established ∧
    ({dispatch with item := .other}.allocatedRisk card framework).established false := by decide +kernel

theorem exact_card_inquiry_gives_identity_separately_from_the_actual_yes_or_no_answer :
    (claimant.issuerIdentityOwed inquiry framework).established ∧
    (claimant.givenResponseOwed inquiry framework confirmed).established ∧
    (reply.suppliedIdentity claimant inquiry framework).established ∧
    (reply.suppliedAnswer claimant inquiry framework confirmed).established ∧
    ({reply with actualAnswerValueGiven := .yes}.suppliedAnswer claimant inquiry framework confirmed).established false ∧
    ({claimant with addressedTo := "Anderer Kontoführer"}.issuerIdentityOwed inquiry framework).established false ∧
    (claimant.issuerIdentityOwed selfInquiry framework).established false ∧
    (claimant.givenResponseOwed inquiry framework {confirmed with value := .unknown}).established ∧
    unsettled (reply.suppliedAnswer claimant inquiry framework {confirmed with value := .unknown}) :=
  by decide +kernel

private def finding (id : String) (sources : List String) (subject outcome : String) (g : Guard) :
    Branch String := ⟨id,sources,subject,outcome,g,none⟩
private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id,description,findings,asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "675m-SICHERHEIT-UND-VERSAND" "Der Ausgeber schützt die Merkmale und versendet das Instrument. Unaufgeforderter Versand und erforderlicher Ersatz werden unterschieden." [
    finding "merkmalsschutz" [accessSource] card.ref.tool "Nur die zur Nutzung berechtigte Person erhält konkreten Zugang zu den personalisierten Merkmalen"
      (security.satisfied issuance card framework),
    finding "unaufgefordert" [unsolicitedSource] card.ref.tool "Unaufgeforderter Versand ohne nötigen Ersatz ist untersagt"
      (dispatch.unsolicitedProhibited card framework),
    finding "ersatz" [unsolicitedSource] card.ref.tool "Die gesetzliche Ausnahme greift bei tatsächlich erforderlichem Ersatz des zuvor ausgegebenen Instruments"
      (replacedDispatch.replacementException framework),
    finding "versandrisiko" [deliveryRiskSource] card.ref.tool "Anbieter trägt Risiko der konkret zugeordneten Versendung"
      (dispatch.allocatedRisk card framework),
    finding "sicherheitsmerkmal" [deliveryRiskSource] card.ref.tool "Anbieter trägt auch Versendungsrisiko des bezeichneten Sicherheitsmerkmals"
      ({dispatch with item := .securityFeatures}.allocatedRisk card framework)],
  demo "675m-KANAELE-UND-KOSTEN" "Geeignete Kanäle für Anzeige und Aufhebungsverlangen sind unterschiedlich eingerichtet. Kostenpflichtige Anzeige und konkret zulässige Kleinbetragsabrede werden geprüft." [
    finding "anzeige" [channelSource] card.ref.tool "Kanal bietet eine jederzeitige, geeignete Anzeigemöglichkeit"
      (channels.reportingOffered issuance card framework mandatory),
    finding "entsperrung" [channelSource] card.ref.tool "Kanal ermöglicht jederzeit das Verlangen, die Sperre aufzuheben"
      (channels.releaseRequestOffered issuance card framework mandatory),
    finding "kleinbetragsabrede" [channelSource] card.ref.tool "Derselbe Kanal bleibt bei wirksam nach § 675i abbedungener Einzelpflicht geschuldet"
      (channels.reportingOffered issuance card framework (.smallInstrument small channelDeviation)),
    finding "kein-entgelt" [freeSource] card.ref.tool "Anbieter ermöglicht die Verlustmeldung tatsächlich kostenfrei"
      (charge.complies issuance card framework),
    finding "cent-gebuehr" [freeSource] card.ref.tool "Ein Cent Meldekosten genügt der Pflicht zur kostenfreien Anzeige"
      ({charge with reportingCostCents := .found 1}.complies issuance card framework)],
  demo "675m-SPERRE-NACH-ANZEIGE" "Ab dem tatsächlichen Zugang der Meldung um die bezeichnete Zeit muss jede weitere einschlägige Nutzung verhindert werden." [
    finding "pflicht" [preventionSource] incident.id "Tatsächlich zugegangene Anzeige begründet eigenständige Pflicht des Ausgebers"
      (preventUse.owed notice incident issuance card framework mandatory),
    finding "rechtzeitig" [preventionSource] incident.id "Anbieter unterbindet alle einschlägigen Nutzungen ab Zugang"
      (preventUse.fulfilled notice incident issuance card framework mandatory),
    finding "zeitfolge-zuspaet" [preventionSource] incident.id "Schutz erst nach Zugang der konkreten Meldung erfüllt die sofortige Pflicht"
      ({preventUse with protectedSince := (dateEvent "Erst später wirksam" (date 2026 10 9 36111)).event}
        |>.fulfilled notice incident issuance card framework mandatory)],
  demo "675m-ACHTZEHN-MONATE" "Die Anfrage zum Nachweis bezieht sich exakt auf die vor 18 Kalendermonaten eingegangene Anzeige. Letzte Sekunde und erster Tag danach werden verglichen." [
    finding "letzter-tag" [receiptProofSource] oldIncident.id "Anfrage am letzten geschützten Kalendertag trägt den Anspruch auf Beweismittel"
      (proofRequest.owed oldNotice oldIncident oldIssue oldCard oldFramework mandatory),
    finding "mittel-bereitgestellt" [receiptProofSource] oldIncident.id "Gesetzlich verlangte Möglichkeit zum Beweis ist tatsächlich bereitgestellt"
      (proofProvision.delivered proofRequest oldNotice oldIncident oldIssue oldCard oldFramework mandatory),
    finding "danach" [receiptProofSource] oldIncident.id "Erst nach Ende des gesetzlichen Mindestzeitraums gestellte Anfrage ist von diesem Mindestzeitraum erfasst"
      ({proofRequest with reached := lateAsk}.owed oldNotice oldIncident oldIssue oldCard oldFramework mandatory)],
  demo "675m-KARTENAUSGEBER-UND-ANTWORT" "Ein anderer Kartenausgeber hat tatsächliche Betragsverfügbarkeit angefragt. Der Zahler verlangt Identifizierungsdaten und die tatsächlich erteilte Nein-Antwort." [
    finding "herkunft" [PaymentCardAvailabilityInformation.infoSource] inquiry.id "Zahler kann die Daten des tatsächlich ersuchenden Kartenausgebers verlangen"
      (claimant.issuerIdentityOwed inquiry framework),
    finding "nein-antwort" [PaymentCardAvailabilityInformation.infoSource] inquiry.id "Tatsächlich erteilte Nein-Antwort wird korrekt an genau den Nutzer weitergereicht"
      (reply.suppliedAnswer claimant inquiry framework confirmed),
    finding "inhalt-vertauscht" [PaymentCardAvailabilityInformation.infoSource] inquiry.id "Ein abweichendes Ja gibt dieselbe tatsächliche Antwort richtig wieder"
      ({reply with actualAnswerValueGiven := .yes}.suppliedAnswer claimant inquiry framework confirmed),
    finding "tatsaechliche-antwort-offen" [PaymentCardAvailabilityInformation.infoSource] inquiry.id "Mitteilung ist bei belegter Erteilung der Antwort auch ohne bekannten Inhalt geschuldet"
      (claimant.givenResponseOwed inquiry framework {confirmed with value := .unknown}),
    finding "erfuellung-offen" [PaymentCardAvailabilityInformation.infoSource] inquiry.id "Die richtige Mitteilung der tatsächlich erteilten Antwort ist trotz unbekanntem Antwortinhalt belegt"
      (reply.suppliedAnswer claimant inquiry framework {confirmed with value := .unknown}),
    finding "kein-drittemittent" [PaymentCardAvailabilityInformation.infoSource] inquiry.id "Ein interner Vorgang beim selben Kontoführer erfüllt die Prüfung eines Ersuchens eines kartenausgebenden Drittdienstleisters"
      (claimant.issuerIdentityOwed selfInquiry framework)]]

def package : Package := ⟨"payment-instrument-issuer-duties","Pflichten des Zahlungsinstrumentausgebers nach § 675m BGB",cases⟩

end GermanLegalLean.BGB.PaymentInstrumentIssuerDutiesCases
