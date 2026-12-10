import GermanLegalLean.Statutes.BGB.PaymentAuthorizationProof
import GermanLegalLean.Statutes.BGB.PaymentUnauthorizedRefundCases
import GermanLegalLean.Statutes.BGB.SmallValuePaymentInstrumentsCases

namespace GermanLegalLean.BGB.PaymentAuthorizationProofCases

open PaymentAuthorizationProof
open PaymentUnauthorizedRefundCases (disputedPayment subject)
open PaymentOrderAccessCases (order transfer issuer payer)
open PaymentServiceAgreementsCases (asOf date dateEvent scope unsettled)
open SmallValuePaymentInstrumentsCases (card)

def dispute : Dossier := ⟨{disputedPayment with legalReview := .disputed},issuer,payer,.yes⟩
def ordinarily : BurdenRule := .statutory .yes
def key : ContextReference := ⟨scope,transfer.id,order.id⟩
def checkEvent := dateEvent "Instrument und personalisierte Merkmale werden tatsächlich überprüft" (date 2026 10 9 58400)
def used : InstrumentCheck := ⟨key,issuer,.payerProvider,"Verfahren V-93",card,checkEvent,.yes,.yes,.yes,.unknown⟩
def regular : ExecutionRecords := ⟨key,issuer,.payerProvider,
  dateEvent "Zahlerdienstleister zeichnet genau diese Ausführung auf" (date 2026 10 9 59600),
  .found (some (dateEvent "Zahlungsbetrag wird auf konkretem Konto ordnungsgemäß verbucht" (date 2026 10 9 58600))),
  .yes,.yes,.yes,.yes⟩
def normal : TechnicalProof := ⟨.checkedInstrument used,regular,.found none⟩
def aliasBank := {regular with recording := dateEvent checkEvent.event.name (date 2026 10 9 59600)}
def serviceName := "Konkreter Auslösedienst P-77"
def initiated : Dossier := {dispute with
  payment := {dispute.payment with subject := {subject with
    order := {order with route := .throughInitiation serviceName .yes}}}}
def initiatorRecord := {regular with
  producer := serviceName
  role := .paymentInitiationProvider
  recording := dateEvent "Auslösedienst übergibt seine genau zugeordneten technischen Vorgangsaufzeichnungen" (date 2026 10 9 59700)
  booking := .found none}
def joint := {normal with initiationProof := .found (some initiatorRecord)}
def foreignInitiator := {initiatorRecord with
  subject := {key with transaction := "Anderer Zahlungsauftrag"}
  recording := dateEvent regular.recording.event.name (date 2026 10 9 59400)}
def record : InstrumentRecord := ⟨used,.yes,.yes⟩
def fraudReview : TopicReview := ⟨.fraud,[],[],.yes,.yes,.yes⟩
def statement : SupportingItem := ⟨key,"Unabhängige Person mit konkreter Kenntnis",issuer,"Zusatzbeleg F-540",
  dateEvent "Verantwortlicher Dienstleister legt zusätzliche dem Fall zugeordnete Aussage vor" (date 2026 11 7 38000),
  .fraud,.yes,.yes,.unknown⟩
def supported := {fraudReview with supporting := [statement]}
def recordFedAgain := {fraudReview with supporting := [{statement with id := checkEvent.event.name}]}
def aliasSupportingPresentation := {fraudReview with supporting := [{statement with
  submitted := dateEvent regular.recording.event.name (date 2026 11 7 38000)}]}
def unclearMerits : TopicReview := ⟨.authorization,[],[],.yes,.unknown,.yes⟩

set_option maxRecDepth 25000
set_option maxHeartbeats 110000000

theorem technical_burden_and_recorded_proof_are_separate_and_need_proper_roles :
    (dispute.providerHasBurden ordinarily).established ∧
    (normal.satisfiesMinimum dispute ordinarily).established ∧
    ({normal with bank := {regular with notAffectedByTechnicalDisruption := .no}}.satisfiesMinimum dispute ordinarily).established false ∧
    ({normal with bank := {regular with booking := .found none}}.satisfiesMinimum dispute ordinarily).established false ∧
    unsettled ({normal with bank := aliasBank}.satisfiesMinimum dispute ordinarily) ∧
    ({normal with initiationProof := .found (some foreignInitiator)}.satisfiesMinimum dispute ordinarily).established ∧
    (normal.satisfiesMinimum initiated ordinarily).established false ∧
    (joint.satisfiesMinimum initiated ordinarily).established ∧
    (normal.satisfiesMinimum {dispute with authorizationDisputedBetweenTheseParticipants := .no} ordinarily).established false :=
  by decide +kernel

theorem authentication_and_technical_minimum_do_not_settle_four_material_assertions :
    (used.authenticated dispute).established ∧
    ({used with personalizedSecurityFeaturesVerifiedAsApplicable := .no}.authenticated dispute).established false ∧
    (record.recordAloneHasLimitedMeaning dispute .authorization).established ∧
    (record.recordAloneHasLimitedMeaning dispute .fraud).established ∧
    (record.recordAloneHasLimitedMeaning dispute .statutoryDuty).established ∧
    (record.recordAloneHasLimitedMeaning dispute .grossTermsBreach).established ∧
    unsettled (unclearMerits.matterEstablished dispute ordinarily normal) ∧
    ({unclearMerits with substantiveFindingAfterIndividualEvidenceAssessment := .yes}.matterEstablished dispute ordinarily normal).established :=
  by decide +kernel

theorem actual_supporting_evidence_is_required_for_fraud_or_culpability_even_with_working_system :
    (fraudReview.supportingRequired dispute ordinarily).established ∧
    ({fraudReview with topic := .willfulFault}.supportingRequired dispute ordinarily).established ∧
    ({fraudReview with topic := .grossFault}.supportingRequired dispute ordinarily).established ∧
    (fraudReview.matterEstablished dispute ordinarily normal).established false ∧
    (recordFedAgain.matterEstablished dispute ordinarily normal).established false ∧
    unsettled (aliasSupportingPresentation.matterEstablished dispute ordinarily normal) ∧
    (supported.matterEstablished dispute ordinarily normal).established ∧
    (supported.supportingSubmitted {dispute with authorizationDisputedBetweenTheseParticipants := .no} ordinarily).established :=
  by decide +kernel

private def finding (id : String) (sources : List String) (outcome : String) (g : Guard) : Branch String :=
  ⟨id,sources,order.id,outcome,g,none⟩
private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id,description,findings,asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "675w-TECHNISCHE-NACHWEISLAST" "Die Autorisierung der tatsächlich ausgeführten Zahlung ist streitig. Ein technisches Nachweisdossier mit oder ohne gesonderten Auslösedienst wird beurteilt." [
    finding "beweislast" [burdenSource] "Der verantwortliche Zahlungsdienstleister trägt den im Fall einschlägigen technischen Nachweis"
      (dispute.providerHasBurden ordinarily),
    finding "authentifizierung" [authenticationSource] "Verfahren prüfte im konkreten Fall Instrumentennutzung und tatsächlich verwendete Sicherheitsmerkmale"
      (used.authenticated dispute),
    finding "grundlagen" [burdenSource,authenticationSource] "Ordnungsgemäße Aufzeichnung, Verbuchung, Authentifizierung und Störungsfreiheit sind für genau diese Ausführung belegt"
      (normal.satisfiesMinimum dispute ordinarily),
    finding "fehlende-verbuchung" [burdenSource] "Ausdrücklich fehlender Buchungsbeleg trägt den technischen Gesamtnachweis"
      ({normal with bank := {regular with booking := .found none}}.satisfiesMinimum dispute ordinarily),
    finding "drittbeteiligung" [burdenSource] "Zahlerbank weist auch die im konkreten Fall notwendigen technischen Akten des Auslösedienstes nach"
      (joint.satisfiesMinimum initiated ordinarily)],
  demo "675w-VIER-MATERIELLE-FRAGEN" "Ein korrekter technischer Datensatz wird mit vier Rechtsfragen und einer jeweils gesonderten Würdigung verglichen." [
    finding "bedeutungsgrenze" [limitedInferenceSource,authorizationSource] "Die bloße Instrumentenaufzeichnung ist für die Autorisierungsfrage rechtlich begrenzt aussagekräftig"
      (record.recordAloneHasLimitedMeaning dispute .authorization),
    finding "betrug" [fraudSource] "Technische Aufzeichnung braucht eine gesonderte Prüfung auf behaupteten Betrug"
      (record.recordAloneHasLimitedMeaning dispute .fraud),
    finding "pflicht" [breachSource] "Wer die konkrete gesetzliche Pflicht verletzt hat, folgt nicht als automatische technische Vermutung"
      (record.recordAloneHasLimitedMeaning dispute .statutoryDuty),
    finding "bedingungen" [useTermsSource] "Der technische Befund entscheidet den erhöhten Vorwurf bezüglich einer Nutzungsbedingung nicht automatisch"
      (record.recordAloneHasLimitedMeaning dispute .grossTermsBreach),
    finding "unbewertete-autorisierung" [authorizationSource] "Ohne materielle Würdigung ist Autorisierung festgestellt"
      (unclearMerits.matterEstablished dispute ordinarily normal)],
  demo "675w-ZUSAETZLICHE-BELEGE" "Neben vollständig belegter technischer Akte werden zusätzliche Unterlagen bei behauptetem Betrug beziehungsweise erhöhtem Verschulden verglichen." [
    finding "vorgelegt" [evidenceSource] "Tatsächlich vorgelegtes zusätzliches Beweismittel gehört zur konkret geprüften Betrugsfrage"
      (supported.supportingSubmitted dispute ordinarily),
    finding "erneut-protokoll" [evidenceSource] "Erneut eingereichtes technisches Protokoll ersetzt in diesem Fall den zusätzlich erforderlichen Beleg"
      (recordFedAgain.matterEstablished dispute ordinarily normal),
    finding "materiell" [evidenceSource,fraudSource] "Zusätzlicher Nachweis und konkret abgeschlossene Beweiswürdigung tragen den materiellen Befund"
      (supported.matterEstablished dispute ordinarily normal)]]

def package : Package := ⟨"payment-authorization-proof","Authentifizierung, technische Aufzeichnung und Nachweiswürdigung nach § 675w BGB",cases⟩

end GermanLegalLean.BGB.PaymentAuthorizationProofCases
