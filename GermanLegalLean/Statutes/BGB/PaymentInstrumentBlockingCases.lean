import GermanLegalLean.Statutes.BGB.PaymentInstrumentBlocking
import GermanLegalLean.Statutes.BGB.PaymentAuthorizationCases

namespace GermanLegalLean.BGB.PaymentInstrumentBlockingCases

open PaymentInstrumentBlocking
open PaymentServiceAgreementsCases (date dateEvent asOf scope framework conclusion account unsettled)
open SmallValuePaymentInstrumentsCases (card)
open PaymentAuthorizationCases (statements confirmedPaymentOrder)
open PerformanceBreach (Occurrence)

private def limitAgreed := dateEvent "Individuelle Betragsobergrenze ist wirksam vereinbart" (date 2026 8 1 36000)
private def limit : SpendingLimit := ⟨card.ref,limitAgreed.event,statements,.found 40000,.yes,.unknown⟩
private def used : LimitUse := ⟨card.ref,confirmedPaymentOrder.id,
  (dateEvent "Nutzung des Instruments für Zahlung im Vergleich" (date 2026 10 5 39000)).event,.found 40001,.yes,.unknown⟩
private def blocked := dateEvent "Konkret zugeordnete Sperrung" (date 2026 10 15 36000)
private def blockedFile : Block := ⟨card.ref,"S-800",blocked.event,conclusion.event,
  [⟨"Sicherheitsgrund G-1",.security .yes,.yes⟩],.yes,.yes,.unknown,.unknown,.unknown,.unknown⟩
private def suspectedUnauthorized : Block := {blockedFile with grounds := [⟨"Unbefugter Gebrauch",.suspectedUnauthorized .yes,.yes⟩]}
private def suspectedFraud : Block := {blockedFile with grounds := [⟨"Zugrunde liegender Betrugsverdacht",.suspectedFraud .yes,.yes⟩]}
private def credit : Block := {blockedFile with grounds := [⟨"Erhöhtes Bonitätsrisiko",.creditRisk .yes .yes,.yes⟩]}
private def notCredit : Block := {credit with grounds := [⟨"Kein Kreditinstrument",.creditRisk .no .yes,.yes⟩]}
private def onlyOtherGroundWasAgreed : Block := {credit with
  grounds := [⟨"Im Fall ausdrücklich ausgeschlossener Sicherheitsgrund",.security .no,.yes⟩,
    ⟨"Positives Bonitätsrisiko außerhalb der Abrede",.creditRisk .yes .yes,.no⟩]}
private def stated : Notice := ⟨scope,blockedFile.id,scope.serviceProvider,scope.user,
  (dateEvent "Sperrmitteilung geht zwei Minuten vor Sperre zu" (date 2026 10 15 35880)).event,
  .yes,.unknown,.unknown,.unknown,.yes,.allApplicableReasonsGiven⟩
private def prompt : Notice := {stated with
  reached := (dateEvent "Sperrnachricht geht gleich nach Sperre zu" (date 2026 10 15 36100)).event
  couldNotifyBeforeReference := .no
  promptlyAfterReference := .yes}
private def exempt : Notice := {stated with
  reasons := .restricted "§ 47 Abs. 1 Nr. 1 GwG, genau zugeordnete Verdachtsmeldung nach § 43 Abs. 1 GwG" .yes .yes}
private def noOtherReasons := {exempt with
  reasons := .restricted "§ 47 Abs. 1 Nr. 1 GwG, nur für die bezeichnete Verdachtsmeldung" .yes .no}
private def noBasis := {stated with reasons := .omittedWithoutGround}
private def contradictoryOrder := {stated with
  reached := (dateEvent "Mitteilung und Sperre exakt gleich datiert" (date 2026 10 15 36000)).event
  beforeReferenceAtSharedMark := .yes
  afterReferenceAtSharedMark := .yes}

private def clearance : Clearance := ⟨card.ref,blockedFile.id,
  (dateEvent "Alle Sperrgründe sind entfallen" (date 2026 10 16 36000)).event,.yes,.unknown⟩
private def release : Restoration := ⟨card.ref,blockedFile.id,
  (dateEvent "Der Anbieter entsperrt tatsächlich das richtige Instrument" (date 2026 10 17 36000)).event,
  .unlocks card.ref,.yes,.unknown,.unknown⟩
private def replaced : Restoration := {release with kind := .replaces card.ref {card.ref with tool := "Instrument neu N800"}}
private def releaseMail : Notice := {prompt with
  reached := (dateEvent "Unverzügliche Nachricht über Entsperrung erreicht Nutzer" (date 2026 10 17 36100)).event}
private def releaseMailAliasesBlock : Notice := {releaseMail with reached := {releaseMail.reached with name := blocked.event.name}}

private def denial : AccessRefusal := ⟨scope,"Zugangsverweigerung AF55",account,"Externer Zahlungsdienstleister I-99",.initiation,
  (dateEvent "Verweigerung des Zugangs zum konkreten Zahlungskonto" (date 2026 11 24 36000)).event,.yes,.yes,.yes,.yes,.unknown⟩
private def denialNotice : Notice := {prompt with
  caseId := denial.id
  reached := (dateEvent "Benachrichtigung an Kontonutzer nach Verweigerung" (date 2026 11 24 36100)).event}
private def assessedForm : AccessNoticeForm := ⟨scope,denial.id,denialNotice.reached,.yes,.yes⟩
private def restrictedDenial : Notice := {denialNotice with reasons := exempt.reasons}

set_option maxRecDepth 22000
set_option maxHeartbeats 78000000

theorem specific_payment_instrument_and_strict_amount_comparison_are_both_checked :
    (limit.agreed card framework).established ∧
    (used.exceeds limit card framework).established ∧
    ({used with reviewedAmountInSameLegalUnit := .found 40000}.exceeds limit card framework).established false ∧
    ({used with instrument.tool := "Nicht in der Vereinbarung bezeichnete Karte"}.exceeds limit card framework).established false ∧
    unsettled ({used with reviewedAmountInSameLegalUnit := .unknown}.exceeds limit card framework) := by decide +kernel

theorem blocking_requires_the_agreement_and_at_least_one_relevant_statutory_ground :
    (blockedFile.permitted card framework).established ∧
    (suspectedUnauthorized.permitted card framework).established ∧
    (suspectedFraud.permitted card framework).established ∧
    (credit.permitted card framework).established ∧
    (notCredit.permitted card framework).established false ∧
    (onlyOtherGroundWasAgreed.permitted card framework).established false ∧
    ({blockedFile with contractAllowsBlockingOnTheRelevantGround := .no}.permitted card framework).established false ∧
    ({blockedFile with agreement := (dateEvent "Vereinbarung eines Sperrrechts erst danach" (date 2026 10 20 36000)).event}
      |>.permitted card framework).established false := by decide +kernel

theorem notification_tests_timing_and_may_withhold_only_the_part_required_by_law :
    (blockedFile.owesNotice card framework).established ∧
    (stated.forBlock blockedFile card framework).established ∧
    (prompt.forBlock blockedFile card framework).established ∧
    ({prompt with couldNotifyBeforeReference := .yes}.forBlock blockedFile card framework).established false ∧
    (exempt.forBlock blockedFile card framework).established ∧
    (noOtherReasons.forBlock blockedFile card framework).established false ∧
    unsettled (contradictoryOrder.forBlock blockedFile card framework) ∧
    (noBasis.forBlock blockedFile card framework).established false := by decide +kernel

theorem clearance_restoration_and_information_about_actual_unblocking_are_different_events :
    (clearance.mustRestore blockedFile card framework).established ∧
    (release.performed clearance blockedFile card framework).established ∧
    (replaced.performed clearance blockedFile card framework).established ∧
    (replaced.owesReleaseNotice blockedFile card framework).established false ∧
    (release.releaseNotice blockedFile card framework releaseMail).established ∧
    unsettled (release.releaseNotice blockedFile card framework releaseMailAliasesBlock) ∧
    ({releaseMail with promptlyAfterReference := .no} |> release.releaseNotice blockedFile card framework).established false ∧
    ({clearance with knownAllGroundsHaveCeased := .no}.mustRestore blockedFile card framework).established false :=
  by decide +kernel

theorem access_refusal_notice_is_separate_from_authority_timing_and_form :
    (denial.owed framework).established ∧
    (denial.allowedUnderSection52Zag framework).established ∧
    ({denial with adequatelyDocumentedUnderSection52Zag := .no}.allowedUnderSection52Zag framework).established false ∧
    ({denial with adequatelyDocumentedUnderSection52Zag := .no}.owed framework).established ∧
    (denialNotice.forAccessRefusal denial framework assessedForm).established ∧
    (restrictedDenial.forAccessRefusal denial framework assessedForm).established ∧
    ({denialNotice with promptlyAfterReference := .no}.forAccessRefusal denial framework assessedForm).established false ∧
    unsettled (denialNotice.forAccessRefusal denial framework {assessedForm with noticeWasActuallyInTheAgreedForm := .unknown}) :=
  by decide +kernel

private def finding (id : String) (sources : List String) (subject outcome : String) (g : Guard) :
    Branch String := ⟨id,sources,subject,outcome,g,none⟩
private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id,description,findings,asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "675k-BETRAGSOBERGRENZE" "Der Vertrag enthält eine festgestellte Betragsobergrenze von 400 Euro für das konkret zur Zustimmung eingesetzte Zahlungsinstrument." [
    finding "vereinbart" [amountSource] card.ref.tool "Die konkrete für den Zahler vereinbarte Instrumentenobergrenze gilt"
      (limit.agreed card framework),
    finding "einen-cent-darueber" [amountSource] used.order "400,01 Euro überschreiten die für diesen Auftrag einschlägige Grenze"
      (used.exceeds limit card framework),
    finding "gleichheit" [amountSource] used.order "Genau 400 Euro überschreiten die Grenze"
      ({used with reviewedAmountInSameLegalUnit := .found 40000}.exceeds limit card framework)],
  demo "675k-SPERRGRUENDE" "Eine konkret vereinbarte Sperrklausel und drei gesetzliche Grundtypen werden für die tatsächlich belegte Karte geprüft." [
    finding "sicherheit" [blockSource,securitySource] blockedFile.id "Sperrbefugnis wurde vereinbart und ein sachlicher Sicherheitsgrund trägt sie"
      (blockedFile.permitted card framework),
    finding "unbefugt" [suspectedSource] blockedFile.id "Belegter Verdacht nicht autorisierter Nutzung trägt die Sperre"
      (suspectedUnauthorized.permitted card framework),
    finding "betrug" [suspectedSource] blockedFile.id "Belegter Betrugsverdacht trägt die Sperre"
      (suspectedFraud.permitted card framework),
    finding "wesentliches-kreditrisiko" [riskSource] blockedFile.id "Wesentlich erhöhtes Ausfallrisiko trägt bei Instrument mit Kreditgewährung"
      (credit.permitted card framework),
    finding "kein-kredit" [riskSource] blockedFile.id "Derselbe Risikogrund trägt ohne Kreditgewährung"
      (notCredit.permitted card framework),
    finding "anderer-vertraglicher-grund" [riskSource,blockSource] blockedFile.id "Bonitätsrisiko außerhalb der konkret vereinbarten Gründe trägt im selben Fall die Sperre"
      (onlyOtherGroundWasAgreed.permitted card framework)],
  demo "675k-SPERRMITTEILUNG" "Begründete Sperrmitteilung erfolgt vorher oder unverzüglich danach. Eine gesetzliche Ausnahme erfasst genau eine benannte, vertrauliche Teilinformation." [
    finding "vor-sperrung" [blockingNoticeSource,reasonsSource] blockedFile.id "Sperrmitteilung vor der Sperre trägt ihre gesetzlichen Gründe"
      (stated.forBlock blockedFile card framework),
    finding "danach" [blockingNoticeSource] blockedFile.id "Unverzügliche Unterrichtung nach Sperre ist rechtzeitig bei Unmöglichkeit einer Vorankündigung"
      (prompt.forBlock blockedFile card framework),
    finding "ausnahme" [secrecySource] blockedFile.id "Für den rechtlich geschützten Teil greift das Offenlegungsverbot, andere Gründe sind mitgeteilt"
      (exempt.forBlock blockedFile card framework),
    finding "andere-gruende-fehlen" [reasonsSource,secrecySource] blockedFile.id "Das Unterlassen weiterer mitzuteilender Gründe ist vom konkreten Verbot gedeckt"
      (noOtherReasons.forBlock blockedFile card framework),
    finding "reihenfolge-streitig" [blockingNoticeSource] blockedFile.id "Die Mitteilung ist bei entgegengesetzten Reihenfolgebelegen an derselben Zeitmarke eindeutig rechtzeitig"
      (contradictoryOrder.forBlock blockedFile card framework)],
  demo "675k-ENTSPERRUNG-ODER-ERSATZ" "Die Sperrgründe entfallen. Das Instrument wird entweder tatsächlich entsperrt oder durch ein neues Instrument ersetzt." [
    finding "anspruch" [restoreSource] blockedFile.id "Nach Wegfall der Gründe muss entsperrt oder ordnungsgemäß ersetzt werden"
      (clearance.mustRestore blockedFile card framework),
    finding "ersatz" [restoreSource] blockedFile.id "Ein tatsächlich rechtlich zugeordneter Ersatz erfüllt die Pflicht"
      (replaced.performed clearance blockedFile card framework),
    finding "entsperrmitteilung" [releaseNoticeSource] blockedFile.id "Nutzer wird über die tatsächliche Entsperrung unverzüglich unterrichtet"
      (release.releaseNotice blockedFile card framework releaseMail),
    finding "nur-ersatz" [releaseNoticeSource] blockedFile.id "Bloßer Ersatz ist als tatsächliche Entsperrung desselben Instruments mitzuteilen"
      (replaced.owesReleaseNotice blockedFile card framework),
    finding "doppelte-sperrkennung" [releaseNoticeSource] blockedFile.id "Die später datierte Unterrichtung darf unter der Kennung der Sperre als festgestellt gelten"
      (release.releaseNotice blockedFile card framework releaseMailAliasesBlock)],
  demo "675k-ZUGANGSVERWEIGERUNG" "Ein eindeutig bezeichneter Auslösedienstleister darf auf das konkrete Zahlungskonto nicht zugreifen. Form, Gründe und tatsächliche Zeit der Mitteilung an den Nutzer werden separat geprüft." [
    finding "pflicht" [accessSource] denial.id "Tatsächliche Zugangsverweigerung löst die Unterrichtungspflicht aus"
      (denial.owed framework),
    finding "form-und-zeit" [accessSource,accessTimeSource] denial.id "Mitteilung wahrt die vereinbarte Form und geht unverzüglich nach belegt unmöglicher Vorabmitteilung zu"
      (denialNotice.forAccessRefusal denial framework assessedForm),
    finding "gesetzliche-ausnahme" [accessSecrecySource] denial.id "Nur der rechtlich geschützte Grund darf in der ansonsten richtigen Mitteilung unterbleiben"
      (restrictedDenial.forAccessRefusal denial framework assessedForm),
    finding "form-offen" [accessSource] denial.id "Die Unterrichtung ist bei unbekannter Einhaltung der vereinbarten Form als ordnungsgemäß belegt"
      (denialNotice.forAccessRefusal denial framework {assessedForm with noticeWasActuallyInTheAgreedForm := .unknown})]]

def package : Package := ⟨"payment-instrument-blocking","Nutzungslimits, Sperren und Zugangsverweigerung nach § 675k BGB",cases⟩

end GermanLegalLean.BGB.PaymentInstrumentBlockingCases
