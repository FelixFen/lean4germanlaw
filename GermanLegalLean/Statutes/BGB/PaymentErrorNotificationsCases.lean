import GermanLegalLean.Statutes.BGB.PaymentErrorNotifications
import GermanLegalLean.Statutes.BGB.PaymentExecutionProofCases

namespace GermanLegalLean.BGB.PaymentErrorNotificationsCases

open PaymentErrorNotifications
open PaymentServiceAgreementsCases (date dateEvent framework account unsettled)
open PaymentTransferAmountsCases (domestic subject)
open PaymentOrderAccessCases (payer issuer transfer receipt)

private def evaluated := date 2027 12 10 56000
private def longFramework : PaymentServiceAgreements.Context :=
  let contract := {framework.contract with asOf := evaluated.tick?.getD 0}
  {framework with evaluated := evaluated, contract := contract}
private def longPayment : PaymentTransferContext.Context := {domestic with order := {domestic.order with context := longFramework}}
def direct : Case := ⟨longPayment,payer,longFramework,.ordinary .payerProvider,.incorrectlyExecuted .yes,.actualOrder⟩
def debit : Debit := ⟨subject,payer,dateEvent "Zahlerkonto wird mit diesem fehlerhaften Vorgang belastet" (date 2026 10 31 38500),
  .onPaymentAccount account,.yes,.unknown⟩
def sentInformation : ProviderInformation := ⟨subject,issuer,payer,dateEvent "Bank informiert über den konkret belasteten Zahlungsvorgang"
  (date 2026 10 31 41600),.article248Section7 .yes,.found none,.unknown,.yes⟩
def arrivedLater :=
  let reached := dateEvent "Erste vollständige Information des Kontoführers geht erst später zu" (date 2026 11 3 47000)
  {sentInformation with reached := reached, route := .article248Section10 .yes .yes}
def standard : Clock := .statutory (.firstValid sentInformation .yes) (.noPostponement .yes)
def laterStart : Clock := .statutory (.firstValid arrivedLater .yes) (.noPostponement .yes)
def noInfoYet : Clock := .statutory (.noneThroughAssessment .yes) (.noPostponement .yes)
def deadlineUnknown : Clock := .statutory (.firstValid sentInformation .yes) .unknown

def knownError : Discovery := ⟨subject,payer,dateEvent "Der Nutzer stellt den konkret falsch ausgeführten Vorgang fest" (date 2026 10 31 45000),.yes,.unknown⟩
def initialNotice : UserNotice := ⟨subject,payer,issuer,dateEvent "Konkret bezogene Anzeige nach Feststellung des Fehlers" (date 2026 11 2 55000),.yes,.yes,.unknown⟩
def oneLastDay := {initialNotice with received := dateEvent "Der Nutzer meldet sich am 30.11. noch rechtzeitig" (date 2027 11 30 68000)}
def oneDayLate := {initialNotice with received := dateEvent "Der Nutzer meldet den Zahlungsvorgang am 1.12." (date 2027 12 1 36000)}
def conflictingNotice := {oneLastDay with received := dateEvent sentInformation.reached.event.name (date 2027 11 30 68000)}
def foreignNotification := {conflictingNotice with subject := {subject with part := "Ausdrücklich fremde Zahlungskomponente"}}
def noNotice : NoticeFile := ⟨[],.found evaluated,.yes⟩
def onLastDay : NoticeFile := ⟨[oneLastDay],.found evaluated,.yes⟩
def afterLastDay : NoticeFile := ⟨[oneDayLate],.found evaluated,.yes⟩
def initialFile : NoticeFile := ⟨[initialNotice],.found evaluated,.yes⟩

def primary : ClaimedPosition := ⟨"Gesetzliche Rückerstattung",subject,payer,issuer,.primary (.payment675 'y') .yes,.yes⟩
def other : ClaimedPosition := ⟨"Eigenständiger Folgeanspruch",subject,payer,issuer,.otherClaim "§ 280 Abs. 1 BGB" .yes,.yes⟩
def deferred : Prevention := ⟨other.id,subject,payer,"Eigenständig belegtes schuldloses Hindernis",.found (date 2027 11 30).day,.yes,.yes⟩
def defense := {primary with position := .liabilityDefence (.payment675 'v') .yes}
def outsideSubchapter := {defense with position := .liabilityDefence (.payment675 'k') .yes}

def remoteService := "Tatsächlich beteiligter Auslösedienst A-8"
def routed : Case := {direct with
  payment := {longPayment with order := {longPayment.order with order := {longPayment.order.order with route := .throughInitiation remoteService .yes}}}
  recipients := .throughInitiator remoteService account .yes}
def onlyRemote : NoticeFile := ⟨[{oneLastDay with partyActuallyReached := remoteService}],.found evaluated,.yes⟩
def remoteDefendant := {other with opponent := remoteService}

def oneOffService : PaymentServiceAgreements.Context := {longFramework with agreement := .single transfer.id .yes}
def oneOffPayment : PaymentTransferContext.Context := {longPayment with order := {longPayment.order with context := oneOffService}}
def oneOff := {direct with payment := oneOffPayment,ownService := oneOffService}
def advanceSingleNotice : ProviderInformation := {sentInformation with
  reached := dateEvent "Qualifizierte Informationen zum Einzelzahlungsvertrag nach Zugang, vor Belastung" (date 2026 10 10 45500)
  route := .article248Section14 .yes
  receiptWhenRequired := .found (some receipt)}
def singleClock : Clock := .statutory (.firstValid advanceSingleNotice .yes) (.noPostponement .yes)

def unrequestedPayment := {longPayment with order := {longPayment.order with order := {longPayment.order.order with
  issued := {longPayment.order.order.issued with established := .no}}}}
def unrequested : Case := {direct with
  payment := unrequestedPayment,error := .unauthorized .yes,
  debitBasis := .unauthorizedDebitWithoutUserOrder debit.charged .yes .yes}

def isDay (expected : Deadlines.Date) (actual : Option Deadlines.Date) : Guard :=
  .check "Der tatsächliche letzte Tag im rechtlich zugeordneten Kalender" (actual == some expected)

set_option maxRecDepth 32000
set_option maxHeartbeats 120000000

theorem immediate_notice_and_outer_clock_are_different_legal_requirements :
    (knownError.dutyArises direct).established ∧
    (initialNotice.promptlyFulfilled knownError direct .unknown .no).established false ∧
    (initialFile.timely debit direct standard).established ∧
    (initialFile.timely debit direct (.statutory .unknown .unknown)).established ∧
    (onLastDay.timely debit direct deadlineUnknown).established ∧
    (standard.withFinalDay debit direct (isDay (date 2027 11 30).day)).established ∧
    (laterStart.withFinalDay debit direct (isDay (date 2027 12 3).day)).established ∧
    unsettled ((Clock.statutory (.firstValid arrivedLater .no) (.noPostponement .yes)).withFinalDay debit direct (isDay (date 2027 12 3).day)) ∧
    (singleClock.withFinalDay debit oneOff (isDay (date 2027 11 30).day)).established := by decide +kernel

theorem a_time_bar_needs_qualifying_provider_information_and_no_timely_notice_in_a_complete_file :
    (primary.primaryBar direct debit afterLastDay standard).established ∧
    (defense.primaryBar direct debit afterLastDay standard).established ∧
    (outsideSubchapter.primaryBar direct debit afterLastDay standard).established false ∧
    (primary.primaryBar direct debit onLastDay standard).established false ∧
    (primary.primaryBar direct debit noNotice noInfoYet).established false ∧
    unsettled (primary.primaryBar direct debit {noNotice with theseAreAllNoticesThroughThatMark := .unknown} standard) ∧
    (afterLastDay.timely debit direct laterStart).established ∧
    unsettled ({onLastDay with received := [conflictingNotice]}.timely debit direct standard) ∧
    ({onLastDay with received := [oneLastDay,foreignNotification]}.timely debit direct standard).established := by decide +kernel

theorem bank_notice_controls_third_party_preservation_and_only_other_claims_have_a_prevention_exception :
    (remoteDefendant.independentInitiationPreserved routed debit onLastDay standard).established ∧
    (remoteDefendant.independentInitiationPreserved routed debit onlyRemote standard).established false ∧
    (remoteDefendant.independentTimeBar routed debit onlyRemote standard (.noneForThisClaimAndDeadline .yes)).established ∧
    (other.independentSurvivesPrevention direct debit noNotice standard deferred).established ∧
    (remoteDefendant.independentSurvivesPrevention routed debit noNotice standard deferred).established ∧
    (primary.independentSurvivesPrevention direct debit noNotice standard {deferred with claim := primary.id}).established false ∧
    unsettled (other.independentTimeBar direct debit noNotice standard (.matched {deferred with legallyRelevantDeadline := .unknown})) := by decide +kernel

theorem an_actual_unrequested_debit_can_fix_the_clock_without_a_fictitious_order :
    (knownError.dutyArises unrequested).established ∧
    (onLastDay.timely debit unrequested standard).established ∧
    (primary.primaryBar unrequested debit afterLastDay standard).established ∧
    (unrequested.payment.order.bound promptSource).established false ∧
    unsettled ({unrequested with debitBasis := .unknown}.bound promptSource) ∧
    unsettled ({unrequested with payment := longPayment}.bound promptSource) := by decide +kernel

private def result (id label : String) (sources : List String) (g : Guard) : Branch String := ⟨id,sources,transfer.id,label,g,none⟩
private def demo (id desc : String) (findings : List (Branch String)) : PackageCase := ⟨id,desc,findings,evaluated.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "676b-FESTSTELLUNG-UND-ANZEIGE" "Der Nutzer stellt den eigenen Zahlungsfehler fest. Seine frühe Anzeige bleibt nach Rechtsprüfung subjektiv verspätet, wahrt aber die gesonderte Höchstfrist." [
    result "pflicht" "Konkrete Fehlerfeststellung hat die unverzügliche Meldepflicht ausgelöst" [promptSource] (knownError.dutyArises direct),
    result "unverzüglich" "Die nachträgliche Anzeige erfüllt die eigenständige Pflicht zur unverzüglichen Meldung" [promptSource]
      (initialNotice.promptlyFulfilled knownError direct .unknown .no),
    result "fristerhaltend" "Dieselbe tatsächliche Anzeige wahrt dennoch die Höchstfrist" [ordinarySource]
      (initialFile.timely debit direct standard)],
  demo "676b-REGULÄRE-UND-SPÄTERE-INFORMATION" "Die Belastung erfolgt am 31. Oktober 2026. Erste wirksame Information am selben Tag oder am 3. November und die jeweils betroffenen Rechtspositionen werden getrennt betrachtet." [
    result "dreizehn-monate" "Mit wirksamer Rahmeninformation ist der 30. November 2027 der letzte Tag" [informationSource]
      (standard.withFinalDay debit direct (isDay (date 2027 11 30).day)),
    result "spätere-information" "Erst spätere Unterrichtung lässt die Frist bis zum 3. Dezember laufen" [informationSource]
      (laterStart.withFinalDay debit direct (isDay (date 2027 12 3).day)),
    result "einzelauftrag" "Rechtlich vollständige Einzelzahlungsinformation nach Zugang und vor Belastung lässt die spätere Belastung als Anker bestehen" [informationSource]
      (singleClock.withFinalDay debit oneOff (isDay (date 2027 11 30).day)),
    result "frist-ausgeschöpft" "Im vollständigen und rechtzeitig unterrichteten Dossier ist die konkret erst verspätet gemeldete Hauptposition ausgeschlossen" [ordinarySource]
      (primary.primaryBar direct debit afterLastDay standard),
    result "einwendung-675v" "Auch die konkret belegte Einwendung des Haftungsunterkapitels fällt beim eigenen Dienstleister unter die Frist" [ordinarySource]
      (defense.primaryBar direct debit afterLastDay standard),
    result "noch-kein-beginn" "Die geltend gemachte gesetzliche Ausschlussfrist ist ohne fristauslösende Information abgelaufen" [informationSource]
      (primary.primaryBar direct debit noNotice noInfoYet),
    result "zeitwiderspruch" "Dieselbe Meldungskennung hat in den beiden tatsächlichen Belegen abweichende bestätigte Zeiten" [ordinarySource,informationSource]
      ({onLastDay with received := [conflictingNotice]}.timely debit direct standard)],
  demo "676b-KONTOFÜHRER-UND-AUSLÖSER" "Eine tatsächlich über den Auslösedienst eingeleitete Zahlung betrifft das eigene Konto. Frühe Anzeige an den Auslöser und an den Kontoführer werden getrennt geprüft." [
    result "richtiges-frist-anker" "Die konkret fristauslösende Information stammt vom Kontoführer" [bankInformationSource]
      (standard.withFinalDay debit routed (isDay (date 2027 11 30).day)),
    result "primär-bei-bank" "Meldung nur an den Auslösedienst vermeidet den Ausschluss der Hauptposition beim Kontoführer nicht" [bankSource]
      (primary.primaryBar routed debit onlyRemote standard),
    result "zweiter-gegner" "Rechtzeitige Anzeige an die Kontobank erhält die andere Rechtsposition auch gegen den konkret beteiligten Auslösedienst" [preservationSource]
      (remoteDefendant.independentInitiationPreserved routed debit onLastDay standard),
    result "schuldlos-verhindert" "Der Nutzer war nachweislich schuldlos verhindert und kann diesen anderen Anspruch gegen den Auslöser weiterhin geltend machen" [initiationExceptionSource]
      (remoteDefendant.independentSurvivesPrevention routed debit noNotice standard deferred)],
  demo "676b-ANDERER-ANSPRUCH-BEI-VERHINDERUNG" "Schuldlose Verhinderung bei genau dieser Frist. Die Sonderregel wird für eine andere Forderung dem Hauptanspruch gegenübergestellt." [
    result "anderer-anspruch" "Schuldlose Verhinderung an der genau feststehenden Frist erhält den anderen Anspruch gegen den eigenen Anbieter" [ordinaryExceptionSource]
      (other.independentSurvivesPrevention direct debit noNotice standard deferred),
    result "keine-hauptposition" "Die Sonderregel bei schuldloser Verhinderung erhält hier auch die Hauptforderung nach § 675y" [ordinaryExceptionSource]
      (primary.independentSurvivesPrevention direct debit noNotice standard {deferred with claim := primary.id})],
  demo "676b-BELASTUNG-OHNE-NUTZERAUFTRAG" "Das Konto wurde ohne Nutzerauftrag tatsächlich unautorisiert belastet. Die konkret dokumentierte Kontobuchung trägt die Einordnung der Meldung." [
    result "ohne-auftrag" "Fristgerechte Meldung ist anhand der tatsächlichen Belastung ohne einen Nutzerauftrag belegt" [ordinarySource,informationSource]
      (onLastDay.timely debit unrequested standard)]]

def package : Package := ⟨"payment-error-notifications","Anzeigepflicht, 13-Monats-Frist und Erhaltung bestimmter Folgeansprüche nach § 676b BGB",cases⟩

end GermanLegalLean.BGB.PaymentErrorNotificationsCases
