import GermanLegalLean.Statutes.BGB.PaymentExecutionDeadlines
import GermanLegalLean.Statutes.BGB.PaymentTransferAmountsCases

namespace GermanLegalLean.BGB.PaymentExecutionDeadlinesCases

open PaymentExecutionDeadlines
open PaymentTransferAmountsCases (domestic dollars mixed outside otherEeaCurrency recipientAgreement payeeBank subject payerSite payeeSite)
open PaymentOrderAccessCases (order transfer receipt calendar cutoff fixed given day12)
open PaymentServiceAgreementsCases (date dateEvent asOf scope unsettled)
open PaymentOrderAccess (lastMoment)
open Obligations (Datum)

def laterCalendar := {calendar with days := calendar.days ++ [
  PaymentOrderAccess.BusinessDayFact.mk (date 2026 10 15).day .yes,
  PaymentOrderAccess.BusinessDayFact.mk (date 2026 10 16).day .yes]}
def plan : PayerPlan := ⟨receipt,laterCalendar,.found none,.found none,.found none,.found none,.statutory .yes,.noLawfulExecutionRefusal .yes⟩
def mondayEnd := lastMoment day12
def tuesdayEnd := lastMoment (date 2026 10 13).day
def thursdayEnd := lastMoment (date 2026 10 15).day
def fridayEnd := lastMoment (date 2026 10 16).day
def withCutoff := {plan with closeOfBusiness := .found (some cutoff)}
def paperSetting : PaperExtension := ⟨subject,order.id,given,.yes,.yes,.yes⟩
def paper := {plan with paper := .found (some paperSetting)}
def laterPrinted := {plan with paper := .found (some {paperSetting with originatedOnPaper := .no})}
def fourDayAgreement : FourDayTerms := ⟨subject,order.id,dateEvent "Vier Geschäftstage sind für diese Zahlung vereinbart" (date 2026 10 8 55000),
  .found 4,.yes,.yes,.unknown⟩
def fourDays := {paper with extension := .found (some fourDayAgreement)}
def fiveDays := {plan with extension := .found (some {fourDayAgreement with days := .found 5})}
private def eeaNok := {otherEeaCurrency with geographic := {otherEeaCurrency.geographic with sites := [payerSite,payeeSite]}}
private def outsideWithNok := {otherEeaCurrency with geographic := {otherEeaCurrency.geographic with placeOfComponent := .outsideEea}}

def expects (p : PayerPlan) (c : PaymentTransferContext.Context) (expected : AvoidanceGrounds.Moment) : Guard :=
  p.withExecutionDeadline c fun derived => .check "Der konkret erwartete Fristablauf stimmt überein" (derived.tick? == expected.tick?)

def fullInTime : Arrival := ⟨subject,payeeBank,dateEvent "Vollständiger Zahlungseingang beim Empfängerdienstleister" mondayEnd,
  .fundsAvailableToRecipientProvider,.found 10000,.yes,.unknown⟩
def tooLittle := {fullInTime with moneyArrivedMinorUnits := .found 9999}
def laterCredit := {fullInTime with
  stage := .creditedToCustomer
  posted := dateEvent "Spätere separate Kundengutschrift ist ein anderer Schritt" (date 2026 10 13 36200)
  moneyArrivedMinorUnits := .found 9750}
def incoming : ArrivalFile := ⟨subject,.found 10000,[fullInTime,laterCredit],.yes,.unknown⟩
def missing := {incoming with arrivals := [tooLittle,laterCredit]}
def sameBookingTwoRoles := {incoming with arrivals := [fullInTime,{laterCredit with posted := fullInTime.posted}]}
def recordOnlyMessage := {incoming with arrivals := [{fullInTime with stage := .paymentMessage}]}
private def beforeDue : PaymentTransferContext.Context := {domestic with order := {domestic.order with
  context := {domestic.order.context with
    evaluated := date 2026 10 12 30000
    contract := {domestic.order.context.contract with asOf := (date 2026 10 12 30000).tick?.getD 0}}}}

def refusal : PaymentOrderRefusal.Refusal := ⟨scope,order.id,"Tatsächliche berechtigte Ablehnung",
  scope.serviceProvider,.execution,dateEvent "Tatsächliche Ausführungsablehnung am Montag" (date 2026 10 12 32100),.yes,.unknown,.unknown⟩
def assessment : PaymentOrderRefusal.ExecutionReview := ⟨scope,order.id,
  .expresslyReviewed scope order.id .no,.no,.yes,.yes⟩
def refused := {plan with clearance := .actualRefusal refusal assessment}
def onlyLaterAgreed := {refused with appointment := .found (some {fixed with
  agreement := (dateEvent "Terminabrede erst nach dieser Ablehnung" (date 2026 10 12 41200)).event
  start := .atFixedDay (.found (date 2026 10 14).day)})}
def message : PaymentOrderRefusal.RefusalNotice := ⟨scope,order.id,refusal.id,scope.serviceProvider,scope.user,
  dateEvent "Zahler wird nach konkreter Ablehnung unterrichtet" (date 2026 10 12 33200),
  .asFarAsPossible .yes,.no,.yes,.yes,.yes,.unknown⟩
def bridge (p : PayerPlan) (endAt : AvoidanceGrounds.Moment) : Guard :=
  let checked := p.noticeLimitAtRefusal domestic refusal endAt .unknown
  match checked.2 with
  | none => checked.1
  | some derived => .all [checked.1,
    message.satisfied refusal domestic.order (.ordinary .yes) (.derivedFromExecutionPeriod derived)]

def viaPayee (c : PaymentTransferContext.Context) : PaymentTransferContext.Context := {c with
  order := {c.order with order := {c.order.order with route := .throughPayee transfer.payee}}}
def agreements : PayeePlan := ⟨subject,recipientAgreement,
  dateEvent "Auftrag erreicht den Zahlungsdienstleister des Empfängers" (date 2026 10 9 46900),
  dateEvent "Weiterleitungsfrist ist im Empfängerverhältnis vereinbart" (date 2026 10 8 42000),
  .found (date 2026 10 9 48900),.yes,.statutory .yes,.unknown,.unknown,.unknown⟩
def debit : DirectDebitSettlement := ⟨subject,transfer.payee,payeeBank,
  dateEvent "Händler meldet Fälligkeit für diese Lastschrift" (date 2026 10 9 47100),
  .found (date 2026 10 13).day,.found (date 2026 10 9 48300),.yes,.yes,.unknown⟩
def delivered : ForwardedOrder := ⟨subject,order.id,payeeBank,scope.serviceProvider,
  dateEvent "Empfängerdienstleister leitet Auftrag an Zahlerbank weiter" (date 2026 10 9 48000),.yes,.unknown⟩
def lateForSettlement := {delivered with
  communicated := dateEvent "Übermittlung liegt noch innerhalb der Abrede, aber nach der bestätigten Verrechnungsgrenze" (date 2026 10 9 48500)}
def contractualVariation : ForwardingVariance := ⟨subject,recipientAgreement.scope,.yes,
  dateEvent "Empfängerdienstleister und Empfängerin vereinbaren konkrete Ausnahme" (date 2026 10 8 46000),.yes,.unknown⟩
def varied := {agreements with regime := .variance contractualVariation}

set_option maxRecDepth 28000
set_option maxHeartbeats 122000000

theorem paper_forward_business_day_and_separate_non_euro_terms_use_distinct_clocks :
    (expects plan domestic mondayEnd).established ∧
    (expects withCutoff domestic tuesdayEnd).established ∧
    (expects paper domestic tuesdayEnd).established ∧
    (expects laterPrinted domestic mondayEnd).established ∧
    (expects fourDays eeaNok thursdayEnd).established ∧
    (expects fourDays eeaNok fridayEnd).established false ∧
    (expects fiveDays eeaNok mondayEnd).established ∧
    unsettled (expects fourDays outsideWithNok thursdayEnd) :=
  by decide +kernel

theorem exact_funds_and_station_control_compliance_while_future_or_unknown_stays_open :
    (incoming.timely plan domestic).established ∧
    (sameBookingTwoRoles.timely plan domestic).established ∧
    (missing.timely plan domestic).established false ∧
    (recordOnlyMessage.timely plan domestic).established false ∧
    unsettled ({incoming with arrivals := [],allRelevantArrivalsThroughDeadlineReviewed := .unknown}.timely plan domestic) ∧
    unsettled ({incoming with arrivals := []}.timely plan beforeDue) ∧
    unsettled ({incoming with arrivals := [fullInTime,fullInTime]}.timely plan domestic) :=
  by decide +kernel

theorem timely_notice_and_post_refusal_execution_are_different_questions :
    (expects refused domestic mondayEnd).established false ∧
    (bridge refused mondayEnd).established ∧
    (bridge onlyLaterAgreed mondayEnd).established ∧
    (bridge onlyLaterAgreed thursdayEnd).established false :=
  by decide +kernel

theorem agreed_forwarding_and_direct_debit_settlement_keep_different_cutoffs :
    (delivered.timelyUnderAgreement agreements (viaPayee domestic)).established ∧
    (delivered.timelyForSettlement debit agreements (viaPayee domestic)).established ∧
    (lateForSettlement.timelyUnderAgreement agreements (viaPayee domestic)).established ∧
    (lateForSettlement.timelyForSettlement debit agreements (viaPayee domestic)).established false ∧
    ({delivered with recipient := payeeBank}.timelyUnderAgreement agreements (viaPayee domestic)).established false ∧
    (delivered.timelyUnderAgreement varied (viaPayee mixed)).established ∧
    (delivered.timelyUnderAgreement varied (viaPayee dollars)).established false :=
  by decide +kernel

theorem geographic_subparts_have_only_the_named_displacements :
    (shortPeriodExcluded dollars).established ∧ (shortPeriodExcluded mixed).established ∧
    (agreedPeriodExcluded dollars).established ∧ (agreedPeriodExcluded mixed).established false ∧
    (forwardingMayDepartInEea dollars).established ∧ (forwardingMayDepartInEea mixed).established false ∧
    (shortPeriodExcluded outside).established false ∧ (expects plan outside mondayEnd).established false :=
  by decide +kernel

private def finding (id : String) (sources : List String) (outcome : String) (g : Guard) : Branch String :=
  ⟨id,sources,order.id,outcome,g,none⟩
private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id,description,findings,asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "675s-GESCHAEFTSTAG-UND-PAPIER" "Nach Empfang am Freitag setzt die tatsächliche Annahmeschwelle, ein ursprünglicher Papierauftrag oder eine geprüfte Vier-Tage-Abrede die jeweils einschlägige Zeitgrenze." [
    finding "regelsatz" [ordinarySource] "Der nächste bestätigte Geschäftstag endet am Montag"
      (expects plan domestic mondayEnd),
    finding "annahmeschwelle" [ordinarySource] "Die wirksame Annahmeschwelle verlegt den Ausführungsanker und damit das Ende auf Dienstag"
      (expects withCutoff domestic tuesdayEnd),
    finding "papier" [paperSource] "Die bestätigte Papierverlängerung fügt der Regelfrist genau einen Geschäftstag hinzu"
      (expects paper domestic tuesdayEnd),
    finding "vier-tage" [nonEuroSource] "Die konkret vereinbarten vier Geschäftstage enden für die Nicht-Euro-EWR-Zahlung am Donnerstag"
      (expects fourDays eeaNok thursdayEnd),
    finding "papier-plus-vier" [nonEuroSource,paperSource] "Papier fügt der Frist nach Satz 2 einen weiteren Tag hinzu"
      (expects fourDays eeaNok fridayEnd)],
  demo "675s-GELDEINGANG-UND-FRISTENDE" "Der für die Zahlung erforderliche Betrag beträgt 100 Einheiten. Maßgeblich sind Ort, Betrag und tatsächliche Zeit des bereinigten Eingangs." [
    finding "genau-am-ende" [ordinarySource] "Der vollständige Geldeingang beim Empfängerdienstleister bis zum Fristablauf ist festgestellt"
      (incoming.timely plan domestic),
    finding "betrag-zu-niedrig" [ordinarySource] "99,99 Einheiten erfüllen bei abgeschlossener Eingangsakte die Pflicht zum Eingang des vollständigen Betrags"
      (missing.timely plan domestic),
    finding "frist-laeuft" [ordinarySource] "Die Zahlung kann schon vor Fristablauf ohne Eingang als rechtzeitig festgestellt werden"
      ({incoming with arrivals := []}.timely plan beforeDue)],
  demo "675s-ABLEHNUNG-UND-MITTEILUNGSFRIST" "Eine tatsächlich berechtigte Ausführungsablehnung und die dafür erforderliche Unterrichtung haben verschiedene zeitliche Bezugspunkte." [
    finding "mitteilung" [ordinarySource] "Aus der davor maßgeblichen Ausführungsfrist folgt die geprüfte obere Grenze der Unterrichtung"
      (bridge refused mondayEnd),
    finding "ausfuehrung-nach-ablehnung" [ordinarySource] "Trotz berechtigter Ablehnung läuft die Ausführungsfrist dieses Auftrags fort"
      (expects refused domestic mondayEnd)],
  demo "675s-WEITERLEITUNG-UND-VERRECHNUNG" "Empfängerbank leitet Lastschriftauftrag an die Zahlerbank. Die vereinbarte Frist und die gesonderte gesicherte Verrechnung haben verschiedene Grenzzeiten." [
    finding "abrede" [forwardingSource] "Weiterleitung erreicht den richtigen Zahlerdienstleister innerhalb der vereinbarten Frist"
      (delivered.timelyUnderAgreement agreements (viaPayee domestic)),
    finding "rechtzeitige-verrechnung" [collectionSource] "Frühe tatsächliche Weiterleitung ermöglicht Verrechnung am mitgeteilten Fälligkeitstag"
      (delivered.timelyForSettlement debit agreements (viaPayee domestic)),
    finding "spaet-fuer-verrechnung" [collectionSource] "Die nur für die vereinbarte Frist rechtzeitige Weiterleitung gewährleistet bereits die gesetzliche Verrechnung"
      (lateForSettlement.timelyForSettlement debit agreements (viaPayee domestic))],
  demo "675s-EWR-AUSNAHMEN" "USD mit zwei EWR-Endanbietern und Euro-Zahlung mit Anbieter außerhalb des EWR werden jeweils für genau den bezeichneten Teil geprüft." [
    finding "a-und-b-regelfrist" [shortExcludedSource] "Der gemischte Zahlungsvorgang verdrängt die allgemeine Frist und Papierverlängerung innerhalb des EWR"
      (shortPeriodExcluded mixed),
    finding "nur-a-nicht-euro" [agreedExcludedSource] "Drittstaatenwährung bei EWR-Endanbietern schließt auch die Sonderfrist aus Satz 2 im EWR-Teil aus"
      (agreedPeriodExcluded dollars),
    finding "nur-a-abdingbar" [forwardingDepartureSource] "Die Weiterleitung ist für den bestätigten EWR-Bestandteil bei Drittstaatenwährung vertraglich abdingbar"
      (forwardingMayDepartInEea dollars),
    finding "b-nicht-abdingbar" [forwardingDepartureSource] "Rein gemischte Beteiligung genügt für die Abweichung innerhalb des EWR"
      (forwardingMayDepartInEea mixed)]]

def package : Package := ⟨"payment-execution-deadlines","Ausführungsfrist, Weiterleitung und geografische Ausnahmen nach § 675s BGB",cases⟩

end GermanLegalLean.BGB.PaymentExecutionDeadlinesCases
