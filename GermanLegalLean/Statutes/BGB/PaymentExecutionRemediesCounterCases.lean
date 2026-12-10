import GermanLegalLean.Statutes.BGB.PaymentExecutionRemediesCases

namespace GermanLegalLean.BGB.PaymentExecutionRemediesCounterCases

open PaymentExecutionRemedies
open PaymentExecutionRemediesCases (push removed nonPerformance fallback noTimelyEvidence afterTime successor)
open PaymentServiceAgreementsCases (date dateEvent framework asOf unsettled)
open PaymentTransferAmountsCases (dollars)
open PaymentOrderAccessCases (order)

private def twoEeaBanksWithDollars := {push with component := dollars}
private def currencyOpen := {twoEeaBanksWithDollars with
  component := {dollars with geographic := {dollars.geographic with currency := .unknown}}}
private def onlyLate := ExecutionProblem.latenessOnly .yes
private def unclassified := ExecutionProblem.unknown

private def historicalPayment (startDay : Std.Time.Day.Ordinal) : Dossier :=
  let signed := date 2017 4 14 36000
  let began := date 2018 1 startDay 36000
  let contract := {framework.contract with concluded := (dateEvent "Altvertrag aus 2017" signed).event}
  let time := PaymentInformationTerritory.TimeRegime.underArticle229Section45 (.found signed) .yes
    (.thisPayment push.component.order.payment.id (.found began) .yes)
  let relationship := {framework with temporal := time, contract := contract}
  let newOrder := {order with issued := (dateEvent "Auftrag bei Beginn der konkreten Abwicklung tatsächlich erteilt" began).event}
  let subject := {push.component.order with context := relationship, order := newOrder}
  {push with component := {push.component with order := subject}}

set_option maxRecDepth 24000
set_option maxHeartbeats 85000000

theorem two_eea_providers_with_us_dollar_transfer_do_not_support_the_specific_illegal_fee :
    (pushAmountOwed twoEeaBanksWithDollars nonPerformance (.found none) fallback (successor 10000)).established ∧
    (pushFeeToPayee twoEeaBanksWithDollars removed (.found none) (fun _ => .top)).established false ∧
    unsettled (pushFeeToPayee currencyOpen removed (.found none) (fun _ => .top)) := by decide +kernel

theorem proved_late_arrival_does_not_turn_an_execution_into_missing_performance :
    (pushAmountOwed push onlyLate (.found none) fallback (successor 10000)).established false ∧
    unsettled (pushAmountOwed push unclassified (.found none) fallback (successor 10000)) ∧
    (noTimelyEvidence.payerCanRequireAssertion push).established := by decide +kernel

theorem legacy_framework_receives_current_section_only_for_transfers_started_on_or_after_transition :
    (pushAmountOwed (historicalPayment 12) nonPerformance (.found none) fallback (successor 10000)).established false ∧
    (pushAmountOwed (historicalPayment 13) nonPerformance (.found none) fallback (successor 10000)).established := by decide +kernel

private def finding (id caseDescription : String) (sources : List String) (guard : Guard) : Branch String :=
  ⟨id,sources,order.id,caseDescription,guard,none⟩
private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id,description,findings,asOf.tick?,[],[]⟩

def counterCases : List PackageCase := [
  demo "675y-GEGENPROBE-DRITTWÄHRUNG" "Zwei EWR-Endanbieter. Für dieselbe nicht ausgeführte Zahlung wird ein Abzug nach § 675q Abs. 1 beanstandet. Die Währung ist als US-Dollar bestätigt oder noch offen." [
    finding "hauptanspruch" "Die separaten Voraussetzungen für die Erstattung des vollständigen Hauptbetrags sind erfüllt" [pushRefundSource]
      (pushAmountOwed twoEeaBanksWithDollars nonPerformance (.found none) fallback (successor 10000)),
    finding "abzug-in-dollar" "Ein gesonderter Anspruch auf Übertragung eines nach § 675q Abs. 1 unzulässigen Abzugs besteht auch bei US-Dollar" [pushFeeSource]
      (pushFeeToPayee twoEeaBanksWithDollars removed (.found none) (fun _ => .top)),
    finding "währung-offen" "Die betrachtete Gebühr ist nach § 675q Abs. 1 bei noch unbekannter Zahlungswährung zu erstatten" [pushFeeSource]
      (pushFeeToPayee currencyOpen removed (.found none) (fun _ => .top))],
  demo "675y-GEGENPROBE-VOLLER-VERSPÄTETER-EINGANG" "Der vollständige Betrag erreicht die Empfängerbank, aber nachweislich verspätet. Eine Vergleichsvariante enthält noch keinen belegten Ausführungsstatus." [
    finding "als-fehlschlag" "Bei bloßer bestätigter Verspätung greift die für Nicht- oder Fehlausführung beanspruchte Haupterstattung" [pushRefundSource]
      (pushAmountOwed push onlyLate (.found none) fallback (successor 10000)),
    finding "nicht-eingeordnet" "Die genaue Grundlage einer Haupterstattung bei noch nicht festgestellter Art der Ausführung trägt" [pushRefundSource]
      (pushAmountOwed push unclassified (.found none) fallback (successor 10000)),
    finding "richtige-valuta" "Die tatsächlich verspätete Ausführung führt zu der spezifischen Wertstellungsposition" [pushDemandSource]
      (noTimelyEvidence.payerCanRequireAssertion push)],
  demo "675y-GEGENPROBE-ÜBERGANG" "Derselbe Altvertrag von 2017. Die konkrete Abwicklung beginnt einmal am 12. Januar 2018 und einmal am gesetzlichen Stichtag 13. Januar 2018." [
    finding "vor-dem-stichtag" "Die aktuelle §-675y-Haupterstattung ist für den vor dem Stichtag begonnenen Vorgang anwendbar" [pushRefundSource]
      (pushAmountOwed (historicalPayment 12) nonPerformance (.found none) fallback (successor 10000)),
    finding "am-stichtag" "Die aktuelle §-675y-Haupterstattung ist für den am Stichtag begonnenen Vorgang anwendbar" [pushRefundSource]
      (pushAmountOwed (historicalPayment 13) nonPerformance (.found none) fallback (successor 10000))]]

def package : Package :=
  let original := PaymentExecutionRemediesCases.package
  {original with cases := original.cases ++ counterCases}

end GermanLegalLean.BGB.PaymentExecutionRemediesCounterCases
