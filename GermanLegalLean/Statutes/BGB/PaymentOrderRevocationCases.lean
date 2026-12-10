import GermanLegalLean.Statutes.BGB.PaymentOrderRevocation
import GermanLegalLean.Statutes.BGB.PaymentOrderAccessCases
import GermanLegalLean.Statutes.BGB.PaymentAuthorizationCases

namespace GermanLegalLean.BGB.PaymentOrderRevocationCases

open PaymentOrderRevocation
open PaymentOrderAccess (OrderCase)
open PaymentOrderAccessCases (calendar order transfer receipt caseData fixed day12 issuer payer)
open PaymentServiceAgreements (Fee)
open PaymentServiceAgreementsCases (scope date dateEvent asOf conclusion unsettled)
open PaymentAuthorizationCases (grant subject)
open PaymentFrameworkChangeCases (statutory)

def early : TimeQuestion := ⟨scope,order.id,payer,date 2026 10 9 50000,.unknown,.unknown⟩
def afterAccess : TimeQuestion := {early with when := date 2026 10 10 39000}
def arrangement : OrdinaryArrangement := ⟨scope,order.id,.directFromPayer,.yes,.found (some receipt),
  .found none,.found none,.found none⟩
def normal : RevocationTerms := ⟨arrangement,calendar,.found none,.ordinary .yes,.reviewedNone .yes,.yes⟩
private def actualEarly : ActualRevocation := ⟨scope,order.id,payer,issuer,
  dateEvent "Zahler widerruft den konkreten Auftrag bei seiner Bank" early.when,.yes,.unknown⟩
private def wrongActor : ActualRevocation := {actualEarly with addressedTo := "Dritte Bank ohne Vollmacht"}

private def initiator := "Initiator E-33"
private def via : OrderCase := {caseData with order := {order with route := .throughInitiation initiator .yes}}
private def receivedConsent : ConsentCutoff := ⟨scope,order.id,payer,initiator,
  dateEvent "Zustimmung ist beim Auslösedienst schon zugegangen" (date 2026 10 9 48000),.yes⟩
private def withInitiator : RevocationTerms := {normal with standard := {arrangement with
  route := .initiationService initiator .yes
  consent := .found (some receivedConsent)}}

private def pull : OrderCase := {caseData with order := {order with route := .throughPayee transfer.payee}}
private def debit : DirectDebit := ⟨scope,order.id,.found day12,.yes⟩
private def withPayee : OrdinaryArrangement := {arrangement with
  route := .byOrThroughPayee transfer.payee
  consent := .found (some {receivedConsent with recipient := transfer.payee})}
private def withDebit : RevocationTerms := {normal with standard := {withPayee with debit := .found (some debit)}}
private def dayJustBeforeEnd : TimeQuestion := {early with when := date 2026 10 9 86399}
private def dayAfterEnd : TimeQuestion := {early with when := date 2026 10 10}
private def scheduled : RevocationTerms := {normal with standard := {arrangement with schedule := .found (some fixed)}}
private def onMondayLast := {early with when := date 2026 10 12 86399}
private def fraudulentRetroactivity := {scheduled with standard := {arrangement with
  schedule := .found (some {fixed with
    agreement := (dateEvent "Ausführungstermin erst später vereinbart" (date 2026 10 12 36000)).event})}}
private def lateAgreed : LateAgreement := ⟨scope,order.id,payer,issuer,
  dateEvent "Anbieter lässt den exakt bestimmten späten Widerruf gesondert zu" (date 2026 10 10 38000),
  .yes,.unknown,.found none,.yes,.found none,.unknown,.unknown⟩
private def late : RevocationTerms := {normal with lateTerms := .found (some lateAgreed)}
private def lateActual : ActualRevocation := {actualEarly with
  reached := dateEvent "Tatsächliche Erklärung des zulässigen späten Widerrufs" afterAccess.when}
private def payeeAssent : PayeeAssent := ⟨scope,order.id,transfer.payee,
  dateEvent "Empfänger stimmt spät zugelassenem Widerruf zu" (date 2026 10 10 38020),.yes,.unknown⟩
private def latePull : RevocationTerms := {late with standard := withPayee}
private def latePullAccepted : RevocationTerms := {latePull with
  lateTerms := .found (some {lateAgreed with assent := .found (some payeeAssent)})}
private def alreadyCompleted : RevocationTerms := {latePullAccepted with
  lateTerms := .found (some {lateAgreed with
    assent := .found (some payeeAssent)
    completedExecution := .found (some (dateEvent "Konkrete empfängerbezogene Zahlung war bereits vollzogen" (date 2026 10 9 64000)))})}
private def completionOnSharedMark (proof : Evidence) : RevocationTerms := {latePullAccepted with
  lateTerms := .found (some {lateAgreed with
    assent := .found (some payeeAssent)
    completedExecution := .found (some (dateEvent "Vollzug und Widerruf im gleichen Zeitraster" afterAccess.when))
    revocationBeforeCompletionAtSharedMark := proof})}
private def fee : Fee := ⟨scope,order.id,conclusion.event,.ancillary .unknown,.found 40,.found 55,.yes,.yes,.yes⟩
private def assessedFee : RevocationFee := ⟨fee,(dateEvent "Später Widerruf wird tatsächlich bearbeitet" (date 2026 10 10 39900)).event,.yes,.unknown⟩

private def system : SystemOrder := ⟨scope,order.id,"Freigegebenes Zahlungssystem SYS-19",payer,transfer.payee,.found early.when,.yes⟩
private def underSystem : RevocationTerms := {normal with system := .systemic system}
private def mappedSubject : PaymentAuthorization.Subject := {subject with order := order,transaction := transfer,executed := .unknown}
private def mappedGrant : PaymentAuthorization.Grant := {grant with extent := .singleOrder order.id}
private def withdrawConsent : PaymentAuthorization.Withdrawal :=
  ⟨scope,"Widerruf der Einwilligung W-11",payer,issuer,.singleOrder order.id,
    (dateEvent "Zustimmung statt Zahlungsauftrag wird widerrufen" early.when).event,
    .yes,.unknown,.unknown,.unknown,statutory⟩

set_option maxRecDepth 22000
set_option maxHeartbeats 86000000

theorem possibility_of_revocation_does_not_depend_on_having_declared_it :
    (normal.possible caseData early).established ∧
    (actualEarly.operates caseData early normal).established ∧
    (wrongActor.operates caseData early normal).established false ∧
    (normal.possible caseData afterAccess).established false ∧
    (consentWithdrawalUnderSection675j withdrawConsent mappedGrant mappedSubject caseData early normal).established :=
  by decide +kernel

theorem earlier_consent_at_initiator_differs_from_later_physical_bank_receipt :
    (receipt.observed via).established ∧
    (withInitiator.possible via early).established false ∧
    unsettled (withInitiator.possible caseData early) ∧
    (withInitiator.possible via {early with when := date 2026 10 9 47000}).established :=
  by decide +kernel

theorem calendar_cutoffs_and_an_already_effective_agreement_are_operative_separately :
    (withDebit.possible pull dayJustBeforeEnd).established ∧
    (withDebit.possible pull dayAfterEnd).established false ∧
    (scheduled.possible caseData onMondayLast).established ∧
    (scheduled.possible caseData {onMondayLast with when := date 2026 10 13}).established false ∧
    (fraudulentRetroactivity.possible caseData afterAccess).established false ∧
    (fraudulentRetroactivity.possible caseData onMondayLast).established :=
  by decide +kernel

theorem late_refound_permission_and_payee_assent_are_scoped_and_do_not_cancel_completed_pull_payment :
    (late.possible caseData afterAccess).established ∧
    (lateActual.operates caseData afterAccess late).established ∧
    (latePull.possible pull afterAccess).established false ∧
    (latePullAccepted.possible pull afterAccess).established ∧
    (alreadyCompleted.possible pull afterAccess).established false ∧
    unsettled ((completionOnSharedMark .unknown).possible pull afterAccess) ∧
    ((completionOnSharedMark .yes).possible pull afterAccess).established ∧
    ((completionOnSharedMark .no).possible pull afterAccess).established false ∧
    (assessedFee.owed lateActual caseData afterAccess late).2 = some 40 :=
  by decide +kernel

theorem payment_system_irrevocability_starts_at_the_precise_system_time :
    (underSystem.system.irrevocable caseData early).established ∧
    (underSystem.possible caseData early).established false ∧
    (underSystem.possible caseData {early with when := date 2026 10 9 49999}).established :=
  by decide +kernel

private def finding (id : String) (sources : List String) (outcome : String) (g : Guard) : Branch String :=
  ⟨id,sources,order.id,outcome,g,none⟩
private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id,description,findings,asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "675p-WIDERRUFSZEIT-UND-ERKLAERUNG" "Zeitliche Möglichkeit besteht vor dem zugeordneten Bankzugang. Der tatsächlich zugegangene Widerruf und der eigenständige Widerruf der Zustimmung werden getrennt geprüft." [
    finding "moeglichkeit" [accessSource] "Auftragswiderruf ist beim geprüften Zeitpunkt vor Bankzugang noch möglich"
      (normal.possible caseData early),
    finding "tatsaechlich" [accessSource] "Die getrennt festgestellte Erklärung widerruft den bezeichneten Auftrag wirksam"
      (actualEarly.operates caseData early normal),
    finding "nach-zugang" [accessSource] "Ohne wirksame Spätzulassung bleibt ein Widerruf nach dem konkret zugeordneten Bankzugang möglich"
      (normal.possible caseData afterAccess)],
  demo "675p-ZUSTIMMUNG-AUSLOESUNG-UND-LASTSCHRIFT" "Bei Zahlung über einen Auslösedienst wird die vor dem Bankzugang zugegangene Zustimmung verglichen. Eine Lastschrift hat einen separat bestimmten vorhergehenden Geschäftstag." [
    finding "noch-vor-ausloeser-zustimmung" [consentSource] "Vor tatsächlich zugegangener Zustimmung zum Auslösungsweg ist ein Widerruf möglich"
      (withInitiator.possible via {early with when := date 2026 10 9 47000}),
    finding "schon-unwiderruflich" [consentSource] "Trotz schon zugegangener Zustimmung beim Auslösedienst ist späterer Widerruf vor dem Bankzugang möglich"
      (withInitiator.possible via early),
    finding "letzter-geschaeftstag" [debitSource] "Bei Lastschrift ist Widerruf am letzten vorgeschalteten Geschäftstag bis Tagesende möglich"
      (withDebit.possible pull dayJustBeforeEnd),
    finding "samstag" [debitSource] "Widerruf am ersten geschäftsfreien Tag nach Ablauf der Lastschriftfrist ist noch rechtzeitig"
      (withDebit.possible pull dayAfterEnd),
    finding "ausloesung-streitig" [consentSource] "Zwei widersprechende Angaben über denselben Auslösungsweg tragen ein eindeutiges Ergebnis"
      (withInitiator.possible caseData early)],
  demo "675p-TERMIN-WIDERRUF" "Für den tatsächlich bereits vereinbarten Termin wird der vorige Geschäftstag ermittelt. Eine erst später vereinbarte Verschiebung wird gesondert geprüft." [
    finding "vereinbarter-termin" [agreedDateSource] "Widerruf ist am Ende des für den vereinbarten Termin maßgeblichen vorherigen Geschäftstags möglich"
      (scheduled.possible caseData onMondayLast),
    finding "nicht-rueckwirkend" [agreedDateSource] "Dieselbe Ausführungsabrede macht den vor ihrer Vereinbarung bereits geprüften Widerruf rechtzeitig"
      (fraudulentRetroactivity.possible caseData afterAccess)],
  demo "675p-SPAETZULASSUNG-UND-ENTGELT" "Später Widerruf ist im jeweiligen Zahlungsdienstverhältnis konkret vereinbart. Bei Empfängerauslösung bleiben Zustimmung und tatsächlicher Vollzug separat nachzuweisen." [
    finding "spät-vereinbart" [lateSource] "Wirksame besondere Vereinbarung ermöglicht den späteren Auftragswiderruf"
      (late.possible caseData afterAccess),
    finding "zusatz-zustimmung" [lateSource,payeeSource] "Auch der zuständige Zahlungsempfänger hat konkret zugestimmt und die Zahlung ist nicht vollendet"
      (latePullAccepted.possible pull afterAccess),
    finding "vollzug-beendet" [lateSource] "Ein bereits vollendeter empfängerbezogener Zahlungsvorgang bleibt widerruflich"
      (alreadyCompleted.possible pull afterAccess),
    finding "entgelt" [feeSource] "Der begründet zugelassene späte Widerruf wurde bearbeitet. Die wirksam vereinbarte Gebühr ist belegbar"
      (assessedFee.owed lateActual caseData afterAccess late).1],
  demo "675p-ZAHLUNGSVERKEHRSSYSTEM" "Für genau den bezeichneten Auftrag zwischen Teilnehmern bestimmt die konkrete Systemregel einen Zeitanker." [
    finding "gleichzeitige-systemgrenze" [systemSource] "Bei Erreichen des tatsächlich bestimmten Zeitpunktes ist der Teilnehmerauftrag unwiderruflich"
      (underSystem.system.irrevocable caseData early),
    finding "frueherer-zeitpunkt" [systemSource] "Eine Sekunde vor der Systemgrenze ist der Teilnehmerauftrag bereits deshalb unwiderruflich"
      (underSystem.system.irrevocable caseData {early with when := date 2026 10 9 49999})]]

def package : Package := ⟨"payment-order-revocation","Widerruf, Widerruflichkeit und besondere Zeitgrenzen nach § 675p BGB",cases⟩

end GermanLegalLean.BGB.PaymentOrderRevocationCases
