import GermanLegalLean.Statutes.BGB.Deadlines
import GermanLegalLean.Statutes.BGB.PaymentChapterExclusions
import GermanLegalLean.Statutes.BGB.PaymentErrorNotifications
import GermanLegalLean.Statutes.BGB.PaymentProviderRecourse
import GermanLegalLean.Statutes.BGB.PaymentTransferContext
import GermanLegalLean.Verification.IndependentPaymentExecution
import GermanLegalLean.Verification.IndependentPaymentValueRefundAndLiability

/-! Independent cases for §§ 676a–676c BGB derived from the current source pins.
The fixtures vary the responsible provider, the date and recipient of a notice,
and the cause of a possible exclusion. Legal assessments used as premises are
separate from the tested computations and evidence checks. -/

namespace GermanLegalLean.Verification.IndependentPaymentNoticeFixture

open GermanLegalLean GermanLegalLean.BGB
open IndependentPaymentOrderAccess (q clock event observed ref payment order)
open IndependentExecutionFixtures (inEeaEuros recipientBank)
open AvoidanceGrounds (Moment)

def dateTime (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal)
    (second : Fin 86400 := 0) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip year month day,second⟩

def october2026 (day : Std.Time.Day.Ordinal) (second : Fin 86400 := 0) : Moment := dateTime 2026 10 day second
def november2026 (day : Std.Time.Day.Ordinal) (second : Fin 86400 := 0) : Moment := dateTime 2026 11 day second
def november2027 (day : Std.Time.Day.Ordinal) (second : Fin 86400 := 0) : Moment := dateTime 2027 11 day second
def december2027 (day : Std.Time.Day.Ordinal) (second : Fin 86400 := 0) : Moment := dateTime 2027 12 day second

def reviewing := december2027 20
def actualBankAccount : PaymentServiceAgreements.Account := ⟨ref,"W73 Zahlungskonto",[ref.user],.yes⟩
def updatedOrder : PaymentOrderAccess.OrderCase :=
  {q with
    context := {q.context with evaluated := reviewing,contract := {q.context.contract with asOf := clock reviewing}}
    payment := {q.payment with movementOccurred := .yes}}
def regular : PaymentTransferContext.Context := ⟨updatedOrder,inEeaEuros,recipientBank,.yes⟩
def actualPisp := "Beauftragter Zahlungsauslösedienst W73"
def initiated : PaymentTransferContext.Context := {regular with order.order.route := .throughInitiation actualPisp .yes}
def affectedPart : PaymentTransferAmounts.ComponentReference := ⟨ref,payment.id,inEeaEuros.component⟩
def debit := observed "Tatsächlich belasteter Vorgang W73 zum Monatsende" (october2026 31 50000)
def detected := observed "Zahlerin kennt den konkreten Fehler" (november2026 5 50000)
def earlyFullDisclosure := observed "Nachweis für § 14 EGBGB erreicht die Zahlerin vor der Belastung" (october2026 20 30000)
def lateDisclosure := observed "Vollständige Unterrichtung über W73, nach tatsächlicher Belastung" (november2026 4 41000)
def onOrdinaryLimit := observed "Anzeige erreicht die Kontobank zum Fristende" (november2027 30 86399)
def afterOrdinaryLimit := observed "Anzeige erreicht die Kontobank nach dem regulären Fristende" (december2027 1)
def endAfterLateDisclosure := observed "Anzeige auf späterem Fristpfad genau am letzten Tag" (december2027 4 86399)

end GermanLegalLean.Verification.IndependentPaymentNoticeFixture

namespace GermanLegalLean.Verification.IndependentPaymentNoticeCalendar

open GermanLegalLean GermanLegalLean.BGB.Deadlines

private def charged : Date := Std.Time.PlainDate.ofYearMonthDayClip 2026 10 31
private def informed : Date := Std.Time.PlainDate.ofYearMonthDayClip 2026 11 4
private def novemberEnd : Date := Std.Time.PlainDate.ofYearMonthDayClip 2027 11 30
private def decemberRaw : Date := Std.Time.PlainDate.ofYearMonthDayClip 2027 12 4
private def nextWorking : Date := Std.Time.PlainDate.ofYearMonthDayClip 2027 12 6

private def endsAt (start stop : Date) : Bool :=
  match periodEnd start .event (.months 13) with
  | .ok actual => actual.lastDay == stop
  | .error _ => false

theorem the_notice_period_is_thirteen_calendar_months_with_month_end_and_distinct_local_shift :
    endsAt charged novemberEnd ∧ endsAt informed decemberRaw ∧
    (evaluate .statute (.period informed .event (.months 13) (.declaration (some "Kassel")))
      [⟨nextWorking,"Kassel",.no⟩]).lastDay? = some nextWorking ∧
    (evaluate .statute (.period informed .event (.months 13) (.declaration (some "Kassel")))
      []).lastDay? = none :=
  by decide +kernel

#print axioms the_notice_period_is_thirteen_calendar_months_with_month_end_and_distinct_local_shift

end GermanLegalLean.Verification.IndependentPaymentNoticeCalendar

namespace GermanLegalLean.Verification.IndependentPaymentProviderRecourse

open GermanLegalLean GermanLegalLean.BGB
open IndependentPaymentOrderAccess (context october q ref order payment observed event calendar unresolved)
open IndependentExecutionFixtures
open IndependentUnauthorizedRefund (noAuthorization)
open PaymentProviderRecourse
open PaymentAuthorizationProof (ContextReference InstrumentCheck)
open PaymentExecutionProof (TechnicalRecords)
open PaymentTransferAmounts (ComponentReference)

set_option maxRecDepth 15500
set_option maxHeartbeats 105000000

private def pisp := "Eigenständiger beauftragter Auslösedienst W73"
private def orderByPisp := {order with route := .throughInitiation pisp .yes}
private def site : PaymentInformationTerritory.ProviderSite := ⟨payment.id,pisp,"Berlin",.initiatingProvider,.eea,.yes⟩
private def paymentGeo : PaymentInformationTerritory.Transaction := {inEeaEuros with sites := inEeaEuros.sites ++ [site]}
private def designated : PaymentTransferContext.Context := ⟨{q with order := orderByPisp},paymentGeo,recipientBank,.yes⟩
private def executionFailed := {designated with order.payment.movementOccurred := .no}
private def pointer : ComponentReference := ⟨ref,payment.id,inEeaEuros.component⟩
private def covered : UnderlyingPosition := .section675u "Tatsächlich geschuldete Erstattung des Hauptbetrags W73"
private def paid : Fulfilment :=
  ⟨pointer,order.id,.payerProvider,context,ref.user,covered,
    observed "Die Kontobank erfüllt die gesetzliche Forderung der Zahlerin" (october 14 34000),.yes,.yes,.unknown⟩
private def accountable : Responsibility := ⟨pointer,ref.serviceProvider,pisp,"Berlin",.initiationProvider,covered,.yes⟩
private def expense : LossFromPerformance :=
  ⟨pointer,covered,ref.serviceProvider,observed "Eigener Euro-Schaden aus dieser Leistung" (october 14 34100),.found 3000,.yes,.unknown⟩
private def compareThirty : Nat → Guard := fun sum => .check "Eigener Schaden nach festgestellter Erfüllung entspricht 30 EUR" (sum == 3000)

private def account : PaymentServiceAgreements.Account := ⟨ref,"Zahlungskonto der Zahlerin W73",[ref.user],.yes⟩
private def parties : InterProviderDispute := ⟨pointer,order.id,ref.serviceProvider,pisp,account,.yes⟩
private def actualDuringPisp := {noAuthorization with subject.order := orderByPisp}
private def authorization : AuthorizationDispute := ⟨parties,actualDuringPisp,.yes⟩
private def execution : ExecutionDispute := ⟨parties,.yes⟩
private def log : TechnicalRecords :=
  ⟨pointer,order.id,pisp,observed "Auslösedienst protokolliert seine technische Bearbeitung" (october 9 58600),
    .found none,.yes,.yes,.no,.yes,.unknown,.unknown⟩
private def tool : PaymentInstrument.Instrument :=
  ⟨⟨ref,"Verfahren zur PIN-Prüfung des persönlich zugeordneten Zahlungsinstruments"⟩,.personalizedInstrument .yes,
    event "Konkrete Instrumentenabrede wurde vorher getroffen" (october 6 39500),.yes,.yes⟩
private def proofOfCheck : InstrumentCheck :=
  ⟨⟨ref,payment.id,order.id⟩,pisp,.paymentInitiationProvider,"Dokumentiertes Authentifizierungsverfahren",tool,
    observed "Sicherheitsmerkmale wurden im konkreten Auslösungsvorgang geprüft" (october 9 57500),.yes,.yes,.yes,.unknown⟩

theorem recourse_follows_actual_discharge_and_causally_identified_own_loss :
    (recourseAmount designated paid accountable expense compareThirty).established ∧
    (recourseAmount designated {paid with actualPerformanceLegallyDischargedPreciselyThisUserClaim := .no}
      accountable expense compareThirty).established false ∧
    unresolved (recourseAmount designated paid {accountable with causeLiesInTheActorsOwnSphere := .unknown}
      expense compareThirty) ∧
    (recourseAmount designated paid {accountable with legallyResponsibleActor := "Sachfremdes Drittinstitut"}
      expense compareThirty).established false ∧
    (recourseAmount designated paid accountable {expense with actualLossCents := .found 0} compareThirty).established false ∧
    (recourseAmount designated paid accountable {expense with position := .section675y "Mangel anderer Anspruchsposition"}
      compareThirty).established false :=
  by decide +kernel

theorem the_bank_and_initiation_provider_have_different_roles_and_the_own_scope_has_no_bank_booking :
    (authorization.burden designated).established ∧
    (authorization.authenticationProved designated proofOfCheck).established ∧
    (authorization.authenticationProved designated {proofOfCheck with producer := ref.serviceProvider}).established false ∧
    (authorization.recordingProved designated log).established ∧
    (authorization.noDisruptionProved designated log).established ∧
    (authorization.noDisruptionProved designated {log with noRelevantTechnicalDisruption := .no}).established false ∧
    ({authorization with payment := {actualDuringPisp with subject.executed := .found none}}.burden designated).established = false :=
  by decide +kernel

theorem an_execution_dispute_requires_legal_receipt_but_neither_proved_completion_nor_bank_booking :
    (execution.burden executionFailed).established ∧
    (execution.recordingProved executionFailed log).established ∧
    (execution.noDisruptionProved executionFailed log).established ∧
    (execution.proofSatisfied executionFailed legalAccess calendar log).established ∧
    (execution.receiptProved executionFailed {legalAccess with provider := "Fremde Zwischenstelle"} calendar).established false ∧
    unresolved (execution.receiptProved executionFailed {legalAccess with legallyReachedProviderOfPayer := .unknown} calendar) :=
  by decide +kernel

private def conflictingRoute := {authorization with payment := noAuthorization}
private def conflictingPayee := {authorization with payment.subject.transaction.payee := "Gleichzeitig belegter fremder Empfänger"}

theorem inconsistent_routes_prevent_the_same_executed_payment_from_being_proved :
    (authorization.burden designated).established ∧
    unresolved (conflictingRoute.burden designated) ∧
    (conflictingRoute.burden designated).gaps.any (·.evidence == Evidence.disputed) ∧
    unresolved (conflictingRoute.recordingProved designated log) ∧
    (conflictingPayee.burden designated).established false :=
  by decide +kernel

#print axioms recourse_follows_actual_discharge_and_causally_identified_own_loss
#print axioms the_bank_and_initiation_provider_have_different_roles_and_the_own_scope_has_no_bank_booking
#print axioms an_execution_dispute_requires_legal_receipt_but_neither_proved_completion_nor_bank_booking
#print axioms inconsistent_routes_prevent_the_same_executed_payment_from_being_proved

end GermanLegalLean.Verification.IndependentPaymentProviderRecourse

namespace GermanLegalLean.Verification.IndependentPaymentErrorNotifications

open GermanLegalLean GermanLegalLean.BGB
open IndependentPaymentOrderAccess (clock ref order payment observed unresolved)
open IndependentExecutionFixtures (legalAccess payeeContext payeeRef recipientBank)
open IndependentPaymentNoticeFixture
open PaymentErrorNotifications
open PaymentServiceAgreements (DatedEvent)
open Deadlines (Date)
open AvoidanceGrounds (Moment)

set_option maxRecDepth 15500
set_option maxHeartbeats 105000000

private def complaint : Case := {
  payment := regular
  claimant := ref.user
  ownService := regular.order.context
  recipients := .ordinary .payerProvider
  error := .incorrectlyExecuted .yes
}
private def throughInit : Case :=
  {complaint with
    payment := initiated
    recipients := .throughInitiator actualPisp actualBankAccount .yes}
private def tiedDebit : Debit := ⟨affectedPart,ref.user,debit,.onPaymentAccount actualBankAccount,.yes,.unknown⟩
private def recordFor (date : DatedEvent := lateDisclosure) : ProviderInformation :=
  ⟨affectedPart,ref.serviceProvider,ref.user,date,.article248Section7 .yes,.found none,.unknown,.yes⟩
private def noticeAfterDisclosure := recordFor
private def usingDates (info : ProviderInformation) : Clock := .statutory (.firstValid info .yes) (.noPostponement .yes)
private def lateClock := usingDates noticeAfterDisclosure
private def calendarExpected (date : Option Date) : Option Date → Guard := fun actual => .check "Maßgeblicher Kalenderstichtag für genau W73" (actual == date)
private def actualNotice (d : DatedEvent) : UserNotice := ⟨affectedPart,ref.user,ref.serviceProvider,d,.yes,.yes,.unknown⟩
private def noticeFrom (d : DatedEvent) : NoticeFile := ⟨[actualNotice d],.found reviewing,.yes⟩
private def empty : NoticeFile := ⟨[],.found reviewing,.yes⟩
private def det : Discovery := ⟨affectedPart,ref.user,detected,.yes,.unknown⟩
private def afterOld := noticeFrom afterOrdinaryLimit
private def earlierService : PaymentServiceAgreements.Context := {regular.order.context with agreement := .single payment.id .yes}
private def single : Case := {complaint with ownService := earlierService,payment.order.context := earlierService}
private def firstAsSingle : ProviderInformation := {noticeAfterDisclosure with
  reached := earlyFullDisclosure
  route := .article248Section14 .yes
  receiptWhenRequired := .found (some legalAccess)}
private def earlyClock := usingDates firstAsSingle
private def monthly := {noticeAfterDisclosure with route := .article248Section10 .yes .yes}
private def withoutInfo : Clock := .statutory (.noneThroughAssessment .yes) (.noPostponement .yes)

theorem the_notice_clock_uses_the_later_of_charge_and_qualifying_information :
    (earlyClock.withFinalDay tiedDebit single (calendarExpected (some (november2027 30).day))).established ∧
    ((noticeFrom onOrdinaryLimit).timely tiedDebit single earlyClock).established ∧
    (afterOld.timely tiedDebit single earlyClock).established false ∧
    (lateClock.withFinalDay tiedDebit complaint (calendarExpected (some (december2027 4).day))).established ∧
    (afterOld.timely tiedDebit complaint lateClock).established ∧
    ((usingDates monthly).withFinalDay tiedDebit complaint (calendarExpected (some (december2027 4).day))).established ∧
    ({noticeAfterDisclosure with reached := earlyFullDisclosure}.qualifies tiedDebit complaint).established false ∧
    unresolved ((usingDates {noticeAfterDisclosure with reached := earlyFullDisclosure}).withFinalDay tiedDebit complaint
      (calendarExpected (some (november2027 30).day))) ∧
    (withoutInfo.withFinalDay tiedDebit complaint (calendarExpected none)).established ∧
    (empty.timeBarArises tiedDebit complaint withoutInfo).established false ∧
    unresolved (empty.timeBarArises tiedDebit complaint .unknown) :=
  by decide +kernel

theorem actual_discovery_and_prompt_notice_are_separate_from_the_long_stop :
    (det.dutyArises complaint).established ∧
    ({det with detectedThisLegallyRelevantError := .unknown}.dutyArises complaint).established = false ∧
    ((actualNotice afterOrdinaryLimit).promptlyFulfilled det complaint .unknown .no).established false ∧
    (afterOld.timely tiedDebit complaint lateClock).established ∧
    (empty.timeBarArises tiedDebit complaint lateClock).established :=
  by decide +kernel

private def againstPisp : ClaimedPosition :=
  ⟨"Eigenständiger Folgeschaden W73",affectedPart,ref.user,actualPisp,.otherClaim "§ 280 Abs. 1 BGB" .yes,.yes⟩
private def atPispOnly := {afterOld with received := [{actualNotice afterOrdinaryLimit with partyActuallyReached := actualPisp}]}
private def prevention : Prevention :=
  ⟨againstPisp.id,affectedPart,ref.user,"Belegter eigener Ausfall ohne Verschulden",.found (december2027 4).day,.yes,.yes⟩
private def mainClaim : ClaimedPosition :=
  ⟨"Spezialanspruch auf Hauptbetrag",affectedPart,ref.user,ref.serviceProvider,.primary (.payment675 'y') .yes,.yes⟩

theorem only_receipt_by_the_servicing_bank_locks_in_the_pisp_preservation_route :
    (againstPisp.independentInitiationPreserved throughInit tiedDebit afterOld lateClock).established ∧
    (againstPisp.independentInitiationPreserved throughInit tiedDebit atPispOnly lateClock).established false ∧
    ({noticeAfterDisclosure with provider := actualPisp}.qualifies tiedDebit throughInit).established false ∧
    unresolved ((usingDates {noticeAfterDisclosure with provider := actualPisp}).withFinalDay tiedDebit throughInit
      (calendarExpected (some (december2027 4).day))) ∧
    (againstPisp.independentSurvivesPrevention throughInit tiedDebit empty lateClock prevention).established ∧
    (againstPisp.independentSurvivesPrevention throughInit tiedDebit empty lateClock
      {prevention with withoutFaultOfThisUser := .no}).established false ∧
    unresolved (againstPisp.independentSurvivesPrevention throughInit tiedDebit empty lateClock
      {prevention with legallyRelevantDeadline := .found (november2027 30).day}) ∧
    (mainClaim.primaryBar throughInit tiedDebit empty lateClock).established :=
  by decide +kernel

private def mistakenNotice := noticeFrom (observed lateDisclosure.event.name (december2027 1))

theorem the_same_notification_identity_cannot_establish_inconsistent_bank_and_customer_dates :
    (afterOld.timely tiedDebit complaint lateClock).established ∧
    unresolved (mistakenNotice.timely tiedDebit complaint lateClock) ∧
    (mistakenNotice.timely tiedDebit complaint lateClock).gaps.any (·.evidence == Evidence.disputed) :=
  by decide +kernel

private def ownStatutoryDefence : ClaimedPosition :=
  ⟨"Einwendung zum Zahlungsinstrument",affectedPart,ref.user,ref.serviceProvider,
    .liabilityDefence (.payment675 'v') .yes,.yes⟩
private def otherNamedPosition : ClaimedPosition :=
  {ownStatutoryDefence with position := .primary (.payment675 'v') .no}
private def outsideSubchapter :=
  {ownStatutoryDefence with position := .liabilityDefence (.payment675 'k') .yes}

theorem a_defence_under_the_liability_subchapter_has_the_ordinary_notice_cutoff :
    (empty.timeBarArises tiedDebit complaint lateClock).established ∧
    (ownStatutoryDefence.primaryBar complaint tiedDebit empty lateClock).established ∧
    (outsideSubchapter.primaryBar complaint tiedDebit empty lateClock).established false ∧
    (otherNamedPosition.primaryBar complaint tiedDebit empty lateClock).established false :=
  by decide +kernel

private def foreignNotice :=
  {actualNotice (observed afterOrdinaryLimit.event.name (december2027 5)) with
    subject := {affectedPart with part := "Andere abgegrenzte Komponente dieser Zahlung"}}
private def alsoAnUnrelatedComponent := {afterOld with received := foreignNotice :: afterOld.received}

theorem an_unrelated_payment_component_does_not_poison_the_bound_receipt_time :
    (afterOld.timely tiedDebit complaint lateClock).established ∧
    (alsoAnUnrelatedComponent.timely tiedDebit complaint lateClock).established ∧
    ((noticeFrom onOrdinaryLimit).timely tiedDebit complaint (.statutory .unknown .unknown)).established :=
  by decide +kernel

private def noActualOrder := {order with issued.established := .no,route := .unknown}
private def unmatchedAccountDebit : PaymentTransferContext.Context := {regular with order.order := noActualOrder}
private def unauthorizedWithoutInstruction : Case := {complaint with
  payment := unmatchedAccountDebit
  error := .unauthorized .yes
  debitBasis := .unauthorizedDebitWithoutUserOrder debit .yes .yes}

theorem a_known_unauthorized_debit_without_any_user_order_still_allows_valid_notice :
    (det.dutyArises unauthorizedWithoutInstruction).established ∧
    (tiedDebit.bound unauthorizedWithoutInstruction).established ∧
    (afterOld.timely tiedDebit unauthorizedWithoutInstruction lateClock).established ∧
    unresolved (tiedDebit.bound {unauthorizedWithoutInstruction with payment := regular}) ∧
    (tiedDebit.bound {unauthorizedWithoutInstruction with payment := regular}).gaps.any
      (·.evidence == Evidence.disputed) :=
  by decide +kernel

private def recipientContract : PaymentServiceAgreements.Context := {payeeContext with
  evaluated := reviewing
  contract := {payeeContext.contract with asOf := clock reviewing}}
private def recipientCase : Case := {complaint with
  claimant := payment.payee
  ownService := recipientContract
  recipients := .ordinary .payeeProvider}
private def recipientDebit : Debit := {tiedDebit with
  debtor := payment.payee
  kind := .onPaymentAccount ⟨payeeRef,"Eigenes Gegenbuchungskonto des Empfängers",[payment.payee],.yes⟩}
private def recipientInfo : ProviderInformation := {noticeAfterDisclosure with
  provider := recipientBank
  addressedUser := payment.payee
  route := .article248Section10Recipient .yes .yes (observed "Belegte fehlerhafte Ausführung auf Empfängerseite" (october2026 30)) .yes}

private def delayedExecution := observed "Erst nach der angeblich fristauslösenden Information ausgeführt" (november2026 6)
private def recipientPrematureInfo :=
  {recipientInfo with route := .article248Section10Recipient .yes .yes delayedExecution .yes}

theorem the_monthly_recipient_route_is_tied_to_their_own_provider_and_actual_execution :
    (recipientInfo.qualifies recipientDebit recipientCase).established ∧
    ((usingDates recipientInfo).withFinalDay recipientDebit recipientCase
      (calendarExpected (some (december2027 4).day))).established ∧
    ({recipientInfo with route := .article248Section7 .yes}.qualifies recipientDebit recipientCase).established false ∧
    (recipientPrematureInfo.qualifies recipientDebit recipientCase).established false :=
  by decide +kernel

private def notFirst : Clock :=
  .statutory (.firstValid noticeAfterDisclosure .no) (.noPostponement .yes)

theorem a_later_valid_notice_is_not_the_unknown_first_valid_notice :
    unresolved (notFirst.withFinalDay tiedDebit complaint
      (calendarExpected (some (december2027 4).day))) ∧
    unresolved (afterOld.timely tiedDebit complaint notFirst) ∧
    ((noticeFrom onOrdinaryLimit).timely tiedDebit complaint notFirst).established :=
  by decide +kernel

#print axioms the_notice_clock_uses_the_later_of_charge_and_qualifying_information
#print axioms actual_discovery_and_prompt_notice_are_separate_from_the_long_stop
#print axioms only_receipt_by_the_servicing_bank_locks_in_the_pisp_preservation_route
#print axioms the_same_notification_identity_cannot_establish_inconsistent_bank_and_customer_dates
#print axioms a_defence_under_the_liability_subchapter_has_the_ordinary_notice_cutoff

#print axioms an_unrelated_payment_component_does_not_poison_the_bound_receipt_time
#print axioms a_known_unauthorized_debit_without_any_user_order_still_allows_valid_notice

#print axioms the_monthly_recipient_route_is_tied_to_their_own_provider_and_actual_execution

#print axioms a_later_valid_notice_is_not_the_unknown_first_valid_notice

end GermanLegalLean.Verification.IndependentPaymentErrorNotifications

namespace GermanLegalLean.Verification.IndependentPaymentChapterExclusions

open GermanLegalLean GermanLegalLean.BGB
open IndependentPaymentOrderAccess (context october q ref order payment observed unresolved)
open PaymentChapterExclusions

set_option maxRecDepth 14500
set_option maxHeartbeats 95000000

private def claim : Claim :=
  ⟨"Beanstandeter W73-Schadensposten",.payment675 'y',"konkrete Erstattungsforderung",
    context,payment.id,ref.serviceProvider,ref.serviceProvider,
    observed "Konkreter rechtlich behaupteter Schadensumstand" (october 13 41000),.yes,.yes,.unknown⟩
private def lossCausation := observed "Außergewöhnlicher, unvermeidbarer tatsächlicher Ausfall" (october 12 40000)
private def exceptional : ForceEvent := ⟨claim.id,ref.serviceProvider,lossCausation,.yes,.yes,.yes,.yes,.yes,.unknown⟩
private def freezing : CompelledConduct :=
  ⟨claim.id,ref.serviceProvider,observed "Gesetzlich gebotener Aufschub dieser gemeldeten Zahlung" (october 12 39700),
    .requiredBy "§ 46 Abs. 1 GwG" .yes,.yes,.yes,.unknown⟩
private def mismatchedDate := {freezing with actualConduct := observed lossCausation.event.name (october 14 42000)}
private def external := {claim with statutoryBasis := .payment675 'i'}
private def ownSecurity := {claim with statutoryBasis := .payment675 'k'}

theorem the_current_chapter_spans_both_payment_instrument_and_liability_rules :
    (claim.withinChapter).established ∧
    (ownSecurity.withinChapter).established ∧
    (external.withinChapter).established false ∧
    (excluded external (.event exceptional) (.actual freezing)).established false :=
  by decide +kernel

theorem the_two_exclusions_are_independent_and_require_concrete_causality :
    (excluded claim (.event exceptional) .unknown).established ∧
    (excluded claim .unknown (.actual freezing)).established ∧
    (excluded claim (.event {exceptional with consequencesNotAvoidableEvenByRequiredDiligence := .no})
      (.noCompelledConduct .yes)).established false ∧
    unresolved (excluded claim (.event {exceptional with unforeseeable := .unknown}) (.noCompelledConduct .yes)) ∧
    (excluded claim (.noQualifyingEvent .yes) (.actual {freezing with basis := .onlyPermittedBy "§ 46 Abs. 2 GwG"})).established false ∧
    (excluded claim (.noQualifyingEvent .yes) (.actual {freezing with causedSpecificallyThisClaimCircumstance := .no})).established false ∧
    (excluded claim (.noQualifyingEvent .yes) (.actual {freezing with provider := "Unbeteiligte Bank"})).established false :=
  by decide +kernel

theorem the_same_cause_with_two_established_dates_leaves_the_exclusion_open :
    (excluded claim (.event exceptional) .unknown).established ∧
    (mismatchedDate.exclusionApplies claim).established false ∧
    unresolved (excluded claim (.event exceptional) (.actual mismatchedDate)) ∧
    (excluded claim (.event exceptional) (.actual mismatchedDate)).gaps.any (·.evidence == Evidence.disputed) :=
  by decide +kernel

private def statutoryRecourse := {claim with
  statutoryBasis := .payment676 (some 'a')
  positionInThatRule := "§ 676a Abs. 1: Bankregress gegen den Auslösedienst"
  liableProvider := "Konkret beteiligter Auslösedienst ohne Vertrag mit der Kontobank"
  invokingParty := "Konkret beteiligter Auslösedienst ohne Vertrag mit der Kontobank"
  recoursePartyLiableForThisPayment := .yes}

theorem the_interprovider_claim_can_have_a_different_individually_bound_liable_provider :
    inChapterThree statutoryRecourse.statutoryBasis ∧
    (statutoryRecourse.withinChapter).established ∧
    unresolved ({statutoryRecourse with recoursePartyLiableForThisPayment := .unknown}.withinChapter) ∧
    (excluded statutoryRecourse (.event {exceptional with party := statutoryRecourse.invokingParty}) .unknown).established :=
  by decide +kernel

#print axioms the_current_chapter_spans_both_payment_instrument_and_liability_rules
#print axioms the_two_exclusions_are_independent_and_require_concrete_causality
#print axioms the_same_cause_with_two_established_dates_leaves_the_exclusion_open
#print axioms the_interprovider_claim_can_have_a_different_individually_bound_liable_provider

end GermanLegalLean.Verification.IndependentPaymentChapterExclusions
