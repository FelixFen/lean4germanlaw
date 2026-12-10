import GermanLegalLean.Statutes.BGB.PaymentOrderAccess
import GermanLegalLean.Statutes.BGB.PaymentOrderRefusal
import GermanLegalLean.Statutes.BGB.PaymentOrderRevocation

/-! Independent case expectations based on the BGB and EGBGB source pins.
The hypothetical payment and the question each identify the relevant actor and
time. The proofs below test the consequence in the formal model. -/

namespace GermanLegalLean.Verification.IndependentPaymentOrderAccess

open GermanLegalLean GermanLegalLean.BGB
open PaymentOrderAccess
open PaymentServiceScope (Reference Contract PaymentTerms)
open PaymentServiceAgreements (Order Transaction DatedEvent)
open AvoidanceGrounds (Moment)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

set_option maxRecDepth 13000
set_option maxHeartbeats 60000000

def october (day : Std.Time.Day.Ordinal) (seconds : Fin 86400 := 0) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 10 day,seconds⟩
def clock (moment : Moment) : Tick := moment.tick?.getD 0
def event (identity : String) (atTime : Moment) : Occurrence := ⟨identity,clock atTime,.yes⟩
def observed (identity : String) (atTime : Moment) : DatedEvent := ⟨event identity atTime,.found atTime⟩
def targetTime := october 30
def ref : Reference := ⟨"Zahlungsdienstrahmen für Konto 72","Zahlerin Z","Zahlerbank B","Überweisung der Zahlerin Z"⟩
def terms : PaymentTerms := ⟨ref,.paymentWithoutCredit,.yes,.yes,.no⟩
def contract : Contract := ⟨ref,event "Zahlungsdiensterahmen entsteht" (october 2),clock targetTime,.yes,.yes,.yes,.paymentService terms⟩
def context : PaymentServiceAgreements.Context := ⟨contract,.payer,.framework ⟨.yes,.found none,.independent⟩,targetTime,
  .directlyAssigned .yes,.yes,.yes⟩
def payment : Transaction := ⟨"Geldbetrag der Überweisung W73",ref.user,"Empfänger E9",.transmits,.yes,.unknown,.no⟩
def order : Order := ⟨ref,"Auftrag W73",payment.id,ref.user,ref.serviceProvider,event "Konkreter Auftrag der Zahlerin erteilt" (october 9 55000),
  .direct ref.serviceProvider,.yes,.yes⟩
def q : OrderCase := ⟨context,order,payment⟩
def day (n : Std.Time.Day.Ordinal) (status : Evidence := .yes) : BusinessDayFact := ⟨(october n).day,status⟩
def calendar : Calendar := ⟨ref,ref.serviceProvider,payment.id,
  [day 9,day 10 .no,day 11 .no,day 12,day 13,day 14,day 15,day 16,day 17 .no,day 18 .no,day 19,day 20],.yes⟩
def priorToCutoff : Receipt := ⟨ref,order.id,ref.serviceProvider,
  observed "Rechtlicher Zugang des richtigen Auftrags bei der Zahlerbank" (october 9 57599),.yes,.unknown⟩
def exactlyAtCutoff : Receipt := {priorToCutoff with actual := observed priorToCutoff.actual.event.name (october 9 57600)}
def afterCutoff : Receipt := {priorToCutoff with actual := observed priorToCutoff.actual.event.name (october 9 57601)}
def saturday : Receipt := {priorToCutoff with actual := observed priorToCutoff.actual.event.name (october 10 37500)}
def correctCutoff : DailyCutoff := ⟨ref,ref.serviceProvider,(october 9).day,57600,.yes⟩
def normalOn (day : Std.Time.Day.Ordinal) (r : Receipt) (c : Calendar) (q : OrderCase) : Guard :=
  r.withOrdinaryTime q c (fun time => .check "Konkreter Zugangstag entspricht der eigenen Erwartung" (time.day == (october day).day))
def executionOn (day : Std.Time.Day.Ordinal) (r : Receipt) (c : Calendar) (q : OrderCase)
    (cutoff : Datum (Option DailyCutoff)) (schedule : Datum (Option Schedule)) : Guard :=
  r.withExecutionAnchor q c cutoff schedule (fun found => .check "Fristanfang entspricht dem überprüften Geschäftstag" (found == (october day).day))
def unresolved (g : Guard) : Bool := !g.established && !g.established false

theorem the_cutoff_shifts_only_execution_and_only_after_the_exact_cutoff :
    (normalOn 9 afterCutoff calendar q).established ∧
    (executionOn 9 priorToCutoff calendar q (.found (some correctCutoff)) (.found none)).established ∧
    (executionOn 9 exactlyAtCutoff calendar q (.found (some correctCutoff)) (.found none)).established ∧
    (executionOn 12 afterCutoff calendar q (.found (some correctCutoff)) (.found none)).established ∧
    (executionOn 9 afterCutoff calendar q (.found (some correctCutoff)) (.found none)).established false ∧
    (executionOn 9 afterCutoff calendar q (.found none) (.found none)).established ∧
    unresolved (executionOn 9 afterCutoff calendar q (.found (some {correctCutoff with provider := "Andere Bank"})) (.found none)) :=
  by decide +kernel

private def openSaturday : Calendar := {calendar with days := [day 9,day 10,day 11 .no,day 12]}
private def ambiguousSaturday : Calendar := {openSaturday with days := (day 10 .no) :: openSaturday.days}
private def absentSunday : Calendar := {calendar with days := [day 9,day 10 .no,day 12]}
private def noonOnShiftedDay := observed "Spätere Erklärung am fiktiven Zugangstag" (october 12 45000)

theorem business_day_fiction_keeps_its_own_institution_dates_and_open_intraday_order :
    (normalOn 12 saturday calendar q).established ∧
    (normalOn 10 saturday openSaturday q).established ∧
    unresolved (normalOn 12 saturday absentSunday q) ∧
    (normalOn 12 saturday ambiguousSaturday q).gaps.any (·.evidence == .disputed) ∧
    unresolved (saturday.withOrdinaryTime q calendar (fun access => access.precedes noonOnShiftedDay .unknown "§ 675n Abs. 1 S. 2")) ∧
    (saturday.withOrdinaryTime q calendar (fun access => access.precedes
      (observed "An einem anderen nachfolgenden Tag" (october 13)) .unknown "§ 675n Abs. 1 S. 2")).established ∧
    ({saturday with provider := "Bank des Empfängers"}.observed q).established false ∧
    unresolved ({saturday with legallyReachedProviderOfPayer := .unknown}.observed q) := by decide +kernel

private def scheduled : Schedule := ⟨ref,order.id,ref.user,ref.serviceProvider,event "Ausführung im Voraus vereinbart" (october 8),
  .atFixedDay (.found (october 16).day),.yes,.unknown,.unknown⟩
private def weekendSchedule : Schedule := {scheduled with start := .atFixedDay (.found (october 17).day)}
private def endedSchedule : Schedule := {scheduled with start := .onPeriodEnd (.found (october 15).day) .yes}
private def funds : DatedEvent := observed "Für genau diese Ausführung erforderlicher Betrag zur Verfügung gestellt" (october 13 38000)
private def provided : Schedule := {scheduled with start := .whenFundsMadeAvailable funds .yes}
private def partOnly : Schedule := {provided with start := .whenFundsMadeAvailable funds .no}
private def earlierFixed : Schedule := {scheduled with start := .atFixedDay (.found (october 8).day)}

theorem fixed_period_and_funding_alternatives_set_only_their_own_execution_anchor :
    (normalOn 9 afterCutoff calendar q).established ∧
    (executionOn 16 afterCutoff calendar q (.found (some correctCutoff)) (.found (some scheduled))).established ∧
    (executionOn 19 afterCutoff calendar q .unknown (.found (some weekendSchedule))).established ∧
    (executionOn 15 afterCutoff calendar q .unknown (.found (some endedSchedule))).established ∧
    (executionOn 13 afterCutoff calendar q .unknown (.found (some provided))).established ∧
    (executionOn 13 afterCutoff calendar q .unknown (.found (some partOnly))).established false ∧
    (executionOn 8 afterCutoff calendar q .unknown (.found (some earlierFixed))).established false ∧
    unresolved (executionOn 16 afterCutoff calendar q (.found none) .unknown) := by decide +kernel

private def otherProviderAgreement := {scheduled with usersOwnProvider := "Nicht für diese Zahlerin handelnde andere Bank"}
private def incompatibleFunds := {funds with event.name := afterCutoff.actual.event.name}
private def aliasedFunding := {provided with start := .whenFundsMadeAvailable incompatibleFunds .yes}
private def aliasedContractDate := {scheduled with agreement.name := afterCutoff.actual.event.name}

theorem correct_parties_and_distinct_event_times_for_the_agreed_anchor :
    (executionOn 16 afterCutoff calendar q (.found none) (.found (some scheduled))).established ∧
    (executionOn 16 afterCutoff calendar q .unknown (.found (some otherProviderAgreement))).established false ∧
    (executionOn 13 afterCutoff calendar q .unknown (.found (some aliasedFunding))).gaps.any (·.evidence == .disputed) ∧
    (executionOn 16 afterCutoff calendar q .unknown (.found (some aliasedContractDate))).gaps.any (·.evidence == .disputed) :=
  by decide +kernel

private def accessOnPlannedDay : Receipt :=
  {afterCutoff with actual := observed "Auftrag geht am vorgesehenen Ausführungstag ein" (october 16 37000)}

theorem same_calendar_day_does_not_establish_receipt_before_scheduled_execution :
    unresolved (executionOn 16 accessOnPlannedDay calendar q .unknown (.found (some scheduled))) ∧
    (executionOn 16 accessOnPlannedDay calendar q .unknown
      (.found (some {scheduled with receivedBeforeAgreedExecutionAtSharedDay := .yes}))).established ∧
    (executionOn 16 accessOnPlannedDay calendar q .unknown
      (.found (some {scheduled with receivedBeforeAgreedExecutionAtSharedDay := .no}))).established false := by decide +kernel

#print axioms same_calendar_day_does_not_establish_receipt_before_scheduled_execution
#print axioms the_cutoff_shifts_only_execution_and_only_after_the_exact_cutoff
#print axioms business_day_fiction_keeps_its_own_institution_dates_and_open_intraday_order
#print axioms fixed_period_and_funding_alternatives_set_only_their_own_execution_anchor
#print axioms correct_parties_and_distinct_event_times_for_the_agreed_anchor


end GermanLegalLean.Verification.IndependentPaymentOrderAccess


namespace GermanLegalLean.Verification.IndependentPaymentOrderRefusalAndRevocation

open GermanLegalLean GermanLegalLean.BGB
open IndependentPaymentOrderAccess (october clock event observed ref context payment order q calendar afterCutoff unresolved)
open PaymentOrderAccess (Receipt Schedule OrderCase)
open PaymentOrderRefusal
open PaymentOrderRevocation
open PaymentServiceAgreements (Fee)
open PaymentServiceScope (PaymentTerms)
open AvoidanceGrounds (Moment)
open Obligations (Datum)

set_option maxRecDepth 13000
set_option maxHeartbeats 70000000

private def laterReceipt := {afterCutoff with actual := observed "Empfang des weitergereichten Auftrags bei der Zahlerinbank" (october 9 58500)}
private def directArrangement : OrdinaryArrangement :=
  ⟨ref,order.id,.directFromPayer,.yes,.found (some laterReceipt),.found none,.found none,.found none⟩
private def revocationTerms : RevocationTerms :=
  ⟨directArrangement,calendar,.found none,.ordinary .yes,.reviewedNone .yes,.yes⟩
private def query (moment : Moment) (ordering : Coincidence := .unknown) : TimeQuestion :=
  ⟨ref,order.id,payment.payer,moment,ordering,.unknown⟩
private def actualEarly : ActualRevocation :=
  ⟨ref,order.id,payment.payer,ref.serviceProvider,observed "Erklärung kommt wirksam an" (october 9 58000),.yes,.unknown⟩

theorem ordinary_cutoff_depends_on_the_legal_receipt_and_its_actual_ordering :
    (revocationTerms.possible q (query (october 9 58000))).established ∧
    (revocationTerms.possible q (query (october 9 59000))).established false ∧
    unresolved (revocationTerms.possible q (query (october 9 58500))) ∧
    (revocationTerms.possible q (query (october 9 58500) .bySameLegalMoment)).established ∧
    (revocationTerms.possible q (query (october 9 58500) .requestAfterAnchor)).established false ∧
    (actualEarly.operates q (query (october 9 58000)) revocationTerms).established ∧
    ({actualEarly with reached.event.established := .no}.operates q (query (october 9 58000)) revocationTerms).established false :=
  by decide +kernel

private def initiator := "Tatsächlich eingebundener Auslösedienst Y"
private def byInitiator : OrderCase := {q with order.route := .throughInitiation initiator .yes}
private def consent : ConsentCutoff :=
  ⟨ref,order.id,payment.payer,initiator,observed "Einwilligung erreicht den Auslösedienst" (october 9 57200),.yes⟩
private def initiated : RevocationTerms := {revocationTerms with standard :=
  {directArrangement with route := .initiationService initiator .yes, consent := .found (some consent)}}
private def afterConsent := query (october 9 58000)
private def assent : PayeeAssent :=
  ⟨ref,order.id,payment.payee,observed "Der Verkäufer stimmt dem späteren Widerruf zu" (october 9 57500),.yes,.unknown⟩
private def lateAgreement : LateAgreement :=
  ⟨ref,order.id,payment.payer,initiator,observed "Individuelle Abrede für den späteren Widerruf" (october 9 57600),.yes,.unknown,.found (some assent),.yes,.unknown,.unknown,.unknown⟩
private def lateInitiated : RevocationTerms := {initiated with lateTerms := .found (some lateAgreement)}
private def debit : DirectDebit := ⟨ref,order.id,.found (october 19).day,.yes⟩
private def viaPayee : OrderCase := {q with order.route := .throughPayee payment.payee}
private def debitTerms : RevocationTerms := {revocationTerms with standard :=
  {directArrangement with route := .byOrThroughPayee payment.payee, debit := .found (some debit)}}

theorem distinct_initiator_and_direct_debit_clocks_with_individual_late_assent :
    (initiated.possible byInitiator (query (october 9 57100))).established ∧
    (initiated.possible byInitiator afterConsent).established false ∧
    (lateInitiated.possible byInitiator afterConsent).established ∧
    ({lateInitiated with lateTerms := .found (some {lateAgreement with assent := .found none})}.possible
      byInitiator afterConsent).established false ∧
    ({lateInitiated with lateTerms := .found (some {lateAgreement with actualRelevantProvider := "Unbeteiligte Bank"})}.possible
      byInitiator afterConsent).established false ∧
    (debitTerms.possible viaPayee (query (october 16 86399))).established ∧
    (debitTerms.possible viaPayee (query (october 17 0))).established false := by decide +kernel

private def systemStop : SystemOrder :=
  ⟨ref,order.id,"Teilnehmersystem K",payment.payer,payment.payee,.found (october 9 58000),.yes⟩
private def irrevocableInSystem : RevocationTerms := {revocationTerms with system := .systemic systemStop}

theorem standalone_system_order_at_the_inclusive_cutoff :
    (irrevocableInSystem.possible q (query (october 9 57999))).established ∧
    (irrevocableInSystem.possible q (query (october 9 58000))).established false ∧
    (irrevocableInSystem.possible q (query (october 9 58001))).established false :=
  by decide +kernel

-- Positive contradiction: one original direct route and another claimed consent route.
theorem claimed_foreign_initiator_keeps_the_conflicting_direct_case_open :
    (q.bound PaymentOrderRevocation.accessSource).established ∧
    (revocationTerms.possible q afterConsent).established ∧
    unresolved (initiated.possible q afterConsent) ∧
    (initiated.possible q afterConsent).gaps.any (·.evidence == .disputed) := by decide +kernel

theorem declaration_at_an_unrelated_bank_cannot_establish_a_direct_revocation :
    ({actualEarly with addressedTo := "Dritte Bank ohne Vertretungsmacht"}.operates
      q (query (october 9 58000)) revocationTerms).established false := by decide +kernel

private def futureDayAgreedLater : Schedule := ⟨ref,order.id,payment.payer,ref.serviceProvider,
  event "Termin erstmals am 12. vereinbart" (october 12 34000),.atFixedDay (.found (october 16).day),.yes,.unknown,.unknown⟩
private def futureTerms : RevocationTerms := {revocationTerms with standard :=
  {directArrangement with schedule := .found (some futureDayAgreedLater)}}

theorem a_later_execution_agreement_does_not_create_a_previous_revocation_window :
    (revocationTerms.possible q (query (october 9 59000))).established false ∧
    (futureTerms.possible q (query (october 9 59000))).established false ∧
    unresolved (futureTerms.possible q (query (october 12 34000))) ∧
    (futureTerms.possible q {(query (october 12 34000)) with schedulingAlreadyInForceAtSharedMark := .yes}).established ∧
    (futureTerms.possible q (query (october 13 59000))).established := by decide +kernel

private def lateDirectDebitAgreement : LateAgreement :=
  {lateAgreement with
    actualRelevantProvider := ref.serviceProvider
    agreed := observed "Sonderabrede über den Lastschriftwiderruf" (october 17 45000)
    completedExecution := .found none}

private def lateDebit (completion : Datum (Option PaymentServiceAgreements.DatedEvent))
    (revocationBeforeCompletionAtSharedMark : Evidence := .unknown) : RevocationTerms :=
  let applicable := {lateDirectDebitAgreement with
    completedExecution := completion
    revocationBeforeCompletionAtSharedMark := revocationBeforeCompletionAtSharedMark}
  {debitTerms with lateTerms := .found (some applicable)}

private def completedPull := observed "Lastschrift ist bereits endgültig vollzogen" (october 19 43200)

theorem late_pull_revocation_distinguishes_outstanding_and_completed_execution :
    ((lateDebit (.found none)).possible viaPayee (query (october 18 45000))).established ∧
    ((lateDebit (.found (some completedPull))).possible viaPayee (query (october 18 45000))).established ∧
    ((lateDebit (.found (some completedPull))).possible viaPayee (query (october 20 45000))).established false ∧
    unresolved ((lateDebit .unknown).possible viaPayee (query (october 20 45000))) ∧
    unresolved ((lateDebit (.found (some completedPull))).possible viaPayee (query (october 19 43200))) ∧
    ((lateDebit (.found (some completedPull)) .yes).possible viaPayee (query (october 19 43200))).established ∧
    ((lateDebit (.found (some completedPull)) .no).possible viaPayee (query (october 19 43200))).established false := by decide +kernel

private def rejected : Refusal :=
  ⟨ref,order.id,"Ablehnung K14",ref.serviceProvider,.execution,observed "Bank verweigert Ausführung" (october 12 30000),.yes,.unknown,.unknown⟩
private def didComply : ExecutionReview := ⟨ref,order.id,.expresslyReviewed ref order.id .yes,.yes,.yes,.no⟩
private def lawfullyRejected : ExecutionReview := {didComply with agreedExecutionConditionsTotal := .no,legallyEstablishedGroundOfLawfulRefusal := .yes}
private def openGround : ExecutionReview := {lawfullyRejected with legallyEstablishedGroundOfLawfulRefusal := .unknown}
private def ordinaryNotice : NoticeRule := .ordinary .yes
private def confidential := Reasons.legallyRestricted "§ 47 GwG, konkretes Offenlegungsverbot" .yes .yes
private def sentNotice : RefusalNotice :=
  ⟨ref,order.id,rejected.id,rejected.provider,payment.payer,observed "Die Bank teilt die Ablehnung mit" (october 12 32000),
    confidential,.yes,.yes,.yes,.yes,.unknown⟩
private def last : NoticeTimeLimit := .derivedFromExecutionPeriod
  ⟨ref,order.id,rejected.id,.found (october 12 33000),.yes⟩
private def toldLate := {sentNotice with reached := observed sentNotice.reached.event.name (october 12 33001)}
private def fee : Fee :=
  ⟨ref,order.id,event "Rahmenabrede enthält angemessenes Nebenentgelt" (october 2),.unknown,.found 100,.found 110,.yes,.yes,.yes⟩

theorem notification_and_the_lawfulness_of_refusal_are_distinct :
    (rejected.noticeOwed q ordinaryNotice).established ∧
    (didComply.forbidden rejected q).established ∧
    (didComply.lawfulExecutionRefusal rejected q).established false ∧
    (lawfullyRejected.forbidden rejected q).established false ∧
    (lawfullyRejected.lawfulExecutionRefusal rejected q).established ∧
    unresolved (openGround.lawfulExecutionRefusal rejected q) ∧
    (rejected.consideredNotReceived lawfullyRejected q .execution675s).established ∧
    (rejected.consideredNotReceived lawfullyRejected q .nonPerformance675y).established ∧
    (rejected.consideredNotReceived lawfullyRejected q .damages675z).established ∧
    (rejected.consideredNotReceived lawfullyRejected q .anotherLegalQuestion).established false ∧
    (rejected.feeOwed lawfullyRejected q fee).2 = some 100 ∧
    (rejected.feeOwed didComply q fee).2 = none := by decide +kernel

private def noTimeLimit := NoticeTimeLimit.noExecutionPeriodApplies order.id .yes
private def initiatorRefusal : Refusal := {rejected with provider := initiator,kind := .paymentInitiation}

theorem prompt_notice_deadline_errors_disclosure_and_initiation_remain_separate :
    (sentNotice.satisfied rejected q ordinaryNotice last).established ∧
    (toldLate.satisfied rejected q ordinaryNotice last).established false ∧
    (toldLate.satisfied rejected q ordinaryNotice noTimeLimit).established ∧
    ({sentNotice with madeImmediatelyAfterRefusal := .no}.satisfied rejected q ordinaryNotice last).established false ∧
    ({sentNotice with reasons := .legallyRestricted "§ 47 GwG" .yes .no}.satisfied rejected q ordinaryNotice last).established false ∧
    ({sentNotice with allPossibleCorrectionOptionsStated := .no}.satisfied rejected q ordinaryNotice last).established false ∧
    (initiatorRefusal.noticeOwed byInitiator ordinaryNotice).established ∧
    (initiatorRefusal.noticeOwed q ordinaryNotice).established false ∧
    (initiatorRefusal.consideredNotReceived lawfullyRejected byInitiator .execution675s).established false ∧
    (initiatorRefusal.feeOwed lawfullyRejected byInitiator fee).2 = none := by decide +kernel

private def collectingBank := "Händlerbank H8"
private def collectingScope : PaymentServiceScope.Reference :=
  ⟨"Inkassovertrag H8",payment.payee,collectingBank,"Eigene Zahlungseinreichung des Händlers"⟩
private def collectingRelationship : PaymentServiceAgreements.Context :=
  let terms : PaymentTerms := ⟨collectingScope,.paymentWithoutCredit,.yes,.yes,.no⟩
  {context with
    role := .payee
    contract := {context.contract with
      ref := collectingScope
      concluded := event "Händler schließt eigenen Inkassovertrag" (october 3)
      basis := .paymentService terms}}
private def collectingRejection : Refusal :=
  {rejected with
    provider := collectingBank
    kind := .payeesProvider collectingRelationship
    refused := observed "Händlerbank verweigert mangels erforderlicher Angaben die Weiterleitung" (october 12 30000)}
private def noticeToMerchant : RefusalNotice :=
  {sentNotice with
    sender := collectingBank
    customer := payment.payee
    reached := observed "Händler erreicht Nachricht zu seinem Einziehungsauftrag" (october 12 32000)
    reasons := .asFarAsPossible .yes}

private def contractLaterThanRefusal :=
  {collectingRelationship with
    contract.concluded := event "Händlervertrag erst nach verweigertem Vorgang" (october 15)}
private def contractAtRefusalMark :=
  {collectingRelationship with
    contract.concluded := event "Händlervertrag bei derselben Uhrzeit wie Einzugsablehnung" (october 12 30000)}

-- BT-Drs. 16/11643, Druck-S. 108, addresses a defective collection order.
theorem notice_to_the_payee_when_its_own_bank_refuses_collection :
    (collectingRejection.noticeOwed viaPayee ordinaryNotice).established ∧
    (noticeToMerchant.satisfied collectingRejection viaPayee ordinaryNotice noTimeLimit).established ∧
    ({noticeToMerchant with customer := payment.payer}.satisfied collectingRejection viaPayee ordinaryNotice noTimeLimit).established false ∧
    (collectingRejection.noticeOwed q ordinaryNotice).established false ∧
    ({collectingRejection with kind := .payeesProvider contractLaterThanRefusal}.noticeOwed viaPayee ordinaryNotice).established false ∧
    unresolved ({collectingRejection with kind := .payeesProvider contractAtRefusalMark}.noticeOwed viaPayee ordinaryNotice) ∧
    ({collectingRejection with kind := .payeesProvider contractAtRefusalMark, refusingProvidersRelationshipInForceAtSharedMark := .yes}.noticeOwed
      viaPayee ordinaryNotice).established ∧
    ({collectingRejection with provider := "Nicht gebundene Bank"}.noticeOwed viaPayee ordinaryNotice).established false ∧
    (didComply.forbidden collectingRejection viaPayee).established false ∧
    (collectingRejection.feeOwed lawfullyRejected viaPayee fee).2 = none := by decide +kernel

private def merchantInstrumentId : PaymentInstrument.InstrumentReference :=
  ⟨collectingScope,"Bis zu 30 Euro begrenztes Verfahren für Einreichungen"⟩
private def merchantInstrument : SmallValuePaymentInstruments.SmallInstrument :=
  ⟨⟨merchantInstrumentId,.paymentProcedure .yes,event "Händler erhält Kleinbetragsverfahren" (october 4),.yes,.yes⟩,
    ⟨.found (some 3000),.found none,.found none,.yes,.no,.no⟩,.yes⟩
private def refusalException : SmallValuePaymentInstruments.Deviation :=
  ⟨merchantInstrumentId,order.id,.refusalNotice,
    event "Der Händler vereinbart Ausnahme bei erkennbarer Nichtausführung" (october 5),
    collectingRejection.refused.event,.yes,.unknown,
    .refusal ⟨merchantInstrumentId,order.id,collectingRejection.refused.event,.yes,.yes⟩,.unknown,.unknown⟩

theorem the_payee_instrument_deviation_is_limited_to_its_own_bank_and_visible_refusal :
    (refusalException.permitted merchantInstrument collectingRelationship .refusalNotice).established ∧
    (collectingRejection.noticeOwed viaPayee (.underSmallInstrument merchantInstrument refusalException)).established false ∧
    unresolved (rejected.noticeOwed q (.underSmallInstrument merchantInstrument refusalException)) := by decide +kernel

private def initiatorScope : PaymentServiceScope.Reference :=
  ⟨"Einzelzahlungsvertrag beim Auslöser",payment.payer,initiator,"Auslösen der konkreten Zahlung W73"⟩
private def ownInitiationRelationship : PaymentServiceAgreements.Context :=
  let terms : PaymentTerms := ⟨initiatorScope,.initiation,.yes,.yes,.no⟩
  {context with
    agreement := .single payment.id .yes
    contract := {context.contract with
      ref := initiatorScope
      concluded := event "Zahlerin beauftragt den Auslösedienst" (october 8 48000)
      basis := .paymentService terms}}
private def tinyInitiatorRefusal : Refusal :=
  {initiatorRefusal with
    id := "Abgelehnter Kleinbetrag am Auslöser"
    refused := observed "Auslösung wird mit sichtbarer Nichtausführung verweigert" (october 12 33700)}
private def initiatorInstrumentId : PaymentInstrument.InstrumentReference :=
  ⟨initiatorScope,"Verfahren für Kleinbeträge beim Auslösedienst"⟩
private def initiatorInstrument : SmallValuePaymentInstruments.SmallInstrument :=
  {merchantInstrument with
    instrument := ⟨initiatorInstrumentId,.paymentProcedure .yes,
      event "Zahlerin nimmt das Kleinbetragsverfahren in Gebrauch" (october 8 49000),.yes,.yes⟩}
private def initiatorException : SmallValuePaymentInstruments.Deviation :=
  {refusalException with
    instrument := initiatorInstrumentId
    agreed := event "Auslösedienst und Zahlerin vereinbaren ausdrücklich Hinweis-Ausnahme" (october 8 50000)
    affected := tinyInitiatorRefusal.refused.event
    basis := .refusal ⟨initiatorInstrumentId,order.id,tinyInitiatorRefusal.refused.event,.yes,.yes⟩}

theorem the_initiator_exception_depends_on_its_own_payment_service_agreement :
    (initiatorException.permitted initiatorInstrument ownInitiationRelationship .refusalNotice).established ∧
    (tinyInitiatorRefusal.noticeOwed byInitiator
      (.underSmallInstrument initiatorInstrument initiatorException (some ownInitiationRelationship))).established false ∧
    unresolved (tinyInitiatorRefusal.noticeOwed byInitiator (.underSmallInstrument initiatorInstrument initiatorException)) ∧
    unresolved (tinyInitiatorRefusal.noticeOwed byInitiator
      (.underSmallInstrument initiatorInstrument initiatorException (some context))) := by decide +kernel

#print axioms the_initiator_exception_depends_on_its_own_payment_service_agreement
#print axioms the_payee_instrument_deviation_is_limited_to_its_own_bank_and_visible_refusal
#print axioms late_pull_revocation_distinguishes_outstanding_and_completed_execution
#print axioms notice_to_the_payee_when_its_own_bank_refuses_collection
#print axioms ordinary_cutoff_depends_on_the_legal_receipt_and_its_actual_ordering
#print axioms distinct_initiator_and_direct_debit_clocks_with_individual_late_assent
#print axioms standalone_system_order_at_the_inclusive_cutoff
#print axioms claimed_foreign_initiator_keeps_the_conflicting_direct_case_open
#print axioms declaration_at_an_unrelated_bank_cannot_establish_a_direct_revocation
#print axioms a_later_execution_agreement_does_not_create_a_previous_revocation_window
#print axioms notification_and_the_lawfulness_of_refusal_are_distinct
#print axioms prompt_notice_deadline_errors_disclosure_and_initiation_remain_separate
end GermanLegalLean.Verification.IndependentPaymentOrderRefusalAndRevocation
