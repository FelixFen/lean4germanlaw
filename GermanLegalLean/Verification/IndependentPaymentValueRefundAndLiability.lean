import GermanLegalLean.Statutes.BGB.PaymentAccountDebitsAndHolds
import GermanLegalLean.Statutes.BGB.PaymentPayerLiability
import GermanLegalLean.Statutes.BGB.PaymentUnauthorizedRefund
import GermanLegalLean.Statutes.BGB.PaymentValueAndAvailability
import GermanLegalLean.Verification.IndependentPaymentExecution

/-! Independent cases based on the preserved BGB, EGBGB and ZAG text.
The proofs distinguish evidential status, actual and legally relevant time,
financial amounts and consequences addressed to each payment service actor. -/

namespace GermanLegalLean.Verification.IndependentValueAndAvailability

open GermanLegalLean GermanLegalLean.BGB
open IndependentPaymentOrderAccess (october q ref payment order observed clock calendar event unresolved)
open IndependentExecutionFixtures
open PaymentValueAndAvailability
open PaymentInformationTerritory (Transaction)
open PaymentServiceAgreements (Account)
open AvoidanceGrounds (Moment)

set_option maxRecDepth 14000
set_option maxHeartbeats 85000000

private def located (g : Transaction := inEeaEuros) : PaymentValueAndAvailability.Context :=
  ⟨payeeContext,
    ⟨payeeContext.contract,payment.id,payeeContext.evaluated,.yes,payeeContext.temporal,
      .transaction {g with scope := payeeRef},.formed⟩,payment.payee,.yes⟩
private def standard := located inEeaEuros
private def law : Terms := .statutory .yes
private def payeesAccount : Account := ⟨payeeRef,"Empfängerkonto 704",[payment.payee],.yes⟩
private def payeeCalendar := {calendar with scope := payeeRef,serviceProvider := recipientBank}
private def received : SettlementReceipt :=
  ⟨payeeRef,payment.id,payment.payee,"Eigenes Verrechnungskonto der N22",.creditedTo payeesAccount,
    observed "Betrag bei eigenem Konto der Empfangsbank eingegangen" (october 9 57400),
    .found 10000,.noneRequired .yes,.yes,.unknown⟩
private def sameDayAvailability : AvailabilityAct :=
  ⟨payment.id,payment.payee,recipientBank,observed "Empfänger kann tatsächlich noch am Freitag verfügen" (october 9 58000),
    .found 10000,.yes,.unknown,.yes⟩
private def slowAvailability : AvailabilityAct :=
  {sameDayAvailability with
    available := observed "Unbegründet erst Montag verfügbar" (october 12 36000)
    withoutCulpableDelay := .no}
private def posted : CreditValue :=
  ⟨payeeRef,payment.id,payeesAccount.id,observed "Konto erst am Montag formal gebucht" (october 12 37000),
    .found (october 9).day,.yes,.unknown⟩
private def thirdExchange := {received with conversion := .onlyBetween (.other "USD" .no) .euro .yes}
private def eeaExchange := {received with conversion := .onlyBetween (.other "NOK" .yes) (.other "SEK" .yes) .yes}

theorem amount_availability_and_later_credit_with_prior_value_date_are_separate :
    (received.availabilityOwed standard law).established ∧
    (eeaExchange.availabilityOwed standard law).established ∧
    (thirdExchange.availabilityOwed standard law).established false ∧
    (sameDayAvailability.promptlyFulfilled received standard law).established ∧
    (slowAvailability.promptlyFulfilled received standard law).established false ∧
    (posted.fulfilled thirdExchange standard law payeeCalendar).established ∧
    ({posted with actualValueDate := .found (october 12).day}.fulfilled received standard law payeeCalendar).established false ∧
    unresolved ({posted with actualValueDate := .unknown}.fulfilled received standard law payeeCalendar) ∧
    ({posted with creditedAccount := "Anderes Konto"}.fulfilled received standard law payeeCalendar).established false ∧
    ({received with amountEnteredThisProviderAccountForThisPayment := .no}.availabilityOwed standard law).established false :=
  by decide +kernel

private def noBeneficiaryAccount := {received with target := .withoutAccount .yes}
private def freedom : Departure :=
  ⟨payeeRef,payment.id,inEeaEuros.component,.beneficiaryWithoutAccount,
    observed "Begrenzte Vereinbarung nur zur Auszahlung ohne Konto" (october 5),.yes,.unknown⟩

theorem the_without_account_variance_needs_its_own_valid_territorial_or_currency_basis :
    (noBeneficiaryAccount.availabilityOwed (located withForeignCurrency) law).established ∧
    (noBeneficiaryAccount.availabilityOwed (located withForeignCurrency) (.assessed freedom)).established false ∧
    (noBeneficiaryAccount.availabilityOwed (located inEeaNorwegianKroner) (.assessed freedom)).established false ∧
    (noBeneficiaryAccount.availabilityOwed (located withForeignProvider) (.assessed freedom)).established ∧
    (noBeneficiaryAccount.availabilityOwed standard (.assessed freedom)).established ∧
    unresolved (noBeneficiaryAccount.availabilityOwed (located withForeignCurrency)
      (.assessed {freedom with component := "Anderer Bestandteil"})) := by decide +kernel

private def deposit : CashDeposit :=
  ⟨payeeRef,payment.id,payment.payer,.yes,payeesAccount,received.received,.found 10000,.yes,.yes,.yes,.unknown⟩
private def immediateValue : CreditValue :=
  {posted with booked := observed "Für diese Bargeldannahme sofort wirksam wertgestellt" (october 9 58100)}
private def ownBusinessDeposit := {deposit with depositorIsConsumerInThisPaymentService := .no}
private def dueMonday (deposit : CashDeposit) (context : PaymentValueAndAvailability.Context) (clock : PaymentOrderAccess.Calendar) :=
  deposit.withBusinessDeadline context law clock (fun t =>
    .check "Ermitteltes Fristende ist am Ende des Geschäftstags Montag"
      (t.tick? == (october 12 86399).tick?))
private def countableMondayAvailability :=
  {slowAvailability with available := observed "Nichtverbrauchergeld am letzten Geschäftstag verfügbar" (october 12 86399)}
private def mondayValue :=
  {posted with actualValueDate := .found (october 12).day}
private def saturdayCalendar : PaymentOrderAccess.Calendar :=
  let saturday : PaymentOrderAccess.BusinessDayFact := ⟨(october 10).day,.yes⟩
  {payeeCalendar with days := saturday :: payeeCalendar.days.filter (·.day != (october 10).day)}

theorem cash_deposit_has_its_own_consumer_clock_and_same_currency_condition :
    (deposit.consumerFulfilled standard law sameDayAvailability immediateValue .yes (.found (october 9).day)).established ∧
    (deposit.consumerFulfilled standard law slowAvailability immediateValue .yes (.found (october 9).day)).established false ∧
    ({deposit with depositedCurrencyMatchesAccountDenomination := .no}.consumerOwed standard law).established false ∧
    ({deposit with depositorIsConsumerInThisPaymentService := .unknown}.consumerOwed standard law |> unresolved) ∧
    (dueMonday ownBusinessDeposit standard payeeCalendar).established ∧
    (ownBusinessDeposit.businessFulfilled standard law payeeCalendar countableMondayAvailability mondayValue).established ∧
    (ownBusinessDeposit.businessFulfilled standard law payeeCalendar countableMondayAvailability
      {mondayValue with actualValueDate := .found (october 13).day}).established false ∧
    (dueMonday ownBusinessDeposit standard saturdayCalendar).established false ∧
    (deposit.consumerOwed (located withForeignCurrency) law).established false ∧
    (deposit.consumerOwed (located withForeignProvider) law).established := by decide +kernel

theorem actual_consumer_value_date_is_required_and_must_meet_its_bound :
    (deposit.consumerFulfilled standard law sameDayAvailability {immediateValue with
      actualValueDate := .found (october 16).day} .yes (.found (october 9).day)).established false ∧
    unresolved (deposit.consumerFulfilled standard law sameDayAvailability
      {immediateValue with actualValueDate := .unknown} .yes (.found (october 9).day)) := by decide +kernel

private def falseEndProvider : PaymentInformationTerritory.ProviderSite :=
  {payeeSite with entity := "Nachweislich fremde EWR-Bank"}
private def wrongTerritory : Transaction :=
  {withForeignCurrency with sites := [payerSite,falseEndProvider,relayInIre]}

theorem a_foreign_end_provider_cannot_support_the_third_currency_inside_exception :
    ((located wrongTerritory).cashRuleExcludedInside).gaps.any (·.evidence == .disputed) ∧
    ((located wrongTerritory).noAccountRuleMayDepart).gaps.any (·.evidence == .disputed) := by decide +kernel

private def priorContractTime : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2017 12 1,0⟩
private def transitionDay (d : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2018 1 d,0⟩
private def evaluatingOldPayment : Moment := transitionDay 20
private def oldPayee (begun : Moment) : PaymentServiceAgreements.Context :=
  {payeeContext with
    evaluated := evaluatingOldPayment
    contract := {payeeContext.contract with
      concluded := event "Zahlungsdienstvertrag entstand vor der Reform" priorContractTime
      asOf := clock evaluatingOldPayment}
    temporal := .underArticle229Section45 (.found priorContractTime) .yes (.thisPayment payment.id (.found begun) .yes)}
private def withVersions (begun : Moment) (forcedCurrent : Bool) : PaymentValueAndAvailability.Context :=
  let old := oldPayee begun
  let version := if forcedCurrent then .directlyAssigned .yes else old.temporal
  {standard with
    userRelationship := old
    locality := {standard.locality with contract := old.contract,asOf := old.evaluated,temporal := version}}
private def historicalReceived (d : Std.Time.Day.Ordinal) := {received with
  received := observed "Empfang dieses Geldbetrags im historischen Prüfbeispiel" (transitionDay d)}

theorem a_locality_assignment_does_not_replace_the_specific_transition :
    ((historicalReceived 12).availabilityOwed (withVersions (transitionDay 12) false) law).established false ∧
    ((historicalReceived 12).availabilityOwed (withVersions (transitionDay 12) true) law).established false ∧
    ((historicalReceived 13).availabilityOwed (withVersions (transitionDay 13) false) law).established := by decide +kernel

#print axioms amount_availability_and_later_credit_with_prior_value_date_are_separate
#print axioms the_without_account_variance_needs_its_own_valid_territorial_or_currency_basis
#print axioms cash_deposit_has_its_own_consumer_clock_and_same_currency_condition
#print axioms actual_consumer_value_date_is_required_and_must_meet_its_bound
#print axioms a_foreign_end_provider_cannot_support_the_third_currency_inside_exception
#print axioms a_locality_assignment_does_not_replace_the_specific_transition

end GermanLegalLean.Verification.IndependentValueAndAvailability

namespace GermanLegalLean.Verification.IndependentDebitAndHolds

open GermanLegalLean GermanLegalLean.BGB
open IndependentPaymentOrderAccess (october q ref payment order observed calendar event unresolved context)
open IndependentExecutionFixtures (legalAccess byPayee)
open PaymentAccountDebitsAndHolds
open PaymentServiceAgreements (Account)

set_option maxRecDepth 14000
set_option maxHeartbeats 85000000

private def payersAccount : Account := ⟨ref,"Eigenes Zahlungskonto 72",[payment.payer],.yes⟩
private def debit : Debit :=
  ⟨ref,order.id,payment.id,payersAccount,observed "Belastung des richtigen Zahlungskontos" (october 9 57400),
    .found (october 9 57400),.yes,.unknown⟩
private def priorDebit := {debit with actuallyDebited := observed "Vor Bankzugang gebuchter Abfluss" (october 9 57000)}
private def correctReceived : ReceiptAtDebit := .received legalAccess calendar .unknown
private def sameMarkDebit := {debit with actuallyDebited := observed debit.actuallyDebited.event.name (october 9 57300)}
private def aliasesReceipt := {debit with actuallyDebited.event.name := legalAccess.actual.event.name}

theorem debit_date_and_required_order_receipt_do_not_collapse :
    (debit.valueDatePermissible q).established ∧
    ({debit with valueForInterest := .found (october 9 57399)}.valueDatePermissible q).established false ∧
    (debit.permissibleTiming q correctReceived).established ∧
    (priorDebit.valueDatePermissible q).established ∧
    (priorDebit.premature q correctReceived).established ∧
    ({debit with valueForInterest := .unknown}.permissibleTiming q correctReceived).established ∧
    unresolved (sameMarkDebit.permissibleTiming q correctReceived) ∧
    (sameMarkDebit.permissibleTiming q (.received legalAccess calendar .yes)).established ∧
    (aliasesReceipt.permissibleTiming q correctReceived).gaps.any (·.evidence == .disputed) := by decide +kernel

private def card : PaymentInstrument.Instrument :=
  ⟨⟨ref,"Tatsächlich vereinbarte Zahlungskarte 17"⟩,.personalizedInstrument .yes,event "Karte wird vertraglich vereinbart" (october 4),.yes,.yes⟩
private def hotelCard : CardContext :=
  ⟨context,payment.id,payment.payer,payment.payee,card,payersAccount,
    observed "Hotel löst konkrete kartengebundene Zahlung aus" (october 8 60000),.yes,.byOrThroughPayee payment.payee .yes,.unknown,.unknown⟩
private def held : HeldAmount :=
  ⟨ref,payment.id,payersAccount.id,ref.serviceProvider,
    observed "Verfügbarer Geldbetrag für diese konkrete Karte gesperrt" (october 9 55500),.found 30000,.yes,.unknown,.no⟩
private def agreedHold : AmountConsent :=
  ⟨ref,payment.id,payersAccount.id,payment.payer,observed "Zahler stimmt der genauen Sperrsumme zu" (october 8 60500),
    .found 30000,.yes,.yes,.unknown⟩

theorem a_card_hold_depends_on_an_effective_exact_amount_authorization_and_route :
    (held.entitled hotelCard agreedHold).established ∧
    ({held with amountMinorUnits := .found 30001}.entitled hotelCard agreedHold).established false ∧
    (held.entitled hotelCard {agreedHold with agreed := observed agreedHold.agreed.event.name (october 9 55600)}).established false ∧
    (held.entitled {hotelCard with route := .otherwise .yes} agreedHold).established false ∧
    ({held with merelyBasedOnCoverageConfirmation := .yes}.entitled hotelCard agreedHold).established false ∧
    (held.entitled hotelCard {agreedHold with explicitlyAndEffectivelyConsentsToHold := .no}).established false ∧
    unresolved ({held with amountMinorUnits := .found 30001}.entitled hotelCard
      {agreedHold with amountCanBeComparedInSameAccountCurrency := .unknown}) := by decide +kernel

private def exactNotice : ExactPaymentNotice :=
  ⟨ref,payment.id,ref.serviceProvider,observed "Zahlerbank erfährt früher die endgültigen 237 Euro" (october 9 56000),.found 23700,.yes⟩
private def actualOrder : MatchingOrderReceipt := ⟨byPayee,legalAccess,calendar,.yes⟩
private def onlyAmount : Triggers := ⟨.found (some exactNotice),.found none⟩
private def onlyOrder : Triggers := ⟨.unknown,.found (some actualOrder)⟩
private def both : Triggers := ⟨.found (some exactNotice),.found (some actualOrder)⟩
private def release : ReleaseAct :=
  ⟨ref,payment.id,held.held.event.name,observed "Reservierung wird ohne schuldhaftes Zögern abgerechnet" (october 9 57500),
    .found 6300,.found 23700,.yes,.yes,.yes,.yes,.unknown⟩

private def estimated : ExactPaymentNotice := {exactNotice with noticeLegallyOfFinalExactAmountOfThisPayment := .no}
private def toldAnotherBank : ExactPaymentNotice := {exactNotice with payerProvider := "Unbeteiligtes Institut"}
private def onlyEstimate : Triggers := ⟨.found (some estimated),.found none⟩
private def onlyWrongBank : Triggers := ⟨.found (some toldAnotherBank),.found none⟩

theorem each_matched_release_trigger_and_the_remaining_balance_have_separate_evidence :
    (held.releaseOwed hotelCard onlyAmount).established ∧
    (held.releaseOwed hotelCard onlyOrder).established ∧
    (release.fulfilled held hotelCard both).established ∧
    (release.fulfilled held hotelCard onlyEstimate).established false ∧
    (held.releaseOwed hotelCard onlyWrongBank).established false ∧
    ({release with amountReleasedMinorUnits := .found 6299}.fulfilled held hotelCard both).established false ∧
    unresolved ({release with genuinelyPromptFromEachApplicableTrigger := .unknown}.fulfilled held hotelCard both) := by decide +kernel

private def january : Std.Time.PlainDate := Std.Time.PlainDate.ofYearMonthDayClip 2018 1 13
private def olderDay (d : Std.Time.Day.Ordinal) : AvoidanceGrounds.Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2017 12 d,0⟩
private def afterReform (second : Fin 86400) : AvoidanceGrounds.Moment := ⟨january,second⟩
private def savedFramework : PaymentServiceAgreements.Context :=
  let evaluation := (⟨Std.Time.PlainDate.ofYearMonthDayClip 2018 1 20,0⟩ : AvoidanceGrounds.Moment)
  {context with
    evaluated := evaluation
    temporal := .underArticle229Section45 (.found (olderDay 1)) .yes
      (.thisPayment payment.id (.found (afterReform 55200)) .yes)
    contract := {context.contract with
      concluded := event "Vor der Reform entstandener Kartenrahmen" (olderDay 1)
      asOf := IndependentPaymentOrderAccess.clock evaluation}}
private def continuingCard := {card with agreement := event "Wirksam vereinbarte ältere Karte" (olderDay 4)}
private def newHoldCase : CardContext :=
  {hotelCard with
    relationship := savedFramework
    card := continuingCard
    initiated := observed "Kartengebundener Vorgang beginnt am neuen Stichtag" (afterReform 55200)}
private def newHold :=
  {held with held := observed "Konkret abgegrenzter neuer Sperrvorgang" (afterReform 55600)}
private def newHoldConsent :=
  {agreedHold with agreed := observed "Neue konkrete Bewilligung des exakten Sperrbetrags" (afterReform 55500)}

theorem later_payment_uses_the_documented_continuing_card_agreement :
    (savedFramework.temporal.current payment.id savedFramework.evaluated holdSource).established ∧
    (newHold.entitled newHoldCase newHoldConsent).established := by decide +kernel

#print axioms later_payment_uses_the_documented_continuing_card_agreement
#print axioms debit_date_and_required_order_receipt_do_not_collapse
#print axioms a_card_hold_depends_on_an_effective_exact_amount_authorization_and_route
#print axioms each_matched_release_trigger_and_the_remaining_balance_have_separate_evidence

end GermanLegalLean.Verification.IndependentDebitAndHolds

namespace GermanLegalLean.Verification.IndependentUnauthorizedRefund

open GermanLegalLean GermanLegalLean.BGB
open IndependentPaymentOrderAccess (october q ref payment order observed clock event calendar context unresolved)
open PaymentUnauthorizedRefund
open PaymentServiceAgreements (Account)
open AvoidanceGrounds (Moment)

set_option maxRecDepth 15000
set_option maxHeartbeats 85000000

private def actuallyPaid := observed "Tatsächliche Ausführung der konkreten nicht autorisierten Zahlung" (october 9 59000)
private def paidSubject : PaymentAuthorization.Subject :=
  ⟨ref,{payment with movementOccurred := .yes},order,.found (some actuallyPaid.event),.found none,.yes,.unknown⟩
def noAuthorization : PaymentUnauthorizedRefund.Case :=
  ⟨context,paidSubject,actuallyPaid,.identifiedLack .yes,.found 3000,.yes⟩
def applies : Rules := .statutory .yes
def actualBank : ServicingReview := ⟨ref,payment.id,ref.serviceProvider,.yes⟩
def preserved : ClaimScope := ⟨payment.id,.yes⟩

private def account : Account := ⟨ref,"Zahlungskonto der Zahlerin 72",[payment.payer],.yes⟩
private def eventualDebit : AffectedDebit :=
  ⟨ref,payment.id,account,observed "Tatsächliche Lastbuchung dieses Zahlungsvorgangs" (october 9 59500),
    .found (october 9 59500),.yes⟩
private def earlyEntry : AffectedDebit :=
  {eventualDebit with
    debit := observed "Konto wird bei Auslösung vor Weitergabe tatsächlich belastet" (october 9 58500)
    interestDateWithoutTheSpecificDebit := .found (october 9 58500)}
private def correction : RestoringEntry :=
  ⟨ref,payment.id,account.id,observed "Kontoberichtigung behält eine zwischenliegende zulässige Gutschrift bei" (october 12 63500),
    .found (october 9 59500),.yes,.unknown,.yes⟩

theorem no_expense_reimbursement_refund_and_account_correction_are_distinct :
    (noAuthorization.expensesBarred applies).established ∧
    (noAuthorization.refundEntitlement applies actualBank preserved).established ∧
    (noAuthorization.restorationEntitlement applies actualBank preserved (.found (some eventualDebit))).established ∧
    (noAuthorization.restorationEntitlement applies actualBank preserved (.found none)).established false ∧
    unresolved (noAuthorization.restorationEntitlement applies actualBank preserved .unknown) ∧
    unresolved ({noAuthorization with legalReview := .unknown}.refundEntitlement applies actualBank preserved) ∧
    unresolved (noAuthorization.refundEntitlement applies actualBank ⟨payment.id,.unknown⟩) ∧
    (correction.fulfilled eventualDebit noAuthorization actualBank).established ∧
    ({correction with counterfactualAccountPositionExactlyRestored := .no}.fulfilled eventualDebit noAuthorization actualBank).established false ∧
    ({correction with valueActuallyUsed := .found (october 12 63500)}.fulfilled eventualDebit noAuthorization actualBank).established false :=
  by decide +kernel

theorem restoration_covers_the_early_debit_assigned_to_the_later_payment :
    (noAuthorization.refundEntitlement applies actualBank preserved).established ∧
    (noAuthorization.restorationEntitlement applies actualBank preserved (.found (some earlyEntry))).established :=
  by decide +kernel

private def artificiallyLateValue := {eventualDebit with interestDateWithoutTheSpecificDebit := .found (october 20 30000)}
private def appliedArtificialDate := {correction with valueActuallyUsed := .found (october 20 30000)}

theorem a_late_proposed_value_date_conflicts_with_the_actual_debit_date :
    (appliedArtificialDate.fulfilled artificiallyLateValue noAuthorization actualBank).gaps.any
      (·.evidence == .disputed) := by decide +kernel

private def firstKnowledge : Awareness :=
  ⟨ref,payment.id,ref.serviceProvider,observed "Zahlerbank erfährt am Samstag von der fehlenden Autorisierung" (october 10 61700),
    .independentlyLearned,.yes,.unknown⟩
private def laterNotice : Awareness :=
  ⟨ref,payment.id,ref.serviceProvider,observed "Kundin meldet dieselbe Zahlung erst am Dienstag" (october 13 36000),
    .notification,.yes,.unknown⟩
private def bothAwareness : AwarenessFile := ⟨.found (some laterNotice),.found (some firstKnowledge),.yes⟩
private def noReport : ReviewFile := .noQualifyingReport .yes
private def due (situ : PaymentUnauthorizedRefund.Case) (evidence : AwarenessFile) (file : ReviewFile)
    (day : Std.Time.Day.Ordinal) : Guard :=
  situ.withStandardDeadline applies actualBank preserved evidence calendar file (fun t =>
    .check "Maßgebliche Höchstfrist läuft bis zum Ende genau dieses Geschäftstags" (t.tick? == (october day 86399).tick?))

private def repaid : ActualRefund :=
  ⟨ref,payment.id,ref.serviceProvider,payment.payer,observed "Zahlerbank erstattet noch am maßgeblichen Geschäftstag" (october 12 63000),
    .found 3000,.yes,.yes,.yes,.unknown⟩
private def afterDue := {repaid with refunded := observed "Erstattung erst nach dem Ablauf der objektiven Höchstfrist" (october 13 0)}

theorem first_bank_knowledge_sets_a_hard_end_independently_of_unjustified_delay :
    (due noAuthorization bothAwareness noReport 12).established ∧
    (due noAuthorization bothAwareness noReport 14).established false ∧
    (due noAuthorization ⟨.found (some laterNotice),.found none,.yes⟩ noReport 14).established ∧
    (repaid.ordinaryTimely noAuthorization applies actualBank preserved bothAwareness calendar noReport).established ∧
    ({repaid with paidWithoutCulpableDelay := .no}.ordinaryTimely
      noAuthorization applies actualBank preserved bothAwareness calendar noReport).established false ∧
    (afterDue.ordinaryTimely noAuthorization applies actualBank preserved bothAwareness calendar noReport).established false ∧
    (correction.ordinaryTimely eventualDebit noAuthorization applies actualBank preserved bothAwareness calendar noReport).established :=
  by decide +kernel

private def suspicion : FraudSuspicion :=
  ⟨ref,payment.id,ref.serviceProvider,payment.payer,"Für diese Fälle zuständige Behörde",
    observed "Berechtigte Gründe zur Zahlerin wurden der Behörde schriftlich mitgeteilt" (october 12 63500),
    .yes,.yes,.unknown⟩
private def tooLate := {suspicion with submitted := observed "Behördenmitteilung erst nach der Höchstfrist" (october 13 0)}
private def orally := {suspicion with groundsWereActuallyCommunicatedInWritingToCompetentAuthority := .no}
private def anotherSuspect := {suspicion with suspiciousPayer := "Nur Verdacht gegen anderen Empfänger"}
private def disproved : SuspicionFinding :=
  ⟨ref,payment.id,suspicion.submitted.event.name,observed "Gezielte Prüfung abgeschlossen, Verdacht ausgeräumt" (october 13 43000),
    .yes,.yes,.unknown⟩

theorem a_timely_written_payer_fraud_report_changes_the_clock_but_not_an_unverified_dossier :
    (due noAuthorization bothAwareness (.report suspicion) 12).established false ∧
    (due noAuthorization bothAwareness (.report tooLate) 12).established ∧
    (due noAuthorization bothAwareness (.report orally) 12).established ∧
    (due noAuthorization bothAwareness (.report anotherSuspect) 12).established ∧
    (noAuthorization.promptReviewOwed applies actualBank preserved bothAwareness calendar suspicion).established ∧
    (noAuthorization.promptReviewOwed applies actualBank preserved bothAwareness calendar tooLate).established false ∧
    (disproved.performanceOwedAfterReview noAuthorization applies actualBank preserved bothAwareness calendar suspicion).established ∧
    unresolved ({disproved with suspicionNotConfirmed := .unknown}.performanceOwedAfterReview
      noAuthorization applies actualBank preserved bothAwareness calendar suspicion) := by decide +kernel

private def initiator := "Vertraglicher Auslösedienst Y17"
private def initiated : PaymentUnauthorizedRefund.Case :=
  {noAuthorization with subject.order.route := .throughInitiation initiator .yes}
private def onlyInitiatorInformed :=
  {laterNotice with provider := initiator}
private def initiatorFile : AwarenessFile := ⟨.found (some onlyInitiatorInformed),.found none,.yes⟩

theorem a_pisp_does_not_replace_the_account_servicing_provider_in_refund_or_its_clock :
    (initiated.refundEntitlement applies actualBank preserved).established ∧
    (initiated.refundEntitlement applies {actualBank with namedDebtor := initiator} preserved).established false ∧
    unresolved (initiated.refundEntitlement applies {actualBank with accountServicingProviderForThePayer := .unknown} preserved) ∧
    unresolved (due initiated initiatorFile noReport 14) ∧
    (due initiated bothAwareness noReport 12).established := by decide +kernel

private def dateInJanuary (d : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2018 1 d,0⟩
def old (d : Std.Time.Day.Ordinal) : PaymentUnauthorizedRefund.Case :=
  let prior := (⟨Std.Time.PlainDate.ofYearMonthDayClip 2017 12 1,0⟩ : Moment)
  let when := dateInJanuary d
  let evaluation := dateInJanuary 20
  let effective : PaymentServiceAgreements.Context := {context with
    evaluated := evaluation
    contract := {context.contract with concluded := event "Alter Zahlungsdiensterahmen" prior,asOf := clock evaluation}
    temporal := .underArticle229Section45 (.found prior) .yes (.thisPayment payment.id (.found when) .yes)}
  let executedAt := observed "Altvertrag mit später eingeleitetem Einzelvorgang" ⟨when.day,61000⟩
  let issuedAt := event "Der konkret einschlägige Auftrag des Altvertrags" ⟨when.day,60000⟩
  {noAuthorization with
    relationship := effective
    subject := {paidSubject with executed := .found (some executedAt.event),order.issued := issuedAt}
    executed := executedAt}

theorem the_transaction_regime_is_retained_for_payments_in_older_frameworks :
    ((old 12).refundEntitlement applies actualBank preserved).established false ∧
    ((old 13).refundEntitlement applies actualBank preserved).established := by decide +kernel

private def reimbursedAfterReview :=
  {repaid with refunded := observed "Erstattung nach unverzüglicher Klärung" (october 13 43100)}
private def correctedAfterReview :=
  {correction with correction := observed "Kontostand nach Ende derselben Prüfung rechtzeitig berichtigt" (october 13 43100)}

theorem after_a_cleared_suspicion_actual_refund_and_restoration_have_their_own_clock :
    (disproved.reviewFulfilled noAuthorization applies actualBank preserved bothAwareness calendar suspicion).established ∧
    (reimbursedAfterReview.timelyAfterReview noAuthorization applies actualBank preserved bothAwareness calendar suspicion disproved).established ∧
    (correctedAfterReview.timelyAfterReview eventualDebit noAuthorization applies actualBank preserved bothAwareness calendar
      suspicion disproved).established ∧
    ({reimbursedAfterReview with paidWithoutCulpableDelay := .no}.timelyAfterReview
      noAuthorization applies actualBank preserved bothAwareness calendar suspicion disproved).established false ∧
    (repaid.timelyAfterReview noAuthorization applies actualBank preserved bothAwareness calendar suspicion disproved).established false :=
  by decide +kernel

theorem a_documented_payment_and_explicitly_denied_execution_are_disputed :
    (({noAuthorization with subject.executed := .found none} :
      PaymentUnauthorizedRefund.Case).refundEntitlement applies actualBank preserved).gaps.any
      (·.evidence == .disputed) := by decide +kernel

#print axioms a_documented_payment_and_explicitly_denied_execution_are_disputed
#print axioms after_a_cleared_suspicion_actual_refund_and_restoration_have_their_own_clock
#print axioms no_expense_reimbursement_refund_and_account_correction_are_distinct
#print axioms restoration_covers_the_early_debit_assigned_to_the_later_payment
#print axioms a_late_proposed_value_date_conflicts_with_the_actual_debit_date
#print axioms first_bank_knowledge_sets_a_hard_end_independently_of_unjustified_delay
#print axioms a_timely_written_payer_fraud_report_changes_the_clock_but_not_an_unverified_dossier
#print axioms a_pisp_does_not_replace_the_account_servicing_provider_in_refund_or_its_clock
#print axioms the_transaction_regime_is_retained_for_payments_in_older_frameworks

end GermanLegalLean.Verification.IndependentUnauthorizedRefund

namespace GermanLegalLean.Verification.IndependentPayerLiability

open GermanLegalLean GermanLegalLean.BGB
open IndependentPaymentOrderAccess (october q ref payment order observed clock event calendar context unresolved)
open IndependentUnauthorizedRefund (noAuthorization applies old)
open PaymentPayerLiability
open PaymentInstrument (Instrument)

set_option maxRecDepth 16000
set_option maxHeartbeats 95000000

private def loss : Damage :=
  ⟨ref,payment.id,ref.serviceProvider,"Eigenständiger ersatzfähiger Bankverlust",
    observed "Zahlerbank erleidet tatsächlich Verlust aus der unautorisierten Übermittlung" (october 12 60000),
    .found 11000,.yes,.unknown⟩
private def card : Instrument :=
  ⟨⟨ref,"Tatsächlich vereinbarte und hier genutzte Zahlungskarte"⟩,.personalizedInstrument .yes,
    event "Verwendung der betroffenen Karte vereinbart" (october 4),.yes,.yes⟩
private def theft := event "Konkreter Diebstahl des betroffenen Instruments" (october 8 56000)
private def use : InstrumentUse :=
  ⟨ref,payment.id,card,"Vorfall 0303 bei genau dieser Karte",.stolen,theft,
    event "Unberechtigter benutzt die konkrete Karte" (october 9 57500),.yes,.unknown,.unknown,.unknown⟩
private def noFraud : FraudAssessment := ⟨ref,payment.id,payment.payer,loss.id,.found none,.no⟩
private def reviewedDemand : DemandReview := ⟨ref,payment.id,ref.serviceProvider,.no⟩
private def ordinary : Assessment :=
  ⟨applies,.found (some use),.found none,.found none,noFraud,.found none,reviewedDemand,.found none,.found none,.found none⟩

private def limited (a : Assessment) (d : Damage) (expected : Nat) : Guard :=
  a.withLimitedAmount noAuthorization d (fun due => .check "Begrenzte Haftung beträgt genau den bezeichneten Eurocentbetrag" (due == expected))
private def full (a : Assessment) (d : Damage) (expected : Nat) : Guard :=
  a.withFullAmount noAuthorization d (fun due => .check "Volle Haftung beträgt genau den bezeichneten Eurocentbetrag" (due == expected))

private def invisible : Detectability := ⟨payment.id,card.ref,use.incident,.yes⟩
private def agency : ProviderLossCause :=
  ⟨payment.id,card.ref,use.incident,"Beauftragte Auslagerungsstelle dieses Instituts",ref.serviceProvider,.outsourcingEntity,.yes,.yes⟩
private def withLoss (amount : Nat) := {loss with euroCents := .found amount}

theorem limited_amount_and_both_exceptions_have_independent_supported_cases :
    (limited ordinary (withLoss 4999) 4999).established ∧
    (limited ordinary (withLoss 5000) 5000).established ∧
    (limited ordinary (withLoss 5001) 5000).established ∧
    (limited ordinary (withLoss 0) 0).established false ∧
    (limited {ordinary with detectable := .found (some invisible)} loss 5000).established false ∧
    (limited {ordinary with providerLoss := .found (some agency)} loss 5000).established false ∧
    unresolved (limited {ordinary with detectable := .unknown} loss 5000) ∧
    (limited {ordinary with rules := .statutory .no} loss 5000).established false := by decide +kernel

private def cardReceived : PaymentUserInstrumentDuties.Receipt :=
  ⟨card.ref,payment.payer,event "Persönlich zugeordnetes Instrument trifft bei der Zahlerin ein" (october 5),.yes,.unknown,.unknown⟩
private def breachedDuty : Breach :=
  ⟨ref,payment.id,loss.id,payment.payer,card,.securityOfInstrument cardReceived,
    event "Nachgewiesen grob fahrlässige kausale Verletzung der Schutzpflicht" (october 7 56000),
    .yes,.yes,.grosslyNegligent,.unknown,.unknown⟩
private def heightened := {ordinary with breached := .found (some breachedDuty)}
private def noCausation := {breachedDuty with causedTheConcreteDamage := .no}
private def illegalCondition : PaymentUserInstrumentDuties.Condition :=
  ⟨card.ref,"AGB Nr.4","Konkret geprüfte unverhältnismäßige Auflage",
    event "Angegriffene Nutzungsbedingung vereinbart" (october 7 35000),.yes,.yes,.no,.yes⟩
private def wrongDuty := {breachedDuty with applicableRule := .agreedInstrumentCondition illegalCondition .unknown}
private def deceit :=
  {noFraud with
    conduct := .found (some (observed "Zahlerin wirkt erst nach Ausführung in betrügerischer Absicht zusammen" (october 14 55000)))
    fraudulentIntentPertainsToThisPaymentAndDamage := .yes}
private def fraudAfterPayment :=
  {ordinary with fraud := deceit,detectable := .found (some invisible)}

theorem gross_causal_breach_and_later_fraud_support_actual_full_damage_without_duplicating_the_limited_amount :
    (full heightened loss 11000).established ∧
    (limited heightened loss 5000).established false ∧
    (full {ordinary with breached := .found (some noCausation)} loss 11000).established false ∧
    (full {ordinary with breached := .found (some wrongDuty)} loss 11000).established false ∧
    (full {ordinary with breached := .found (some {breachedDuty with fault := .ordinary})} loss 11000).established false ∧
    (full fraudAfterPayment loss 11000).established := by decide +kernel

private def twoFactors : Method :=
  ⟨ref,payment.id,"Rechtlich unabhängiges Zwei-Kategorien-Verfahren",[.knowledge,.possession],.yes,.yes,.yes⟩
private def refuses : NoAcceptance :=
  ⟨ref,payment.id,.payee,payment.payee,observed "Händler lehnt dieses richtig zugeordnete starke Verfahren ab" (october 9 58000),
    twoFactors,.yes,.unknown⟩
private def withNoAcceptance := {heightened with failureToAccept := .found (some refuses)}
private def noDemand := {heightened with didNotRequire.noStrongProcedureWasRequiredForThisPayment := .yes}
private def repeatedKnowledge := {twoFactors with factors := [.knowledge,.knowledge]}
private def noProperOffer := {refuses with method := repeatedKnowledge}
private def recourse : Recourse :=
  ⟨ref,payment.id,ref.serviceProvider,payment.payee,loss.id,.found 6500,.yes,.yes⟩
private def balance (r : Recourse) (a : Assessment) (d : Damage) (expected : Nat) : Guard :=
  r.withAmount noAuthorization a d (fun due => .check "Kausal verursachter Restschaden beträgt genau den bezeichneten Eurocentbetrag" (due == expected))

theorem strong_authentication_separates_demand_acceptance_fraud_and_recourse :
    (twoFactors.strong noAuthorization).established ∧
    (repeatedKnowledge.strong noAuthorization).established false ∧
    (full noDemand loss 11000).established false ∧
    (full withNoAcceptance loss 11000).established false ∧
    (full {heightened with failureToAccept := .found (some noProperOffer)} loss 11000).established ∧
    (full {noDemand with fraud := deceit} loss 11000).established ∧
    (balance recourse withNoAcceptance loss 6500).established ∧
    (balance recourse noDemand loss 6500).established false ∧
    (balance {recourse with allegedDebtor := "Andere Stelle"} withNoAcceptance loss 6500).established false ∧
    (balance {recourse with amountCausedByNonAcceptanceEuroCents := .found 11001} withNoAcceptance loss 11001).established false := by decide +kernel

private def confoundedFailure : NoAcceptance :=
  {refuses with recorded := observed loss.incurred.event.name (october 9 58000)}
private def confoundedRecourse := {withNoAcceptance with failureToAccept := .found (some confoundedFailure)}

theorem same_identity_with_different_times_cannot_confirm_authentication_recourse :
    (balance recourse confoundedRecourse loss 6500).gaps.any (·.evidence == .disputed) := by decide +kernel

private def settledIncident : PaymentUserInstrumentDuties.Incident :=
  ⟨card.ref,use.incident,.stolen,.found theft,.found (some (event "Zahlerin bemerkt Diebstahl am Folgetag" (october 9 55400))),
    .yes,.unknown,.unknown,.unknown⟩
private def affirmedNotice : PaymentUserInstrumentDuties.LossNotice :=
  ⟨card.ref,use.incident,payment.payer,ref.serviceProvider,
    event "Verlustanzeige erreicht ihre konkrete Bank" (october 9 56000),.provider,.yes,.unknown,.yes,.unknown,.unknown⟩
private def protectionFromReport : ReportProtection := ⟨affirmedNotice,settledIncident,.unknown,.unknown⟩
private def reported := {heightened with report := .found (some protectionFromReport)}
private def afterUseNotice :=
  {affirmedNotice with reached := event affirmedNotice.reached.name (october 9 58000)}
private def sameMarkNotice :=
  {affirmedNotice with reached := event affirmedNotice.reached.name (october 9 57500)}
private def reportedWith (n : PaymentUserInstrumentDuties.LossNotice) : Assessment :=
  {reported with report := .found (some {protectionFromReport with notice := n})}

theorem report_protection_follows_the_time_of_use_and_fraud_is_a_separate_exception :
    (full reported loss 11000).established false ∧
    (full (reportedWith afterUseNotice) loss 11000).established ∧
    unresolved (full (reportedWith sameMarkNotice) loss 11000) ∧
    (full {reported with fraud := deceit} loss 11000).established := by decide +kernel

private def contradictoryUse :=
  {use with incidentOccurred := event theft.name (october 9 57000)}
private def contradictorySameIncident : Assessment :=
  {reported with misuse := .found (some contradictoryUse)}

theorem an_apparently_pre_loss_report_is_open_for_conflicting_dates_of_the_same_incident :
    (contradictorySameIncident.protectionAfterReport noAuthorization loss).gaps.any (·.evidence == .disputed) ∧
    unresolved (full contradictorySameIncident loss 11000) := by decide +kernel

private def actualIssuer : PaymentInstrumentIssuerDuties.Issuance :=
  ⟨card.ref,ref.serviceProvider,event "Bank hat dieses Instrument ausgegeben" (october 5),.yes,.unknown⟩
private def reportingUnreachable : PaymentInstrumentIssuerDuties.Channels :=
  ⟨card.ref,event "Meldekanal bei Verlustkenntnis außer Betrieb" (october 9 55500),.no,.yes,.yes⟩
private def earlierMaterialOutage : ProviderMeansReview :=
  ⟨card.ref,actualIssuer,reportingUnreachable,.reviewedNoEffectiveDeparture .yes,.yes⟩
private def atUseOutage := {earlierMaterialOutage with available.assessed.atTime := use.used.atTime}

theorem earlier_relevant_reporting_outage_displaces_only_the_limited_liability_path :
    (limited {ordinary with missingMeans := .found (some earlierMaterialOutage)} loss 5000).established false ∧
    (limited {ordinary with missingMeans := .found (some atUseOutage)} loss 5000).established false ∧
    (full {heightened with missingMeans := .found (some atUseOutage)} loss 11000).established := by decide +kernel

private def oldInstrument :=
  {card with agreement := event "Ältere wirksame Kartenabrede" ⟨Std.Time.PlainDate.ofYearMonthDayClip 2017 12 4,0⟩}
private def newerPayment := old 13
private def firstApplicableDay (second : Fin 86400) : AvoidanceGrounds.Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2018 1 13,second⟩
private def newerUse := {use with
  instrument := oldInstrument
  incidentOccurred := event "Eintritt des konkret abgegrenzten Kartenverlusts" (firstApplicableDay 59990)
  used := event "Kartenmissbrauch im aktuellen Zahlungsrecht" (firstApplicableDay 60500)}
private def newLoss :=
  {loss with
    incurred := observed "Schaden aus dem nach dem Stichtag abgewickelten Vorgang" (firstApplicableDay 61500)}
private def cappedWithContinuingInstrument := {ordinary with misuse := .found (some newerUse)}

theorem the_current_individual_payment_can_use_the_documented_continuing_instrument_agreement :
    (newLoss.linked newerPayment limitSource).established ∧
    (cappedWithContinuingInstrument.withLimitedAmount newerPayment newLoss (fun amount =>
      .check "Maßgeblicher Höchstbetrag bei neuem Zahlungsvorgang" (amount == 5000))).established := by decide +kernel

#print axioms the_current_individual_payment_can_use_the_documented_continuing_instrument_agreement
#print axioms limited_amount_and_both_exceptions_have_independent_supported_cases
#print axioms gross_causal_breach_and_later_fraud_support_actual_full_damage_without_duplicating_the_limited_amount
#print axioms strong_authentication_separates_demand_acceptance_fraud_and_recourse
#print axioms same_identity_with_different_times_cannot_confirm_authentication_recourse
#print axioms report_protection_follows_the_time_of_use_and_fraud_is_a_separate_exception
#print axioms an_apparently_pre_loss_report_is_open_for_conflicting_dates_of_the_same_incident
#print axioms earlier_relevant_reporting_outage_displaces_only_the_limited_liability_path

end GermanLegalLean.Verification.IndependentPayerLiability
