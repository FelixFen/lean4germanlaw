import GermanLegalLean.Statutes.BGB.PaymentAuthorizationProof
import GermanLegalLean.Statutes.BGB.PaymentAuthorizedRefundHandling
import GermanLegalLean.Verification.IndependentPaymentExecution
import GermanLegalLean.Verification.IndependentPaymentValueRefundAndLiability

/-! Independent cases based on the pinned §§ 675w and 675x BGB and
Art. 229 § 45 EGBGB. The examples compare concrete proof records, times,
account entries and statutory branches. The facts requiring individual legal
assessment remain explicit case premises. -/

namespace GermanLegalLean.Verification.IndependentPaymentAuthorizationProof

open GermanLegalLean GermanLegalLean.BGB
open IndependentPaymentOrderAccess (october ref order payment observed event unresolved)
open IndependentUnauthorizedRefund (noAuthorization)
open PaymentAuthorizationProof

set_option maxRecDepth 14500
set_option maxHeartbeats 95000000

private def base := {noAuthorization with legalReview := .unknown}
private def dispute : Dossier := ⟨base,ref.serviceProvider,ref.user,.yes⟩
private def term : BurdenRule := .statutory .yes
private def related : ContextReference := ⟨ref,payment.id,order.id⟩
private def tool : PaymentInstrument.Instrument :=
  ⟨⟨ref,"Kartennummer …128"⟩,.personalizedInstrument .yes,
    event "Kartenabrede einschließlich konkret vereinbartem PIN-Verfahren" (october 3 40000),.yes,.yes⟩
private def stamp := observed "Im Ablauf erfolgreich geprüftes Instrument und PIN" (october 9 58900)
private def pin : InstrumentCheck :=
  ⟨related,ref.serviceProvider,.payerProvider,"PIN-Prüfung",tool,stamp,.yes,.yes,.yes,.unknown⟩
private def useOnly : InstrumentRecord := ⟨pin,.yes,.yes⟩
private def posting := observed "Tatsächliche Zahlung ordnungsgemäß auf Zahlungskonto verbucht" (october 9 60100)
private def bank : ExecutionRecords :=
  ⟨related,ref.serviceProvider,.payerProvider,
    observed "Ausführung im System für Zahlung W73 protokolliert" (october 9 59300),
    .found (some posting),.yes,.yes,.yes,.yes⟩
private def technical : TechnicalProof := ⟨.checkedInstrument pin,bank,.found none⟩
private def fraudQuestion : TopicReview := ⟨.fraud,[],[],.yes,.unknown,.yes⟩
private def evidence : SupportingItem :=
  ⟨related,"Identifizierte Zeugin des Zahlers",ref.serviceProvider,"Nachweis zu eigenem Verhalten",
    observed "Bank legt später unabhängige Zeugenaussage vor" (october 15 46000),.fraud,.yes,.yes,.unknown⟩
private def independentFraud :=
  {fraudQuestion with supporting := [evidence],substantiveFindingAfterIndividualEvidenceAssessment := .yes}
private def untouched : TopicReview := ⟨.authorization,[],[],.yes,.unknown,.yes⟩

theorem the_bank_proves_technical_facts_if_its_user_disputes_the_executed_payment :
    (dispute.providerHasBurden term).established ∧
    ({dispute with claimant := "Fremder Zeuge"}.providerHasBurden term).established false ∧
    unresolved ({dispute with authorizationDisputedBetweenTheseParticipants := .unknown}.providerHasBurden term) ∧
    (technical.satisfiesMinimum dispute term).established ∧
    unresolved ({technical with bank := {bank with booking := .unknown}}.satisfiesMinimum dispute term) ∧
    ({technical with bank := {bank with notAffectedByTechnicalDisruption := .no}}.satisfiesMinimum dispute term).established false :=
  by decide +kernel

theorem ordinary_authentication_checks_this_instrument_and_its_personalized_features :
    (pin.authenticated dispute).established ∧
    ({pin with personalizedSecurityFeaturesVerifiedAsApplicable := .no}.authenticated dispute).established false ∧
    unresolved ({pin with subject := {related with transaction := "Fremde, gleich hohe Zahlung"}}.authenticated dispute) :=
  by decide +kernel

theorem a_technical_file_and_the_individual_findings_are_distinct :
    (useOnly.recordAloneHasLimitedMeaning dispute .authorization).established ∧
    (useOnly.recordAloneHasLimitedMeaning dispute .grossTermsBreach).established ∧
    (technical.satisfiesMinimum dispute term).established ∧
    unresolved (untouched.matterEstablished dispute term technical) ∧
    (fraudQuestion.supportingRequired dispute term).established ∧
    (fraudQuestion.supportingSubmitted dispute term).established false ∧
    (independentFraud.matterEstablished dispute term technical).established ∧
    ({independentFraud with supporting := [{evidence with id := stamp.event.name}]}.matterEstablished dispute term technical).established false :=
  by decide +kernel

private def corruptedSubmission := {evidence with submitted := observed posting.event.name (october 15 46000)}
private def unrelatedLog : ExecutionRecords :=
  {bank with
    subject := {related with transaction := "Nachbarzahlung aus fremdem Verhältnis"}
    role := .paymentInitiationProvider
    producer := "An der Direktzahlung nicht beteiligtes Institut"
    recording := observed bank.recording.event.name (october 19 55000)
    booking := .found none}

theorem the_same_record_id_cannot_prove_fraud_at_two_incompatible_times :
    (technical.satisfiesMinimum dispute term).established ∧
    (independentFraud.matterEstablished dispute term technical).established ∧
    unresolved ({independentFraud with supporting := [corruptedSubmission]}.matterEstablished dispute term technical) ∧
    ({independentFraud with supporting := [corruptedSubmission]}.matterEstablished dispute term technical).gaps.any
      (·.evidence == Evidence.disputed) :=
  by decide +kernel

theorem foreign_initiator_records_do_not_turn_a_direct_payment_into_a_dispute :
    (technical.satisfiesMinimum dispute term).established ∧
    ({technical with initiationProof := .found (some unrelatedLog)}.satisfiesMinimum dispute term).established :=
  by decide +kernel

#print axioms the_bank_proves_technical_facts_if_its_user_disputes_the_executed_payment
#print axioms ordinary_authentication_checks_this_instrument_and_its_personalized_features
#print axioms a_technical_file_and_the_individual_findings_are_distinct
#print axioms the_same_record_id_cannot_prove_fraud_at_two_incompatible_times
#print axioms foreign_initiator_records_do_not_turn_a_direct_payment_into_a_dispute

end GermanLegalLean.Verification.IndependentPaymentAuthorizationProof

namespace GermanLegalLean.Verification.IndependentAuthorizedRefund

open GermanLegalLean GermanLegalLean.BGB
open IndependentPaymentOrderAccess (clock october event observed order payment ref calendar day unresolved)
open IndependentExecutionFixtures (byPayee recipientBank inEeaEuros withForeignProvider withForeignCurrency)
open PaymentAuthorizedRefund
open PaymentAuthorizedRefundHandling
open PaymentServiceAgreements (Account)
open PaymentTransferAmounts (ComponentReference)
open AvoidanceGrounds (Moment)

set_option maxRecDepth 15000
set_option maxHeartbeats 95000000

private def december (n : Std.Time.Day.Ordinal) (seconds : Fin 86400 := 0) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 12 n,seconds⟩
private def september (n : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 9 n,0⟩
private def reviewDate := december 20
private def paymentOrder : PaymentOrderAccess.OrderCase :=
  {byPayee with
    payment := {byPayee.payment with movementOccurred := .yes}
    context := {byPayee.context with
      evaluated := reviewDate
      contract := {byPayee.context.contract with
        asOf := clock reviewDate
        concluded := event "Wirksamer Rahmenvertrag schon seit September" (september 1)}}}
private def actual (geography := inEeaEuros) : PaymentTransferContext.Context :=
  ⟨paymentOrder,geography,recipientBank,.yes⟩
private def situation := actual
private def subject : ComponentReference := ⟨ref,payment.id,inEeaEuros.component⟩
private def account : Account := ⟨ref,"Konto 72",[ref.user],.yes⟩
private def receipt : Charge :=
  ⟨subject,.assessed subject ref.user .yes,observed "Empfängerauftrag wird ausgeführt" (october 9 59000),
    observed "Belastung beim Zahler wegen der konkreten Lastschrift" (october 9 60000),.found 30000,.found (some account),.yes,.unknown⟩
private def rules : ScopeReview := .ordinary .yes
private def expected : Expectation := ⟨subject,.yes,.found 17000,.yes,.yes,.yes,.notRelevant .yes,.yes⟩
private def rights : Rights := ⟨rules,rules,rules,expected,.other,.found none⟩
private def claimAt (date : Moment) : Request :=
  ⟨subject,"Erstattungsbegehren der Zahlerin",ref.user,ref.serviceProvider,
    observed "Geltendmachung erreicht Zahlerbank" date,.yes,.unknown,.conditional⟩
private def early := claimAt (october 9 62000)
private def lastDay := claimAt (december 4 86399)
private def nextDay := claimAt (december 5)
private def eightWeeks : AssertionPeriod := ⟨subject,rules,.legallyNoPostponement .yes⟩
private def weekdays : PaymentOrderAccess.Calendar :=
  {calendar with days := [day 9,day 10 .no,day 11 .no,day 12,day 13,day 14,day 15,day 16,
    day 17 .no,day 18 .no,day 19,day 20,day 21,day 22,day 23]}
private def tenDays : ResponsePeriod := ⟨subject,rules,weekdays⟩
private def threeHundred (n : Nat) : Guard := .check "Der vollständige Betrag beträgt 300 EUR" (n == 30000)
private def credited : AccountCredit :=
  ⟨subject,early.id,account.id,observed "Spätere tatsächliche Gutschrift auf Konto 72" (october 20 48000),
    .found (october 9).day,.yes,.unknown⟩
private def payBackOnLast : PaymentBack :=
  ⟨subject,early.id,ref.serviceProvider,ref.user,
    observed "Zahlerin empfängt 300 EUR" (october 23 86399),.found 30000,.yes,.yes,.unknown⟩
private def refusedOnLast : RefusalLetter :=
  ⟨subject,early.id,ref.serviceProvider,ref.user,
    observed "Zahlerin empfängt eine Ablehnung" (october 23 86399),.yes,.yes,.yes,.yes,.unknown⟩
private def disputeAfterRequest : ProviderDemand :=
  ⟨subject,early.id,ref.serviceProvider,ref.user,
    observed "Bank verlangt zwei Nachweise" (october 12 38000),.yes,.unknown⟩

theorem the_refundable_amount_is_the_whole_charge_and_follows_two_conditional_facts :
    (refundOwed rights receipt situation eightWeeks early threeHundred).established ∧
    ({rights with expectation := {expected with exactAmountMissingWhenAuthorizing := .no}}.conditional receipt situation).established false ∧
    ({rights with expectation := {expected with amountReasonablyExpectedMinorUnits := .found 30000}}.conditional receipt situation).established false ∧
    unresolved ({rights with expectation := {expected with expectedAndChargedAmountsOnSameBasis := .unknown}}.conditional receipt situation) ∧
    (credited.correctlyValueDated receipt situation early rights eightWeeks weekdays).established ∧
    ({credited with valueDate := .found (october 20).day}.correctlyValueDated receipt situation early rights eightWeeks weekdays).established false :=
  by decide +kernel

theorem last_statutory_day_and_tenth_actual_business_day_have_separate_triggers :
    (eightWeeks.timely receipt situation lastDay).established ∧
    (eightWeeks.timely receipt situation nextDay).established false ∧
    ({eightWeeks with adjustment := .unknown}.timely receipt situation lastDay).established ∧
    (payBackOnLast.timelyFulfilled receipt situation early tenDays).established ∧
    ({payBackOnLast with paidMinorUnits := .found 13000}.timelyFulfilled receipt situation early tenDays).established false ∧
    ({payBackOnLast with performed := observed payBackOnLast.performed.event.name (october 24)}.timelyFulfilled receipt situation early tenDays).established false ∧
    (refusedOnLast.reasonsInTime receipt situation early tenDays).established ∧
    (refusedOnLast.guidanceProvided receipt situation early tenDays).established ∧
    ({refusedOnLast with actualArbitrationInformationUnderUklag := .no}.guidanceProvided receipt situation early tenDays).established false :=
  by decide +kernel

private def coreWhenConditionsFail := {rights with scheme := .core .yes,expectation := {expected with exactAmountMissingWhenAuthorizing := .no}}
private def businessWhenConditionsFail := {coreWhenConditionsFail with scheme := .businessToBusiness .yes}

theorem both_sepa_schemes_independently_protect_a_timely_request :
    (coreWhenConditionsFail.conditional receipt situation).established false ∧
    (coreWhenConditionsFail.unconditionalSepa receipt situation).established ∧
    (businessWhenConditionsFail.unconditionalSepa receipt situation).established ∧
    (sepaRefusalForbidden coreWhenConditionsFail receipt situation eightWeeks early tenDays).established ∧
    (sepaRefusalForbidden coreWhenConditionsFail receipt situation eightWeeks nextDay tenDays).established false ∧
    (coreWhenConditionsFail.unconditionalSepa receipt (actual withForeignCurrency)).established false ∧
    (conditionalExcludedInside (actual withForeignProvider)).established ∧
    (mayDepartInside (actual withForeignProvider)).established ∧
    (conditionalExcludedInside (actual withForeignCurrency)).established false :=
  by decide +kernel

private def receivedNotice : AdvanceNotice :=
  ⟨subject,ref.user,payment.payee,observed "Vier Wochen vorher erhaltene Vorabinformation" (september 11),.yes,.unknown⟩
private def agreedWaiver : Waiver :=
  ⟨subject,ref.user,ref.serviceProvider,observed "Gesondert vereinbarter Erstattungsverzicht" (september 2),
    observed "Unmittelbare Zustimmung bei eigener Bank für die konkrete zukünftige Zahlung" (september 3),.yes,.yes,
    .due (.found (october 9).day) (.found (some receivedNotice)),.unknown,.unknown,.unknown⟩
private def renumberedNotice := {receivedNotice with reached.event.name := agreedWaiver.agreed.event.name}
private def contradictsAgreement :=
  {agreedWaiver with notice := .due (.found (october 9).day) (.found (some renumberedNotice))}

theorem the_waiver_fails_if_the_agreed_information_reaches_the_payer_one_day_too_late :
    (agreedWaiver.applies receipt situation rules).established ∧
    ({coreWhenConditionsFail with waiver := .found (some agreedWaiver)}.unconditionalSepa receipt situation).established false ∧
    ({agreedWaiver with notice := .due (.found (october 9).day) (.found (some
      {receivedNotice with reached := observed receivedNotice.reached.event.name (september 12)}))}.applies receipt situation rules).established false ∧
    unresolved ({coreWhenConditionsFail with waiver := .unknown}.unconditionalSepa receipt situation) :=
  by decide +kernel

theorem two_established_dates_for_the_same_event_leave_the_waiver_open :
    (agreedWaiver.applies receipt situation rules).established ∧
    unresolved (contradictsAgreement.applies receipt situation rules) ∧
    (contradictsAgreement.applies receipt situation rules).gaps.any (·.evidence == Evidence.disputed) ∧
    unresolved ({coreWhenConditionsFail with waiver := .found (some contradictsAgreement)}.unconditionalSepa receipt situation) :=
  by decide +kernel

private def onlySepa := {early with consideredBasis := .sepa}

theorem the_conditional_proof_demand_does_not_apply_to_an_exclusively_sepa_request :
    (coreWhenConditionsFail.conditional receipt situation).established false ∧
    (refundOwed coreWhenConditionsFail receipt situation eightWeeks onlySepa threeHundred).established ∧
    (sepaRefusalForbidden coreWhenConditionsFail receipt situation eightWeeks onlySepa tenDays).established ∧
    (disputeAfterRequest.proofOwedForBasisOne receipt situation coreWhenConditionsFail onlySepa).established false ∧
    (disputeAfterRequest.proofOwedForBasisOne receipt situation rights early).established ∧
    (disputeAfterRequest.proofOwedForBasisOne receipt situation coreWhenConditionsFail {early with consideredBasis := .both}).established ∧
    unresolved (disputeAfterRequest.proofOwedForBasisOne receipt situation rights {early with consideredBasis := .unknown}) :=
  by decide +kernel

#print axioms the_refundable_amount_is_the_whole_charge_and_follows_two_conditional_facts
#print axioms last_statutory_day_and_tenth_actual_business_day_have_separate_triggers
#print axioms both_sepa_schemes_independently_protect_a_timely_request
#print axioms the_waiver_fails_if_the_agreed_information_reaches_the_payer_one_day_too_late
#print axioms two_established_dates_for_the_same_event_leave_the_waiver_open
#print axioms the_conditional_proof_demand_does_not_apply_to_an_exclusively_sepa_request

end GermanLegalLean.Verification.IndependentAuthorizedRefund
