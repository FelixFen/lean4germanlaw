import GermanLegalLean.Verification.IndependentPaymentExecution
import GermanLegalLean.Statutes.BGB.PaymentExecutionRemedies
import GermanLegalLean.Statutes.BGB.PaymentRecoveryAndTrace

/-! Independent cases for § 675y BGB from the pinned BGB source.
The fixtures vary the payment route, actual availability of funds, interest,
recipient account and date. The scope of the cross-reference in subsection 4
is an explicit legal assessment in these model checks. -/

namespace GermanLegalLean.Verification.IndependentPaymentExecutionRemedies

open GermanLegalLean GermanLegalLean.BGB
open IndependentPaymentOrderAccess (october q ref order payment observed calendar unresolved)
open IndependentExecutionFixtures
open PaymentExecutionRemedies
open PaymentRecoveryAndTrace
open PaymentCustomerIdentifiers (IdentifierEntry IdentifierScheme CodeMatch Execution Target)
open PaymentExecutionDeadlines (PayerPlan Arrival Clearance PayeePlan ForwardedOrder)
open PaymentTransferAmounts (ComponentReference)
open PaymentServiceAgreements (Account)
open AvoidanceGrounds (Moment)

set_option maxRecDepth 15000
set_option maxHeartbeats 105000000

private def regular : Clearance := .noLawfulExecutionRefusal .yes
private def transfer (orderFile := q) (geo := inEeaEuros) : PaymentTransferContext.Context :=
  ⟨orderFile,geo,recipientBank,.yes⟩
private def push : Dossier := ⟨transfer,.found 40000,.yes,.unknown,regular,.yes⟩
private def pull : Dossier := {push with component := transfer byPayee}
private def part : ComponentReference := ⟨ref,payment.id,inEeaEuros.component⟩
private def chooser : PrincipalRemedy → Guard := fun remedy =>
  .check "Genau der Zahler verlangt vom wirklichen Zahleranbieter 400 Euro"
    (remedy.amountMinorUnits == 40000 && remedy.provider == ref.serviceProvider && remedy.claimant == payment.payer)
private def noIdentifierIssue : IdentifierDefense := .noDefectiveUserIdentifier .yes
private def absent : ExecutionProblem := .notPerformed .yes .yes
private def charge : PayerAccountEntry :=
  ⟨part,⟨ref,"W73 belastetes Konto",[ref.user],.yes⟩,
    observed "Bank belastete den ursprünglichen Auftrag mit 400 EUR" (october 9 62000),.yes⟩
private def payeeSide : PayeeRole := ⟨payeeContext⟩
private def plan : PayerPlan := ⟨legalAccess,calendar,.found none,.found none,.found none,.found none,.statutory .yes,regular⟩
private def received (date : Moment) (amount : Nat := 40000) : Arrival :=
  ⟨part,recipientBank,observed "Originaler Eingang bei Empfängerbank W73" date,
    .fundsAvailableToRecipientProvider,.found amount,.yes,.unknown⟩
private def confirmation (arrival : Arrival) : ReceiptProof :=
  ⟨part,ref.serviceProvider,arrival,observed "Zahlerbank legt den Nachweis über diesen Bankeingang vor" (october 16 39000),
    .yes,.yes,.unknown⟩
private def thanks := confirmation (received (october 12 52000))
private def partly := confirmation (received (october 12 52000) 39300)

private def owe (d : Dossier := push) (b : ExecutionProblem := absent)
    (receiptFile : Obligations.Datum (Option ReceiptProof) := .found none)
    (identifier : IdentifierDefense := noIdentifierIssue) : Guard :=
  pushAmountOwed d b receiptFile identifier chooser

private def errorInProcessing := observed "Konkreter Ausführungsfehler zu W73 am vereinbarten Geschäftstag" (october 12 50000)
private def bad := ExecutionProblem.defective errorInProcessing .yes
private def financialDifference : Nat → Guard := fun amount => .check "Nur die rechtswidrig abgezogenen 7 Euro" (amount == 700)
private def identifierFault (who : String) (amount : Nat) : IdentifierDefense :=
  .wrong ⟨part,order.id,who,.yes,.found amount,.yes⟩
private def wrongBuy := identifierFault payment.payer 40000
private def otherPerson := identifierFault payment.payee 40000
private def cutoffLabel := observed "Empfängerbank wird nach Terminlieferung 13.10. verspätet erreicht" (october 13 58000)
private def lateProved := confirmation ({(received (october 13 58000)) with posted := cutoffLabel})
private def separatePostingDefect := {lateProved with noOtherDefectBeyondDelay := .no}
private def lateAsk : LateArrivalReview := ⟨lateProved,plan,.found none⟩
private def independentlyDefective : LateArrivalReview := ⟨separatePostingDefect,plan,.found none⟩
private def dualArrival := {lateAsk with
  timelyArrivalProved := .found (some (confirmation
    {lateProved.funds with posted := observed lateProved.funds.posted.event.name (october 12 45000)}))}

private def payeeEstablished : PayeePerformance :=
  ⟨payeeSide,part,observed "Empfängerbank beweist ihre Pflichten zum W73-Ablauf" (october 14 39000),.yes,.yes⟩
private def forwardedAt (time : Moment) : ForwardedOrder :=
  ⟨part,order.id,recipientBank,ref.serviceProvider,observed "Tatsächlicher Weitergabevorgang W73" time,.yes,.unknown⟩

theorem authorization_order_failure_full_principal_and_the_matched_account_are_distinct :
    (owe).established ∧
    (owe push bad).established ∧
    (owe push bad (.found (some thanks))).established false ∧
    (owe push bad (.found (some partly))).established ∧
    (owe push bad (.found (some {thanks with funds := {thanks.funds with stage := .creditedToCustomer}}))).established ∧
    unresolved (owe push absent .unknown) ∧
    (withAccountRestoration push owe (.found (some charge)) (fun _ => .top)).established ∧
    (withAccountRestoration push owe (.found none) (fun _ => .top)).established false :=
  by decide +kernel

private def initiatedOrder (provider : String) : PaymentOrderAccess.OrderCase :=
  {q with order.route := .throughInitiation provider .yes}

private def initiatedPush (provider : String) : Dossier :=
  {push with
    component := transfer (initiatedOrder provider)
    payerProviderServesThisExactAccountIfInitiated := .yes}

theorem actual_initiator_and_exact_chapter_exceptions_do_not_switch_the_debtor :
    (owe (initiatedPush "Beauftragter Auslösedienst")).established ∧
    (owe (initiatedPush ref.serviceProvider)).established false ∧
    (owe {push with component := transfer q withForeignProvider}).established false ∧
    (owe {push with component := transfer q withForeignCurrency}).established :=
  by decide +kernel

theorem a_wrong_identifier_excludes_only_the_matching_users_claim_for_the_affected_amount :
    (owe push bad (.found none) wrongBuy).established false ∧
    (owe push bad (.found none) otherPerson).established ∧
    (pullAmountOwed pull bad payeeEstablished noIdentifierIssue chooser).established ∧
    (pullAmountOwed pull bad payeeEstablished otherPerson chooser).established ∧
    (pullAmountOwed pull bad payeeEstablished wrongBuy chooser).established false ∧
    (pushAmountOwed push bad (.found none) (identifierFault payment.payer 700)
      (fun remedy => .check "Davon bleiben 393 EUR erstattungsfähig" (remedy.amountMinorUnits == 39300))).established ∧
    unresolved (owe push bad (.found none) (identifierFault payment.payer 40001)) :=
  by decide +kernel

theorem push_delay_has_its_own_credit_route_and_debtor :
    (lateAsk.payerCanRequireAssertion push).established ∧
    (lateAsk.payerBankCanClaimCredit push payeeSide).established ∧
    (lateAsk.servicingMustAssert push).established false ∧
    (independentlyDefective.payerCanRequireAssertion push).established :=
  by decide +kernel

theorem positive_timely_and_late_dates_for_the_same_receipt_leave_that_proof_in_dispute :
    unresolved (dualArrival.payerCanRequireAssertion push) ∧
    (dualArrival.payerCanRequireAssertion push).gaps.any (·.evidence == Evidence.disputed) ∧
    unresolved (dualArrival.timelyProofEndsLiability push) :=
  by decide +kernel

theorem denying_an_alternative_performance_description_does_not_prove_a_failure :
    unresolved (owe push (.properlyPerformed .no)) ∧
    unresolved (owe push (.latenessOnly .no)) ∧
    (owe push (.latenessOnly .yes)).established false ∧
    (owe push (.properlyPerformed .yes)).established false :=
  by decide +kernel

theorem the_original_order_exists_at_the_relevant_forwarding_and_actual_error :
    (pullTransmissionFulfilled pull absent payeeSide (forwardedAt (october 9 60000)) .yes).established ∧
    (pullTransmissionFulfilled pull absent payeeSide (forwardedAt (october 8 59000)) .yes).established false ∧
    (owe push (.defective (observed errorInProcessing.event.name (october 8 50000)) .yes)).established false :=
  by decide +kernel

private def forwardPlan : PayeePlan :=
  ⟨part,payeeContext,observed "W73 geht bei der Empfängerbank ein" (october 9 55500),
    observed "Für W73 geltende frühere Vereinbarung" (october 6),.found (october 9 57000),
    .yes,.statutory .yes,.unknown,.unknown,.unknown⟩
private def forwardOnTime : ForwardingProof :=
  ⟨part,forwardPlan,forwardedAt (october 9 56800),.found none,.yes⟩
private def forwardTooLate := {forwardOnTime with sent := forwardedAt (october 12 43000)}
private def cleanReferral : IdentifierOnTimelyForwarding := .solelyRestitutionIncorporated .yes

theorem pull_late_forwarding_and_late_amount_receipt_apply_to_different_proof_objects :
    (pullCreditAfterLateForwarding pull forwardTooLate).established ∧
    (pullCreditAfterLateForwarding pull forwardOnTime).established false ∧
    (pullRefundAfterTimelyForwarding pull forwardOnTime absent (.found none) plan cleanReferral chooser).established ∧
    unresolved (pullRefundAfterTimelyForwarding pull forwardOnTime absent .unknown plan cleanReferral chooser) ∧
    (pullRecipientCreditAfterMerelyLateReceipt pull forwardOnTime lateProved plan).established ∧
    (pullRecipientCreditAfterMerelyLateReceipt pull forwardOnTime separatePostingDefect plan).established false ∧
    (pullRefundAfterTimelyForwarding pull forwardOnTime absent (.found (some lateProved)) plan cleanReferral chooser).established false :=
  by decide +kernel

theorem the_exact_referral_scope_remains_an_explicit_executable_question :
    (pullRefundAfterTimelyForwarding pull forwardOnTime bad (.found none) plan cleanReferral chooser).established ∧
    (pullRefundAfterTimelyForwarding pull forwardOnTime bad (.found none) plan
      (.exclusionIncorporated wrongBuy .yes) chooser).established false ∧
    unresolved (pullRefundAfterTimelyForwarding pull forwardOnTime bad (.found none) plan .unknown chooser) :=
  by decide +kernel

private def deducted : UnlawfulFee :=
  ⟨part,"Bei Übermittlung tatsächlich abgezogene Gebühr",observed "Sieben Euro werden bei Überweisung abgezogen" (october 9 58500),
    .section675qParagraphOne,.found 700,.yes,.yes,.unknown⟩
private def payeeWrongFee := {deducted with
  normPosition := .section675qParagraphTwo
  recipientTermsOfDeduction := .found (.statutory .yes)}

theorem an_unlawful_fee_is_returned_with_the_roles_and_amount_of_the_respective_route :
    (pushFeeToPayee push deducted (.found none) financialDifference).established ∧
    (pushFeeToPayee push payeeWrongFee (.found none) financialDifference).established false ∧
    (pullFeeToPayee pull payeeWrongFee payeeSide financialDifference).established ∧
    (pushFeeToPayee push deducted (.found (some thanks)) financialDifference).established false :=
  by decide +kernel

private def nonMarketCurrency := {push with component := transfer q withForeignCurrency}

theorem an_excluded_transfer_duty_cannot_support_the_unlawful_fee_claim :
    (PaymentTransferAmounts.transferExcluded nonMarketCurrency.component).established ∧
    (owe nonMarketCurrency).established ∧
    (pushFeeToPayee nonMarketCurrency deducted (.found none) financialDifference).established false :=
  by decide +kernel

private def movement : Dossier := {push with component := transfer {q with payment.movementOccurred := .yes}}
private def scheme : IdentifierScheme :=
  ⟨q.context,"Bestandsverzeichnis für Zahlungskontonummern",.paymentAccount,
    observed "Bank teilt gültiges Verfahren zum Zahlungsauftrag mit" (october 3 31000),.yes,.yes,.yes,.payerProvider⟩
private def entry : IdentifierEntry :=
  ⟨ref,order.id,payment.id,scheme.id,ref.user,
    observed "Zahlerin vertippt sich schon in der Eingabe" (october 8 40200),"Konto 9824",.yes,.unknown⟩
private def wrongRecipient := Target.paymentAccount "9824" "Irrtümlicher Geldempfänger S"
private def intendedRecipient := Target.paymentAccount "9825" payment.payee
private def moneyMoved := observed "Tatsächliche Ausführung zur fehlerhaften Kundenkennung" (october 12 39200)
private def recordedMapping : CodeMatch :=
  ⟨order.id,payment.id,scheme.id,entry.input,ref.serviceProvider,.yes,wrongRecipient,moneyMoved⟩
private def executed : Execution :=
  ⟨⟨ref,order.id,ref.serviceProvider,.yes⟩,moneyMoved,entry.input,wrongRecipient,.unknown,.yes,.unknown⟩
private def wrongFile : WrongCodeExecution :=
  ⟨part,entry,scheme,executed,.found recordedMapping,.found intendedRecipient,"Eigener Anbieter des fremden Empfängers",.yes,.yes⟩
private def requestEffort : EffortNotice :=
  ⟨part,ref.user,ref.serviceProvider,observed "Zahlerin verlangt Rückholbemühungen" (october 13 40000),.yes,.unknown⟩
private def effort : RecoveryEfforts :=
  ⟨part,ref.user,ref.serviceProvider,observed "Zahlerbank ersucht um Rückabwicklung der konkreten Zahlung" (october 14 44000),.yes,.unknown⟩
private def cooperation : RecipientCooperation :=
  ⟨part,wrongFile.payeeProviderOfErroneouslyPaidRecipient,ref.serviceProvider,
    observed "Richtiger Fremdanbieter übermittelt nötige Angaben" (october 15 42000),.yes,.unknown⟩
private def failure : UnsuccessfulRecovery :=
  ⟨part,observed "Konkrete Rückholung nach Bemühungen rechtlich nicht mehr möglich" (october 18 42500),.yes,.unknown,.unknown⟩
private def written : WrittenInformationRequest :=
  ⟨part,ref.user,ref.serviceProvider,observed "Schriftliches Informationsersuchen der Zahlerin" (october 19 43500),.yes,.yes,.unknown⟩
private def reply : InformationToPayer :=
  ⟨part,written.reached.event.name,ref.serviceProvider,ref.user,
    observed "Verfügbare Anspruchsinformation erreicht die Zahlerin" (october 20 50000),.yes,.unknown⟩
private def needInformation (r : WrittenInformationRequest) (w : WrongCodeExecution := wrongFile) : Guard :=
  r.informationOwed movement w requestEffort effort cooperation failure

theorem the_wrong_beneficiary_chain_uses_the_correct_parties_and_a_real_written_request :
    (wrongFile.bound movement).established ∧
    (requestEffort.received movement wrongFile).established ∧
    (effort.fulfilled movement wrongFile requestEffort).established ∧
    (cooperation.fulfilled movement wrongFile).established ∧
    ({cooperation with sentBy := recipientBank}.fulfilled movement wrongFile).established false ∧
    (needInformation written).established ∧
    (needInformation {written with submittedInLegalWrittenForm := .no}).established false ∧
    (reply.fulfilled written movement (needInformation written)).established :=
  by decide +kernel

private def substitution : WrongCodeExecution :=
  {wrongFile with paymentExecuted := {executed with processedCode := "Konto von der Bank eigenmächtig ersetzt"}}

theorem an_established_substitution_does_not_create_an_identifier_defense :
    (substitution.bound movement).established false ∧
    (owe movement bad).established ∧
    (owe movement bad (.found none) (substitution.reviewForAmount movement (.found 40000) .yes)).established :=
  by decide +kernel

private def ownCost : IncidentCost :=
  ⟨part,.payer,payment.payer,ref.serviceProvider,.interest,.debitedToPaymentAccount,
    observed "Zahlerbank bucht Zinsbelastung von 12 Euro" (october 18 48000),.found (some charge.account),.found 1200,.yes⟩
private def bookkeepingOnly := {charge.account with paymentAccountWithinTerms := .no}
private def interestCost : Nat → Guard := fun n => .check "Eigene Zinskosten betragen 12 Euro" (n == 1200)
private def requestTrace : TraceRequest :=
  ⟨part,.payer,payment.payer,ref.serviceProvider,observed "Zahlerin verlangt Nachforschung" (october 15 40000),.yes,.unknown⟩
private def result : TracingOutcome :=
  ⟨part,observed "Zahlerdienstleister ermittelt die Laufbahn des Auftrags" (october 16 40000),
    observed "Nachforschungsergebnis geht Zahlerin zu" (october 18 39500),
    ref.serviceProvider,ref.user,.yes,.yes,.unknown,.unknown⟩

theorem correctly_assigned_interest_and_trace_proofs_are_independent_of_principal_recovery :
    (ownCost.withRepayment push bad interestCost).established ∧
    ({ownCost with chargedBy := recipientBank}.withRepayment push bad interestCost).established false ∧
    (requestTrace.owed push absent).established ∧
    (requestTrace.owed pull absent).established false ∧
    (result.fulfilled requestTrace push absent).established ∧
    unresolved ({result with actualResultCommunicated := .unknown}.fulfilled requestTrace push absent) :=
  by decide +kernel

theorem a_booking_for_the_claim_requires_the_actual_payment_account :
    (ownCost.withRepayment push bad interestCost).established ∧
    ({ownCost with paymentAccountForCharge := .found (some bookkeepingOnly)}.withRepayment push bad interestCost).established false ∧
    ({ownCost with action := .invoiced,paymentAccountForCharge := .found (some bookkeepingOnly)}.withRepayment push bad interestCost).established :=
  by decide +kernel

private def unrelatedTimely : ReceiptProof :=
  confirmation {lateProved.funds with
    recipientProvider := "Fremde Bank für diese Zahlungsposition"
    posted := observed lateProved.funds.posted.event.name (october 12 45000)}
private def withExtraneousArrival := {lateAsk with timelyArrivalProved := .found (some unrelatedTimely)}

theorem a_funds_record_from_the_wrong_bank_cannot_poison_the_receipt_chronology :
    (unrelatedTimely.full push timelyReceiptSource).established false ∧
    (lateAsk.payerCanRequireAssertion push).established ∧
    (withExtraneousArrival.payerCanRequireAssertion push).established :=
  by decide +kernel

#print axioms authorization_order_failure_full_principal_and_the_matched_account_are_distinct
#print axioms actual_initiator_and_exact_chapter_exceptions_do_not_switch_the_debtor
#print axioms a_wrong_identifier_excludes_only_the_matching_users_claim_for_the_affected_amount
#print axioms push_delay_has_its_own_credit_route_and_debtor
#print axioms positive_timely_and_late_dates_for_the_same_receipt_leave_that_proof_in_dispute
#print axioms denying_an_alternative_performance_description_does_not_prove_a_failure
#print axioms the_original_order_exists_at_the_relevant_forwarding_and_actual_error

#print axioms pull_late_forwarding_and_late_amount_receipt_apply_to_different_proof_objects
#print axioms the_exact_referral_scope_remains_an_explicit_executable_question
#print axioms an_unlawful_fee_is_returned_with_the_roles_and_amount_of_the_respective_route
#print axioms an_excluded_transfer_duty_cannot_support_the_unlawful_fee_claim

#print axioms the_wrong_beneficiary_chain_uses_the_correct_parties_and_a_real_written_request
#print axioms an_established_substitution_does_not_create_an_identifier_defense
#print axioms correctly_assigned_interest_and_trace_proofs_are_independent_of_principal_recovery
#print axioms a_booking_for_the_claim_requires_the_actual_payment_account

#print axioms a_funds_record_from_the_wrong_bank_cannot_poison_the_receipt_chronology

end GermanLegalLean.Verification.IndependentPaymentExecutionRemedies
