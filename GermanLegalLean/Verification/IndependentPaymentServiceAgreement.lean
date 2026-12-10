import GermanLegalLean.Statutes.BGB.PaymentServiceAgreements


/-!
Unabhängige Gegenproben zu § 675f BGB. Die synthetischen Akten unterscheiden
Zahlungsauftrag, tatsächliche Geldbewegung, Vertragsart, Kontozugang und Entgeltgrund.
-/

namespace GermanLegalLean.Verification.IndependentPaymentServiceAgreement

open GermanLegalLean GermanLegalLean.BGB
open PaymentServiceAgreements
open PaymentServiceScope (Reference Contract PaymentTerms)
open PaidBusinessManagement (RuleSection)
open PerformanceBreach (Occurrence)
open AvoidanceGrounds (Moment)

set_option maxRecDepth 9200
set_option maxHeartbeats 40000000

private def on (year : Int) (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip year month day,0⟩
private def clock (time : Moment) : Tick := time.tick?.getD 0
private def observed (identity : String) (time : Moment) : Occurrence := ⟨identity,clock time,.yes⟩
private def day (d : Std.Time.Day.Ordinal) := on 2026 10 d
private def asOf := day 20
private def ref : Reference := ⟨"Zahlungsdienstvertrag P-52","Person N","Institut O","Eigenständiger Zahlungsdienst"⟩
private def terms : PaymentTerms := ⟨ref,.paymentWithoutCredit,.yes,.yes,.no⟩
private def bank : Contract := ⟨ref,observed "Schluss des Zahlungsdienstvertrags P-52" (day 5),clock asOf,.yes,.yes,.yes,.paymentService terms⟩
private def onePayment := "Überweisungsauftrag A52"
private def current : PaymentServiceAgreements.Context := ⟨bank,.payer,.single onePayment .yes,asOf,.directlyAssigned .yes,.yes,.yes⟩
private def acct : Account := ⟨ref,"Konto 52",[ref.user,"Mitinhaber D"],.yes⟩
private def framework : PaymentServiceAgreements.Context := {
  current with agreement := .framework ⟨.yes,.found (some acct),.partOf "Digitaler Vertrag HA-52" .yes⟩ }
private def frameworkWithoutKnownAccount : PaymentServiceAgreements.Context := {
  framework with agreement := .framework ⟨.yes,.unknown,.independent⟩ }
private def unknownBoth (g : Guard) : Bool := !g.established && !g.established false

theorem single_execution_multiple_payments_and_exact_account_are_independent_positions :
    (current.mustExecuteSingle onePayment).established ∧
    (current.mustExecuteSingle "Andere Überweisung").established false ∧
    ({current with role := .payee}.mustExecuteSingle onePayment).established ∧
    (current.mustMaintainAccount acct.id).established false ∧
    framework.mustExecuteFramework.established ∧
    frameworkWithoutKnownAccount.mustExecuteFramework.established ∧
    unknownBoth (frameworkWithoutKnownAccount.mustMaintainAccount acct.id) ∧
    (framework.mustMaintainAccount acct.id).established ∧
    (framework.mustMaintainAccount "das eigene andere Konto").established false ∧
    (framework.connectedFramework "Digitaler Vertrag HA-52").established ∧
    (framework.connectedFramework "Eine andere Rahmenverbindung").established false := by decide +kernel

private def access : Access := ⟨acct,"Anweisung X über Drittdienst","Drittdienst T",.initiation,.yes,.yes,.yes⟩
private def inactiveOnline : Access := {access with onlineActuallyAccessibleToTheUser := .no}
private def unclearOnline : Access := {access with onlineActuallyAccessibleToTheUser := .unknown}
private def agreementBetweenProviders : ProviderCondition := ⟨ref,acct.id,access.externalProvider,access.requestedService,.yes,.yes⟩
private def oldStart := on 2017 12 13
private def onCutoff := on 2018 1 13
private def beforeCutoff := on 2018 1 12
private def oldFramework (reference : Moment) : PaymentServiceAgreements.Context := {
  framework with
  contract.concluded := observed "Altvertrag P-52 wirksam seit 2017" oldStart
  contract.asOf := clock reference
  evaluated := reference
  temporal := .underArticle229Section45 (.found oldStart) .yes .entireRelationship}

theorem online_access_exception_proof_and_contract_condition_are_separate_in_legacy_context :
    (access.available (oldFramework onCutoff)).established ∧
    (access.available (oldFramework beforeCutoff)).established false ∧
    (inactiveOnline.blockedByOfflineAccount (oldFramework onCutoff)).established ∧
    unknownBoth (unclearOnline.available (oldFramework onCutoff)) ∧
    (unclearOnline.providerBearsOfflineExceptionProof (oldFramework onCutoff)).established ∧
    (agreementBetweenProviders.prohibited access (oldFramework onCutoff)).established ∧
    ({agreementBetweenProviders with account := "Anderes Konto"}.prohibited access (oldFramework onCutoff)).established false ∧
    ({agreementBetweenProviders with demandsSeparateContractWithThisServiceForAccess := .no}.prohibited access framework).established false :=
  by decide +kernel

private def moneyTransfer : Transaction := ⟨onePayment,ref.user,"Zahlungsempfänger E",.transmits,.yes,.disputed,.yes⟩
private def issued : Order := ⟨ref,"Weisung des Zahlers",onePayment,ref.user,ref.serviceProvider,
  observed "Auftrag über 76 EUR erteilt" (day 10),.throughPayee moneyTransfer.payee,.yes,.yes⟩

theorem a_payment_and_its_instruction_do_not_follow_the_underlying_civil_relationship :
    moneyTransfer.qualifies.established ∧
    (issued.qualifies moneyTransfer current).established ∧
    ({issued with route := .direct ref.serviceProvider}.qualifies moneyTransfer current).established ∧
    ({issued with route := .throughInitiation "Beauftragter Auslöser 32" .yes}.qualifies moneyTransfer current).established ∧
    ({issued with issuer := "Nur der Verkäufer"}.qualifies moneyTransfer current).established false ∧
    ({issued with addressedToPayersProvider := "Buchungsstelle eines Dritten"}.qualifies moneyTransfer current).established false :=
  by decide +kernel

private def noExecutionRecorded : Transaction := {moneyTransfer with movementOccurred := .unknown}
private def executionIsNegated : Transaction := {moneyTransfer with movementOccurred := .no}

theorem an_already_issued_order_for_concrete_movement_does_not_prove_or_require_its_execution :
    (issued.qualifies noExecutionRecorded current).established ∧
    (issued.qualifies executionIsNegated current).established ∧
    unknownBoth noExecutionRecorded.qualifies ∧ executionIsNegated.qualifies.established false := by decide +kernel

private def alreadyAgreed : Fee := ⟨ref,"Grundpreis einer ausgeführten Echtzeitüberweisung",
  observed "Konkrete Gebühr vereinbart" (day 8),.mainService,.found 190,.found 190,.yes,.yes,.yes⟩
private def unpaidZero : Fee := {alreadyAgreed with amountCents := .found 0}
private def unresolvedAmount : Fee := {alreadyAgreed with amountCents := .unknown}
private def unlawfulAncillary : Fee := {
  alreadyAgreed with
  item := "Vertragskündigung bearbeitet"
  basis := .ancillary (.excludedPurportedReference (.payment675 'h') "Absatz 4") }
private def selfAuthorizing : Fee := {
  unlawfulAncillary with basis := .ancillary (.excludedPurportedReference (.payment675 'f') "Absatz 5 Satz 2") }
private def sameNamedConclusionAtOtherDate : Fee := {
  alreadyAgreed with agreement := {bank.concluded with atTime := clock (day 8)} }
private def bundledAgreedFee : Fee := {alreadyAgreed with agreement := bank.concluded}

theorem a_known_zero_negates_the_payment_obligation_while_an_unknown_amount_only_prevents_quantification :
    (unpaidZero.mainDuty framework).established false ∧ (unpaidZero.amountOwed framework).1.established false ∧
    (unpaidZero.amountOwed framework).2 = none ∧ (unresolvedAmount.mainDuty framework).established ∧
    unknownBoth (unresolvedAmount.amountOwed framework).1 := by decide +kernel

private def refusedAction : AncillaryAssessment := ⟨ref,"Ausführung des bezeichneten Auftrags berechtigt abgelehnt",
  .lawfulRejection,observed "Entscheidung über konkreten Auftrag" (day 9),.yes,.unknown⟩
private def lawfulSpecialFee : Fee := {
  alreadyAgreed with
  item := refusedAction.item
  basis := .ancillary (.specificallyAssessed refusedAction)}
private def replaced : AncillaryAssessment := ⟨ref,"Ersatz des gestohlenen Zahlungsinstruments",
  .replacementOfInstrument,observed "Konkretes Ersatzinstrument bereitgestellt" (day 9),.yes,.found 110⟩
private def replacementExpense : Fee := {
  lawfulSpecialFee with
  item := replaced.item
  basis := .ancillary (.specificallyAssessed replaced)}

theorem the_actual_fee_authorizing_provisions_are_distinct_from_a_prohibition_or_a_generic_fee_rule :
    (unlawfulAncillary.ancillaryDuty framework).established false ∧
    (unlawfulAncillary.amountOwed framework).2 = none ∧
    (selfAuthorizing.ancillaryDuty framework).established false ∧ (selfAuthorizing.amountOwed framework).2 = none ∧
    (lawfulSpecialFee.amountOwed framework).2 = some 190 ∧
    (lawfulSpecialFee.amountOwed current).2 = none ∧
    (replacementExpense.ancillaryDuty framework).established false ∧
    ({replacementExpense with amountCents := .found 110}.amountOwed framework).2 = some 110 := by decide +kernel

theorem a_combined_price_agreement_can_share_the_exact_calendar_time_of_framework_conclusion :
    (sameNamedConclusionAtOtherDate.amountOwed framework).2 = none ∧
    (sameNamedConclusionAtOtherDate.amountOwed framework).1.gaps.any (·.evidence == .disputed) ∧
    (bundledAgreedFee.amountOwed framework).2 = some 190 ∧
    (alreadyAgreed.amountOwed framework).2 = some 190 := by decide +kernel

private def ruleOnDiscount : IncentiveExclusion := ⟨ref,"Unternehmen darf keinen Bonus gewähren",moneyTransfer.payer,
  "Zahlungsinstrument Z",.otherBenefit,.yes,.yes,.yes⟩

theorem the_payees_discount_exclusion_is_evaluated_for_this_instrument_under_its_own_framework :
    (ruleOnDiscount.prohibited {framework with role := .payee}).established ∧
    ({ruleOnDiscount with incentive := .reduction}.prohibited {framework with role := .both}).established ∧
    (ruleOnDiscount.prohibited framework).established false ∧
    (ruleOnDiscount.prohibited {current with role := .payee}).established false ∧
    ({ruleOnDiscount with incentive := .surcharge}.prohibited {framework with role := .payee}).established false := by decide +kernel

private def aliasedRefusal : AncillaryAssessment := {
  refusedAction with trigger := observed bank.concluded.name (day 9) }
private def concurrentAliasInFeeRecord := {
  lawfulSpecialFee with basis := .ancillary (.specificallyAssessed aliasedRefusal) }

theorem a_statutory_fee_trigger_cannot_reuse_the_contract_closure_identity_at_a_different_time :
    (lawfulSpecialFee.amountOwed framework).2 = some 190 ∧
    (concurrentAliasInFeeRecord.amountOwed framework).1.gaps.any (·.evidence == .disputed) ∧
    (concurrentAliasInFeeRecord.amountOwed framework).2 = none := by decide +kernel

#print axioms single_execution_multiple_payments_and_exact_account_are_independent_positions
#print axioms online_access_exception_proof_and_contract_condition_are_separate_in_legacy_context
#print axioms a_payment_and_its_instruction_do_not_follow_the_underlying_civil_relationship
#print axioms an_already_issued_order_for_concrete_movement_does_not_prove_or_require_its_execution
#print axioms a_known_zero_negates_the_payment_obligation_while_an_unknown_amount_only_prevents_quantification
#print axioms the_actual_fee_authorizing_provisions_are_distinct_from_a_prohibition_or_a_generic_fee_rule
#print axioms a_combined_price_agreement_can_share_the_exact_calendar_time_of_framework_conclusion
#print axioms the_payees_discount_exclusion_is_evaluated_for_this_instrument_under_its_own_framework

#print axioms a_statutory_fee_trigger_cannot_reuse_the_contract_closure_identity_at_a_different_time

end GermanLegalLean.Verification.IndependentPaymentServiceAgreement
