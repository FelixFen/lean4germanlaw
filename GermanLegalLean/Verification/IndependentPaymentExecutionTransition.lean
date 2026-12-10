import GermanLegalLean.Verification.IndependentPaymentExecution
import GermanLegalLean.Statutes.BGB.PaymentExecutionRemedies

namespace GermanLegalLean.Verification.IndependentPaymentExecutionTransition

open GermanLegalLean GermanLegalLean.BGB
open IndependentPaymentOrderAccess (q ref order payment clock event unresolved)
open IndependentExecutionFixtures (inEeaEuros recipientBank)
open PaymentExecutionRemedies
open AvoidanceGrounds (Moment)

private def signed : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2017 11 3,37300⟩
private def asOf : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2018 1 28,0⟩
private def starts (n : Std.Time.Day.Ordinal) (second : Fin 86400) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2018 1 n,second⟩

private def paymentFile (began : Moment) (legallyEstablished : Evidence := .yes) : Dossier :=
  let contract := {q.context.contract with concluded := event "Vor der Reform geschlossener Rahmenvertrag" signed,asOf := clock asOf}
  let chosenVersion := PaymentInformationTerritory.TimeRegime.underArticle229Section45 (.found signed) .yes
    (.thisPayment payment.id (.found began) legallyEstablished)
  let relationship := {q.context with contract := contract,evaluated := asOf,temporal := chosenVersion}
  let instruction := {order with issued := event "Beginn der versuchten Durchführung der konkreten Einzelzahlung" began}
  ⟨⟨⟨relationship,instruction,payment⟩,inEeaEuros,recipientBank,.yes⟩,.found 42000,.yes,.unknown,.noLawfulExecutionRefusal .yes,.yes⟩
private def evaluate (d : Dossier) : Guard :=
  pushAmountOwed d (.notPerformed .yes .yes) (.found none) (.noDefectiveUserIdentifier .yes)
    fun recovery => .check "Erstattungsposition betrifft den vollständigen seit der Reform geprüften Betrag" (recovery.amountMinorUnits == 42000)

set_option maxRecDepth 14000
set_option maxHeartbeats 85000000

theorem the_transition_uses_the_actual_execution_start_even_for_the_same_existing_framework :
    (evaluate (paymentFile (starts 12 86399))).established false ∧
    (evaluate (paymentFile (starts 13 0))).established ∧
    unresolved (evaluate (paymentFile (starts 13 0) .unknown)) :=
  by decide +kernel

#print axioms the_transition_uses_the_actual_execution_start_even_for_the_same_existing_framework

end GermanLegalLean.Verification.IndependentPaymentExecutionTransition
