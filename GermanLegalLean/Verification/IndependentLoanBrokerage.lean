import GermanLegalLean.Statutes.BGB.LoanBrokerageFees
import GermanLegalLean.Statutes.BGB.ConsumerLoanWithdrawalPeriodCases

namespace GermanLegalLean.Verification.IndependentLoanBrokerage

open BGB.LoanBrokerageScope
open BGB.LoanBrokerageInformation
open BGB.LoanBrokerageAdvice
open BGB.LoanBrokerageContractForm
open BGB.LoanBrokerageFees
open BGB.AvoidanceGrounds (Moment)
open BGB.LoanObligations (LoanRef)
open BGB.ConsumerLoanWithdrawalPeriodCases (date doc received scopeFor plain openG)
open Std.Internal (mkRat)

private def day (n : Std.Time.Day.Ordinal) : Moment := date 2026 12 n
private def act (id : String) (n : Std.Time.Day.Ordinal) : Event := ⟨id,.occurred (day n)⟩
private def financing : LoanRef := ⟨"Finanzierung R201","Kreditgeber R10","Kundin P15"⟩
private def order : Reference := ⟨"Vermittlung Q12","Vermittlerin Z41",financing⟩
private def context : BGB.ConsumerLoanScope.Context :=
  ⟨financing,day 9,day 30,.concluded,.given .yes,.given .yes,.yes,.yes,.yes⟩
private def credit : BGB.ConsumerLoanScope.Facts := ⟨context,.yes,.absent .yes,.absent .yes,.absent .yes,
  .absent .yes,.absent .yes,.absent .yes,⟨none,.yes⟩,.absent .yes⟩
private def chron : Chronology :=
  ⟨day 7,.yes,day 30,act "Kundin und Vermittlerin schließen ab" 7,act "Vermittlung beginnt" 8,
    act "Die vermittelte Finanzierung entsteht" 9⟩
private def broker : Case := ⟨order,.loan credit,chron,.consumer,.given .yes,.mediation,.yes,.promisedByConsumer .yes,.consumer .yes⟩
private def outsideOnly : Case := {broker with
  principal := .onlyThirdParty "Rechtlich alleinige Auftraggeberin E81" .yes
  remuneration := .promisedByAnother "Rechtlich alleinige Auftraggeberin E81" .yes }
private def incorrectlyExtendedClosing : Case := {outsideOnly with
  chronology.futureOrCurrentFinancing := act "Als späterer Abschluss eingegebene Finanzierungsdaten" 15 }
private def notice (id : String) (n : Std.Time.Day.Ordinal) : Delivery :=
  ⟨order,financing.borrower,act id n,.otherDurable .yes,.yes,.yes,.unknown⟩
private def thirdInfo (n : Std.Time.Day.Ordinal) : CommissionNotice :=
  ⟨notice "Nur die einschlägigen Drittentgelte und Vermittlerbefugnisse offengelegt" n,
    .unknown,.known 34500 .yes,.yes,.yes,.unknown⟩
private def consultant : Advice := ⟨order,"Beratung P15-A7","Spezifischer Beratungsumfang für dieses Vorhaben",
  act "Vermittlerin bietet die Beratung" 3,act "Tatsächliche Beratung zum konkreten Bauvorhaben" 6,
  act "Getrennter Beratungsvertrag" 5,.yes⟩
private def noActualConsulting : Advice := {consultant with actualAdvice.observed := .absent}
private def outputFor (n : Std.Time.Day.Ordinal) : AdvisoryFollowThrough :=
  ⟨order,consultant.id,.recommendsSuitable ["Ausdrücklich beurteiltes Produkt P41"] .yes,
    notice "Ergebnis der persönlichen Beratung mit konkreter Empfehlung" n,.yes,.no,.unknown,.unknown,.unknown⟩

private def writing : BGB.Form.DeclarationFacts := {
  readable := .yes
  declarantNamed := .yes
  declarationOnMedium := .yes
  personallyAddressed := .yes
  sufficientlyAccessibleRetention := .yes
  unchangedReproduction := .yes }
private def ordinaryDisclosure : CommissionNotice :=
  ⟨notice "Information vor Unterzeichnung des Vermittlungsvertrags" 6,
    .known 23000 .yes,.none .yes,.yes,.yes,.identified [⟨"Versandkosten",.maximum 800,.yes⟩] .yes⟩
private def correctForm : Conditions := ⟨
  .found ⟨order,{declarations := .bilateral writing writing},.yes⟩,
  .found ⟨order,"Vermittlungsurkunde B41","Gesonderter Darlehensantrag N14",.no⟩,
  .found (some ordinaryDisclosure),.found none,.notDueForThisBrokerage .yes⟩
private def payout : Performance := ⟨order,act "Tatsächliche Auszahlung an Kundin" 12,.receivedMoney .yes,.yes⟩
private def remuneration : FeeClaim := ⟨order,.found 23000,.yes,payout,
  .specificallyAssessed financing (day 30) .yes,.yes,.none .yes⟩
private def refundedExpense : ExpenseClaim := ⟨order,"Versandkosten",.yes,
  [⟨"Auslagenbeleg R19",act "Vermittlerin zahlt selbst" 8,.found 1280,.yes,.yes⟩],.yes⟩

private def priorFinancing : LoanRef := ⟨"Frühzeitig abzulösendes ursprüngliches Darlehen R13","Alte Darlehensgeberin",
  financing.borrower⟩
private def replacement : Refinancing := ⟨priorFinancing,financing,.yes,.yes,
  ⟨priorFinancing,.found (mkRat 4 1),.yes⟩,⟨financing,.found (mkRat 41 10),.yes⟩,.yes⟩
private def aid : BGB.ConsumerFinancingAidScope.Facts := {
  BGB.ConsumerFinancingAidScope.Examples.ordinary with
  context := {context with isMoneyLoan := .no}
  instalments := .absent .yes }
private def aidCase : Case := {broker with funding := .assistance aid}
private def aidProvided : Performance := {payout with asProvided := .financingAssistance .yes .yes}

private def atReview (t : Moment) : Case := {
  broker with
  chronology.asOf := t
  funding := .loan {credit with context.asOf := t} }
private def calendar (t : Moment) (initiallyComplete : Evidence) : BGB.ConsumerLoanWithdrawalPeriods.Clock := {
  plain with
  context := {scopeFor financing .general (day 9) with withdrawalRight.loan.context.asOf := t}
  initial := .recorded {doc financing (day 9) with allLegallyRequiredGeneralInformationContained := initiallyComplete}
  generalAdvice := .recorded ⟨received financing "Eigenständige ordnungsgemäße Widerrufsbelehrung" (day 9),.yes,.yes⟩ }
private def expiresAt (t : Moment) (initiallyComplete : Evidence) : FeeClaim :=
  {remuneration with withdrawal := .expiredInLoanCalendar (calendar t initiallyComplete)}
private def lastOrdinary := date 2026 12 23 86399
private def dayAfterOrdinary := date 2026 12 24
private def dayAfterAbsolute := date 2027 12 24

set_option maxRecDepth 24500
set_option maxHeartbeats 115000000

theorem the_actual_contract_and_transition_are_requirement_specific :
    broker.applies.established ∧ (correctForm.void broker).established false ∧
    ({broker with chronology.subjectSince := date 2026 11 19}.applies).established false ∧
    ({broker with chronology.subjectSince := date 2026 11 20}.applies).established ∧
    ({correctForm with ordinaryNotice := .unknown}.void broker |> openG) ∧
    ({correctForm with ordinaryNotice := .found none}.void broker).established :=
  by
    repeat' apply And.intro
    all_goals decide +kernel

theorem fee_depends_on_actual_financing_and_the_nonexercise_finding :
    (remuneration.owed broker correctForm).established ∧ (remuneration.amount broker correctForm) = some 23000 ∧
    ({remuneration with withdrawal := .exercisedInTime}.owed broker correctForm).established false ∧
    ({remuneration with noTimelyWithdrawalWasActuallyMade := .no}.owed broker correctForm).established false ∧
    openG ({remuneration with noTimelyWithdrawalWasActuallyMade := .unknown}.owed broker correctForm) ∧
    (aidProvided.qualifies aidCase).established ∧
    openG ({aidProvided with asProvided := .financingAssistance .yes .unknown}.qualifies aidCase) :=
  by
    repeat' apply And.intro
    all_goals decide +kernel

theorem determinate_refinancing_and_actual_expenses_use_the_correct_price_measures :
    (replacement.triggered broker).established ∧ (replacement.nonIncreasing broker).established false ∧
    ({replacement with replacementRate.percent := .found (mkRat 4 1)}.nonIncreasing broker).established ∧
    openG ({replacement with
        replacementRate.percent := .found (mkRat 4 1)
        previousBrokerageCostsExcluded := .unknown}.nonIncreasing broker) ∧
    (refundedExpense.amount broker correctForm).2 = some 800 :=
  by
    repeat' apply And.intro
    all_goals decide +kernel

theorem the_observed_financing_close_cannot_be_replaced_by_a_freestanding_marker :
    ((thirdInfo 8).complete outsideOnly).established ∧
    ((thirdInfo 11).complete outsideOnly).established false ∧
    sameMoment incorrectlyExtendedClosing.funding.context.atTime (day 9) ∧
    openG ((thirdInfo 11).complete incorrectlyExtendedClosing) ∧
    ((thirdInfo 8).complete {outsideOnly with chronology.futureOrCurrentFinancing.observed := .unknown}).established :=
  by
    repeat' apply And.intro
    all_goals decide +kernel

theorem the_recommendation_requires_actual_advice_and_the_right_sequence :
    ((outputFor 7).complied consultant broker).established ∧
    ((outputFor 1).complied consultant broker).established false ∧
    ((outputFor 7).complied noActualConsulting broker).established false ∧
    openG ((outputFor 6).complied consultant broker) ∧
    ({outputFor 6 with resultPartOfOrAfterAdviceAtSharedMarker := .yes}.complied consultant broker).established :=
  by
    repeat' apply And.intro
    all_goals decide +kernel

theorem a_zero_agreed_fee_does_not_create_a_payment_obligation :
    ({remuneration with amountAgreedCents := .found 0}.owed broker correctForm).established false ∧
    ({remuneration with amountAgreedCents := .found 0}.amount broker correctForm) = none ∧
    ({remuneration with amountAgreedCents := .unknown}.owed broker correctForm).established ∧
    ({remuneration with amountAgreedCents := .unknown}.amount broker correctForm) = none :=
  by
    repeat' apply And.intro
    all_goals decide +kernel

theorem ordinary_and_absolute_loan_periods_require_their_own_evidentiary_basis :
    ((expiresAt lastOrdinary .yes).owed (atReview lastOrdinary) correctForm).established false ∧
    ((expiresAt dayAfterOrdinary .yes).owed (atReview dayAfterOrdinary) correctForm).established ∧
    ((expiresAt dayAfterAbsolute .no).owed (atReview dayAfterAbsolute) correctForm).established ∧
    openG (({remuneration with withdrawal := .expiredInLoanCalendar {
      calendar dayAfterAbsolute .no with generalAdvice := .absent .yes} }).owed (atReview dayAfterAbsolute) correctForm) ∧
    ((expiresAt dayAfterAbsolute .no).owed (atReview dayAfterOrdinary) correctForm).established false :=
  by
    repeat' apply And.intro
    all_goals decide +kernel

#print axioms the_actual_contract_and_transition_are_requirement_specific
#print axioms fee_depends_on_actual_financing_and_the_nonexercise_finding
#print axioms determinate_refinancing_and_actual_expenses_use_the_correct_price_measures
#print axioms the_observed_financing_close_cannot_be_replaced_by_a_freestanding_marker
#print axioms the_recommendation_requires_actual_advice_and_the_right_sequence
#print axioms a_zero_agreed_fee_does_not_create_a_payment_obligation
#print axioms ordinary_and_absolute_loan_periods_require_their_own_evidentiary_basis
end GermanLegalLean.Verification.IndependentLoanBrokerage
