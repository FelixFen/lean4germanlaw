import GermanLegalLean.Statutes.BGB.WorkPriceReductionAndWarranty

open GermanLegalLean BGB

namespace GermanLegalLean.Independent.WorkDefects

open WorkDefectSelfRemedies WorkPriceReductionAndWarranty
open WorkDefectSelfRemedies.Examples (day4 preparation self refusedForCosts recorded emptyRecord)
open WorkPriceReductionAndWarranty.Examples (valuation reduction repay payment exercise partyPosition guarantee restricted)
open WorkContracts.Examples (contract ref)
open WorkDefects.Examples (key review)

set_option maxRecDepth 20000
set_option maxHeartbeats 18000000

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

private def early : WorkContracts.Review := {contract with asOf := day4 17}

private def failed : CureBarrier :=
  ⟨key,preparation.matter.duty,"Von der Werkstatt bestätigter Fehlversuch",.occurred (day4 12),.yes⟩

private def unreasonable : CureBarrier :=
  ⟨key,preparation.matter.duty,"Risiko eines weiteren sachbezogenen Versuchs",.occurred (day4 11),.yes⟩

private def refuse := {refusedForCosts with occurred := .occurred (day4 12)}

theorem reasons_which_dispense_with_the_period_must_actually_have_occurred :
    let actual := {preparation with refused := recorded refuse}
    let costly := {preparation with refused := recorded {refuse with occurred := .absent}}
    let failedCure := {preparation with failed := recorded failed}
    let unacceptable := {preparation with unreasonable := recorded unreasonable}
    (actual.waiver review early .withdrawal .refusalForCosts).established ∧
    (costly.waiver review early .withdrawal .refusalForCosts).established false ∧
    (failedCure.waiver review early .damagesInLieu .failed).established ∧
    (unacceptable.waiver review early .reduction .unreasonable).established ∧
    ({unacceptable with unreasonable := recorded {unreasonable with duty := "anderes Werk"}}.waiver
      review early .reduction .unreasonable).established false := by decide

theorem actual_lawful_refusal_overrides_an_independent_reason_to_act_without_a_period :
    let earlier := {self with preparation := {preparation with failed := recorded failed}}
    let rejected := {earlier with preparation := {earlier.preparation with refused := recorded refuse}}
    (self.allowed review early).established false ∧
    (earlier.allowed review early).established ∧
    (rejected.preparation.waiver review early .withdrawal .failed).established ∧
    (rejected.allowed review early).established false ∧
    openGuard ({earlier with preparation := {earlier.preparation with refused := {}}}.allowed review early) := by decide

private def planned : SelfRemedyExpense :=
  ⟨key,self.definitePlan,"Kostenvoranschlag Position 5",.projected,.occurred (day4 24),.absent,.found 72000,.yes,.yes⟩

theorem required_anticipated_costs_can_be_advanced_independently_of_actual_repair :
    planned.netCents self review contract .projected = some 72000 ∧
    planned.netCents self review contract .incurred = none ∧
    ({planned with necessaryForThatAction := .no}.applicable self review contract .projected).established false ∧
    openGuard ({planned with necessaryForThatAction := .unknown}.applicable self review contract .projected) := by decide

theorem a_completed_action_refutes_the_projected_advance :
    let completed := {planned with performed := .occurred (day4 23)}
    let unknownExecution := {planned with performed := .unknown}
    (completed.applicable self review contract .projected).established false ∧
    completed.netCents self review contract .projected = none ∧
    openGuard (unknownExecution.applicable self review contract .projected) := by decide

private def moreParties : JointExercise :=
  let a := exercise.participants
  let buyer := "Timo Brühl"
  let supplier := "Werkstatt Kastanie"
  let target := partyPosition
  let lastTime := AvoidanceGrounds.Observation.occurred (day4 26)
  let pair := fun customer contractor =>
    {target with customer,contractor,access := lastTime}
  {exercise with
    participants := {a with customers := a.customers ++ [buyer],contractors := a.contractors ++ [supplier]}
    effective := lastTime
    received := [target,pair buyer ref.contractor,pair ref.customer supplier,pair buyer supplier]}

theorem last_required_receipt_must_cover_every_person_on_each_side :
    let m := {reduction with exercise := moreParties}
    let missingBuyer := {m with exercise.received := moreParties.received.filter (·.customer == ref.customer)}
    let missingSeller := {m with exercise.received := moreParties.received.filter (·.contractor == ref.contractor)}
    (m.permitted review contract).established ∧
    (m.minorBreachDoesNotBar review contract).established ∧
    (missingBuyer.permitted review contract).established false ∧
    (missingSeller.permitted review contract).established false ∧
    openGuard ({missingSeller with exercise.closedHistory := .unknown}.permitted review contract) := by decide

private def choosingValues : Valuation := {valuation with values := .found ⟨120000,100000,75000⟩}

private def paid957 : Repayment :=
  {repay with
    valuation := choosingValues
    payments.entries := [{payment with cents := 95700}]}

theorem exact_reduction_and_repayment_depend_on_formation_values_and_actual_payment :
    choosingValues.reducedPrice reduction review contract = some (90000 * 100000,100000) ∧
    ({choosingValues with valuesAt := .occurred (day4 19)}.scope reduction review contract).established false ∧
    paid957.excess review contract = some (5700 * 100000,100000) ∧
    ({paid957 with payments.entries := [{payment with cents := 85000}]}.scope review contract).established false ∧
    openGuard ({choosingValues with basis := .estimated .yes .unknown}.usedEstimate reduction review contract) := by decide

theorem necessity_to_estimate_is_supported_without_a_completed_estimate :
    let waiting := {choosingValues with values := .unknown,basis := .estimated .yes .unknown}
    let wrongMatter := {waiting with action := "andere Minderung"}
    (waiting.estimateRequired reduction review contract).established ∧
    openGuard (waiting.usedEstimate reduction review contract) ∧
    waiting.reducedPrice reduction review contract = none ∧
    (wrongMatter.estimateRequired reduction review contract).established false ∧
    (choosingValues.estimateRequired reduction review contract).established false := by decide

theorem an_independent_quality_guarantee_covers_only_the_relevant_characteristic :
    let excludingFraud := {restricted with guarantee := recorded guarantee}
    let differentCharacteristic := {excludingFraud with guarantee := recorded {guarantee with aspect := "Schutzlack"}}
    (excludingFraud.cannotInvoke review contract .guaranteed).established ∧
    (excludingFraud.cannotInvoke review contract .concealed).established false ∧
    (differentCharacteristic.cannotInvoke review contract .guaranteed).established false := by decide

#print axioms reasons_which_dispense_with_the_period_must_actually_have_occurred
#print axioms actual_lawful_refusal_overrides_an_independent_reason_to_act_without_a_period
#print axioms required_anticipated_costs_can_be_advanced_independently_of_actual_repair
#print axioms a_completed_action_refutes_the_projected_advance
#print axioms last_required_receipt_must_cover_every_person_on_each_side
#print axioms exact_reduction_and_repayment_depend_on_formation_values_and_actual_payment
#print axioms necessity_to_estimate_is_supported_without_a_completed_estimate
#print axioms an_independent_quality_guarantee_covers_only_the_relevant_characteristic

end GermanLegalLean.Independent.WorkDefects
