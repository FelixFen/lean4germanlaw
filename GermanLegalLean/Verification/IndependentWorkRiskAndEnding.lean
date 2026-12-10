import GermanLegalLean.Statutes.BGB.WorkRiskAndEnding

namespace GermanLegalLean.BGB.IndependentWork643645

open AvoidanceGrounds (Moment)
open CreditorDefault (Facts PerformanceEvent)
open PerformanceBreach (Record)
open WorkContracts (WorkRef Review)
open WorkAcceptance (Scope ActualAcceptance)
open WorkCooperation (ReviewOfOmission)
open WorkRiskAndEnding
open Std.Time

private def day (n : Day.Ordinal) : Moment := ⟨PlainDate.ofYearMonthDayClip 2028 3 n,0⟩
private def tick (n : Day.Ordinal) : Tick := (day n).tick?.getD 0
private def work : WorkRef := ⟨"Werk KW 52","Betrieb Aydin","Frau Wolters","Dachausbau Ost"⟩
private def review : Review := ⟨work,day 29,.occurred (day 10),.yes,.yes,.yes⟩
private def scope : Scope := ⟨review,.whole,.unknown⟩
private def action := "Freigabe der Arbeitsfläche Dachausbau Ost"
private def workItem := "Dachausbau gemäß Bauplan KW52"
private def item : CreditorDefault.Performance := ⟨work.id,workItem,work.work,work.contractor,work.customer⟩
private def absent : Record PerformanceEvent := ⟨none,.yes⟩
private def defaults : Facts := {
  key := item, time := tick 14, asOf := tick 28, obligationExamined := .yes,
  ability := some ⟨item,tick 14,.yes⟩, acceptance := .notAccepted,
  actualOffer := absent, verbalOffer := absent, priorRefusal := absent,
  cooperation := {action := action, actionNeededForThisPerformance := .yes, timing := .fixedByCalendar (tick 14),
                  performed := absent, invoked := absent},
  ended := absent }
private def omitted : ReviewOfOmission := ⟨work,workItem,action,defaults,.unknown⟩
private def reminder : Reminder := ⟨work,"Nachholaufforderung 79",action,work.contractor,work.customer,
  .occurred (day 17),.found (day 23),.yes,.yes,.found none,.yes⟩
private def fulfillment : Fulfillment := ⟨work,reminder.demandId,action,.occurred (day 22),.yes⟩
private def loss : LossReview := ⟨scope.key,.occurred (day 20),.yes,.found none,.found none,.found none⟩
private def actual : ActualAcceptance := ⟨scope.key,"Protokoll 87",work.customer,.occurred (day 19),.yes⟩
private def risk : DefaultRisk := ⟨scope.key,workItem,defaults,.yes⟩
private def shipment : DispatchRisk := ⟨scope.key,"Versendung 87",.occurred (day 18),"Aydins Werkstatt",
  "Baustelle Ost","Frachtbetrieb Eroglu",.freightCarrier,.yes,.yes,.yes⟩
private def instruction : DispatchInstruction := ⟨scope.key,shipment.id,"Anweisung isolierte Abdeckung 89",.yes,
  .occurred (day 16),.occurred (day 20),.yes,.yes,.no,.yes⟩
private def material : MaterialRisk := ⟨scope.key,"Seitenträger Lot 16",work.customer,.occurred (day 11),
  .occurred (day 16),.yes,.yes⟩
private def failure : AllocableWorkFailure := ⟨loss,.nowImpossible,"Konstruktionsanweisung vom Besteller",.yes,.yes,.no⟩
private def workCosts : PriorWorkCosts := ⟨scope.key,.found 120000,.found 3500,.yes⟩

private def unresolved (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

theorem expiry_and_sufficient_timely_performance_are_different_grounds :
    (reminder.authorized omitted review).established ∧
    (reminder.dissolved omitted review).established ∧
    ({reminder with fulfillment := .found (some fulfillment)}.dissolved omitted review).established false ∧
    ({reminder with fulfillment := .found (some {fulfillment with performedAt := .occurred (day 24)})}.dissolved omitted review).established ∧
    ({reminder with firstAfterDeadline := .found (day 31)}.dissolved omitted review).established false ∧
    unresolved ({reminder with fulfillment := .found (some {fulfillment with action := "Andere Mitwirkung"})}.dissolved omitted review) ∧
    ({reminder with stillPendingAtDeadline := .no}.dissolved omitted review).established false := by decide

theorem contradictory_fulfillment_before_or_at_reminder_never_dissolves :
    let before := {fulfillment with performedAt := .occurred (day 16)}
    let contradictory := {reminder with fulfillment := .found (some before)}
    unresolved (contradictory.authorized omitted review) ∧
    unresolved (contradictory.dissolved omitted review) ∧
    unresolved ({reminder with fulfillment := .found (some {before with performedAt := .occurred (day 17)})}.authorized omitted review) ∧
    ({reminder with fulfillment := .found (some {before with performedAt := .occurred (day 17)})}.dissolved omitted review).established false ∧
    ({reminder with fulfillment := .found (some {before with completedRequiredAction := .no})}.dissolved omitted review).established := by decide

theorem prior_acceptance_later_acceptance_and_wrong_default_have_different_consequences :
    (loss.contractorBears scope).established ∧
    ({loss with acceptance := .found (some (.actual actual))}.contractorBears scope).established false ∧
    ({loss with acceptance := .found (some (.actual {actual with received := .occurred (day 21)}))}.contractorBears scope).established ∧
    unresolved ({loss with acceptance := .found (some (.actual {actual with received := loss.loss}))}.contractorBears scope) ∧
    ({loss with acceptanceDefault := .found (some risk)}.afterDefault scope).established ∧
    unresolved ({loss with acceptanceDefault := .found (some {risk with key.contract.id := "Fremder Vertrag"})}.contractorBears scope) ∧
    ({loss with dispatch := .found (some shipment)}.afterDispatch scope).established :=
  by decide

theorem independently_qualifying_instructions_match_the_actual_shipment_and_causal_loss :
    (instruction.responsibility shipment scope).established ∧
    ({instruction with urgentReason := .yes}.responsibility shipment scope).established false ∧
    ({instruction with causedDamageToCustomer := .no}.responsibility shipment scope).established false ∧
    ({instruction with dispatchId := "Versendung 51"}.responsibility shipment scope).established false := by decide

theorem self_transport_leaves_instruction_responsibility_independent_from_carrier_risk :
    let byWrongMeans := {shipment with
      carrier := "Selbsttransport durch Aydin"
      carrierKind := .other
      handedToDesignatedCarrierByContractor := .no }
    (byWrongMeans.shifted scope (day 20)).established false ∧
    (instruction.responsibility byWrongMeans scope).established ∧
    ({instruction with urgentReason := .yes}.responsibility byWrongMeans scope).established false ∧
    ({instruction with causedDamageToCustomer := .no}.responsibility byWrongMeans scope).established false ∧
    ({instruction with delivered := .occurred (day 19)}.responsibility byWrongMeans scope).established false ∧
    (instruction.responsibility {byWrongMeans with destination := byWrongMeans.placeOfPerformance} scope).established false ∧
    unresolved (instruction.responsibility {byWrongMeans with shipmentRequestedByCustomer := .unknown} scope) := by decide

theorem earlier_supply_can_qualify_but_the_material_loss_must_occur_from_contract_formation :
    let earlyLoss := {material with supplied := .occurred (day 8), loss := .occurred (day 9)}
    (material.relief scope).established ∧
    ({material with affectedTheSameSuppliedMaterial := .no}.relief scope).established false ∧
    (earlyLoss.relief scope).established false ∧
    ({earlyLoss with loss := .occurred (day 16)}.relief scope).established ∧
    ({material with supplied := .occurred (day 17)}.relief scope).established false := by decide

theorem conditional_fee_distinguishes_causation_time_responsibility_and_the_alternative_ending :
    (failure.costsOwed scope).established ∧
    ({failure with actuallyCausedFailure := .no}.costsOwed scope).established false ∧
    ({failure with contractorResponsibleCauseContributed := .yes}.costsOwed scope).established false ∧
    unresolved ({failure with contractorResponsibleCauseContributed := .unknown}.costsOwed scope) ∧
    ({failure with incident.acceptance := .found (some (.actual actual))}.costsOwed scope).established false ∧
    workCosts.amount scope lossClaimSource (failure.costsOwed scope) = some 123500 ∧
    workCosts.fromDissolution reminder omitted scope = some 123500 ∧
    workCosts.fromDissolution {reminder with fulfillment := .found (some fulfillment)} omitted scope = none ∧
    workCosts.fromDissolution {reminder with fulfillment := .found (some {fulfillment with performedAt := .occurred (day 16)})} omitted scope = none :=
  by decide

#print axioms expiry_and_sufficient_timely_performance_are_different_grounds
#print axioms contradictory_fulfillment_before_or_at_reminder_never_dissolves
#print axioms prior_acceptance_later_acceptance_and_wrong_default_have_different_consequences
#print axioms independently_qualifying_instructions_match_the_actual_shipment_and_causal_loss
#print axioms self_transport_leaves_instruction_responsibility_independent_from_carrier_risk
#print axioms earlier_supply_can_qualify_but_the_material_loss_must_occur_from_contract_formation
#print axioms conditional_fee_distinguishes_causation_time_responsibility_and_the_alternative_ending

end GermanLegalLean.BGB.IndependentWork643645
