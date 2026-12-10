import GermanLegalLean.Statutes.BGB.WorkRemuneration
import GermanLegalLean.Statutes.BGB.WorkCooperation

namespace GermanLegalLean.BGB.IndependentWorkAcceptanceAndRemuneration

open AvoidanceGrounds (Moment Observation)
open WorkContracts (WorkRef Review)
open WorkAcceptance WorkRemuneration Std.Time

private def clock (d : Day.Ordinal) (second : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip 2027 5 d,second⟩
private def event (d : Day.Ordinal) (second : Fin 86400 := 0) : Observation := .occurred (clock d second)
private def work : WorkRef := ⟨"Auftrag KIN-21","Glasservice Milla","Jaro Peters","Einbau einer Glasfront"⟩
private def scenario : Review := ⟨work,clock 26,event 8,.yes,.yes,.yes⟩
private def world : Scope := ⟨scenario,.whole,.unknown⟩
private def partialWork : Scope := ⟨scenario,.identified "Flügeltür",.yes⟩
private def complete : Completion := ⟨world.key,event 12 36000,.yes⟩
private def request : Demand := ⟨world.key,"Anforderung KIN 100",work.contractor,work.customer,event 13 36000,.found (clock 20),.yes⟩
private def document : Form.Facts := {declarations := .single {
  readable := .yes,declarantNamed := .yes,declarationOnMedium := .yes,personallyAddressed := .yes,
  sufficientlyAccessibleRetention := .yes,unchangedReproduction := .yes}}
private def message : ConsequenceNotice :=
  ⟨world.key,request.id,"Hinweis E14",request.received,.yes,.yes,.yes,.yes,document⟩
private def deem : DeemingReview := ⟨complete,request,.no,.yes,.found (some message),[],.yes,.found none⟩
private def refusal : Refusal := ⟨world.key,request.id,work.customer,event 19 86399,.yes,.yes⟩
private def action : ActualAcceptance := ⟨world.key,"Protokoll K-9",work.customer,event 17 41000,.yes⟩
private def defect : KnownDefect := ⟨world.key,action.id,"Luftspalt unter der Tür",action.received,.yes,.yes,.no⟩

private def fee : Fee := ⟨world.key,"Werklohn KIN 11",.yes,.unknown,.yes,.found 295000⟩
private def doorFee : Fee := ⟨partialWork.key,"Vergütung für Flügeltür",.yes,.yes,.yes,.found 82000⟩
private def third : DownstreamPromise := ⟨world.key,"Weiterauftrag BB-5",work.customer,"Amira Boden",event 2,.yes⟩
private def paid : DownstreamEvent := ⟨world.key,third.id,event 16,.yes,.yes,.yes,.found 124000⟩
private def acceptedByThird : DownstreamEvent := {paid with occurred := event 19,relatedFeeCents := .found 178000}
private def security : SecurityRequirement := ⟨world.key,third.id,paid.occurred,.found none,.unknown⟩
private def requestInfo : InformationRequest :=
  ⟨world.key,third.id,"Auskunftsverlangen ZP45",work.contractor,work.customer,event 14,.found (clock 22),.yes,.yes,.yes⟩
private def infoSecurity : SecurityRequirement := {security with assessedAt := event 22}
private def upstream : Security := ⟨world.key,third.id,"Aval B6","Gegenaval A9",event 18,.yes,.yes⟩
private def withSecurity : SecurityRequirement :=
  {security with securityGivenByCustomerToThirdForPossibleDefects := .found (some "Aval B6"), equivalent := .found (some upstream)}
private def retainer : Withholding :=
  ⟨world.key,fee.id,defect.defect,.yes,.found 60000,.found 81000,.regularDouble .yes⟩
private def interest : InterestReview := ⟨world.key,fee.id,.yes,.no⟩

private def openCase (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

theorem actual_and_minor_defect_duties_depend_on_a_finished_acceptable_work :
    let regular : DutyReview := ⟨complete,.yes,.no,.no⟩
    let minor := {regular with conformsWithoutDefects := .no,onlyMinorDefects := .yes}
    (regular.owed world).established && (minor.owed world).established &&
    (minor.refusalOnMinorDefectBarred world).established &&
    ({minor with onlyMinorDefects := .no}.owed world).established false &&
    ({minor with excludedByNatureOfWork := .yes}.owed world).established false &&
    ({minor with completion.workActuallyFinished := .no}.owed world).established false := by decide

theorem a_grounded_refusal_before_expiry_blocks_the_fiction_and_post_deadline_is_late :
    (deem.effect world).established &&
    ({deem with refusals := [refusal]}.effect world).established false &&
    ({deem with refusals := [{refusal with received := event 20}]}.effect world).established &&
    ({deem with refusals := [{refusal with identifiesAtLeastOneAllegedDefect := .no}]}.effect world).established &&
    openCase ({deem with refusals := [{refusal with identifiesAtLeastOneAllegedDefect := .unknown}]}.effect world) &&
    openCase ({deem with refusalHistoryCompleteThroughDeadline := .no}.effect world) := by decide

theorem refusal_to_a_different_contractor_or_customer_cannot_replace_a_completed_case_file :
    let wrong := {refusal with byCustomer := "Fremde Person"}
    ({deem with refusals := [wrong]}.effect world).established &&
    openCase ({deem with refusals := [wrong],refusalHistoryCompleteThroughDeadline := .unknown}.effect world) &&
    ({deem with refusals := [{refusal with received := event 12 42000}]}.effect world).established := by decide

theorem consumer_notice_requires_both_warnings_durable_personal_form_and_corresponding_receipt :
    let oral := {document with declarations := .single {declarationOnMedium := .no}}
    let later := {message with received := event 14}
    (deem.effect world).established &&
    ({deem with hint := .found (some {message with explainsSilence := .no})}.effect world).established false &&
    ({deem with hint := .found (some {message with explainsRefusalWithoutDefect := .no})}.effect world).established false &&
    ({deem with hint := .found (some {message with form := oral})}.effect world).established false &&
    ({deem with hint := .found (some later)}.effect world).established false &&
    ({deem with hint := .found none,customerActsAsConsumer := .yes}.effect world).established false &&
    ({deem with hint := .found none,customerActsAsConsumer := .no}.effect world).established := by decide

theorem actual_acceptance_before_expiry_and_the_defect_specific_reservation_are_distinct :
    ({deem with actual := .found (some action)}.effect world).established false &&
    (defect.restriction action world).established &&
    ({defect with rightsReservedForThisDefectOnAcceptance := .yes}.restriction action world).established false &&
    ({defect with factsAt := event 18}.restriction action world).established false &&
    openCase ({defect with knownToCustomerAtAcceptance := .unknown}.restriction action world) &&
    ((Acceptance.deemed deem).checked world deemedSource).established := by decide

theorem the_order_between_completion_and_the_demand_remains_open_at_one_time_mark :
    let same := {deem with demand.received := complete.occurred,customerActsAsConsumer := .no,hint := .found none}
    openCase (same.demand.qualified world same.completion) && openCase (same.effect world) := by decide

theorem an_acceptance_at_the_exclusive_boundary_does_not_displace_the_fiction :
    let atBoundary := {action with received := event 20}
    let evaluated := {deem with actual := .found (some atBoundary)}
    (evaluated.acceptedByExpiry world (clock 20)).established false && (evaluated.effect world).established := by decide

theorem a_warning_is_not_verified_with_a_demand_to_a_different_addressee :
    let evaluated := {deem with demand.addressee := "Fremde Person"}
    (evaluated.hintDelivered world).established false && evaluated.hintForm.established && (evaluated.effect world).established false := by decide

theorem an_acceptance_for_a_different_contract_leaves_this_works_fiction_open :
    let foreign := {action with key.contract.id := "Genau anderer Vertrag"}
    let evaluated := {deem with actual := .found (some foreign)}
    openCase (evaluated.acceptedByExpiry world (clock 20)) && openCase (evaluated.effect world) := by decide

theorem payment_at_acceptance_distinguishes_the_whole_and_a_separately_priced_part :
    let whole := fee.onAcceptance world (.actual action)
    let partAccepted := Acceptance.actual {action with key := partialWork.key}
    let priced := doorFee.onAcceptance partialWork partAccepted
    whole.guard.established && whole.payableBy.bind Moment.tick? == (clock 17 41000).tick? &&
    priced.guard.established && priced.appliesToFeeCents == some 82000 &&
    (doorFee.onAcceptance partialWork (.actual action)).guard.established false &&
    ({doorFee with partPriceDeterminedSeparately := .no}.onAcceptance partialWork partAccepted).guard.established false &&
    openCase ({doorFee with partPriceDeterminedSeparately := .unknown}.onAcceptance partialWork partAccepted).guard := by decide

theorem downstream_paths_require_their_specific_promise_event_amount_and_invoice_information :
    let p := fee.accelerated world third (.thirdPaid paid) security
    let a := fee.accelerated world third (.thirdAccepted acceptedByThird .yes) {security with assessedAt := acceptedByThird.occurred}
    let q := fee.accelerated world third (.informationExpired requestInfo) infoSecurity
    p.guard.established && p.appliesToFeeCents == some 124000 &&
    a.guard.established && a.appliesToFeeCents == some 178000 && q.guard.established && q.appliesToFeeCents == some 295000 &&
    (fee.accelerated world third (.thirdPaid {paid with coversThisWork := .no}) security).guard.established false &&
    (fee.accelerated world third (.informationExpired {requestInfo with asksForStatutoryFacts := .no}) infoSecurity).guard.established false &&
    openCase (fee.accelerated world third (.informationExpired {requestInfo with fullyReviewedFailureToProvideInformation := .unknown}) infoSecurity).guard := by decide

theorem later_counter_security_delays_maturity_and_stale_security_evidence_does_not_transfer :
    let p := fee.accelerated world third (.thirdPaid paid) withSecurity
    let earlier := {withSecurity with equivalent := .found (some {upstream with givenAt := event 15})}
    let other := {withSecurity with equivalent := .found (some {upstream with identifiedThirdPartySecurity := "Fremde Sicherheit"})}
    p.guard.established && p.payableBy.bind Moment.tick? == (clock 18).tick? &&
    (fee.accelerated world third (.thirdPaid paid) earlier).payableBy.bind Moment.tick? == (clock 16).tick? &&
    (fee.accelerated world third (.thirdPaid paid) other).guard.established false &&
    (fee.accelerated {world with context.asOf := clock 17} third (.thirdPaid paid) withSecurity).guard.established false := by decide

theorem early_payment_can_accelerate_remuneration_only_from_conclusion_and_current_security_review :
    let advance := {paid with occurred := event 5}
    let stale := fee.accelerated world third (.thirdPaid advance) {security with assessedAt := advance.occurred}
    let evaluated := fee.accelerated world third (.thirdPaid advance) {security with assessedAt := scenario.concluded}
    stale.guard.established false && evaluated.guard.established &&
    evaluated.payableBy.bind Moment.tick? == (clock 8).tick? := by decide

theorem an_information_deadline_requires_an_existing_downstream_promise_at_receipt :
    let laterPromise := {third with agreedAt := event 24}
    let evaluated := fee.accelerated world laterPromise (.informationExpired requestInfo) infoSecurity
    evaluated.guard.established false &&
    (fee.accelerated world {third with agreedAt := event 15} (.informationExpired requestInfo) infoSecurity).guard.established false := by decide

theorem an_unsuccessful_information_deadline_is_effective_even_with_an_unquantified_fee :
    let disputedFee := {fee with amountCents := .unknown}
    (requestInfo.unsuccessful third world).established &&
    (disputedFee.accelerated world third (.informationExpired requestInfo) infoSecurity).guard.established &&
    (disputedFee.accelerated world third (.informationExpired requestInfo) infoSecurity).appliesToFeeCents == none := by decide

theorem retention_caps_and_interest_at_actual_and_deemed_acceptance_follow_distinct_grounds :
    let maturity := fee.onAcceptance world (.actual action)
    (retainer.eligible maturity world).established && retainer.allowedCents maturity world == some 81000 &&
    ({retainer with remainingMatureFeeCents := .found 200000}.allowedCents maturity world) == some 120000 &&
    ({retainer with defectRemovalClaimAvailable := .no}.eligible maturity world).established false &&
    (interest.fromAcceptance fee world (.actual action)).established &&
    (interest.fromAcceptance fee world (.deemed deem)).established &&
    ({interest with paymentDeferredAtAcceptance := .yes}.fromAcceptance fee world (.deemed deem)).established false &&
    (interest.fromAcceptance fee {world with context.asOf := clock 19} (.deemed deem)).established false := by decide

theorem a_fully_paid_fee_leaves_no_amount_eligible_for_retention :
    let m := fee.onAcceptance world (.actual action)
    let paidAll := {retainer with remainingMatureFeeCents := .found 0}
    (paidAll.eligible m world).established false && paidAll.allowedCents m world == none := by decide

#print axioms actual_and_minor_defect_duties_depend_on_a_finished_acceptable_work
#print axioms a_grounded_refusal_before_expiry_blocks_the_fiction_and_post_deadline_is_late
#print axioms refusal_to_a_different_contractor_or_customer_cannot_replace_a_completed_case_file
#print axioms consumer_notice_requires_both_warnings_durable_personal_form_and_corresponding_receipt
#print axioms actual_acceptance_before_expiry_and_the_defect_specific_reservation_are_distinct
#print axioms the_order_between_completion_and_the_demand_remains_open_at_one_time_mark
#print axioms an_acceptance_at_the_exclusive_boundary_does_not_displace_the_fiction
#print axioms a_warning_is_not_verified_with_a_demand_to_a_different_addressee
#print axioms an_acceptance_for_a_different_contract_leaves_this_works_fiction_open
#print axioms payment_at_acceptance_distinguishes_the_whole_and_a_separately_priced_part
#print axioms downstream_paths_require_their_specific_promise_event_amount_and_invoice_information
#print axioms later_counter_security_delays_maturity_and_stale_security_evidence_does_not_transfer
#print axioms early_payment_can_accelerate_remuneration_only_from_conclusion_and_current_security_review
#print axioms an_information_deadline_requires_an_existing_downstream_promise_at_receipt
#print axioms an_unsuccessful_information_deadline_is_effective_even_with_an_unquantified_fee
#print axioms retention_caps_and_interest_at_actual_and_deemed_acceptance_follow_distinct_grounds
#print axioms a_fully_paid_fee_leaves_no_amount_eligible_for_retention

end GermanLegalLean.BGB.IndependentWorkAcceptanceAndRemuneration
