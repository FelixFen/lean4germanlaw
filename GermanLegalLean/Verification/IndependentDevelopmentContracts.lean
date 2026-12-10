import GermanLegalLean.Statutes.BGB.DevelopmentPayments
import GermanLegalLean.Statutes.BGB.ConsumerProgressSecurity

namespace GermanLegalLean.Independent.DevelopmentContracts

open GermanLegalLean GermanLegalLean.BGB
open Std.Time
open WorkContracts (WorkRef)
open DevelopmentContracts DevelopmentPaymentSafeguards DevelopmentPayments

private def march (d : Day.Ordinal) : AvoidanceGrounds.Moment :=
  WorkContracts.Examples.day 2032 3 d
private def tick (d : Day.Ordinal) : Tick := (march d).tick?.getD 0
private def work : WorkRef :=
  ⟨"UR 228/32", "Brückenwiese Bau GmbH", "Jan Berg", "Umbau Haus U mit zwei Einheiten"⟩
private def firstUnit := "Haus U · Wohnungsgrundbuch Blatt 904"
private def secondUnit := "Haus U · Wohnungsgrundbuch Blatt 909"
private def firstTitle : TitleClaim :=
  ⟨work, "Anspruch Wohnung A", work.customer, work.contractor, firstUnit, .ownershipTransfer⟩
private def secondTitle : TitleClaim :=
  {firstTitle with claimId := "Anspruch Wohnung B", land := secondUnit}
private def project : DevelopmentContracts.Case :=
  ⟨⟨work, march 29, .occurred (march 2), .yes, .yes, .yes⟩, .house, .conversion, firstUnit, .yes,
    .duty firstTitle .yes, .naturalPerson .yes⟩
private def secondProject : DevelopmentContracts.Case :=
  {project with land := secondUnit, title := .duty secondTitle .yes}
private def buildingRight : DevelopmentContracts.Case :=
  {project with title := .duty {firstTitle with right := .buildingRightTransfer} .yes}
private def stages : List Stage :=
  [.groundworks, .shell, .roof, .heating, .plumbing, .electrical, .windows, .interiorPlaster,
    .screed, .sanitaryTiles, .occupiableAndHandover, .facade, .completed]
private def ground : Tranche := ⟨"Erdarbeiten", [.groundworks], 12000000⟩
private def shell : Tranche := ⟨"Rohbau", [.shell], 11200000⟩
private def entry : Tranche := ⟨"Bezugsfertigkeit", [.occupiableAndHandover], 3360000⟩
private def plan : RatePlan := ⟨work, 40000000, .yes, stages, .yes, [ground, shell, entry], .yes⟩
private def shellBill : Demand := ⟨work, "Forderung R-24", shell.id, march 15, shell.agreedCents, .yes, .yes⟩
private def entryBill : Demand := {shellBill with installmentId := entry.id, amountCents := entry.agreedCents}
private def release : EncumbranceRelease :=
  ⟨.yes, .yes, .cancellationAfterProgressPayment .yes, .yes, .yes, .yes, .unknown⟩
private def safeguardOfFirstUnit : OrdinarySafeguards :=
  ⟨work, some firstTitle, some (tick 15), .yes, .yes, .yes, .no, .yes, .unit .yes, .securedRelease release, .permit .yes⟩
private def finished (stage : Stage) (name : String) (d : Day.Ordinal) (e := Evidence.yes) : ProgressEntry :=
  ⟨stage, .reached ⟨name, tick d, e⟩ .yes, .unknown⟩
private def record : ProgressFile := ⟨work, [
  finished .groundworks "Protokoll ERD" 5, finished .shell "Protokoll ROH" 11,
  finished .occupiableAndHandover "Protokoll BEZUG" 14], .yes⟩
private def guarantee : AlternateSafeguards := ⟨work, some (tick 15), .reimbursementSecurity .yes .yes .yes⟩
private def greaterRate : SecuredRate := ⟨work, shell.id, 14300000, .yes⟩
private def securedBill : Demand := {shellBill with amountCents := 14300000}
private def openIssue (g : Guard) : Bool := !(g.established || g.established false)
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 18000
set_option maxHeartbeats 23000000

theorem development_contract_needs_both_components_and_keeps_the_queried_title_exact :
    project.qualifies.established ∧ buildingRight.qualifies.established ∧
    ({project with title := .noDutyAfterReview}.qualifies).established false ∧
    ({project with isWorkOwedUnderThisContract := .no}.qualifies).established false ∧
    ({project with title := .duty secondTitle .yes}.qualifies).established false ∧
    openIssue {project with title := .unknown}.qualifies ∧
    (project.purchaseLaw firstTitle).established ∧
    (project.purchaseLaw secondTitle).established false ∧
    (project.constructionLaw work).established := by
  decide

theorem exclusions_are_closed_over_the_named_provisions_and_absatz :
    ([WorkRule.freeTermination, .terminationForCause, .variation, .variationPrice,
      .interimRelief, .constructionMortgage, .descriptionAsTerms, .withdrawal, .advanceCap].all
       fun rule => (project.workRuleExcluded work rule).established) ∧
    ([WorkRule.interpretationOfDescription, .constructionSchedule, .consumerPerformanceSecurity,
      .progressSecurity, .constructionDocuments, .other].all
       fun rule => (project.workRuleExcluded work rule).established false) := by
  decide

theorem ownership_and_inheritable_right_use_different_first_and_remaining_portions :
    plan.fractionCents .ownershipTransfer [.groundworks] = (120000000000, 10000) ∧
    plan.fractionCents .buildingRightTransfer [.groundworks] = (80000000000, 10000) ∧
    plan.fractionCents .ownershipTransfer [.shell] = (112000000000, 10000) ∧
    plan.fractionCents .buildingRightEstablishment [.shell] = (128000000000, 10000) ∧
    (plan.withinAmount .ownershipTransfer shell).established ∧
    (plan.withinAmount .ownershipTransfer {shell with agreedCents := shell.agreedCents + 1}).established false := by
  decide

private def noHeating : RatePlan :=
  {plan with contractCents := 97000000, applicableStages := stages.filter (· != .heating)}
private def adjusted : Tranche := {shell with agreedCents := 28000000}
private def many (n : Nat) : RatePlan :=
  {plan with agreedTranches := (stages.take n).map fun s => ⟨s.label, [s], 1⟩}

theorem absence_of_a_stage_changes_the_rest_basis_but_keeps_the_first_portion :
    noHeating.fractionCents .ownershipTransfer [.groundworks] = (282270000000, 9700) ∧
    noHeating.fractionCents .ownershipTransfer [.shell] = (271600000000, 9700) ∧
    (noHeating.withinAmount .ownershipTransfer adjusted).established ∧
    (noHeating.withinAmount .ownershipTransfer {adjusted with agreedCents := adjusted.agreedCents + 1}).established false ∧
    openIssue ({noHeating with stageCoverageChecked := .unknown}.checked project) := by
  decide

theorem seven_stages_and_repeated_explicit_components_are_independent_checks :
    ((many 7).checked project).established ∧ ((many 8).checked project).established false ∧
    ({plan with agreedTranches := [ground, {shell with components := [.groundworks]}]}.checked project).established false ∧
    ({noHeating with agreedTranches := [⟨"Entfallene Heizung", [.heating], 500⟩]}.checked project).established false := by
  decide

theorem ordinary_safeguards_and_actual_contract_term_and_work_are_cumulative :
    (ordinaryPayment project shellBill plan safeguardOfFirstUnit record).established ∧
    (ordinaryPayment project {shellBill with agreementForDemandLegallyEstablished := .no}
      plan safeguardOfFirstUnit record).established false ∧
    openIssue (ordinaryPayment project {shellBill with pinnedOrdinancesApply := .unknown}
      plan safeguardOfFirstUnit record) ∧
    (ordinaryPayment project shellBill plan {safeguardOfFirstUnit with developerMayWithdrawUnderContract := .yes}
      record).established false ∧
    (ordinaryPayment project shellBill plan {safeguardOfFirstUnit with propertyRecord := .unit .no}
      record).established false ∧
    (ordinaryPayment project shellBill plan {safeguardOfFirstUnit with release := .securedRelease {release with statementsDeliveredToPurchaser := .no}}
      record).established false ∧
    (ordinaryPayment project shellBill plan safeguardOfFirstUnit
      {record with entries := [finished .shell "Rohbau zu spät" 20]}).established false := by
  decide

theorem occupation_does_not_replace_the_offer_of_possession_in_exchange :
    (ordinaryPayment project entryBill plan safeguardOfFirstUnit record).established ∧
    (ordinaryPayment project entryBill plan safeguardOfFirstUnit
      {record with possessionOfferedInExchange := .no}).established false ∧
    openIssue (ordinaryPayment project entryBill plan safeguardOfFirstUnit
      {record with possessionOfferedInExchange := .unknown}) := by
  decide

theorem supplied_calendar_boundary_distinguishes_the_leap_day_from_first_march :
    let februaryEnd := WorkContracts.Examples.day 2032 2 29
    let permit := BuildingApproval.developerConfirmation .yes .yes .yes (some (march 1)) .yes
    (permit.ready februaryEnd).established false ∧ (permit.ready (march 1)).established ∧
    (BuildingApproval.ready (.developerConfirmation .yes .no .yes (some (march 1)) .yes) (march 1)).established false ∧
    openIssue (BuildingApproval.ready (.developerConfirmation .yes .yes .yes none .unknown) (march 1)) := by
  decide

theorem alternative_safety_can_replace_ordinary_payments_and_needs_agreement :
    (ordinaryPayment project securedBill plan safeguardOfFirstUnit record).established false ∧
    (alternativePayment project securedBill greaterRate guarantee).established ∧
    (alternativePayment project {securedBill with agreementForDemandLegallyEstablished := .no} greaterRate guarantee).established false ∧
    (alternativePayment project securedBill greaterRate {guarantee with ground := .reimbursementSecurity .no .yes .yes}).established false ∧
    (alternativePayment project securedBill greaterRate {guarantee with ground := .reimbursementSecurity .yes .yes .no}).established false ∧
    openIssue (alternativePayment project securedBill greaterRate {guarantee with ground := .reimbursementSecurity .yes .yes .unknown}) := by
  decide

theorem qualified_waiver_requires_the_separate_deed_and_merchant_register_excerpt :
    (alternativePayment project securedBill greaterRate
      {guarantee with ground := .separateWaiver (.merchant .yes .yes) .yes}).established ∧
    (alternativePayment project securedBill greaterRate
      {guarantee with ground := .separateWaiver (.merchant .yes .no) .yes}).established false ∧
    (alternativePayment project securedBill greaterRate
      {guarantee with ground := .separateWaiver .publicEntityOrPublicFund .no}).established false ∧
    (alternativePayment project securedBill greaterRate
      {guarantee with ground := .separateWaiver .other .yes}).established false := by
  decide

theorem consumer_security_remains_applicable_independently_of_the_payment_route :
    (consumerPerformanceSecurity project).established ∧
    (consumerPerformanceSecurity {project with purchaserKind := .naturalPerson .no}).established false ∧
    openIssue (consumerPerformanceSecurity {project with purchaserKind := .unknown}) ∧
    (project.workRuleExcluded work .advanceCap).established ∧
    (project.workRuleExcluded work .consumerPerformanceSecurity).established false := by
  decide

theorem proof_for_one_title_of_same_contract_does_not_validate_the_other_title :
    (project.purchaseLaw secondTitle).established false ∧
    (secondProject.purchaseLaw secondTitle).established ∧
    openIssue (ordinaryPayment secondProject shellBill plan safeguardOfFirstUnit record) ∧
    (ordinaryPayment secondProject shellBill plan {safeguardOfFirstUnit with securedTitle := some secondTitle} record).established ∧
    openIssue (ordinaryPayment project shellBill plan {safeguardOfFirstUnit with reviewedAt := some (tick 14)} record) := by
  decide

private def rejectedSecondEntry : ProgressEntry := finished .windows "Protokoll ROH" 20 .no

theorem negated_other_stage_evidence_is_not_an_id_collision :
    let recordedWithDisprovenEntry := {record with entries := record.entries ++ [rejectedSecondEntry]}
    (record.confirmedStage shellBill .shell).established ∧
    (recordedWithDisprovenEntry.confirmedStage shellBill .shell).established ∧
    !(disputed (recordedWithDisprovenEntry.confirmedStage shellBill .shell)) := by
  decide

theorem all_relevant_encumbrances_can_be_absent_with_factual_proof :
    (ordinaryPayment project shellBill plan
      {safeguardOfFirstUnit with release := .noneAfterReview .yes} record).established ∧
    openIssue (ordinaryPayment project shellBill plan
      {safeguardOfFirstUnit with release := .noneAfterReview .unknown} record) ∧
    (ordinaryPayment project shellBill plan
      {safeguardOfFirstUnit with release := .noneAfterReview .no} record).established false := by
  decide

private def publicProject : DevelopmentContracts.Case :=
  {project with purchaserKind := .publicEntityOrPublicFund}

theorem public_entity_waiver_and_natural_person_consumer_have_one_role_source :
    (alternativePayment project securedBill greaterRate
      {guarantee with ground := .separateWaiver .publicEntityOrPublicFund .yes}).established false ∧
    (alternativePayment publicProject securedBill greaterRate
      {guarantee with ground := .separateWaiver .publicEntityOrPublicFund .yes}).established ∧
    (consumerPerformanceSecurity publicProject).established false ∧
    (consumerPerformanceSecurity project).established ∧
    (alternativePayment project securedBill greaterRate
      {guarantee with ground := .separateWaiver (.merchant .yes .yes) .yes}).established := by
  decide

theorem two_confirmed_times_for_the_same_milestone_event_still_create_dispute :
    let expanded := {record with entries := record.entries ++ [finished .windows "Protokoll ROH" 12]}
    openIssue (expanded.confirmedStage shellBill .shell) ∧ disputed (expanded.confirmedStage shellBill .shell) := by
  decide

private def groundBill : Demand :=
  {shellBill with requestId := "Forderung Erd-01", installmentId := ground.id, amountCents := ground.agreedCents}
private def consumer : ConsumerProgressSecurity.ConstructionContext :=
  ⟨⟨work.id, work.customer, work.contractor, tick 2, .yes, .yes, .given .yes, .given .yes, .yes⟩,
    tick 29, ⟨work.work, .main .buildingOrStructure, .yes⟩, work.work, .conversion .yes, .yes,
    .ownershipTransfer .yes⟩
private def securityBridge : FirstSecurityCrossCheck :=
  ⟨ground.id, consumer,
   ⟨⟨work.id, ⟨"Zahlung Erd-01", tick 18, .yes⟩, .found 12000000, .yes⟩,
    ⟨work.id, ⟨"Preis laut UR 228/32", tick 2, .yes⟩, .found 40000000, .yes⟩, .yes⟩⟩

theorem cross_package_security_calculates_the_amount_for_the_same_first_payment :
    securityBridge.numerator project groundBill plan safeguardOfFirstUnit record = some 200000000 ∧
    {securityBridge with installmentId := "fremde Rate"}.numerator project groundBill plan safeguardOfFirstUnit record = none ∧
    {securityBridge with first.remuneration.cents := .found 39000000}.numerator project groundBill plan safeguardOfFirstUnit record = none ∧
    {securityBridge with first.instalment.occasion.atTime := tick 14}.numerator project groundBill plan safeguardOfFirstUnit record = none ∧
    {securityBridge with context.contract.customer := "Fremder Verbraucher"}.numerator project groundBill plan safeguardOfFirstUnit record = none := by
  decide

theorem separately_applicable_security_remains_open_to_evaluate_without_section650i_scope :
    (consumerPerformanceSecurity project).established ∧
    openIssue ({securityBridge with context.workKind := .conversion .no}.supportedForOrdinaryRate
      project groundBill plan safeguardOfFirstUnit record) := by
  decide

theorem a_disproven_duplicate_of_the_same_stage_does_not_block_the_confirmed_event :
    let expanded := {record with entries := record.entries ++ [finished .shell "Ausdrücklich verneintes späteres Rohbaudatum" 13 .no]}
    (expanded.confirmedStage shellBill .shell).established ∧
    !(disputed (expanded.confirmedStage shellBill .shell)) := by
  decide

theorem express_denial_of_the_stage_remains_distinct_from_a_disproven_occurrence :
    let denial : ProgressEntry := ⟨.shell, .notReached, .unknown⟩
    let expanded := {record with entries := record.entries ++ [denial]}
    let onlyDenied := {record with entries := [finished .shell "Falsche Beobachtung" 13 .no]}
    (onlyDenied.confirmedStage shellBill .shell).established false ∧
    openIssue (expanded.confirmedStage shellBill .shell) ∧ disputed (expanded.confirmedStage shellBill .shell) := by
  decide

#print axioms express_denial_of_the_stage_remains_distinct_from_a_disproven_occurrence
#print axioms development_contract_needs_both_components_and_keeps_the_queried_title_exact
#print axioms exclusions_are_closed_over_the_named_provisions_and_absatz
#print axioms ownership_and_inheritable_right_use_different_first_and_remaining_portions
#print axioms absence_of_a_stage_changes_the_rest_basis_but_keeps_the_first_portion
#print axioms seven_stages_and_repeated_explicit_components_are_independent_checks
#print axioms ordinary_safeguards_and_actual_contract_term_and_work_are_cumulative
#print axioms occupation_does_not_replace_the_offer_of_possession_in_exchange
#print axioms supplied_calendar_boundary_distinguishes_the_leap_day_from_first_march
#print axioms alternative_safety_can_replace_ordinary_payments_and_needs_agreement
#print axioms qualified_waiver_requires_the_separate_deed_and_merchant_register_excerpt
#print axioms consumer_security_remains_applicable_independently_of_the_payment_route
#print axioms proof_for_one_title_of_same_contract_does_not_validate_the_other_title
#print axioms negated_other_stage_evidence_is_not_an_id_collision
#print axioms all_relevant_encumbrances_can_be_absent_with_factual_proof
#print axioms public_entity_waiver_and_natural_person_consumer_have_one_role_source
#print axioms two_confirmed_times_for_the_same_milestone_event_still_create_dispute
#print axioms cross_package_security_calculates_the_amount_for_the_same_first_payment
#print axioms separately_applicable_security_remains_open_to_evaluate_without_section650i_scope
#print axioms a_disproven_duplicate_of_the_same_stage_does_not_block_the_confirmed_event

end GermanLegalLean.Independent.DevelopmentContracts
