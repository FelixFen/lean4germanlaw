import GermanLegalLean.Statutes.BGB.ConstructionInterimRelief
import GermanLegalLean.Statutes.BGB.ConstructionMortgageClaim

open GermanLegalLean GermanLegalLean.BGB
open Std.Time
open AvoidanceGrounds (Moment)
open WorkContracts (Review WorkRef)
open ConstructionContractScope (WorkScope UpkeepImportance)
open ConstructionInterimRelief
open ConstructionMortgageClaim

namespace GermanLegalLean.Independent.ConstructionReliefAndMortgage

private def date (day : Day.Ordinal) : Moment := WorkContracts.Examples.day 2032 6 day

private def contract : WorkRef := ⟨"Vertrag D62", "Bau Dritte GmbH", "Mina Lenz", "Errichtung der Kalthalle"⟩
private def review : Review := ⟨contract, date 22, .occurred (date 3), .yes, .yes, .yes⟩
private def work : WorkScope := ⟨contract, ⟨"Kalthalle am Mühlenweg", .main .buildingOrStructure, .yes⟩, .creation, .yes⟩
private def upkeep : UpkeepImportance := ⟨contract, work.target.id, work.target.id, .no, .no, .no⟩
private def actual : ExecutionStart :=
  ⟨contract, work.target.id, "Baubeginn Vorgang BW3", .occurred (date 10), .yes, .unknown⟩
private def application : InterimApplication :=
  ⟨contract, work.target.id, "3 O 421/32", contract.contractor, contract.customer,
    .occurred (date 12), date 12, .interimInjunction, .direction "Änderung Torbreite T4" .yes, .yes, .no⟩
private def applicationReview : InterimReview := ⟨application, work, upkeep, .established actual⟩
private def earlyApplication : InterimReview :=
  {applicationReview with application.application := .occurred (date 8), application.decisionAt := date 8}
private def procedure : ProcedureFile := ⟨contract, application.docket, .yes, .yes, .no⟩
private def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxHeartbeats 26000000
set_option maxRecDepth 12000

theorem filing_snapshot_and_distinct_later_decision :
    (applicationReview.waivesCredibilityOfGround review).established ∧
    (earlyApplication.waivesCredibilityOfGround review).established false ∧
    ({earlyApplication with application.decisionAt := date 14}.waivesCredibilityOfGround review).established ∧
    ({earlyApplication with application.decisionAt := date 7}.waivesCredibilityOfGround review).established false ∧
    ({earlyApplication with application.decisionAt := date 23}.waivesCredibilityOfGround review).established false := by decide

theorem same_work_actual_commencement_and_certain_event_order :
    let sameMark := {applicationReview with application.decisionAt := date 13}
    let sameStart := {actual with began := .occurred (date 13)}
    let ordered := {sameStart with earlierThanDecisionDespiteSameMark := .yes}
    openIssue ({applicationReview with history := .established {actual with target := "Kalthalle am Kiefernring"}}.waivesCredibilityOfGround review) ∧
    openIssue ({applicationReview with history := .established {actual with began := .unknown}}.waivesCredibilityOfGround review) ∧
    openIssue ({applicationReview with history := .established {actual with firstActualPhysicalExecution := .no}}.waivesCredibilityOfGround review) ∧
    openIssue ({sameMark with history := .established sameStart}.waivesCredibilityOfGround review) ∧
    ({sameMark with history := .established ordered}.waivesCredibilityOfGround review).established := by decide

theorem limited_negative_construction_record :
    ({applicationReview with history := .noExecutionThrough contract work.target.id (date 12) .yes}.waivesCredibilityOfGround
      review).established false ∧
    openIssue ({applicationReview with history := .noExecutionThrough contract work.target.id (date 11) .yes}.waivesCredibilityOfGround review) ∧
    openIssue ({applicationReview with history := .noExecutionThrough contract work.target.id (date 12) .unknown}.waivesCredibilityOfGround review) := by decide

theorem application_and_legal_issue_limit_the_ground_waiver :
    ({applicationReview with application.subject := .remunerationAdjustment "Mehrvergütung aus T4" .yes}.waivesCredibilityOfGround
      review).established ∧
    ({applicationReview with application.subject := .other "Auseinandersetzung über Abschlagsrechnung"}.waivesCredibilityOfGround
      review).established false ∧
    ({applicationReview with application.kind := .arrest}.waivesCredibilityOfGround review).established false ∧
    ({applicationReview with application.developerContract := .yes}.waivesCredibilityOfGround review).established false := by decide

theorem ground_waiver_preserves_claim_and_independent_procedure :
    (procedure.canProceedWithoutGroundProof applicationReview review).established ∧
    ({procedure with credibleUnderlyingClaim := .no}.canProceedWithoutGroundProof applicationReview review).established false ∧
    openIssue ({procedure with credibleUnderlyingClaim := .unknown}.canProceedWithoutGroundProof applicationReview review) ∧
    openIssue ({procedure with independentConditionsForInterimOrder := .disputed}.canProceedWithoutGroundProof applicationReview review) ∧
    ({procedure with docket := "9 O 112/32"}.canProceedWithoutGroundProof applicationReview review).established false := by decide

private def land : Possession.Thing := ⟨"Flurstück 906/8", .land⟩
private def parcel : SiteParcel := ⟨contract, work.target.id, land, .whole, review.asOf, .reviewed contract.customer .yes, .yes⟩
private def debt : WorkDebt := ⟨contract, "Offene Vergütung Werk M", .yes, .found 390000⟩
private def progress : ProgressFile := ⟨contract, work.target.id, review.asOf, .no⟩
private def account : CompletedWorkAccount :=
  ⟨debt.id, review.asOf, ⟨⟨contract, .whole⟩, .found 210000, .found 13000, .yes⟩, .yes, [], .yes⟩
private def pendingGrant : GrantReview := ⟨contract, land.id, debt.id, .whole, review.asOf, .yes⟩
private def demand : Demand :=
  ⟨.building work upkeep, .no, parcel, debt, progress, account, .reviewedNoSecurity debt.id .yes, pendingGrant⟩
private def bankSecurity : ObtainedSecurity :=
  ⟨contract, debt.id, "Garantie Sparbank BB/25", .under650fTwo, .occurred (date 20), .yes, .yes, .found 91000⟩

theorem construction_site_is_the_customers_identified_parcel_at_assessment :
    (demand.claimToGrant review).established ∧
    ({demand with parcel.title := .reviewed "Kein Vertragspartner" .yes}.claimToGrant review).established false ∧
    openIssue ({demand with parcel.title := .unknown}.claimToGrant review) ∧
    openIssue ({demand with parcel.examinedAt := date 21}.claimToGrant review) ∧
    ({demand with parcel.legallyTheConstructionParcel := .no}.claimToGrant review).established false ∧
    ({demand with parcel.target := "Unabhängige Werkstatt"}.claimToGrant review).established false ∧
    openIssue ({demand with grant.parcel := "Flurstück 906/9"}.claimToGrant review) := by decide

theorem architects_corresponding_claim_and_property_developer_exclusion :
    ({demand with basis := .architecture contract work.target.id .yes .yes}.claimToGrant review).established ∧
    openIssue ({demand with basis := .architecture contract work.target.id .unknown .yes}.claimToGrant review) ∧
    ({demand with developerContract := .yes}.claimToGrant review).established false ∧
    ({demand with grant.wholeRequestedExtentStillUnfulfilled := .no}.claimToGrant review).established false := by decide

theorem unfinished_work_and_separate_expenses_alter_amount_at_completion :
    (demand.claimForPriorWork review).established ∧
    demand.remainingAmount review = some 223000 ∧
    ({demand with progress.complete := .yes}.remainingAmount review) = some 390000 ∧
    ({demand with progress.complete := .yes}.claimForPriorWork review).established false ∧
    openIssue ({demand with previousWork.amount.separateExpensesCents := .unknown}.claimToGrant review) ∧
    openIssue ({demand with previousWork.examinedAt := date 21}.claimToGrant review) := by decide

theorem already_received_security_only_counts_for_assigned_claim_and_period :
    ({demand with otherSecurity := .obtained bankSecurity}.remainingAmount review) = some 132000 ∧
    openIssue ({demand with otherSecurity := .obtained {bankSecurity with obtained := .absent}}.claimToGrant review) ∧
    openIssue ({demand with otherSecurity := .obtained {bankSecurity with obtained := .occurred (date 24)}}.claimToGrant review) ∧
    openIssue ({demand with otherSecurity := .obtained {bankSecurity with claim := "Andere Vergütung"}}.claimToGrant review) ∧
    openIssue ({demand with otherSecurity := .obtained {bankSecurity with activeAndLegallyObtainedUnderRoute := .no}}.claimToGrant
      review) ∧
    openIssue ({demand with otherSecurity := .obtained {bankSecurity with coversThisRemunerationSlice := .no}}.claimToGrant
      review) := by decide

private def withoutSeparateExpenses : Demand :=
  {demand with previousWork.amount.separateExpensesCents := .found 0}

theorem full_assigned_security_on_a_proved_unpaid_amount_excludes_grant :
    let protection := {bankSecurity with coveredCentsWithoutOverlap := .found 210000}
    let protectedDemand := {withoutSeparateExpenses with otherSecurity := .obtained protection}
    (protectedDemand.excludedByObtainedSecurity review).established ∧
    (protectedDemand.claimToGrant review).established false ∧
    protectedDemand.remainingAmount review = none := by decide

-- A credited part payment applies to the previously performed work in this claim.
private def payment : AllocatedPayment :=
  ⟨contract, debt.id, "Gutgeschriebene Zahlung Q12", .occurred (date 21), 70000, .yes⟩
private def partiallyPaid : Demand :=
  {withoutSeparateExpenses with debt.currentCents := .found 140000, previousWork.payments := [payment]}

theorem unfinished_work_excludes_credited_part_payment :
    partiallyPaid.debt.currentCents.value? = some 140000 ∧
    (partiallyPaid.claimForPriorWork review).established ∧
    partiallyPaid.remainingAmount review = some 140000 := by decide

theorem receipt_of_security_covering_the_entire_net_debt_excludes_grant :
    let protection := {bankSecurity with coveredCentsWithoutOverlap := .found 140000}
    let fullyProtected := {partiallyPaid with otherSecurity := .obtained protection}
    (fullyProtected.claimToGrant review).established false ∧
    (fullyProtected.excludedByObtainedSecurity review).established ∧
    fullyProtected.remainingAmount review = none := by decide

theorem a_later_credit_does_not_change_the_prior_snapshot :
    let laterPayment := {payment with paid := .occurred (date 24)}
    let earlierDebt := {partiallyPaid with debt.currentCents := .found 210000, previousWork.payments := [laterPayment]}
    let laterReview := {review with asOf := date 25}
    let laterDebt := {partiallyPaid with
      parcel.examinedAt := laterReview.asOf
      progress.examinedAt := laterReview.asOf
      previousWork.examinedAt := laterReview.asOf}
    let finalDebt := {laterDebt with previousWork.payments := [laterPayment], grant.examinedAt := laterReview.asOf}
    earlierDebt.remainingAmount review = some 210000 ∧ finalDebt.remainingAmount laterReview = some 140000 := by decide

theorem a_later_payment_with_unknown_allocation_does_not_block_the_earlier_result :
    let future := {payment with
      paid := .occurred (date 24)
      attributableToThisPerformedWorkOrExpenses := .unknown}
    let earlierDebt := {partiallyPaid with debt.currentCents := .found 210000, previousWork.payments := [future]}
    (earlierDebt.claimToGrant review).established ∧ earlierDebt.remainingAmount review = some 210000 := by decide

theorem allocation_uncertainty_and_repeated_payment_do_not_invent_an_amount :
    let unassigned := {payment with attributableToThisPerformedWorkOrExpenses := .unknown}
    let sameIdDifferentAmount := {payment with cents := 15000}
    openIssue ({partiallyPaid with previousWork.payments := [unassigned]}.claimToGrant review) ∧
    ({partiallyPaid with previousWork.payments := [payment, payment]}.remainingAmount review) = none ∧
    ({partiallyPaid with previousWork.payments := [payment, sameIdDifferentAmount]}.remainingAmount review) = none ∧
    openIssue ({partiallyPaid with previousWork.payments := []}.claimToGrant review) := by decide

theorem proven_bounds_cover_all_successful_amounts (d : Demand) (r : Review) (net outstanding : Nat)
    (amount : d.remainingAmount r = some net) (debtAmount : d.debt.currentCents = .found outstanding) :
    net ≤ outstanding := d.remainingBoundedByKnownOutstanding r net outstanding amount debtAmount

#print axioms filing_snapshot_and_distinct_later_decision
#print axioms same_work_actual_commencement_and_certain_event_order
#print axioms limited_negative_construction_record
#print axioms application_and_legal_issue_limit_the_ground_waiver
#print axioms ground_waiver_preserves_claim_and_independent_procedure
#print axioms construction_site_is_the_customers_identified_parcel_at_assessment
#print axioms architects_corresponding_claim_and_property_developer_exclusion
#print axioms unfinished_work_and_separate_expenses_alter_amount_at_completion
#print axioms already_received_security_only_counts_for_assigned_claim_and_period
#print axioms full_assigned_security_on_a_proved_unpaid_amount_excludes_grant
#print axioms unfinished_work_excludes_credited_part_payment
#print axioms receipt_of_security_covering_the_entire_net_debt_excludes_grant
#print axioms a_later_credit_does_not_change_the_prior_snapshot
#print axioms a_later_payment_with_unknown_allocation_does_not_block_the_earlier_result
#print axioms allocation_uncertainty_and_repeated_payment_do_not_invent_an_amount
#print axioms proven_bounds_cover_all_successful_amounts

end GermanLegalLean.Independent.ConstructionReliefAndMortgage
