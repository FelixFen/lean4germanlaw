import GermanLegalLean.Statutes.BGB.ConstructionPerformanceSecurity
import GermanLegalLean.Statutes.BGB.ConstructionSecurityConsequences
import GermanLegalLean.Statutes.BGB.ConstructionTerminationForm

open GermanLegalLean GermanLegalLean.BGB
open Std.Time
open WorkContracts (WorkRef Review)
open ConstructionContractScope (WorkScope UpkeepImportance)
open ConstructionMortgageClaim (ConstructionBasis)
open ConstructionPerformanceSecurity
open ConstructionSecurityConsequences
open ConstructionTerminationForm (Document)

namespace GermanLegalLean.Independent.ConstructionSecurity

private def day := WorkContracts.Examples.day
private def ref : WorkRef := ⟨"Bauvertrag T-201", "Bau Gasser GmbH", "Kardax AG", "Werkhof West"⟩
private def review : Review := ⟨ref, day 2034 6 22, .occurred (day 2033 4 8), .yes, .yes, .yes⟩
private def work : WorkScope := ⟨ref, ⟨"Westhalle", .main .buildingOrStructure, .yes⟩, .creation, .yes⟩
private def upkeep : UpkeepImportance := ⟨ref, work.target.id, work.target.id, .no, .no, .no⟩
private def construction : ConstructionBasis := .building work upkeep
private def regime : Regime := ⟨construction, .no, .no, .no, .no, .otherConfirmed, .no, .no⟩
private def fee : FeeComponent := ⟨ref, "Werkvergütung T62", "Hauptlohn L61", .original, .yes, .found 190000⟩
private def amendment : FeeComponent := ⟨ref, fee.demand, "Nachtragslohn L72", .additional "Auftrag R19", .yes, .found 40000⟩
private def demand : SecurityDemand := ⟨fee.demand, [fee, amendment], [], .yes, .yes, .no, .no⟩
private def legalOffset : Offset :=
  ⟨ref, demand.id, "Gegenanspruch G11", review.asOf, .yes, .yes, .no, .found 35600⟩
private def bank : Instrument :=
  ⟨ref, demand.id, "Garantie B102", "Treubank", .bank .yes, .otherPaymentPromise,
    .occurred (day 2033 5 19), .yes, .found 253000, .noneConfirmed⟩
private def delivered : ReceivedSecurity :=
  ⟨bank, .occurred (day 2033 6 1), .yes, .yes, .found 230000, .yes⟩
private def costs : AnnualCost :=
  ⟨ref, bank.id, "Ein nachgewiesenes Jahr", .occurred (day 2033 6 1), .occurred (day 2034 6 1), (1,1),
    .found 253000, .found 7500, .yes, .yes, .no, .no⟩
private def undecided (g : Guard) : Bool := !(g.established || g.established false)

set_option maxHeartbeats 26000000
set_option maxRecDepth 14000

theorem base_plus_extra_order_and_only_qualified_setoff :
    demand.netPrincipal regime review = some 230000 ∧
    demand.totalHundredths regime review = some 25300000 ∧
    ({demand with offsets := [legalOffset]}.netPrincipal regime review) = some 194400 ∧
    ({demand with offsets := [{legalOffset with undisputed := .no}]}.netPrincipal regime review) = some 230000 ∧
    ({demand with offsets := [{legalOffset with undisputed := .unknown}]}.netPrincipal regime review) = none ∧
    ({demand with acceptedWork := .yes}.despitePerformance regime review).established := by decide

theorem actual_received_security_and_annual_cost_limits :
    (bank.sufficient demand regime review).established ∧
    (delivered.qualified demand regime review).established ∧
    ({delivered with received := .absent}.qualified demand regime review).established false ∧
    costs.exactAmount delivered demand regime review = some (506000,100) ∧
    ({costs with thatObjectionWasUnfounded := .yes}.exactAmount delivered demand regime review) = some (506000,100) ∧
    ({costs with requiredBecauseOfCustomersObjection := .yes, thatObjectionWasUnfounded := .yes}.exactAmount
      delivered demand regime review) = none := by decide

-- The valid guarantee covered the full charged year. Review takes place after expiry.
-- The customer's accrued reimbursement claim has not been paid or released.
theorem proved_costs_survive_expiry_while_mortgage_preclusion_checks_current_effect :
    let expired := {delivered with stillEffectiveAtAssessment := .no}
    let debt : ConstructionMortgageClaim.WorkDebt := ⟨ref, demand.id, .yes, .found 230000⟩
    (costs.reimbursable expired demand regime review).established ∧
    costs.exactAmount expired demand regime review = some (506000,100) ∧
    (expired.qualified demand regime review).established false ∧
    (expired.toMortgageHistory demand regime review debt).isNone ∧
    undecided ({costs with securityEffectiveDuringPeriod := .unknown}.reimbursable expired demand regime review) ∧
    ({costs with securityEffectiveDuringPeriod := .no}.reimbursable expired demand regime review).established false := by decide

theorem public_and_consumer_exceptions_depend_on_proved_distinct_branches :
    let consumer := {regime with customerConsumer := .yes, protectedContract := .consumerConstruction .yes}
    let managed := {consumer with authorizedFinancingManager := .yes, actuallyManagedByThatPerson := .yes}
    ({regime with publicLawEntity := .yes, insolvencyLegallyUnavailable := .yes}.applies review).established false ∧
    ({regime with publicLawEntity := .yes, insolvencyLegallyUnavailable := .no}.applies review).established ∧
    ({regime with customerConsumer := .yes, protectedContract := .consumerConstruction .yes}.applies review).established false ∧
    (managed.applies review).established := by decide

-- The replacement refers to the exact entire original remuneration item.
private def successor : FeeComponent := {fee with item := "Ersatz des Hauptlohns L61", basis := .substitute fee.item}
theorem same_original_and_replacement_are_excluded_from_double_counting :
    ({demand with parts := [successor, amendment]}.netPrincipal regime review) = some 230000 ∧
    ({demand with parts := [fee, successor, amendment]}.netPrincipal regime review) = none := by decide

private def written : Form.Facts :=
  {declarations := .single {actualDocument := .yes, handwrittenNameSignature := .yes}}
private def qualifiedSignature : Form.Facts :=
  {declarations := .single {actualElectronicDocument := .yes, addedName := .yes, ownQualifiedSignature := .yes},
    electronicReplacementExcluded := .no}
private def signed : Document :=
  ⟨ref,"Kündigung W83",ref.contractor,ref.customer,.occurred (day 2033 10 2),written,.yes⟩
private def notice : WorkTermination.Notice :=
  {key := ⟨ref,.whole⟩, id := signed.notice, sender := ref.contractor, recipient := ref.customer,
    issued := signed.issued, content := .unknown, endAt := .onReceipt,
    correspondsToLegalInterpretation := .yes, otherwiseValidAsDeclaration := .yes,
    extentAliveImmediatelyBeforeEnding := .yes, extentAliveOnReceipt := .yes}

theorem form_links_identity_and_issue_but_leaves_missing_access_open :
    (signed.conforms construction review).established ∧
    ({signed with form := qualifiedSignature}.forNotice notice construction review).established ∧
    (signed.forNotice {notice with id := "Fremde Kündigung W88"} construction review).established false ∧
    undecided (signed.forNotice {notice with issued := .occurred (day 2033 10 3)} construction review) ∧
    undecided (notice.effect review ConstructionTerminationForm.writtenSource).1 := by decide

private def scanned : Form.Facts := {
  declarations := .single {
    actualDocument := .no
    actualElectronicDocument := .yes
    addedName := .yes
    ownQualifiedSignature := .no
    certifiedQualifiedSignature := .no
    certifiedHandwrittenElectronicSignature := .no
    certifiedHandwrittenElectronicMark := .no}
  electronicReplacementExcluded := .no
  jointNotarialRecording := .no
  judicialSettlement := .no}

theorem form_requirement_distinguishes_a_scan_a_notarial_act_and_ordinary_maintenance :
    let ordinary := ConstructionBasis.building {work with kind := .maintenance} upkeep
    let architect := ConstructionBasis.architecture ref work.target.id .yes .yes
    ({signed with form := scanned}.formDefect construction review).established ∧
    ({signed with form := {scanned with jointNotarialRecording := .yes}}.conforms construction review).established ∧
    (signed.required ordinary review).established false ∧
    (signed.conforms architect review).established := by decide

private def payment : BankPayment :=
  ⟨ref, bank.id, demand.id, bank.providerId, .acknowledged .yes, .found 146000, .yes⟩

theorem reserve_and_bank_payment_have_separate_requirements :
    ({bank with revocation := .subjectTo .yes .yes}.sufficient demand regime review).established ∧
    ({bank with revocation := .subjectTo .yes .no}.sufficient demand regime review).established false ∧
    (payment.allows bank demand regime review).established ∧
    ({payment with linkedAuthority := .provisionalJudgment .yes .no}.allows bank demand regime review).established false ∧
    ({payment with linkedAuthority := .provisionalJudgment .yes .yes}.allows bank demand regime review).established ∧
    ({payment with amountCents := .found 253001}.allows bank demand regime review).established false ∧
    (payment.allows {bank with provider := .bank .no} demand regime review).established false := by decide

private def establishedSunset : SecurityDeadline :=
  ⟨ref, demand.id, "Zuordnung und Fristsetzung W62", .occurred (day 2033 9 12),
    .found (day 2033 9 30), .yes, .yes, .yes⟩
private def receivedNotice : WorkTermination.Notice :=
  let sent := (day 2033 10 2).tick?.getD 0
  let reached := (day 2033 10 3).tick?.getD 0
  {notice with access := some (.assessed ⟨notice.id, ref.customer, ⟨sent,reached,.yes,.yes⟩,.yes⟩)}
private def cancellation : SecurityTermination := ⟨receivedNotice,signed,demand.id,establishedSunset.request,.yes,.yes⟩

theorem missed_deadline_qualifies_only_with_evidence_and_prior_expiry :
    (establishedSunset.canSuspend demand regime review .yes).established ∧
    (establishedSunset.canSuspend demand regime review .no).established false ∧
    undecided ({establishedSunset with noAdequateSecurityByExpiry := .unknown}.unfulfilled demand regime review) ∧
    ({establishedSunset with periodReasonable := .no}.unfulfilled demand regime review).established false ∧
    (cancellation.operative establishedSunset demand regime review).established ∧
    (cancellation.operative {establishedSunset with firstAfterExpiry := .found (day 2033 10 4)}
      demand regime review).established false ∧
    ({cancellation with writing.notice := "Anderes Kündigungsdokument"}.operative
      establishedSunset demand regime review).established false := by decide

private def ending := (day 2033 10 3).tick?.getD 0
private def price : WorkTermination.FeeSplit :=
  ⟨notice.key, notice.id, ending, .found ⟨390000,270000,120000⟩, .yes⟩
private def deductions : WorkTermination.DeductionAccount :=
  ⟨notice.key, notice.id, ending, ⟨.found 60000,.yes⟩, ⟨.found 30000,.yes⟩, ⟨.found 10000,.yes⟩, .yes⟩

theorem five_percent_is_confined_to_unrendered_work_and_displaced_by_accounting :
    let proof : SecuritySettlement := ⟨price,.documented deductions⟩
    let normal : SecuritySettlement := ⟨price,.noCounterproofAfterReview .yes⟩
    proof.itemizedAmount cancellation establishedSunset demand regime review = some 290000 ∧
    proof.presumedAmount cancellation establishedSunset demand regime review = none ∧
    normal.presumedAmount cancellation establishedSunset demand regime review = some (27600000,100) ∧
    normal.itemizedAmount cancellation establishedSunset demand regime review = none := by decide

theorem deviating_clause_is_reviewed_in_its_actual_scope :
    let clause : Divergence := ⟨ref,"Abweichung von Sicherungsrecht",.occurred (day 2033 9 8),.yes⟩
    let publicBody := {regime with publicLawEntity := .yes, insolvencyLegallyUnavailable := .yes}
    (clause.invalid regime review).established ∧
    ({clause with deviatingFromOneOfFirstFiveParagraphs := .no}.invalid regime review).established false ∧
    (clause.invalid publicBody review).established false := by decide

#print axioms reserve_and_bank_payment_have_separate_requirements
#print axioms missed_deadline_qualifies_only_with_evidence_and_prior_expiry
#print axioms five_percent_is_confined_to_unrendered_work_and_displaced_by_accounting
#print axioms deviating_clause_is_reviewed_in_its_actual_scope

#print axioms base_plus_extra_order_and_only_qualified_setoff
#print axioms actual_received_security_and_annual_cost_limits
#print axioms public_and_consumer_exceptions_depend_on_proved_distinct_branches
#print axioms proved_costs_survive_expiry_while_mortgage_preclusion_checks_current_effect
#print axioms same_original_and_replacement_are_excluded_from_double_counting
#print axioms form_links_identity_and_issue_but_leaves_missing_access_open
#print axioms form_requirement_distinguishes_a_scan_a_notarial_act_and_ordinary_maintenance

end GermanLegalLean.Independent.ConstructionSecurity
