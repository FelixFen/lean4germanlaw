import GermanLegalLean.Statutes.BGB.CustodyPerformance

namespace GermanLegalLean.Verification.IndependentCustodyRules

open GermanLegalLean GermanLegalLean.BGB
open CustodyAgreements CustodyPerformance
open PerformanceBreach (Occurrence)
open ReimbursementAndRemoval (ExpenseKey OutstandingDebt)

set_option maxRecDepth 13000
set_option maxHeartbeats 85000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def item : Ref := ⟨"Koffer gegen raumbezogene Lagerung übergeben", "Alice", "Ruth", "Verschlossener grüner Koffer"⟩
private def event (label : String) (time : Tick) : Occurrence := ⟨label,time,.yes⟩
private def p (label : String) (time : Tick) : Point := ⟨item,event label time⟩
private def contract : Contract := ⟨item,event "Aufbewahrung wirksam vereinbart" 100,224,.ordinaryMovable .yes,.yes,.yes⟩
private def deposit : Deposit := ⟨item,event "Koffer zur Verwahrung übernommen" 120,item.depositor,item.keeper,.yes,.unknown,.unknown,.unknown,.unknown⟩
private def byCourier : Deposit := {deposit with handedBy := "Rechtlich für Alice tätige Übergabehelferin", legallyHandedForIdentifiedDepositor := .yes}
private def presumedFee : FeeReview := ⟨item,contract.concluded,.yes,.yes⟩
private def notConcludedAccordingToFeeFile := {presumedFee with attachedToConclusion.established := .no}

theorem deposit_and_implied_pay_depend_on_different_acts_and_the_correct_object :
    (contract.formed dutySource).established ∧
    (deposit.safekeepingOwed contract).established ∧
    ({deposit with ref.object := "Anderes Gepäckstück"}.safekeepingOwed contract).established false ∧
    ({deposit with handover := event "Erst in der Zukunft erfolgende Übergabe" 255}.safekeepingOwed contract).established false ∧
    (deposit.safekeepingOwed {contract with effectiveAgreementForSafekeeping := .no}).established false ∧
    (presumedFee.implied contract).established ∧
    ({presumedFee with noExpressFeeOrFreeTerms := .no}.implied contract).established false ∧
    unresolved ({presumedFee with couldBeExpectedOnlyForFeeInThoseCircumstances := .unknown}.implied contract) :=
  by decide +kernel

private def during (label : String) (t : Tick) : CustodyAt := ⟨p label t,.yes,.unknown,.unknown⟩
private def conduct := during "Anbringen einer Schutzhülle während der laufenden Aufbewahrung" 139
private def usualCare : CareReview := ⟨conduct,.yes,.yes,.no,.no⟩

theorem diligence_in_own_affairs_does_not_remove_gross_negligence_or_apply_to_paid_custody :
    (usualCare.ownStandard contract deposit).established ∧
    (usualCare.answersForFault contract deposit).established false ∧
    ({usualCare with grossNegligenceInThisConduct := .yes}.answersForFault contract deposit).established ∧
    ({usualCare with usedOwnUsualCareForComparableAffair := .no}.answersForFault contract deposit).established ∧
    ({usualCare with custodyUndertakenWithoutCharge := .no}.ownStandard contract deposit).established false :=
  by decide +kernel

private def helper : ThirdPerson := ⟨conduct,"Ein bei der Erfüllung eingesetzter Gehilfe",.assisting,.yes,.no,.yes⟩
private def independent := {helper with role := .independentCustodian,delegate := "Anderswo selbständig arbeitender Dritter"}
private def allowed : PlacementPermission := ⟨item,independent.delegate,event "Konkret erlaubte Drittunterbringung" 127,.yes,.unknown⟩

theorem permitted_independent_custody_and_assistance_use_distinct_attribution :
    (independent.defaultBars contract deposit (.residualDoubt .yes)).established ∧
    (independent.keeperOnlyAnswersForPlacement contract deposit (.legallyGranted allowed)).established ∧
    (independent.ownPlacementFault contract deposit (.legallyGranted allowed)).established false ∧
    ({independent with keeperFaultInChoosingOrPlacing := .yes}.ownPlacementFault contract deposit (.legallyGranted allowed)).established ∧
    (independent.assistantFaultAttributed contract deposit).established false ∧
    (helper.assistantFaultAttributed contract deposit).established ∧
    (helper.placedWithPermission contract deposit (.legallyGranted allowed)).established false ∧
    (independent.placedWithPermission contract deposit (.legallyGranted {allowed with grant := event allowed.grant.name 164})).established false :=
  by decide +kernel

private def topic := "Verlegung des Koffers aus der Halle in ein Fach"
private def message (subject sender recipient label : String) (t : Tick) : CustodyPerformance.Communication :=
  ⟨item,subject,sender,recipient,event label t,.yes,.yes⟩
private def expected := message topic item.keeper item.depositor "Zurechenbare Änderungsanzeige" 135
private def received := message topic item.depositor item.keeper "Tatsächlich erhaltene Entscheidung" 145
private def move : Change :=
  ⟨topic,during "Änderung der Lagerungsmethode" 152,"Hallenlagerung","Eingeschlossenes Fach",.yes,.yes,.no,
    .informedApproval received,.unknown,.yes⟩
private def procedure : ChangeProcedure := ⟨expected,.unknown,.unknown⟩
private def noOpportunityToWait := {move with whetherDelayIsDangerous := .yes,depositorDecision := .noDecision .yes}
private def foreignDecision := {received with ref.contract := "Tatsächlich anderer Vertrag über andere Sachen"}
private def urgencyWithForeignDecision := {noOpportunityToWait with depositorDecision := .informedApproval foreignDecision}
private def laterAnswer := {received with reached := event received.reached.name 160}

theorem change_requires_procedure_unless_specific_danger_is_established_and_danger_does_not_supply_approval :
    (move.substantivePower contract deposit).established ∧
    (move.dutyToNotifyAndWait contract deposit).established ∧
    (procedure.fulfilled move contract deposit).established ∧
    (procedure.fulfilled {move with depositorDecision := .informedApproval laterAnswer} contract deposit).established false ∧
    (noOpportunityToWait.permittedWithProcedure contract deposit (.found none)).established ∧
    ({noOpportunityToWait with informedApprovalCouldReasonablyBeExpected := .no}.permittedWithProcedure
      contract deposit (.found none)).established false :=
  by decide +kernel

private def costEvent := during "Vorher sachlich gebotene Verpackung bezahlt oder beauftragt" 148
private def expense : Expense :=
  ⟨item,"Erforderliche Schutzverpackung",item.keeper,costEvent.action.event,.actualCustody costEvent,.yes,.yes,.unknown⟩
private def debtKey : ExpenseKey := ⟨expense.expense,item.keeper,item.depositor,item.object⟩
private def unpaid : OutstandingDebt :=
  ⟨debtKey,"Für die Schutzverpackung eingegangene Schuld","Dritter: Liefergeschäft",expense.occurred,
    .yes,.yes,.yes,.atTime 235 .yes⟩
private def paid : ExpensePayment := ⟨item,expense.expense,item.keeper,expense.occurred,.found 3500,.yes⟩
private def amount (cents : Nat) : Nat → Guard := fun n => .check "Von der Forderung erfasster Betrag" (n == cents)

theorem expense_reimbursement_and_release_apply_to_the_actual_purpose_and_precise_amount :
    (expense.reimbursement contract deposit paid (amount 3500)).established ∧
    (expense.reimbursement contract deposit {paid with amountCents := .found 0} (amount 3500)).established false ∧
    (expense.releaseOwed contract deposit unpaid).established ∧
    (expense.allowSecurityInstead contract deposit unpaid).established ∧
    ({expense with expendedBy := item.depositor}.releaseOwed contract deposit unpaid).established false ∧
    ({expense with reasonablyRegardedAsNecessaryAtThisTime := .no}.releaseOwed contract deposit unpaid).established false :=
  by decide +kernel

private def hazard : Hazard := ⟨item,"Nachweislich defektes und undichtes Batteriefach",deposit.handover,.yes,.yes,.unknown,.no⟩
private def loss : ThingDamage := ⟨item,item.keeper,"Beschädigtes konkretes Lagerregal",hazard.id,event "Eigentlicher Kontaktschaden" 185,.found 9700,.yes,.unknown⟩
private def actualWarning := message hazard.id item.depositor item.keeper "Für diese Gefahr ausreichende Warnung" 165
private def pastOnly := {actualWarning with reached := event actualWarning.reached.name 189}
private def noWarning : WarningReview := .noWarning .yes

theorem depositors_hazard_liability_depends_on_cause_and_each_exemption_has_its_own_evidence :
    (loss.amountOwed contract deposit hazard noWarning (amount 9700)).established ∧
    (loss.entitlement contract deposit {hazard with depositorKnewAtDeposit := .no, depositorOughtToHaveKnownAtDeposit := .no} noWarning).established false ∧
    unresolved (loss.entitlement contract deposit {hazard with depositorKnewAtDeposit := .unknown} noWarning) ∧
    (loss.entitlement contract deposit {hazard with custodianActuallyKnewWithoutWarningAtLegallyRelevantTime := .yes} noWarning).established false ∧
    (loss.entitlement contract deposit hazard (.actual actualWarning .yes .unknown)).established false ∧
    (loss.entitlement contract deposit hazard (.actual pastOnly .yes .unknown)).established ∧
    ({loss with causedByThisHazard := .no}.entitlement contract deposit hazard noWarning).established false :=
  by decide +kernel

theorem a_foreign_approval_cannot_settle_whether_the_depositor_refused_this_storage_change :
    (noOpportunityToWait.permittedWithProcedure contract deposit (.found none)).established ∧
    unresolved (urgencyWithForeignDecision.permittedWithProcedure contract deposit (.found none)) :=
  by decide +kernel

theorem an_expressly_denied_linked_occurrence_cannot_be_used_as_positive_evidence :
    (presumedFee.implied contract).established ∧
    disputed (notConcludedAccordingToFeeFile.implied contract) ∧
    disputed (loss.entitlement contract deposit {hazard with propertyAtDeposit.established := .no} noWarning) :=
  by decide +kernel

theorem legally_attributed_delivery_and_acceptance_can_both_use_a_different_actual_actor :
    (deposit.safekeepingOwed contract).established ∧

    (byCourier.safekeepingOwed contract).established ∧
    unresolved ({byCourier with legallyHandedForIdentifiedDepositor := .unknown}.safekeepingOwed contract) ∧
    ({byCourier with legallyHandedForIdentifiedDepositor := .no}.safekeepingOwed contract).established false ∧
    ({byCourier with receivedBy := "Rechtlich für Ruth handelnde Mitarbeiterin",legallyAcceptedForIdentifiedKeeper := .yes}.safekeepingOwed contract).established :=
  by decide +kernel


private def duplicatedDecision := {received with reached := event deposit.handover.name 145}
private def oneCommonEvent := {received with reached := deposit.handover}
private def urgentWith (answer : CustodyPerformance.Communication) := {noOpportunityToWait with depositorDecision := .informedApproval answer}

theorem emergency_does_not_make_an_actually_used_inconsistent_decision_reliable :
    disputed ((urgentWith duplicatedDecision).permittedWithProcedure contract deposit (.found none)) ∧
    ((urgentWith oneCommonEvent).permittedWithProcedure contract deposit (.found none)).established :=
  by decide +kernel

theorem a_later_answer_in_a_complete_own_file_does_not_prevent_an_earlier_urgent_change :
    (procedure.fulfilled {move with depositorDecision := .informedApproval laterAnswer} contract deposit).established false ∧
    ((urgentWith laterAnswer).permittedWithProcedure contract deposit (.found none)).established :=
  by decide +kernel

#print axioms emergency_does_not_make_an_actually_used_inconsistent_decision_reliable
#print axioms a_later_answer_in_a_complete_own_file_does_not_prevent_an_earlier_urgent_change
#print axioms deposit_and_implied_pay_depend_on_different_acts_and_the_correct_object
#print axioms diligence_in_own_affairs_does_not_remove_gross_negligence_or_apply_to_paid_custody
#print axioms permitted_independent_custody_and_assistance_use_distinct_attribution
#print axioms change_requires_procedure_unless_specific_danger_is_established_and_danger_does_not_supply_approval
#print axioms expense_reimbursement_and_release_apply_to_the_actual_purpose_and_precise_amount
#print axioms depositors_hazard_liability_depends_on_cause_and_each_exemption_has_its_own_evidence
#print axioms a_foreign_approval_cannot_settle_whether_the_depositor_refused_this_storage_change
#print axioms an_expressly_denied_linked_occurrence_cannot_be_used_as_positive_evidence
#print axioms legally_attributed_delivery_and_acceptance_can_both_use_a_different_actual_actor

end GermanLegalLean.Verification.IndependentCustodyRules
