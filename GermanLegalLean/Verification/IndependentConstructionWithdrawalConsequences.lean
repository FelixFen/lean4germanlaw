import GermanLegalLean.Statutes.BGB.ConstructionWithdrawalValue

namespace GermanLegalLean.Verification.IndependentConstructionWithdrawalConsequences

open GermanLegalLean.BGB
open GermanLegalLean.BGB.AvoidanceGrounds (Moment)
open GermanLegalLean.BGB.ConstructionWithdrawalClock
open GermanLegalLean.BGB.ConstructionWithdrawalValue
open GermanLegalLean.BGB.ConsumerConstructionWithdrawal (NoticeFile)
open Std.Time

private def on (year : Int) (month : Month.Ordinal) (day : Day.Ordinal) : Moment :=
  WorkContracts.Examples.day year month day

private def tick (stamp : Moment) : Tick := stamp.tick?.getD 0
private def conclusion := on 2030 9 1
private def assessment := on 2031 9 29
private def mid := on 2030 9 7
private def consumer := "Karla Sommer"
private def builder := "Flussufer Bau GmbH"
private def id := "Neubau am Kanal B34"

private def construction : ConsumerConstructionContracts.Context :=
  ⟨⟨id,consumer,builder,tick conclusion,.yes,.yes,.given .yes,.given .yes,.yes⟩,
    tick assessment,⟨"Stadtvilla B34",.main .buildingOrStructure,.yes⟩,"Errichtung der Stadtvilla",
    .newBuilding .yes,.yes,.workOnly⟩
private def scope : Scope :=
  ⟨construction,⟨id,builder,consumer,.conclusion (tick conclusion),.no⟩,conclusion,.unknown⟩

private def readableNotice : Form.DeclarationFacts :=
  { readable := .yes, declarantNamed := .yes, declarationOnMedium := .yes, personallyAddressed := .yes,
    sufficientlyAccessibleRetention := .yes, unchangedReproduction := .yes }

private def delivered (arrives : Moment) : DatedNotice :=
  let documentId := "Legales Muster B34-W"
  let atTime := tick arrives
  let file : NoticeFile :=
    ⟨id, documentId, builder, consumer,
      some (.assessed ⟨documentId,consumer,⟨atTime,atTime,.yes,.yes⟩,.yes⟩),
      readableNotice, .model ⟨.yes,.yes⟩⟩
  ⟨file,arrives,.yes⟩

private def bare : Clock := ⟨scope,.unknown,.calendarEnd .yes,.calendarEnd .yes⟩
private def early : Clock := {bare with history := .firstProper (delivered (on 2030 8 30))}
private def later : Clock := {bare with history := .firstProper (delivered (on 2030 9 3))}
private def lateNotice : Clock := {bare with history := .firstProper (delivered (on 2031 9 10))}
private def correctDay (g : Guard × Option Deadlines.Date) (day : Moment) : Bool :=
  g.1.established && g.2 == some day.day
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def showsDispute (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

private def revoked : Exercise :=
  ⟨id,consumer,builder,⟨"Widerrufstag B34",tick mid,.yes⟩,.constructionRight scope,.yes⟩
private def supplied : RenderedWork :=
  ⟨id,"Fundament gemäß Position 03",⟨"Ortbeton am Fundament",tick (on 2030 9 6),.yes⟩,.yes,.unknown,.yes⟩
private def price : Appraisal := ⟨id,supplied.portion,.found 219748,.yes,.no,.found 203167,.yes⟩

set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

theorem actual_first_delivery_uses_the_later_formation_or_receipt :
    correctDay early.regularEnd (on 2030 9 15) ∧
    correctDay later.regularEnd (on 2030 9 17) ∧
    (later.dispatchTimelyAfterConclusion (on 2030 9 17)).established ∧
    (later.dispatchTimelyAfterConclusion (on 2030 9 18)).established false := by decide +kernel

theorem exact_notice_document_recipient_and_qualified_start_are_checked :
    let valid := delivered (on 2030 9 3)
    let wrongReceipt := some (LeaseNoticeEvidence.Access.assessed ⟨valid.notice.id,"Nachbarin R",
      ⟨tick valid.received,tick valid.received,.yes,.yes⟩,.yes⟩)
    let wrongReceiver := {valid with notice.access := wrongReceipt}
    let conflictingDates := {valid with received := on 2030 9 4}
    let incompleteFile := {valid with noEarlierQualifiedNotice := .unknown}
    let unrelatedNotice := {valid with notice.contract := "Fremde Baustelle am Kanal"}
    (! (wrongReceiver.firstProperDelivery scope).established) ∧
    showsDispute (conflictingDates.firstProperDelivery scope) ∧
    openGuard (incompleteFile.firstProperDelivery scope) ∧
    (unrelatedNotice.firstProperDelivery scope).established false := by decide +kernel

theorem date_adjustment_passes_a_proven_holiday_and_requires_a_lawful_workday :
    let monday := on 2030 9 16
    let tuesday := on 2030 9 17
    let holidays : Deadlines.Holidays := [⟨monday.day,"Wiesengrund",.yes⟩,⟨tuesday.day,"Wiesengrund",.no⟩]
    let known := {early with regularTreatment := .workingDay "Wiesengrund" holidays .yes}
    let incomplete := {early with regularTreatment := .workingDay "Wiesengrund" [⟨monday.day,"Wiesengrund",.yes⟩] .yes}
    correctDay known.regularEnd tuesday ∧
    (known.dispatchTimelyAfterConclusion tuesday).established ∧
    openGuard (incomplete.dispatchTimelyAfterConclusion tuesday) := by decide +kernel

theorem later_regular_calendar_does_not_extend_the_absolute_limit :
    let atLimit := on 2031 9 15
    let after := on 2031 9 16
    correctDay lateNotice.regularEnd (on 2031 9 24) ∧
    correctDay bare.longStop atLimit ∧
    (lateNotice.dispatchTimelyAfterConclusion atLimit).established ∧
    (lateNotice.dispatchTimelyAfterConclusion after).established false ∧
    (bare.expiredAtLongStop after).established := by decide +kernel

theorem absence_of_conclusion_or_notarial_consumption_prevents_the_section_650l_clock :
    let noContract := {scope with construction.contract.concluded := .no}
    let notarial := {scope with notarialReview.notarisation := .yes}
    (noContract.qualified noticeSource).established false ∧
    (notarial.qualified noticeSource).established false ∧
    ({bare with scope := noContract}.longStop).2 = none ∧
    ({bare with scope := notarial}.longStop).2 = none := by decide +kernel

theorem reliable_earliest_ends_establish_timeliness_before_both_bounds_without_exact_dates :
    let unresolved := {bare with longStopTreatment := .unknown}
    let unadjusted := {later with regularTreatment := .unknown}
    let monday := on 2030 9 16
    let unknownHoliday := {early with regularTreatment := .workingDay "Wiesengrund" [⟨monday.day,"Wiesengrund",.yes⟩] .yes}
    unresolved.longStop.2 = none ∧
    unadjusted.regularEnd.2 = none ∧
    (unresolved.dispatchTimelyAfterConclusion (on 2030 9 2)).established ∧
    (bare.dispatchTimelyAfterConclusion (on 2030 9 15)).established ∧
    (unknownHoliday.dispatchTimelyAfterConclusion (on 2030 9 15)).established ∧
    (unadjusted.dispatchTimelyAfterConclusion (on 2030 9 17)).established ∧
    openGuard (bare.dispatchTimelyAfterConclusion (on 2030 9 16)) ∧
    openGuard (unadjusted.dispatchTimelyAfterConclusion (on 2030 9 18)) ∧
    (unresolved.expiredAtLongStop (on 2031 9 15)).established false ∧
    openGuard (unresolved.expiredAtLongStop (on 2031 9 16)) := by decide +kernel

theorem compensation_requires_exact_partial_work_and_scopes_valuation_separately :
    (supplied.owedValue revoked construction).established ∧
    ({supplied with performance.atTime := tick (on 2030 9 8)}.owedValue revoked construction).established false ∧
    ({supplied with returnExcludedByNature := .no}.owedValue revoked construction).established false ∧
    openGuard (supplied.owedValue {revoked with legallyEffectiveExerciseAtThisTime := .unknown} construction) ∧
    price.amount supplied revoked construction = some (.agreed 219748) ∧
    ({price with disproportionatelyHigh := .yes}.amount supplied revoked construction) = some (.market 203167) ∧
    ({price with portion := "Gesamtes Gebäude"}.amount supplied revoked construction) = none ∧
    ({price with disproportionatelyHigh := .disputed}.amount supplied revoked construction) = none := by decide +kernel

theorem incompatible_development_records_dispute_section_650l_eligibility_without_creating_value_debt :
    let developer := {construction with landComponent := .ownershipTransfer .yes}
    (developer.landComponent.forDevelopment ConsumerConstructionWithdrawal.rightSource).established ∧
    openGuard (revoked.applies developer) ∧ showsDispute (revoked.applies developer) ∧
    openGuard (supplied.owedValue revoked developer) ∧
    (supplied.owedValue revoked construction).established := by decide +kernel

theorem independently_attested_conflicting_event_identifier_leaves_the_compensation_claim_disputed :
    let confused := {supplied with performance.name := revoked.event.name}
    let sameTimeButInOrder := {supplied with performance.atTime := revoked.event.atTime, priorDespiteEqualMark := .yes}
    let g := confused.owedValue revoked construction
    openGuard g ∧ showsDispute g ∧
    (sameTimeButInOrder.owedValue revoked construction).established := by decide +kernel

theorem compliance_before_consumer_signature_is_distinct_from_an_operating_later_clock :
    let written := delivered (on 2030 9 3)
    let day := on 2030 8 29
    let signature : ConsumerBuildingDescription.ConsumerDeclaration :=
      ⟨id,consumer,⟨"Bauantrag unterschrieben",tick day,.yes⟩,.yes⟩
    let intended := {scope.notarialReview with occasion := .proposedCourse signature.made.name (tick day)}
    (ConsumerConstructionWithdrawal.noticeOwed construction signature intended).established ∧
    (written.notice.complies construction signature intended).established false ∧
    (written.firstProperDelivery scope).established ∧
    correctDay later.regularEnd (on 2030 9 17) := by decide +kernel

theorem otherwise_ineffective_agreement_needs_a_bound_independent_withdrawal_entitlement :
    let ineffectiveness := {scope with construction.contract.otherwiseEffective := .no}
    let independentlyUsable := {ineffectiveness with rightUsableDespiteOtherValidityIssue := .yes}
    let excluded := {ineffectiveness with rightUsableDespiteOtherValidityIssue := .no}
    openGuard (ineffectiveness.qualified noticeSource) ∧
    (independentlyUsable.qualified noticeSource).established ∧
    (excluded.qualified noticeSource).established false :=
  by decide +kernel

theorem conflicting_calendar_anchor_remains_disputed_without_false_expiry_conclusion :
    let atReview := on 2031 9 25
    let contested := {bare with scope.concluded := on 2031 8 29, longStopTreatment := .unknown}
    showsDispute (contested.scope.qualified expirySource) ∧
    (bare.expiredAtLongStop atReview).established ∧
    openGuard (contested.expiredAtLongStop atReview) ∧
    showsDispute (contested.expiredAtLongStop atReview) :=
  by decide +kernel

#print axioms actual_first_delivery_uses_the_later_formation_or_receipt
#print axioms exact_notice_document_recipient_and_qualified_start_are_checked
#print axioms date_adjustment_passes_a_proven_holiday_and_requires_a_lawful_workday
#print axioms later_regular_calendar_does_not_extend_the_absolute_limit
#print axioms absence_of_conclusion_or_notarial_consumption_prevents_the_section_650l_clock
#print axioms reliable_earliest_ends_establish_timeliness_before_both_bounds_without_exact_dates
#print axioms compensation_requires_exact_partial_work_and_scopes_valuation_separately
#print axioms incompatible_development_records_dispute_section_650l_eligibility_without_creating_value_debt
#print axioms independently_attested_conflicting_event_identifier_leaves_the_compensation_claim_disputed
#print axioms compliance_before_consumer_signature_is_distinct_from_an_operating_later_clock

#print axioms otherwise_ineffective_agreement_needs_a_bound_independent_withdrawal_entitlement
#print axioms conflicting_calendar_anchor_remains_disputed_without_false_expiry_conclusion
end GermanLegalLean.Verification.IndependentConstructionWithdrawalConsequences
