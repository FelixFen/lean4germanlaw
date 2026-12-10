import GermanLegalLean.Statutes.BGB.MaintenanceArrears
import GermanLegalLean.Statutes.BGB.MaintenanceWaiverAndDeath
import GermanLegalLean.Statutes.BGB.MaintenanceOutsideMarriage

namespace GermanLegalLean.Verification.IndependentMaintenanceArrears

open GermanLegalLean GermanLegalLean.BGB
open RelativeSupport MaintenanceArrears MaintenanceWaiverAndDeath MaintenanceOutsideMarriage
open MaintenancePerformance (DatedClaimEvent)
open Deadlines (Date)
open PerformanceBreach (Occurrence)
open Std.Time (PlainDate)

set_option maxRecDepth 16000
set_option maxHeartbeats 120000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == .disputed)
private def event (id : String) (atTime : Tick) : Occurrence := ⟨id,atTime,.yes⟩
private def child := "Ines Wild"
private def father := "Hamza Meier"
private def mother := "Kathrin Wild"
private def r : Review := ⟨⟨"Familienakte P97",child,father,"Genau zugeordnete Unterhaltsposition"⟩,65,119,.yes⟩
private def b : MaintenancePerformance.Basis :=
  .determined r.context "Konkret geschuldeter gesetzlicher Unterhalt" .yes
private def dated (id : String) (atTime : Tick) (d : Date) : DatedClaimEvent := ⟨r.context,event id atTime,d,.yes⟩
private def may1 := PlainDate.ofYearMonthDayClip 2026 5 1
private def may20 := PlainDate.ofYearMonthDayClip 2026 5 20
private def june5 := PlainDate.ofYearMonthDayClip 2026 6 5
private def jan15 := PlainDate.ofYearMonthDayClip 2025 1 15
private def anniversary := PlainDate.ofYearMonthDayClip 2026 1 15
private def nextDay := PlainDate.ofYearMonthDayClip 2026 1 16

private def q : RetrospectiveClaim :=
  ⟨r.context,may1,.yes,dated "Geltendmachung ab Mai P97-5" 104 june5,.yes,.damagesForNonPerformance⟩
private def information : PriorTrigger :=
  ⟨dated "Wirksame Auskunftsaufforderung P97-3" 74 may20,.demandForInformation,child,"Einkünfte und Vermögen",.yes,.unknown,.unknown⟩
private def file (trigger : PriorTrigger) : TriggerFile := ⟨r.context,[trigger],.yes⟩
private def beginning : FirstOfMonthGround := ⟨r.context,may1,.yes⟩

theorem month_first_is_preserved_only_for_the_proven_month_and_legal_basis :
    ((file information).ordinaryRecovery q r b [beginning]).established = true ∧
    unresolved ((file information).ordinaryRecovery q r b []) = true ∧
    disputed ((file information).ordinaryRecovery q r b
      [beginning,{beginning with liabilityAlreadyExistedInPrincipleOnThisDay := .no}]) = true ∧
    ((file {information with actor := "Fremde unberechtigte Person"}).ordinaryRecovery q r b [beginning]).established false = true ∧
    ((file information).ordinaryRecovery
      {q with dayOfClaimedPortion := PlainDate.ofYearMonthDayClip 2026 4 30} r b [beginning]).established false = true := by
  decide +kernel

private def n : SpecialNeed :=
  ⟨r.context,dated "Sonderbedarf entstanden P97-SD" 65 jan15,"Ausnahmsweise erfasste Hilfsmittelkosten",.yes,.yes,.unknown,.no⟩
private def ns (d : Date) : RetrospectiveClaim :=
  ⟨r.context,jan15,.yes,dated "Antrag Hilfsmittelkosten P97" 100 d,.yes,.performance⟩
private def dc (id : String) (t : Tick) : PriorTrigger :=
  ⟨dated id t jan15,.default,father,"Rechtlich wirksamer Verzug bezogen auf P97-SD",.yes,.unknown,.unknown⟩
private def lawsuit := {dc "Konkret auf P97-SD erweiterte Klage" 55 with kind := .pendingLawsuit, actor := child}
private def noTriggers : TriggerFile := ⟨r.context,[],.yes⟩

theorem special_need_requires_a_relevant_earlier_event_after_the_anniversary :
    (n.mayDemandForPast noTriggers (ns anniversary) r b).established = true ∧
    (n.mayDemandForPast noTriggers (ns nextDay) r b).established false = true ∧
    (n.mayDemandForPast (file (dc "Verzug nach Entstehung" 68)) (ns nextDay) r b).established = true ∧
    (n.mayDemandForPast (file (dc "Verfrühter Verzug" 59)) (ns nextDay) r b).established false = true ∧
    disputed (n.mayDemandForPast (file (dc n.arose.event.name 68)) (ns nextDay) r b) = true ∧
    unresolved (n.mayDemandForPast (file lawsuit) (ns nextDay) r b) = true ∧
    (n.mayDemandForPast (file {lawsuit with proceedingCoversThisSpecialNeedDespiteEarlierPendency := .yes})
      (ns nextDay) r b).established = true := by decide +kernel

private def feb1 := PlainDate.ofYearMonthDayClip 2026 2 1
private def mar5 := PlainDate.ofYearMonthDayClip 2026 3 5
private def apr30 := PlainDate.ofYearMonthDayClip 2026 4 30
private def prepayment : PrepaymentReview :=
  ⟨r.context,dated "Tatsächliche Vorauszahlung P97-01" 30 feb1,dated "Erneute Bedürftigkeit P97-19" 55 mar5,
    apr30,.yes,.yes,.yes,.yes,.ordinaryMoneyRent feb1 .yes⟩
private def choosePeriod (determination : DatedClaimEvent) : PrepaymentReview :=
  {prepayment with chosenPeriod := .debtorDetermined feb1 apr30 determination .yes .yes}

theorem ordinary_prepayment_has_an_end_and_bundled_but_not_double_dated_determination :
    (prepayment.stillDischarges r b).established = true ∧
    ({prepayment with claimedDay := may1}.stillDischarges r b).established false = true ∧
    ((choosePeriod (dated "Gesonderte frühere Bestimmung" 20 feb1)).stillDischarges r b).established = true ∧
    ((choosePeriod prepayment.paid).stillDischarges r b).established = true ∧
    disputed ((choosePeriod (dated prepayment.paid.event.name 20 feb1)).stillDischarges r b) = true := by decide +kernel

private def death : PartyDeath := ⟨r.context,.claimant,child,dated "Belegter Tod der Berechtigten" 71 may20,.yes⟩
private def debtorDeath : PartyDeath := ⟨r.context,.debtor,father,{death.death with event.name := "Tod des Vaters"},.yes⟩
private def past : StatusAtDeath := .past ⟨r.context,may1,.damagesForNonPerformance,.yes,.unknown⟩
private def stillFuture : StatusAtDeath := .ordinaryFuture r.context june5 .yes
private def advanceSameDay (wasDue : Evidence) : StatusAtDeath :=
  .dueInAdvance ⟨r.context,may20,.yes,wasDue,.yes⟩
private def burial : FuneralGap :=
  ⟨r.context,child,"Rechtlich zugeordnete Bestattung 63-B",
    ⟨r.context,230000,.yes⟩,⟨r.context,90000,.yes⟩,.yes,.yes⟩

theorem death_leaves_two_reserved_routes_and_unrecoverable_costs_for_the_claimant_only :
    (past.preserves death r).established = true ∧
    (stillFuture.extinguishes death r b).established = true ∧
    (stillFuture.extinguishes debtorDeath r b).established = true ∧
    ((advanceSameDay .yes).preserves debtorDeath r).established = true ∧
    unresolved ((advanceSameDay .unknown).preserves death r) = true ∧
    (death.withBurialCostDuty burial r b (fun amount => .check "1.400 EUR Rest" (amount == 140000))).established = true ∧
    (debtorDeath.withBurialCostDuty burial r b (fun _ => .top)).established false = true ∧
    unresolved (death.withBurialCostDuty {burial with recoverableFromHeir.correctlyAssessedForThisPart := .unknown}
      r b (fun _ => .top)) = true := by decide +kernel

private def p : FamilyScope :=
  ⟨r.context,⟨child,mother,father,"Elternstellung aus Anerkennung, keine Familienereignisse nach §§1592 Nr. 1,1593"⟩,
    .yes,.yes,.yes,.yes,.yes⟩
private def noDeviation : RuleSelection := ⟨p.family,r.context,.found none,.no,.yes⟩
private def deviating : RuleSelection := ⟨p.family,r.context,.found (some .birthMaintenance),.yes,.yes⟩

theorem rules_for_the_exact_unmarried_parents_have_only_the_documented_deviation :
    (p.applies r).established = true ∧
    ({p with parentsDidNotMarryEachOtherAfterTheBirth := .no}.applies r).established false = true ∧
    (deviating.priorityOf p r .birthMaintenance).established = true ∧
    (deviating.priorityOf p r .mothersFuneral).established false = true ∧
    (deviating.generalRulesApply p r).established false = true := by decide +kernel

theorem no_deviation_requires_complete_review_and_never_selects_a_special_rule :
    (noDeviation.priorityOf p r .mothersFuneral).established false = true ∧
    (noDeviation.priorityOf p r .birthMaintenance).established false = true ∧
    (noDeviation.generalRulesApply p r).established = true ∧
    unresolved (({noDeviation with allOtherPotentialDeviationsExamined := .unknown}).generalRulesApply p r) = true ∧
    disputed (({noDeviation with actuallyModifiesThisQuestion := .yes}).priorityOf p r .mothersFuneral) = true :=
  by decide +kernel

#print axioms month_first_is_preserved_only_for_the_proven_month_and_legal_basis
#print axioms special_need_requires_a_relevant_earlier_event_after_the_anniversary
#print axioms ordinary_prepayment_has_an_end_and_bundled_but_not_double_dated_determination
#print axioms death_leaves_two_reserved_routes_and_unrecoverable_costs_for_the_claimant_only
#print axioms rules_for_the_exact_unmarried_parents_have_only_the_documented_deviation
#print axioms no_deviation_requires_complete_review_and_never_selects_a_special_rule

end GermanLegalLean.Verification.IndependentMaintenanceArrears
