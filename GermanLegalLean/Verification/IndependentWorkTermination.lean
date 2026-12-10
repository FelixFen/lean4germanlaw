import GermanLegalLean.Statutes.BGB.WorkCostEstimateOverrun
import GermanLegalLean.Statutes.BGB.WorkTerminationForCause

namespace GermanLegalLean.BGB.IndependentWork648649

open Std.Time
open WorkTermination
open WorkTerminationForCause (ImportantTermination WorkGround StatusLink StatusRequest Refusal Appointment Nonattendance Excuse EarnedFee)
open WorkCostEstimateOverrun (CostCancellation CostClaim EstimateBasis Forecast Warning)
open WorkContracts (Review WorkRef EstimateReview)
open WorkAcceptance (Key)
open PerformanceBreach (Occurrence)
open ContractAdaptationAndTermination (AddressedStep RemedyPeriod KnowledgePeriod Preparations)
open WorkContracts.Examples (day)

private def date (n : Day.Ordinal) := day 2033 10 n
private def tick (n : Day.Ordinal) : Tick := (date n).tick?.getD 0
private def work : WorkRef :=
  ⟨"H65", "Bauhandwerk Zeth", "Mira Roth", "Werkhof mit eigenständig abgrenzbarer Hebevorrichtung"⟩
private def contract : Review := ⟨work,date 30,.occurred (date 3),.yes,.yes,.yes⟩
private def whole : Key := ⟨work,.whole⟩
private def part : Key := ⟨work,.identified "Hebevorrichtung"⟩

private def access (id recipient : String) (issued arrived : Day.Ordinal) : Option LeaseNoticeEvidence.Access :=
  some (.assessed ⟨id,recipient,⟨tick issued,tick arrived,.yes,.yes⟩,.yes⟩)

private def notice : Notice :=
  ⟨whole,"Erklärung N44",work.customer,work.contractor,.occurred (date 10),
    access "Erklärung N44" work.contractor 10 12,.free,.onReceipt,.yes,.yes,.yes,.yes⟩
private def free : FreeTermination :=
  ⟨notice,⟨work,notice.id,.completed (.occurred (date 15)) .yes .unknown⟩⟩
private def split : FeeSplit :=
  ⟨whole,notice.id,tick 12,.found ⟨101005,42500,58505⟩,.yes⟩
private def cents (n : Nat) : Credit := ⟨.found n,.yes⟩
private def deductions : DeductionAccount :=
  ⟨whole,notice.id,tick 12,cents 23100,cents 2240,cents 300,.yes⟩
private def account : FreeSettlement := ⟨split,.documented deductions⟩
private def presume : FreeSettlement := ⟨split,.noCounterproofAfterReview .yes⟩
private def noOverrun := Guard.bottom
private def unresolved (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

theorem first_receipt_and_effect_are_different_work_termination_times :
    (free.operative contract).established ∧
    ({free with notice.sender := work.contractor}.operative contract).established false ∧
    ({free with stage.history := .completed (.occurred (date 11)) .yes .unknown}.operative contract).established false ∧
    unresolved ({free with stage.history := .completed (.occurred (date 12)) .yes .unknown}.operative contract) ∧
    ({free with notice.endAt := .later (tick 18) .yes}.operative contract).established ∧
    account.agreedAmount {free with notice.endAt := .later (tick 18) .yes} contract noOverrun = none := by decide

theorem fee_calculations_use_the_identified_split_and_the_unperformed_portion :
    account.agreedAmount free contract noOverrun = some 75365 ∧
    account.presumedAmount free contract noOverrun = none ∧
    presume.presumedAmount free contract noOverrun = some (4542525,100) ∧
    ({account with deductions := .documented {deductions with notice := "Andere Kündigung"}}.agreedAmount free contract noOverrun) = none ∧
    unresolved ({account with deductions := .documented {deductions with notice := "Andere Kündigung"}}.presumed free contract noOverrun) :=
  by decide

private def cause := "Fehlfunktion bei sicherheitsrelevanter Bauarbeit"
private def causeNoticeId := "Kündigung X74"
private def act (label : String) (n : Day.Ordinal) : Occurrence := ⟨label,tick n,.yes⟩
private def caseNotice : Notice :=
  ⟨part,causeNoticeId,work.customer,work.contractor,.occurred (date 11),
    access causeNoticeId work.contractor 11 12,.forCause cause,.later (tick 14) .yes,.yes,.yes,.yes,.yes⟩
private def calledForRepairs : AddressedStep :=
  ⟨"Frist X33",work.id,cause,work.customer,work.contractor,act "Abhilfe verlangt" 6,act "Zugang der Frist" 7,.yes⟩
private def timeToCure : RemedyPeriod :=
  ⟨calledForRepairs,⟨some (tick 10),.yes⟩,.yes,.yes⟩
private def considered : KnowledgePeriod :=
  ⟨act "Besteller entdeckt konkreten Fehler" 5,work.customer,cause,⟨some (tick 12),.yes⟩,.unknown⟩
private def noneChecked : PerformanceBreach.Record α := ⟨none,.yes⟩
private def noPreparations : Preparations := {
  period := noneChecked
  warning := noneChecked
  refusedSeriouslyAndFinally := noneChecked
  essential := {fixedInContract := .no}
  specialCircumstances := noneChecked
  balancedImmediateTermination := .no }
private def causeFacts : WorkGround := {
  key := part
  notice := causeNoticeId
  id := cause
  event := act "Fehler bei Hebevorrichtung" 4
  isContractualBreach := .yes
  allCircumstancesConsidered := .yes
  interestsOfBothPartiesBalanced := .yes
  continuedPerformanceUntilCompletionUnreasonable := .yes
  preparations := {noPreparations with period := ⟨some timeToCure,.yes⟩}
  knowledge := ⟨some considered,.yes⟩ }
private def termination : ImportantTermination := ⟨caseNotice,causeFacts,.yes⟩
private def status : StatusLink := ⟨part,causeNoticeId,tick 14⟩
private def conference : Appointment :=
  ⟨status,"Besprechung F90",.occurred (date 20),.yes,.setByOther work.customer (.occurred (date 16)) .yes .yes⟩
private def missed : Nonattendance := ⟨conference,work.contractor,work.customer,.yes,.noneAfterReview .yes⟩
private def excuse : Excuse :=
  ⟨conference.id,work.contractor,work.customer,"Bescheinigte Krankheit",.occurred (date 19),.occurred (date 19),.yes,.no,.yes,.yes⟩
private def inspected : StatusRequest :=
  ⟨status,"Mitwirkungsverlangen A78",work.customer,work.contractor,.occurred (date 16),.yes⟩
private def decline : Refusal :=
  ⟨inspected.id,work.contractor,work.customer,.occurred (date 18),.yes⟩
private def performed : EarnedFee := ⟨status,"Preis für erstellte Teile",.found 19675,.yes⟩

theorem important_cause_procedure_attaches_to_receipt_but_performance_to_effect :
    (termination.partial contract).established ∧
    ({termination with relevantPartIsSeparable := .no}.operative contract).established false ∧
    ({termination with ground.preparations := noPreparations}.operative contract).established false ∧
    ({termination with ground.knowledge := ⟨some {considered with cutoff := ⟨some (tick 11),.yes⟩},.yes⟩}.operative contract).established false ∧
    performed.amount termination contract = some 19675 ∧
    ({performed with link.effectiveAt := tick 12}.amount termination contract) = none :=
  by decide

theorem cooperation_refusal_and_excused_absence_are_distinct_burden_routes :
    (inspected.made termination contract).established ∧
    ({inspected with received := .occurred (date 13)}.made termination contract).established false ∧
    (decline.bears inspected termination contract).established ∧
    (missed.bears termination contract).established ∧
    ({missed with excuse := .reviewed excuse .yes}.excused termination contract).established ∧
    ({missed with excuse := .reviewed excuse .yes}.bears termination contract).established false ∧
    ({missed with appointment.basis := .setByOther work.customer (.occurred (date 22)) .yes .yes}.bears termination contract).established false :=
  by decide

private def estimate : EstimateReview :=
  ⟨work,"Kostendokument M85",.occurred (date 2),.yes,.unknown⟩
private def estimateBasis : EstimateBasis := ⟨estimate,.occurred (date 3),.yes,.no⟩
private def costForecast : Forecast := ⟨work,estimate.id,.occurred (date 7),.yes,.yes,.yes,.yes⟩
private def overrun : CostCancellation :=
  ⟨{free with notice.content := .forCostOverrun estimate.id},estimateBasis,costForecast,.yes⟩
private def warning : Warning :=
  ⟨work,estimate.id,"Anzeige M13",work.contractor,work.customer,.occurred (date 8),.yes,.yes⟩
private def payment : CostClaim := ⟨notice.id,tick 12,⟨whole,.found 36850,.found 6150,.yes⟩,.yes⟩

theorem overrun_duty_and_displacement_use_different_triggers :
    (overrun.restricts contract).established ∧
    (overrun.displaces account contract).established ∧
    payment.amount overrun contract = some 43000 ∧
    ({overrun with basis.accuracyGuaranteedByContractor := .yes}.restricts contract).established false ∧
    ({overrun with actuallyTerminatedForThisReason := .no}.restricts contract).established false ∧
    ({costForecast with cannotCompleteWithoutIt := .unknown}.noticeObligation estimateBasis contract).established ∧
    (warning.timely costForecast estimateBasis contract).established ∧
    ({warning with withoutUndueDelay := .no}.timely costForecast estimateBasis contract).established false :=
  by decide

theorem recorded_overrun_motive_remains_relevant_without_an_explanation_in_the_notice :
    let laterProvenMotive := {overrun with ending.notice.content := .free}
    (laterProvenMotive.ending.operative contract).established ∧
    (laterProvenMotive.restricts contract).established ∧
    payment.amount laterProvenMotive contract = some 43000 ∧
    unresolved ({laterProvenMotive with actuallyTerminatedForThisReason := .unknown}.restricts contract) ∧
    ({laterProvenMotive with actuallyTerminatedForThisReason := .no}.restricts contract).established false :=
  by decide

#print axioms first_receipt_and_effect_are_different_work_termination_times
#print axioms fee_calculations_use_the_identified_split_and_the_unperformed_portion
#print axioms important_cause_procedure_attaches_to_receipt_but_performance_to_effect
#print axioms cooperation_refusal_and_excused_absence_are_distinct_burden_routes
#print axioms overrun_duty_and_displacement_use_different_triggers
#print axioms recorded_overrun_motive_remains_relevant_without_an_explanation_in_the_notice

end GermanLegalLean.BGB.IndependentWork648649
