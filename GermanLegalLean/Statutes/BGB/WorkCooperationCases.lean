import GermanLegalLean.Statutes.BGB.WorkCooperation

namespace GermanLegalLean.BGB.WorkCooperationCases

open AvoidanceGrounds (Moment)
open CreditorDefault (Facts PerformanceEvent)
open PerformanceBreach (Record)
open WorkContracts (WorkRef Review)
open WorkCooperation
open Std.Time

private def day (n : Day.Ordinal) : Moment := ⟨PlainDate.ofYearMonthDayClip 2026 11 n,0⟩
private def tick (n : Day.Ordinal) : Tick := (day n).tick?.getD 0
private def work : WorkRef := ⟨"Werkvertrag MS-42","Malerbetrieb Albers","Schulverein Neues Haus","Fassadenanstrich Westflügel"⟩
private def contract : Review := ⟨work,day 21,.occurred (day 2),.yes,.yes,.yes⟩
private def action := "Den vereinbarten Zugang zum Westflügel freigeben"
private def task := "Anstrich am Westflügel"
private def performance : CreditorDefault.Performance := ⟨work.id,task,work.work,work.contractor,work.customer⟩
private def recorded (name : String) (n : Day.Ordinal) : Record PerformanceEvent :=
  ⟨some ⟨performance,⟨name,tick n,.yes⟩,.yes⟩,.yes⟩
private def verifiedAbsent : Record PerformanceEvent := ⟨none,.yes⟩
private def establishedDefault : Facts := {
  key := performance,time := tick 12,asOf := tick 20,obligationExamined := .yes,
  ability := some ⟨performance,tick 12,.yes⟩,acceptance := .notAccepted,
  actualOffer := verifiedAbsent,verbalOffer := verifiedAbsent,priorRefusal := verifiedAbsent,
  cooperation := {
    action
    actionNeededForThisPerformance := .yes
    timing := .fixedByCalendar (tick 12)
    performed := verifiedAbsent
    invoked := verifiedAbsent },
  announced := verifiedAbsent,ended := verifiedAbsent }
private def omitted : ReviewOfOmission := ⟨work,task,action,establishedDefault,.unknown⟩
private def cost : AmountReview := ⟨⟨work,action,day 12,day 16,.yes⟩,.found 360000,.found 68000,
  .found 15000,.found 13000,.yes,.yes⟩
private def noReadiness := {omitted with default := {establishedDefault with ability := some ⟨performance,tick 12,.no⟩}}
private def noOmission :=
  {omitted with default.cooperation.performed := recorded "Zugang wurde schon freigegeben" 11}
private def unrelated := {omitted with default.key := {performance with subject := "Anderer Gebäudeteil"}}
private def endedEarlier := {omitted with default.ended := recorded "Annahmeverzug beendet" 14}
private def unresolved (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem only_same_necessary_unperformed_cooperation_causing_default_triggers_compensation :
    (omitted.causedDefault contract).established ∧
    (noReadiness.causedDefault contract).established false ∧
    (noOmission.causedDefault contract).established false ∧
    (unrelated.causedDefault contract).established false ∧
    unresolved ({omitted with default.cooperation.performed := {}}.causedDefault contract) := by decide

theorem proved_default_duration_and_both_offsets_determine_the_allocated_amount :
    cost.interval.seconds? = some (4 * 86400) ∧
    cost.netCents omitted contract = some 40000 ∧
    ({cost with alternateEarnableCents := .unknown}.netCents omitted contract) = none ∧
    ({cost with offsetsAttributedWithoutOverlap := .no}.netCents omitted contract) = none ∧
    (endedEarlier.causedDefault contract).established ∧
    cost.netCents endedEarlier contract = none := by decide

theorem a_legally_assigned_period_value_is_evaluated_for_the_proved_duration :
    let allocated := {cost with valueForPeriodCents := .found 390000}
    (allocated.basis omitted contract).established ∧
    allocated.netCents omitted contract = some 362000 ∧
    ({allocated with allocatedByDurationAndFee := .unknown}.netCents omitted contract) = none := by decide

private def caseOf (id description : String) (o : ReviewOfOmission) (x : AmountReview) : PackageCase :=
  let amount := x.netCents o contract
  let stated := amount.elim "Die angemessene Entschädigung ist noch nicht beziffert."
    (fun cents => s!"Die für den geprüften Zeitraum bestimmte Nettoentschädigung beträgt {cents} Cent.")
  ⟨"work-cooperation-" ++ id,description,[
    ⟨"work-cooperation-compensation",[compensationSource],work.subject,
      "Das Unterlassen der erforderlichen Mitwirkung trägt einen Entschädigungsanspruch.",
      o.causedDefault contract,some o.default.time⟩,
    ⟨"work-cooperation-net",[assessmentSource],work.subject,stated,
       .all [x.basis o contract,
         if amount.isSome then .top else .fact "Es sind die vollständigen für diesen Zeitraum ermittelten Beträge verfügbar"
           .unknown [assessmentSource]],none⟩],
    contract.asOf.tick?,[],[]⟩

def package : Package := ⟨"work-cooperation","Annahmeverzug wegen fehlender Mitwirkung und Entschädigung (§ 642 BGB)",[
  caseOf "calendrical-omission" "Die notwendige kalendermäßig bestimmte Freigabe bleibt aus. Bewertet werden vier belegte Tage und die zugeordneten Beträge." omitted cost,
  caseOf "contractor-unable" "Der Unternehmer ist beim maßgeblichen Termin selbst nicht leistungsfähig." noReadiness cost,
  caseOf "cooperation-performed" "Der Besteller hat die konkrete Mitwirkung bereits vor dem festgelegten Termin erbracht." noOmission cost,
  caseOf "other-work" "Der eingetragene Annahmeverzug betrifft ein anderes Werk." unrelated cost,
  caseOf "missing-offset" "Welche Beträge durch anderweitige Verwendung erzielbar waren, ist für die Verzugszeit nicht ermittelt."
    omitted {cost with alternateEarnableCents := .unknown},
  caseOf "legally-allocated-period-valuation" "Für die konkrete Verzugszeit ist in diesem synthetischen Fall ein Vergütungsanteil als Rechtsbefund vorgegeben."
    omitted {cost with valueForPeriodCents := .found 390000},
  caseOf "default-ended-during-period" "Der Annahmeverzug endet schon während der ursprünglich für die Berechnung angesetzten Zeit."
    endedEarlier cost,
  caseOf "offsets-are-not-separately-verified" "Ob die angegebenen Ersparnisse und Erwerbsmöglichkeiten dieselbe Position doppelt erfassen, bleibt streitig."
    omitted {cost with offsetsAttributedWithoutOverlap := .disputed}
]⟩

end GermanLegalLean.BGB.WorkCooperationCases
