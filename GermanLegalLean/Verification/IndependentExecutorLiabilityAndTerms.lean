import GermanLegalLean.Statutes.BGB.TestamentaryExecutorLiability
import GermanLegalLean.Statutes.BGB.TestamentaryExecutorOfficeTerms

namespace GermanLegalLean.BGB.IndependentExecutor2219to2221

open TestamentaryExecutorAppointment (Acceptance)
open TestamentaryExecutorDuties (OfficeState)
open TestamentaryExecutorLiability TestamentaryExecutorOfficeTerms
open DamageCompensation (DamageRef)
open PerformanceBreach (Occurrence)
open PerformanceStandards (ResponsibilityFacts OtherConduct)
open InheritanceAcceptance (Observed)

set_option maxRecDepth 42000
set_option maxHeartbeats 25000000

private def refuted (g : Guard) : Bool := g.established false
private def opened (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

private def estate : TestamentaryExecutorAppointment.Context :=
  ⟨⟨⟨"Akte K190","Nachlass Anger",301,.yes⟩,"Verfügung D91","Lutz Anger",Observed.at 8⟩,
   "Nachlass N85","Geschäftsanordnung D7",39,Observed.at 39,.yes,"Nachlassgericht Oker",.yes⟩

private def accepted : Acceptance := ⟨estate.key,"Anni Kohl","Testamentsvollstreckung R11",Observed.at 52,.yes⟩
private def active : OfficeState := ⟨estate,accepted,251,.yes⟩
private def inactive : OfficeState := {active with stillHoldsThisOfficeAtTime := .no}
private def second : OfficeState :=
  let assigned := {estate with clause := "Zweite Einzelanordnung J31"}
  ⟨assigned,⟨assigned.key,"Luise Kohl","Testamentsvollstreckung R12",Observed.at 55,.yes⟩,active.atTime,.yes⟩

private def heir := "Aleks Anger"
private def legatee := "Hendrik Böhmer"
private def task := "Fachgerechte Instandsetzung der Spezialpresse S17"
private def part := "Betriebsnotwendiges Ersatzteil S18"

private def claim (office : OfficeState := active) (injured : String := heir) : ClaimReview :=
  let act : Occurrence := ⟨s!"Ungeeignete Wartung durch {office.accepted.person}",116,.yes⟩
  let caseBreach : DutyBreach :=
    ⟨office.ref,"Pflichtverletzung B82",task,act,.duringOffice .yes,.assessed task .yes,.yes⟩
  let damage : DamageRef := ⟨"Schadensposition S87",injured,office.accepted.person,"Schadenseintritt S8",part⟩
  let protectedParty : ProtectedParty :=
    if injured == heir then .heir ⟨office.context.key,injured,.yes,.unknown⟩
    else .legatee ⟨office.ref,"Ergänzungsverfügung D110","Vermächtnis M17",injured,part,task,.yes,.yes⟩
  let assessment : ResponsibilityFacts := {
    debtor := office.accepted.person
    differentStandard := .no
    personalResponsibilityCapacity := .yes
    intent := .no
    lackedRequiredCare := .yes }
  ⟨caseBreach,protectedParty,⟨office.ref,act.name,assessment,.yes⟩,
   ⟨damage,⟨damage.occurrence,130,.yes⟩,.yes⟩,⟨office.ref,caseBreach.id,damage,.yes⟩⟩

theorem heir_liability_needs_concrete_breach_fault_and_causally_linked_actual_damage :
    let r := claim
    (r.liable active).established ∧ (r.liable inactive).established ∧
    refuted ({r with breach.violatedThisDuty := .no}.liable active) ∧
    refuted ({r with fault.findings.lackedRequiredCare := .no}.liable active) ∧
    refuted ({r with loss.actuallyHarmed := .no}.liable active) ∧
    refuted ({r with loss.occurred.atTime := 111}.liable active) ∧
    refuted ({r with loss.occurred.atTime := 255}.liable active) ∧
    refuted ({r with breach.conduct.atTime := 51}.liable active) ∧
    refuted ({r with cause.breach := "Fremder Verstoß"}.liable active) ∧
    opened ({r with cause.thisDamageCausedByThisViolation := .unknown}.liable active) :=
  by decide +kernel

theorem only_damage_within_the_covered_legacy_is_protected :
    let ownLoss := claim active legatee
    let covered : LegacyScope := ⟨active.ref,"Ergänzungsverfügung D110","Vermächtnis M17",legatee,part,task,.yes,.yes⟩
    (ownLoss.liable active).established ∧
    refuted ({ownLoss with claimant := .other legatee}.liable active) ∧
    refuted ({ownLoss with claimant := .legatee {covered with coveredComponent := "Fremde Position"}}.liable active) ∧
    refuted ({ownLoss with claimant := .legatee {covered with preciselyThisLegacyAssignedForImplementation := .no}}.liable active) ∧
    opened ({ownLoss with claimant := .legatee {covered with damagePositionWithinThatImplementation := .unknown}}.liable active) :=
  by decide +kernel

theorem supported_attribution_and_support_for_the_executors_own_fault_are_independent :
    let r := claim
    let indirect : OtherConduct := ⟨"Gehilfin T8",.usedForPerformance,.yes,.yes⟩
    let noOwn := {r with fault.findings.lackedRequiredCare := .no}
    (r.liable active).established ∧ refuted (noOwn.liable active) ∧
    ({noOwn with fault.findings.otherConduct := some indirect}.liable active).established ∧
    refuted ({noOwn with fault.findings.otherConduct := some {indirect with person := active.accepted.person}}.liable active) ∧
    opened ({noOwn with fault.auxiliaryFileComplete := .unknown}.liable active) :=
  by decide +kernel

theorem joint_liability_requires_distinct_people_and_the_same_identified_unity_of_loss :
    let firstCase := claim
    let secondCase := claim second
    let both : JointReview := ⟨firstCase,secondCase,active,second⟩
    let aRepeatedPerson : JointReview := ⟨firstCase,firstCase,active,active⟩
    let otherClock := {both with second.loss.occurred.atTime := 131}
    (both.coversBoth).established ∧ both.debt.isSome ∧
    refuted aRepeatedPerson.coversBoth ∧
    refuted ({both with second.fault.findings.lackedRequiredCare := .no}.coversBoth) ∧
    refuted ({both with second := claim second legatee}.coversBoth) ∧
    opened otherClock.coversBoth ∧ disputed otherClock.coversBoth ∧ otherClock.debt.isNone := by decide +kernel

private def retrospective : ClaimReview :=
  let r := claim
  let before : Occurrence := ⟨"Rechtliches Amtsende E94",91,.yes⟩
  {r with breach.duration := .survivingOffice before .yes}

theorem confirmed_end_and_ongoing_appointment_are_now_explicitly_disputed :
    (retrospective.liable inactive).established ∧ (active.operative []).established ∧
    opened (retrospective.liable active) ∧ disputed (retrospective.liable active) ∧
    (retrospective.liable {active with stillHoldsThisOfficeAtTime := .unknown}).established ∧
    disputed (retrospective.liable {active with stillHoldsThisOfficeAtTime := .disputed}) ∧
    !(retrospective.finding active).supported := by decide +kernel

theorem incompatible_times_for_one_occurrence_are_disputed_without_barring_immediate_damage :
    let r := claim
    let sameId := r.breach.conduct.name
    let replacement := {r.loss.ref with occurrence := sameId}
    let differentTime := {r with loss.ref := replacement,loss.occurred.name := sameId,cause.damage := replacement}
    let sameTime := {differentTime with loss.occurred.atTime := differentTime.breach.conduct.atTime}
    differentTime.breach.conduct.name = differentTime.loss.occurred.name ∧
    differentTime.breach.conduct.atTime < differentTime.loss.occurred.atTime ∧
    opened (differentTime.liable active) ∧ disputed (differentTime.liable active) ∧
    !(differentTime.finding active).supported ∧
    (sameTime.liable active).established ∧
    refuted ({sameTime with cause.thisDamageCausedByThisViolation := .no}.liable active) :=
  by decide +kernel

private def bindingTerm : TestamentaryTerm := {
  office := active.ref
  instrument := {estate.will with id := "Testamentarischer Zusatz D51",executed := Observed.at 24}
  clause := "Eigenständige Zusatzanordnung Z63"
  legallyAppliesToThisOffice := .yes }
private def waiver : ExemptionReview := ⟨bindingTerm,"Rechnungslegung R915",.obligationsToHeirsUnder2218,.yes,.yes⟩

theorem ineffectiveness_of_the_specified_waiver_does_not_independently_establish_the_underlying_duty :
    let four : List DutyClass := [.inventoryUnder2215,.administrationUnder2216,.obligationsToHeirsUnder2218,.compensationUnder2219]
    four.all (fun category => ({waiver with category}.barred active).established) ∧
    (waiver.dutyRemains active).established ∧
    refuted ({waiver with category := .otherDuty "Auftragsvollzug aus § 2203"}.barred active) ∧
    refuted ({waiver with term.instrument.testator := "Andere Person"}.barred active) ∧
    opened ({waiver with dutyOtherwiseBindsInThisExtent := .unknown}.dutyRemains active) :=
  by decide +kernel

private def service : OfficeService :=
  ⟨active.ref,"Vergütungsantrag D58","Veräußerung des Lagerräumungsbestands",⟨"Vollzogene Lagerräumung",119,.yes⟩,.yes,.yes⟩
private def search : TermSearch := ⟨active.ref,service.claim,active.atTime,.yes,.yes⟩
private def assessment : ReasonableAssessment := ⟨active.ref,service.claim,service.task,.found 78000,.yes⟩
private def statutory : CompensationReview := ⟨service,.noDifferentOrder search,some assessment⟩
private def special (rate : AlternativeRate) : CompensationReview :=
  ⟨service,.differentOrder ⟨bindingTerm,service.claim,service.task,rate,.yes⟩,some assessment⟩

theorem default_remuneration_requires_real_work_within_the_appointment_and_a_known_absence_of_special_terms :
    (statutory.statutory active).established ∧ (statutory.statutory inactive).established ∧
    statutory.determinedCents active = some 78000 ∧
    ({statutory with amount := none}.statutory active).established ∧
    ({statutory with amount := none}.determinedCents active).isNone ∧
    refuted ({statutory with service.activity.atTime := 48}.statutory active) ∧
    refuted ({statutory with service.activity.atTime := 252}.statutory active) ∧
    refuted ({statutory with service.actualConductOfAssignedOffice := .no}.statutory active) ∧
    opened ({statutory with terms := .unknown}.statutory active) :=
  by decide +kernel

theorem testamentary_alternatives_preserve_scope_and_separate_different_grounds_from_zero_and_amounts :
    let fixed := special (.fixed 52000)
    let excluded := special .noRemuneration
    let calculable := special (.differentBasis "Ergebnisabhängige Quote P8")
    let unrelated : PayOrder := ⟨bindingTerm,service.claim,"Andere Amtsführung",.fixed 52000,.yes⟩
    (fixed.alternative active).established ∧ refuted (fixed.statutory active) ∧
    fixed.determinedCents active = some 52000 ∧
    (excluded.excludedByTestator active).established ∧ excluded.determinedCents active = some 0 ∧
    (calculable.alternative active).established ∧ calculable.determinedCents active = Option.none ∧
    opened ({fixed with terms := .differentOrder unrelated}.statutory active) ∧
    ({fixed with terms := .differentOrder unrelated}.determinedCents active).isNone :=
  by decide +kernel

theorem a_shared_death_and_execution_tick_requires_a_separate_finding_about_order :
    let simultaneous := {bindingTerm with instrument.executed := Observed.at estate.fall}
    let prior := {simultaneous with executedBeforeDeathAtSharedTick := .yes}
    let following := {simultaneous with executedBeforeDeathAtSharedTick := .no}
    let contested := {simultaneous with executedBeforeDeathAtSharedTick := .disputed}
    let late := {prior with instrument.executed := Observed.at (estate.fall + 1)}
    let payFor := fun term => {statutory with terms := .differentOrder ⟨term,service.claim,service.task,.fixed 52000,.yes⟩}
    simultaneous.instrument.executed.time = estate.death.time ∧
    opened ({waiver with term := simultaneous}.barred active) ∧ opened ((payFor simultaneous).fixedAmount active) ∧
    ({waiver with term := prior}.barred active).established ∧ (payFor prior).determinedCents active = some 52000 ∧
    refuted ({waiver with term := following}.barred active) ∧ refuted ((payFor following).fixedAmount active) ∧
    disputed ((payFor contested).fixedAmount active) ∧ refuted ({waiver with term := late}.barred active) :=
  by decide +kernel

#print axioms heir_liability_needs_concrete_breach_fault_and_causally_linked_actual_damage
#print axioms only_damage_within_the_covered_legacy_is_protected
#print axioms supported_attribution_and_support_for_the_executors_own_fault_are_independent
#print axioms joint_liability_requires_distinct_people_and_the_same_identified_unity_of_loss
#print axioms confirmed_end_and_ongoing_appointment_are_now_explicitly_disputed
#print axioms incompatible_times_for_one_occurrence_are_disputed_without_barring_immediate_damage
#print axioms ineffectiveness_of_the_specified_waiver_does_not_independently_establish_the_underlying_duty
#print axioms default_remuneration_requires_real_work_within_the_appointment_and_a_known_absence_of_special_terms
#print axioms testamentary_alternatives_preserve_scope_and_separate_different_grounds_from_zero_and_amounts
#print axioms a_shared_death_and_execution_tick_requires_a_separate_finding_about_order

end GermanLegalLean.BGB.IndependentExecutor2219to2221
