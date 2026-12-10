import GermanLegalLean.Statutes.BGB.TestamentaryExecutorSpecialAssignments
import GermanLegalLean.Statutes.BGB.JointTestamentaryExecutors

namespace GermanLegalLean.BGB.IndependentExecutor2222to2224

open TestamentaryExecutorAppointment (Acceptance)
open TestamentaryExecutorDuties (OfficeState)
open TestamentaryExecutorSpecialAssignments JointTestamentaryExecutors
open SuccessiveInheritanceAssets (Estate)
open TestamentaryLegacyAllocation (Scope)
open TestamentaryChargeExecution (Duty)
open InheritanceAcceptance (Observed)

set_option maxRecDepth 50000
set_option maxHeartbeats 40000000

private def refuted (g : Guard) : Bool := g.established false
private def opened (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

private def context : TestamentaryExecutorAppointment.Context :=
  ⟨⟨⟨"Akte K190","Nachlass Anger",301,.yes⟩,"Verfügung D91","Lutz Anger",Observed.at 8⟩,
   "Nachlass N85","Geschäftsanordnung D7",39,Observed.at 39,.yes,"Nachlassgericht Oker",.yes⟩

private def accepted : Acceptance := ⟨context.key,"Anni Kohl","Testamentsvollstreckung R11",Observed.at 52,.yes⟩
private def incumbent : OfficeState := ⟨context,accepted,251,.yes⟩
private def officeAt (time : Tick) : OfficeState := {incumbent with atTime := time}
private def second : OfficeState :=
  let assigned := {context with clause := "Zweite Einzelanordnung J31"}
  ⟨assigned,⟨assigned.key,"Luise Kohl","Testamentsvollstreckung R12",Observed.at 97,.yes⟩,incumbent.atTime,.yes⟩
private def substitute : OfficeState :=
  let assigned := {context with clause := "Ersatzernennung J32"}
  ⟨assigned,⟨assigned.key,"Mario Anger","Ersatzvollstreckung R13",Observed.at 171,.yes⟩,incumbent.atTime,.yes⟩

private def appointment : SpecialAppointment :=
  ⟨⟨context,[accepted.person],.yes⟩,incumbent.ref,.yes⟩
private def laterHeir := "Aleks Anger"
private def initialHeir := "Emine Anger"

private def estate (triggerAt : Option Tick) (provedPending : Bool := false) : Estate :=
  let designation := {context.will with id := "Nacherbenregelung D26"}
  let m : SuccessiveInheritance.Matter :=
    ⟨⟨designation,"Nacherbenklausel K81",context.estate,context.fall,.yes,.yes,.unknown,.no⟩,
     "Anteil W73",.yes⟩
  let successor : SuccessiveInheritance.Candidate :=
    ⟨m.link,laterHeir,some context.fall,.natural .yes,.yes,none,.unclear⟩
  let event := "Testamentarische Bedingung B23"
  let subject := "Bedingung zur Nacherbfolge für Aleks Anger"
  let sequence : SuccessiveInheritance.Arrangement :=
    ⟨m,.named initialHeir m.position .yes,.named successor,.specified event subject .yes,.other,
     ⟨.yes,.no,.no,.no⟩⟩
  let facts : SuccessiveInheritance.TimingFacts := {
    legal := { arrangement := sequence, trigger := triggerAt.map fun t => ⟨m.link,event,subject,Observed.at t,.yes⟩ }
    initial := some ⟨m.link,initialHeir,Observed.at context.fall,.yes⟩ }
  let p : SuccessiveInheritanceContinuation.Position := ⟨facts,.specified,laterHeir⟩
  let record := if provedPending then some ⟨m.link,laterHeir,p.asOf,true,.yes⟩ else none
  ⟨⟨⟨p,record⟩,⟨m.link,context.fall,some 309,.yes⟩,.openRecord,.ruledOut .yes⟩,initialHeir,.yes⟩

private def mission : SuccessiveMission := ⟨appointment,estate (some 201),laterHeir⟩
private def right : SuccessiveTask := ⟨incumbent.ref,mission.inheritance.matter.link,laterHeir,
  "Verlangen des Nachlassverzeichnisses gemäß § 2121",.exerciseRight,.yes⟩

theorem successive_administration_has_distinct_appointment_and_temporally_bounded_rights_and_duties :
    let protectedDuty := {right with direction := .fulfillDuty,task := "Genau zugewiesene Pflicht P15"}
    (mission.appointed (officeAt 199)).established ∧ (mission.appointed (officeAt 219)).established ∧
    (right.within mission (officeAt 199) .exerciseRight).established ∧
    (protectedDuty.within mission (officeAt 199) .fulfillDuty).established ∧
    refuted (right.within mission (officeAt 219) .exerciseRight) ∧
    refuted (right.within mission (officeAt 51) .exerciseRight) ∧
    opened (right.within mission (officeAt 201) .exerciseRight) ∧
    refuted ({right with beneficiary := initialHeir}.within mission (officeAt 199) .exerciseRight) ∧
    opened (right.within {mission with inheritance := estate none} (officeAt 199) .exerciseRight) ∧
    (right.within {mission with inheritance := estate none true} (officeAt 199) .exerciseRight).established :=
  by decide +kernel

theorem the_special_appointment_needs_execution_by_the_reference_date :
    let day := officeAt 6
    day.atTime < 8 ∧
    context.will.executed.time = some 8 ∧
    refuted (mission.appointed day) ∧
    (mission.appointed (officeAt 8)).established ∧
    !(mission.findings day right).any (fun f =>
      f.id == "2222-testator-appointed-an-executor-for-the-identified-successive-heirs-position" && f.supported) :=
  by decide +kernel

theorem a_raw_trigger_does_not_end_the_assignment_without_a_legally_operative_entry :
    let stopped := {mission with inheritance.fallLegallyOperative := .no}
    let fullyPending := {mission with inheritance := {estate (some 201) true with fallLegallyOperative := .no}}
    let when := officeAt 215
    stopped.inheritance.fall = some 201 ∧
    refuted (stopped.inheritance.operativeFall [successorSource]) ∧
    (right.within stopped (officeAt 199) .exerciseRight).established ∧
    opened (right.within stopped when .exerciseRight) ∧
    (right.within fullyPending when .exerciseRight).established ∧
    refuted (right.within mission when .exerciseRight) :=
  by decide +kernel

private def burdenBearer := "Selma Anger"
private def scope : Scope :=
  let w := {context.will with id := "Vermächtnistestament V30",review.asOf := incumbent.atTime}
  ⟨⟨w,"Mit Beschwer belegtes Vermächtnis A29",context.estate,context.fall,.yes,.yes,.unknown,.no⟩,
   "Erhaltungsbetrag zur Werkstatt", "Genau bezeichnete Reparaturauflage", .yes⟩

private def burdenRole (role : TestamentaryLegacyAllocation.Burden.Role := .legatee) :
    TestamentaryLegacyAllocation.Burden.RoleAt := ⟨scope.key,burdenBearer,role,incumbent.atTime,.yes⟩
private def duty : Duty := ⟨⟨scope,.yes⟩,burdenBearer,burdenBearer,.yes⟩
private def supervisor : LegateeMission := ⟨appointment,.testamentaryCharge duty burdenRole⟩
private def supervise : SupervisoryTask :=
  ⟨incumbent.ref,burdenBearer,scope.key,"Durchführung der Reparatur nachhalten",.yes⟩
private def subLegacy : LegateeMission := ⟨appointment,.subLegacy
  ⟨⟨scope,.yes⟩,burdenBearer,burdenRole,.appoints ⟨scope.key,"Anordnung U91",.yes⟩ burdenBearer⟩⟩

theorem legatee_supervision_requires_the_particular_burden_and_an_operating_office :
    (supervisor.appointed incumbent).established ∧ (supervise.within supervisor incumbent).established ∧
    (supervise.within subLegacy incumbent).established ∧
    refuted (supervise.within {supervisor with provision := .testamentaryCharge duty (burdenRole .heir)} incumbent) ∧
    refuted ({supervise with burdenedPerson := "Jemand anderes"}.within supervisor incumbent) ∧
    refuted ({supervise with burden.clause := "Andere Last"}.within supervisor incumbent) ∧
    refuted (supervise.within supervisor {incumbent with stillHoldsThisOfficeAtTime := .no}) ∧
    opened ({supervise with implementsTheSpecificallyAssignedBurden := .unknown}.within supervisor incumbent) :=
  by decide +kernel

private def group : Group := ⟨context,"Gemeinschaft G41","Werkstattverwaltung A76",incumbent.atTime,
  [⟨incumbent,"Gemeinschaft G41",.yes⟩,⟨second,"Gemeinschaft G41",.yes⟩],.yes⟩

private def direction (kind : DecisionDomain) : DirectionReview :=
  ⟨group.id,context.key,group.business,kind,group.atTime,.yes⟩
private def defaultFor (kind : DecisionDomain) : Arrangement := .statutory (direction kind)

theorem joint_administration_requires_distinct_current_people_in_the_identical_assignment :
    let replaced := {group with members := [⟨incumbent,group.id,.yes⟩,⟨{second with stillHoldsThisOfficeAtTime := .no},group.id,.yes⟩]}
    let duplicates := {group with members := [⟨incumbent,group.id,.yes⟩,⟨incumbent,group.id,.yes⟩]}
    let other := Arrangement.different (direction .administration) "Wirksame Sonderregel A21"
    (group.jointAdministration (defaultFor .administration)).established ∧
    refuted (replaced.jointAdministration (defaultFor .administration)) ∧
    opened ({replaced with rosterComplete := .unknown}.jointAdministration (defaultFor .administration)) ∧
    disputed (duplicates.jointAdministration (defaultFor .administration)) ∧
    refuted (group.jointAdministration other) ∧ (other.otherApplies group .administration).established ∧
    opened (group.jointAdministration (defaultFor .dispute)) :=
  by decide +kernel

private def dispute : Disagreement :=
  ⟨group.id,incumbent.ref,second.ref,"Lagerplatz verlängern","Lagerplatz wechseln",group.business,
   ⟨"Streit über den Lagerort E30",124,.yes⟩,.yes⟩
private def ruling : ProbateDecision :=
  ⟨group.id,context.probateCourt,dispute.raised.name,"Lagerplatz verlängern",
    ⟨"Zugestellter Beschluss B27",149,.yes⟩,.yes⟩

theorem probate_resolution_requires_an_actual_dispute_and_an_effective_matching_judicial_order :
    let default := defaultFor .dispute
    (dispute.mayDecide group default).established ∧ (ruling.resolves dispute group default).established ∧
    refuted ({dispute with ofSecond := incumbent.ref}.mayDecide group default) ∧
    refuted ({ruling with court := "Anderes Gericht"}.resolves dispute group default) ∧
    refuted ({ruling with effect.atTime := 120}.resolves dispute group default) ∧
    opened ({ruling with operativeInThisSpecificDispute := .unknown}.resolves dispute group default) :=
  by decide +kernel

theorem a_disagreement_before_the_interested_people_took_office_does_not_support_the_courts_power :
    let beforeAppointment := {dispute with raised.atTime := 49}
    let beforeSecondAppointment := {dispute with raised.atTime := 75}
    let rulingEarly := {ruling with effect.atTime := 51}
    49 < 52 ∧ 51 < 97 ∧ !(beforeAppointment.mayDecide group (defaultFor .dispute)).established ∧
    !(beforeSecondAppointment.mayDecide group (defaultFor .dispute)).established ∧
    !(rulingEarly.resolves beforeAppointment group (defaultFor .dispute)).established := by decide +kernel

theorem a_dispute_and_an_order_cannot_use_the_same_event_identity_at_different_times :
    let repeated := {ruling with effect.name := dispute.raised.name}
    repeated.effect.name = dispute.raised.name ∧ dispute.raised.atTime < repeated.effect.atTime ∧
    opened (repeated.resolves dispute group (defaultFor .dispute)) ∧
    disputed (repeated.resolves dispute group (defaultFor .dispute)) := by decide +kernel

private def departedMember : Member := ⟨{second with stillHoldsThisOfficeAtTime := .no},group.id,.yes⟩
private def oneLeft : Group := {group with members := [⟨incumbent,group.id,.yes⟩,departedMember]}
private def vacancy : Vacancy := ⟨group.id,second.ref,⟨"Wegfall W15",150,.yes⟩,.yes⟩

theorem continuation_after_vacancy_requires_a_complete_group_and_a_proven_termination :
    let default := defaultFor .vacancy
    (vacancy.remainingContinue oneLeft default).established ∧
    disputed (vacancy.remainingContinue group default) ∧
    opened (vacancy.remainingContinue {oneLeft with rosterComplete := .unknown} default) ∧
    refuted ({vacancy with gone.atTime := 276}.remainingContinue oneLeft default) ∧
    refuted (vacancy.remainingContinue oneLeft (.different (direction .vacancy) "Andere wirksame Fortführungsregel")) :=
  by decide +kernel

theorem a_confirmed_later_acceptance_cannot_coexist_with_the_earlier_termination :
    let tooEarly := {vacancy with gone.atTime := 75}
    (second.accepted.established second.context second.accepted.person []).established ∧
    second.accepted.accepted.time = some 97 ∧ tooEarly.gone.atTime < 97 ∧
    opened (tooEarly.remainingContinue oneLeft (defaultFor .vacancy)) ∧
    disputed (tooEarly.remainingContinue oneLeft (defaultFor .vacancy)) := by decide +kernel

theorem only_previous_active_members_acquire_the_continuation_effect_of_the_old_vacancy :
    let withReplacement := {oneLeft with members := oneLeft.members ++ [⟨substitute,group.id,.yes⟩]}
    let onlyReplacement := {withReplacement with members := [departedMember,⟨substitute,group.id,.yes⟩]}
    let result := vacancy.finding withReplacement (defaultFor .vacancy)
    substitute.accepted.accepted.time = some 171 ∧ vacancy.gone.atTime < 171 ∧
    (withReplacement.activeMember substitute.ref remainingSource).established ∧
    result.supported ∧ result.eventAt == some group.atTime ∧
    ((vacancy.remainingMembers withReplacement).map (·.office.ref) == [incumbent.ref]) ∧
    result.outcome == "Die beim Wegfall bereits amtierenden Personen Anni Kohl führen diese Aufgabe am Stichtag fort." ∧
    !(vacancy.remainingContinue onlyReplacement (defaultFor .vacancy)).established :=
  by decide +kernel

private def protection : Preservation :=
  ⟨group.id,incumbent.ref,"Spezialpresse P62","Schadhaftes Dach zum Schutz der Presse unverzüglich abdichten",.yes,.yes⟩

theorem necessary_preservation_requires_the_particular_object_and_an_active_executor :
    (protection.mayActAlone group).established ∧
    refuted ({protection with measureNecessaryForPreservation := .no}.mayActAlone group) ∧
    refuted ({protection with belongsToJointlyAdministeredEstateAtAction := .no}.mayActAlone group) ∧
    refuted ({protection with byMember := substitute.ref}.mayActAlone group) ∧
    refuted ({protection with byMember := second.ref}.mayActAlone oneLeft) ∧
    opened ({protection with measureNecessaryForPreservation := .unknown}.mayActAlone group) :=
  by decide +kernel

#print axioms successive_administration_has_distinct_appointment_and_temporally_bounded_rights_and_duties
#print axioms the_special_appointment_needs_execution_by_the_reference_date
#print axioms a_raw_trigger_does_not_end_the_assignment_without_a_legally_operative_entry
#print axioms legatee_supervision_requires_the_particular_burden_and_an_operating_office
#print axioms joint_administration_requires_distinct_current_people_in_the_identical_assignment
#print axioms probate_resolution_requires_an_actual_dispute_and_an_effective_matching_judicial_order
#print axioms a_disagreement_before_the_interested_people_took_office_does_not_support_the_courts_power
#print axioms a_dispute_and_an_order_cannot_use_the_same_event_identity_at_different_times
#print axioms continuation_after_vacancy_requires_a_complete_group_and_a_proven_termination
#print axioms a_confirmed_later_acceptance_cannot_coexist_with_the_earlier_termination
#print axioms only_previous_active_members_acquire_the_continuation_effect_of_the_old_vacancy
#print axioms necessary_preservation_requires_the_particular_object_and_an_active_executor


theorem conflicting_execution_times_for_the_same_document_are_now_disputed :
    let alternateDate := {appointment with designation.context.will.executed := Observed.at 13}
    let differentlyDated := {mission with appointment := alternateDate}
    alternateDate.designation.context.will.id = context.will.id ∧
    opened (differentlyDated.appointed (officeAt 199)) ∧ disputed (differentlyDated.appointed (officeAt 199)) :=
  by decide +kernel

theorem a_later_expressly_ineffective_attempt_does_not_block_a_proven_earlier_vacancy :
    let noEffective := {departedMember with office.accepted.effectiveForThisAppointment := .no}
    let wrong := {oneLeft with members := [⟨incumbent,group.id,.yes⟩,noEffective]}
    let never := {noEffective with office.accepted.accepted := Observed.absent}
    let trulyGone := {oneLeft with members := [⟨incumbent,group.id,.yes⟩,never]}
    let early := {vacancy with gone.atTime := 75}
    refuted (noEffective.office.accepted.established noEffective.office.context second.accepted.person []) ∧
    (early.remainingContinue trulyGone (defaultFor .vacancy)).established ∧
    (early.remainingContinue wrong (defaultFor .vacancy)).established ∧
    (vacancy.remainingContinue {oneLeft with members := [⟨incumbent,group.id,.yes⟩,
      {noEffective with office.accepted.accepted := Observed.at 150}]}
      (defaultFor .vacancy)).established := by decide +kernel

theorem an_unrecorded_execution_time_is_distinct_from_two_conflicting_times :
    let unknown := {officeAt 199 with context.will.executed := (⟨none,.yes⟩ : Observed)}
    opened (mission.appointed unknown) ∧ !(disputed (mission.appointed unknown)) :=
  by decide +kernel

#print axioms conflicting_execution_times_for_the_same_document_are_now_disputed
#print axioms a_later_expressly_ineffective_attempt_does_not_block_a_proven_earlier_vacancy
#print axioms an_unrecorded_execution_time_is_distinct_from_two_conflicting_times

end GermanLegalLean.BGB.IndependentExecutor2222to2224
