import GermanLegalLean.Statutes.BGB.TortFoundations
import GermanLegalLean.Statutes.BGB.PaidBusinessManagement

namespace GermanLegalLean.BGB.TortOrganizationalLiability

open TortFoundations
open PerformanceBreach (Occurrence)
open SuretyAgreement (fact gap)
open PaidBusinessManagement (chronology)

abbrev assignmentSource := "bgb.831.1.1.principal_liable_for_unlawful_harm_in_execution_of_the_assigned_task"
abbrev assignmentCareSource := "bgb.831.1.2.principal_may_show_due_care_in_selection_equipment_and_direction"
abbrev assignmentUnavoidableSource := "bgb.831.1.2.principal_may_show_same_harm_even_with_due_care"
abbrev contractedAssignmentSource := "bgb.831.2.1.contractor_assuming_the_designated_organizational_task_has_corresponding_liability"
abbrev legalSupervisionSource := "bgb.832.1.1.person_legally_obliged_to_supervise_is_liable_for_the_supervised_persons_tort"
abbrev supervisionCareSource := "bgb.832.1.2.proper_performance_of_the_supervision_duty_excludes_liability"
abbrev supervisionUnavoidableSource := "bgb.832.1.2.same_harm_despite_proper_supervision_excludes_liability"
abbrev contractualSupervisionSource := "bgb.832.2.1.contractual_assumption_of_supervision_has_the_same_liability"

structure DutyKey where
  incident : IncidentKey
  obliged : String
  assignedDuty : String
  atConduct : Tick
  deriving BEq, Repr

def DutyKey.bound (key : DutyKey) (harm : Harm) : Bool :=
  key.incident == harm.key && key.atConduct == harm.conduct.atTime &&
    !key.obliged.isEmpty && !key.assignedDuty.isEmpty && key.obliged != harm.key.responsible && key.obliged != harm.key.injured

structure DueCareDefence where
  duty : DutyKey
  identicalDamageWithProperCare : Evidence := .unknown
  deriving Repr

def DueCareDefence.unavoidable (defence : DueCareDefence) (duty : DutyKey) (source : String) : Guard :=
  if defence.duty != duty then gap source "Unvermeidbarkeit desselben Schadens bei richtiger Wahrnehmung dieser Pflicht"
  else fact source "Der konkrete Schaden wäre auch bei der gebotenen Sorgfalt entstanden" defence.identicalDamageWithProperCare

structure AssignedTask where
  duty : DutyKey
  specifiedTask : String
  appointment : Occurrence
  subordinateAppointmentForThisTask : Evidence := .unknown
  lossWasCausedInExecutionOfThisTask : Evidence := .unknown
  workerCausedThisDamageUnlawfully : Evidence := .unknown
  deriving Repr

def AssignedTask.applies (task : AssignedTask) (harm : Harm) (asOf : Tick) (source : String) : Guard :=
  if !task.duty.bound harm || task.specifiedTask.isEmpty then
    gap source "Konkret bestellte Person, verantwortlicher Geschäftsherr und erteilte Verrichtung sind bestimmt"
  else .all [harm.established asOf source,
    task.appointment.observed asOf "Bestellung für die konkrete Verrichtung" [source],
    chronology source [task.appointment,harm.conduct,harm.damage],
    .check "Die erfasste Verrichtung war bei der schädigenden Tätigkeit bereits übertragen"
      (task.appointment.atTime ≤ harm.conduct.atTime),
    fact source "Die handelnde Person wurde vom Geschäftsherrn in der erfassten Weise zur Verrichtung bestellt"
      task.subordinateAppointmentForThisTask,
    fact source "Gerade in Ausführung der übertragenen Verrichtung wurde die geschädigte Person betroffen"
      task.lossWasCausedInExecutionOfThisTask,
    fact source "Die bestellte Person hat den konkreten Schaden in der Verrichtung widerrechtlich verursacht"
      task.workerCausedThisDamageUnlawfully]

structure ConditionalCare where
  thisDutyWasRequired : Evidence := .unknown
  requiredCareExercised : Evidence := .unknown
  deriving Repr

def ConditionalCare.satisfied (care : ConditionalCare) (label source : String) : Guard :=
  .any [.deny (fact source (label ++ " war konkret geschuldet") care.thisDutyWasRequired),
    fact source (label ++ " entsprach der rechtlich gebotenen Sorgfalt") care.requiredCareExercised]

structure AssignmentCare where
  duty : DutyKey
  selectedWithDueCare : Evidence := .unknown
  equipment : ConditionalCare
  direction : ConditionalCare
  deriving Repr

def AssignmentCare.satisfied (review : AssignmentCare) (task : AssignedTask) : Guard :=
  if review.duty != task.duty then gap assignmentCareSource "Sorgfalt bei Auswahl, Beschaffung oder Leitung der konkret übertragenen Verrichtung"
  else .all [fact assignmentCareSource "Die konkret bestellte Person wurde mit der gebotenen Sorgfalt ausgewählt"
      review.selectedWithDueCare,
    review.equipment.satisfied "Beschaffung der erforderlichen Vorrichtungen oder Gerätschaften" assignmentCareSource,
    review.direction.satisfied "Leitung der konkreten Verrichtung" assignmentCareSource]

def AssignedTask.compensation (task : AssignedTask) (care : AssignmentCare) (unavoidable : DueCareDefence) (harm : Harm)
    (asOf : Tick) : Guard :=
  .all [task.applies harm asOf assignmentSource,
    .deny (.any [care.satisfied task,unavoidable.unavoidable task.duty assignmentUnavoidableSource])]

inductive OrganizationDuty where | selection | procurement | direction
  deriving BEq, Repr

def OrganizationDuty.text : OrganizationDuty → String
  | .selection => "Auswahl der bestellten Person"
  | .procurement => "Beschaffung notwendiger Vorrichtungen oder Gerätschaften"
  | .direction => "Leitung der Verrichtung"

structure ContractedOrganization where
  contractor : DutyKey
  forAssignment : DutyKey
  contract : Occurrence
  assumed : OrganizationDuty
  taskLegallyAndEffectivelyAssumedByContract : Evidence := .unknown
  handledWithDueCare : Evidence := .unknown
  deriving Repr

def ContractedOrganization.compensation (record : ContractedOrganization) (task : AssignedTask) (unavoidable : DueCareDefence)
    (harm : Harm) (asOf : Tick) : Guard :=
  if record.forAssignment != task.duty || !record.contractor.bound harm || record.contractor.obliged == task.duty.obliged then
    gap contractedAssignmentSource "Tatsächlich durch Vertrag übernommene Aufgabe für den konkret geprüften Geschäftsherrn"
  else .all [task.applies harm asOf contractedAssignmentSource,
    record.contract.observed asOf "Wirksame vertragliche Übernahme von Auswahl, Beschaffung oder Leitung" [contractedAssignmentSource],
    chronology contractedAssignmentSource [record.contract,task.appointment,harm.conduct,harm.damage],
    .check "Der Vertrag war vor oder bei dem für die Aufgabe maßgeblichen Vorgang geschlossen"
      (record.contract.atTime ≤ if record.assumed == .selection then task.appointment.atTime else harm.conduct.atTime),
    fact contractedAssignmentSource ("Durch Vertrag für den Geschäftsherrn übernommen wurde die " ++ record.assumed.text)
      record.taskLegallyAndEffectivelyAssumedByContract,
    .deny (.any [fact contractedAssignmentSource "Die vertraglich übernommene Aufgabe wurde mit gebotener Sorgfalt ausgeführt"
        record.handledWithDueCare,unavoidable.unavoidable record.contractor assignmentUnavoidableSource])]

inductive NeedForSupervision where | minorAge | mentalCondition | physicalCondition
  deriving BEq, Repr

def NeedForSupervision.text : NeedForSupervision → String
  | .minorAge => "wegen Minderjährigkeit"
  | .mentalCondition => "wegen des geistigen Zustands"
  | .physicalCondition => "wegen des körperlichen Zustands"

inductive SupervisionBasis where
  | statutory (provision : String)
  | contractual (agreement : Occurrence)
  deriving Repr

structure SupervisionDuty where
  duty : DutyKey
  basis : SupervisionBasis
  reason : NeedForSupervision
  supervisionWasLegallyRequiredForThisReason : Evidence := .unknown
  obligedInThisScopeAtThisConduct : Evidence := .unknown
  supervisedPersonCausedDamageUnlawfully : Evidence := .unknown
  actualSupervisionMetTheConcreteDuty : Evidence := .unknown
  deriving Repr

def SupervisionDuty.source (review : SupervisionDuty) : String :=
  match review.basis with
  | .statutory _ => legalSupervisionSource
  | .contractual _ => contractualSupervisionSource

def SupervisionDuty.applies (review : SupervisionDuty) (harm : Harm) (asOf : Tick) : Guard :=
  let source := review.source
  if !review.duty.bound harm then gap source "Rechtliche Aufsicht genau über die schädigende Person im geprüften Umfang"
  else .all [harm.established asOf source,
    match review.basis with
    | .statutory law => .check "Gesetzliche Grundlage der konkreten Aufsicht ist bezeichnet" !law.isEmpty
    | .contractual act => .all [act.observed asOf "Geschlossener und einschlägiger Aufsichtsvertrag" [source],
        chronology source [act,harm.conduct,harm.damage],
        .check "Der Aufsichtsvertrag war bei der Handlung der beaufsichtigten Person bereits geschlossen" (act.atTime ≤ harm.conduct.atTime)],
    fact source ("Die konkret erfasste Aufsicht war rechtlich geboten " ++ review.reason.text)
      review.supervisionWasLegallyRequiredForThisReason,
    fact source "Die bezeichnete Person traf die konkrete Aufsichtspflicht bei der schädigenden Handlung"
      review.obligedInThisScopeAtThisConduct,
    fact source "Die beaufsichtigte Person hat die geschädigte andere Person widerrechtlich geschädigt"
      review.supervisedPersonCausedDamageUnlawfully]

def SupervisionDuty.properlyExercised (review : SupervisionDuty) : Guard :=
  fact supervisionCareSource "Die verlangte Aufsicht über die konkret beaufsichtigte Person wurde zur maßgeblichen Zeit ausgeübt"
    review.actualSupervisionMetTheConcreteDuty

def SupervisionDuty.compensation (review : SupervisionDuty) (unavoidable : DueCareDefence) (harm : Harm) (asOf : Tick) : Guard :=
  .all [review.applies harm asOf,
    .deny (.any [review.properlyExercised,unavoidable.unavoidable review.duty supervisionUnavoidableSource])]

end GermanLegalLean.BGB.TortOrganizationalLiability
