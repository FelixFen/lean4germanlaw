import GermanLegalLean.Statutes.BGB.TortFoundations
import GermanLegalLean.Statutes.BGB.PaidBusinessManagement
import GermanLegalLean.Statutes.BGB.CaseEvidence

namespace GermanLegalLean.BGB.TortBuildingLiability

open PerformanceBreach (Occurrence)
open Obligations (Datum)
open SuretyAgreement (fact gap followedBy)
open PaidBusinessManagement (chronology)

abbrev currentPossessorSource := "bgb.836.1.1.land_possessor_answers_for_defective_collapse_or_detachment"
abbrev currentCareSource := "bgb.836.1.2.due_care_in_averting_the_danger_excludes_the_possessors_liability"
abbrev priorPossessorSource := "bgb.836.2.1.earlier_possessor_is_liable_for_one_year_after_possession_ends"
abbrev priorCareSource := "bgb.836.2.1.earlier_possessor_is_excused_by_due_care_during_possession"
abbrev successorCareSource := "bgb.836.2.1.later_possessors_possible_avoidance_by_due_care_excuses_earlier_possessor"
abbrev ownerLikeSource := "bgb.836.3.1.possession_is_possession_as_if_owner"
abbrev substituteSource := "bgb.837.1.possessor_of_work_on_anothers_land_under_a_right_is_liable_instead"
abbrev keeperMaintenanceSource := "bgb.838.1.one_who_undertakes_maintenance_for_the_possessor_is_correspondingly_liable"
abbrev userMaintenanceSource := "bgb.838.1.one_who_must_maintain_under_a_use_right_is_correspondingly_liable"

structure StructureKey where
  incident : String
  parcel : String
  installation : String
  injuredPerson : String
  loss : String
  deriving BEq, Repr

inductive BuildingFailure where
  | collapse
  | separation (part : String)
  deriving Repr

inductive BuildingInjury where | death | bodilyInjury | harmToHealth | propertyDamage
  deriving Repr

def BuildingInjury.text : BuildingInjury → String
  | .death => "Tod eines Menschen"
  | .bodilyInjury => "Körperverletzung"
  | .harmToHealth => "Gesundheitsverletzung"
  | .propertyDamage => "Sachbeschädigung"

structure BuildingDamage where
  scope : StructureKey
  failure : BuildingFailure
  injuryKind : BuildingInjury
  failed : Occurrence
  damage : Occurrence
  isBuildingOrAttachedWork : Evidence := .unknown
  defectOfConstructionCausedFailure : Evidence := .unknown
  deficientMaintenanceCausedFailure : Evidence := .unknown
  lossWasCausedByThisFailure : Evidence := .unknown
  pinnedNormApplies : Evidence := .unknown
  deriving Repr

def BuildingDamage.established (damage : BuildingDamage) (asOf : Tick) (source : String) : Guard :=
  let key := damage.scope
  .all [.check "Grundstück, Bauwerk, geschädigte Person und konkreter Schaden sind bestimmt"
      (![key.incident,key.parcel,key.installation,key.injuredPerson,key.loss].any String.isEmpty),
    damage.failed.observed asOf "Festgestellter Einsturz oder festgestellte Ablösung" [source],
    match damage.failure with
    | .collapse => .top
    | .separation part => .check "Der abgelöste Teil des Bauwerks ist konkret bezeichnet" !part.isEmpty,
    damage.damage.observed asOf ("Konkret eingetretener Schaden aus " ++ damage.injuryKind.text) [source],
    chronology source [damage.failed,damage.damage],
    .check "Der Einsturz oder die Ablösung betraf die Zeit bis zum Schadenseintritt"
      (damage.failed.atTime ≤ damage.damage.atTime),
    fact source "Gegenstand ist ein Gebäude oder ein anderes mit dem Grundstück verbundenes Werk" damage.isBuildingOrAttachedWork,
    .any [fact source "Der Einsturz oder die Ablösung folgt aus fehlerhafter Errichtung" damage.defectOfConstructionCausedFailure,
      fact source "Der Einsturz oder die Ablösung folgt aus mangelhafter Unterhaltung" damage.deficientMaintenanceCausedFailure],
    fact source "Der konkrete Schaden wurde gerade durch diesen Einsturz oder diese Ablösung verursacht" damage.lossWasCausedByThisFailure,
    fact source "Die geprüfte Normfassung ist für diesen Schadensvorgang maßgeblich" damage.pinnedNormApplies]

structure PremisesPosition where
  scope : StructureKey
  holder : String
  assessedAtFailure : Tick
  actualControl : Evidence := .unknown
  deriving Repr

def PremisesPosition.applies (position : PremisesPosition) (damage : BuildingDamage) (source : String) : Guard :=
  if position.scope != damage.scope || position.assessedAtFailure != damage.failed.atTime ||
      position.holder.isEmpty then
    gap source "Bezeichnete Verantwortung für genau dieses Grundstück oder Werk beim konkreten Schadensvorgang"
  else fact source "Der bezeichnete Besitz oder die zugeordnete Unterhaltungspflicht bestand in der erfassten Rolle"
    position.actualControl

structure LandPossessor where
  position : PremisesPosition
  possessedTheParcelAsIfItWereTheirOwn : Evidence := .unknown
  dueCareToPreventThisDanger : Evidence := .unknown
  deriving Repr

def LandPossessor.ownerLike (holder : LandPossessor) (damage : BuildingDamage) : Guard :=
  .all [holder.position.applies damage ownerLikeSource,
    fact ownerLikeSource "Der Besitzer besaß gerade dieses Grundstück als ihm gehörend"
      holder.possessedTheParcelAsIfItWereTheirOwn]

structure BuildingUnderRight where
  position : PremisesPosition
  right : String
  landBelongsToAnother : Evidence := .unknown
  heldThisBuildingInExerciseOfThisRight : Evidence := .unknown
  dueCareToPreventThisDanger : Evidence := .unknown
  deriving Repr

def BuildingUnderRight.substitutes (holder : BuildingUnderRight) (damage : BuildingDamage) : Guard :=
  .all [holder.position.applies damage substituteSource,
    .check "Das ausgeübte Recht am fremden Grundstück ist bezeichnet" !holder.right.isEmpty,
    fact substituteSource "Das Grundstück ist für den Besitzer des Bauwerks fremd" holder.landBelongsToAnother,
    fact substituteSource "Die Person besitzt genau dieses Werk in Ausübung des konkret bezeichneten Rechts"
      holder.heldThisBuildingInExerciseOfThisRight]

def BuildingUnderRight.compensation (holder : BuildingUnderRight) (damage : BuildingDamage) (asOf : Tick) : Guard :=
  .all [damage.established asOf substituteSource,holder.substitutes damage,
    .check "Der Ersatzanspruch richtet sich gegen eine vom Geschädigten verschiedene Person"
      (holder.position.holder != damage.scope.injuredPerson),
    .deny (fact currentCareSource "Der anstelle des Grundstücksbesitzers Verantwortliche achtete auf die gebotene Gefahrenabwehr"
      holder.dueCareToPreventThisDanger)]

inductive SubstituteRecord where
  | checked (scope : StructureKey) (failureAt : Tick) (positions : List BuildingUnderRight) (completeExamination : Evidence)
  | unknown | disputed
  deriving Repr

private def BuildingUnderRight.merge (first second : BuildingUnderRight) : BuildingUnderRight :=
  { first with
    position.actualControl := CaseEvidence.merge first.position.actualControl second.position.actualControl
    landBelongsToAnother := CaseEvidence.merge first.landBelongsToAnother second.landBelongsToAnother
    heldThisBuildingInExerciseOfThisRight := CaseEvidence.merge first.heldThisBuildingInExerciseOfThisRight
      second.heldThisBuildingInExerciseOfThisRight }

def SubstituteRecord.applies (record : SubstituteRecord) (damage : BuildingDamage) : Guard :=
  match record with
  | .checked scope failureAt candidates complete =>
    if scope != damage.scope || failureAt != damage.failed.atTime then
      gap substituteSource "Nachweis zum besonderen Rechtsbesitz am konkreten Werk im Zeitpunkt des Ereignisses"
    else
      let relevant := candidates.filter fun item =>
        item.position.scope == scope && item.position.assessedAtFailure == failureAt
      let classified := relevant.map fun first =>
        (relevant.foldl (fun merged second =>
          if second.position.holder == first.position.holder && second.right == first.right then merged.merge second
          else merged) first).substitutes damage
      .any (classified ++
        [fact substituteSource "Ein weiterer, noch nicht geprüfter Rechtsbesitz könnte die Verantwortlichkeit übernehmen"
          (absentEvidence complete)])
  | .unknown => gap substituteSource "Für das Gebäude oder Werk möglicherweise ausgeübtes Besitzrecht auf fremdem Grundstück"
  | .disputed => fact substituteSource "Einschlägige andere rechtlich ausgeübte Besitzposition ist streitig" .disputed

def LandPossessor.compensation (holder : LandPossessor) (damage : BuildingDamage) (substitute : SubstituteRecord)
    (asOf : Tick) : Guard :=
  .all [damage.established asOf currentPossessorSource,holder.ownerLike damage,
    .check "Der Ersatzanspruch richtet sich gegen eine vom Geschädigten verschiedene Person"
      (holder.position.holder != damage.scope.injuredPerson),
    .deny (.any [substitute.applies damage,
      fact currentCareSource "Der Eigenbesitzer beobachtete die gebotene Sorgfalt zur Abwendung der konkreten Gefahr"
        holder.dueCareToPreventThisDanger])]

inductive PreviousRole where
  | landAsIfOwner (possession : Evidence)
  | workUnderRight (right : String) (possessedWorkOnAnothersLandUnderThisRight : Evidence)
      (continuationOfLiabilityApplies : Evidence)
  | responsibleForMaintenance (basis : String) (formerDuty : Evidence) (continuationOfLiabilityApplies : Evidence)
  deriving Repr

def PreviousRole.applies : PreviousRole → Guard
  | .landAsIfOwner possession => fact ownerLikeSource
      "Die frühere Person besaß das Grundstück als ihr gehörend" possession
  | .workUnderRight right possession continuation => .all [
      .check "Das zuvor ausgeübte Recht am fremden Grundstück ist bezeichnet" !right.isEmpty,
      fact substituteSource "Der frühere Besitz am Werk beruhte auf der Ausübung des bezeichneten Rechts" possession,
      fact priorPossessorSource "Die Jahreshaftung ist auf die beendete Rechtsbesitzposition anwendbar" continuation]
  | .responsibleForMaintenance basis duty continuation => .all [
      .check "Der Grund der früheren Unterhaltungspflicht für das Werk ist bezeichnet" !basis.isEmpty,
      fact priorPossessorSource "Die frühere Unterhaltungspflicht betraf das konkret geprüfte Werk" duty,
      fact priorPossessorSource "Die Jahreshaftung gilt entsprechend für diese beendete Unterhaltungspflicht" continuation]

structure SuccessorOpportunity where
  scope : StructureKey
  holder : String
  acquired : Occurrence
  opportunityAt : Tick
  hadLegallyRelevantPossessionAtOpportunity : Evidence := .unknown
  stillTimeToAvertAtFailureMark : Evidence := .unknown
  couldAvertThePreciseDangerWithDueCare : Evidence := .unknown
  deriving Repr

private def SuccessorOpportunity.couldAvert (entry : SuccessorOpportunity) (damage : BuildingDamage) (former : String)
    (ended : Occurrence) (asOf : Tick) : Guard :=
  .all [
    .check "Der zeitlich spätere Besitzer ist bestimmt und vom früheren Besitzer verschieden"
      (!entry.holder.isEmpty && entry.holder != former),
    entry.acquired.observed asOf "Festgestellter Besitzbeginn eines Nachfolgers" [successorCareSource],
    chronology successorCareSource [ended,entry.acquired,damage.failed,damage.damage],
    .check "Die geprüfte Möglichkeit der Gefahrenabwehr lag innerhalb der in Betracht kommenden Zeit des Nachfolgers"
      (ended.atTime ≤ entry.acquired.atTime && entry.acquired.atTime ≤ entry.opportunityAt),
    if entry.opportunityAt == damage.failed.atTime then
      fact successorCareSource "Bei derselben Zeitmarke bestand vor dem Einsturz noch eine Gefahrenabwehrmöglichkeit"
        entry.stillTimeToAvertAtFailureMark
    else .check "Die Möglichkeit zur Abwendung bestand vor dem Ereignis" (entry.opportunityAt < damage.failed.atTime),
    fact successorCareSource "Zu diesem Zeitpunkt hatte der Nachfolger die rechtlich einschlägige Besitzposition"
      entry.hadLegallyRelevantPossessionAtOpportunity,
    fact successorCareSource "Dieser spätere Besitzer hätte die konkrete Gefahr bei gebotener Sorgfalt abwenden können"
      entry.couldAvertThePreciseDangerWithDueCare]

private def SuccessorOpportunity.merge (first second : SuccessorOpportunity) : SuccessorOpportunity :=
  { first with
    acquired.established := CaseEvidence.merge first.acquired.established second.acquired.established
    hadLegallyRelevantPossessionAtOpportunity := CaseEvidence.merge first.hadLegallyRelevantPossessionAtOpportunity
      second.hadLegallyRelevantPossessionAtOpportunity
    stillTimeToAvertAtFailureMark := CaseEvidence.merge first.stillTimeToAvertAtFailureMark second.stillTimeToAvertAtFailureMark
    couldAvertThePreciseDangerWithDueCare := CaseEvidence.merge first.couldAvertThePreciseDangerWithDueCare
      second.couldAvertThePreciseDangerWithDueCare }

inductive LaterPossessor where
  | checked (scope : StructureKey) (failureAt : Tick) (positions : List SuccessorOpportunity)
      (completeExamination : Evidence)
  | unknown | disputed
  deriving Repr

def LaterPossessor.couldAvert (later : LaterPossessor) (damage : BuildingDamage) (former : String)
    (ended : Occurrence) (asOf : Tick) : Guard :=
  match later with
  | .checked scope failureAt candidates complete =>
    if scope != damage.scope || failureAt != damage.failed.atTime then
      gap successorCareSource "Nachfolgerakte zum bezeichneten Grundstück oder Werk im maßgeblichen Zeitabschnitt"
    else
      let relevant := candidates.filter (·.scope == scope)
      let classified := relevant.map fun first =>
        let sameOpportunity := relevant.filter fun second =>
          first.holder == second.holder && first.acquired.name == second.acquired.name &&
            first.opportunityAt == second.opportunityAt
        let merged := sameOpportunity.foldl SuccessorOpportunity.merge first
        .all [chronology successorCareSource (sameOpportunity.map (·.acquired)),merged.couldAvert damage former ended asOf]
      .any (classified ++
        [fact successorCareSource "Ein weiterer noch nicht geprüfter Nachfolger könnte die Gefahr abwenden"
          (absentEvidence complete)])
  | .unknown => gap successorCareSource "Abwendungsmöglichkeit eines späteren Besitzers"
  | .disputed => fact successorCareSource "Abwendungsmöglichkeit eines späteren Besitzers ist streitig" .disputed

structure FormerPossessor where
  scope : StructureKey
  former : String
  endOfPossession : Occurrence
  role : PreviousRole
  legallyDeterminedAnnualLimit : Datum Tick
  occurredAfterEndWhenAtTheSameTime : Evidence := .unknown
  dueCareDuringPossession : Evidence := .unknown
  laterPossessor : LaterPossessor := .unknown
  deriving Repr

def FormerPossessor.withinYear (holder : FormerPossessor) (damage : BuildingDamage) (asOf : Tick) : Guard :=
  if holder.scope != damage.scope || holder.former.isEmpty || holder.former == damage.scope.injuredPerson then
    gap priorPossessorSource "Früherer rechtlich einschlägiger Besitzer genau dieses Grundstücks oder Werks"
  else .all [holder.endOfPossession.observed asOf "Tatsächliches Ende des rechtlich erfassten Besitzes" [priorPossessorSource],
    holder.role.applies,
    chronology priorPossessorSource [holder.endOfPossession,damage.failed,damage.damage],
    followedBy holder.endOfPossession damage.failed holder.occurredAfterEndWhenAtTheSameTime priorPossessorSource,
    match holder.legallyDeterminedAnnualLimit with
    | .found limit => .check s!"Einsturz oder Ablösung liegt innerhalb des rechtlich festgelegten Jahres bis t={limit}"
        (holder.endOfPossession.atTime < limit && damage.failed.atTime ≤ limit)
    | .unknown => gap priorPossessorSource "Rechtlich bestimmtes Ende der Einjahresfrist ab der konkreten Besitzbeendigung"
    | .disputed => fact priorPossessorSource "Rechtlich bestimmtes Jahresende der Nachhaftung ist streitig" .disputed]

def FormerPossessor.compensation (holder : FormerPossessor) (damage : BuildingDamage) (asOf : Tick) : Guard :=
  .all [damage.established asOf priorPossessorSource,holder.withinYear damage asOf,
    .deny (.any [fact priorCareSource "Der frühere Besitzer wahrte während seines Besitzes die gebotene Sorgfalt"
          holder.dueCareDuringPossession,
      holder.laterPossessor.couldAvert damage holder.former holder.endOfPossession asOf])]

inductive MaintenanceCustomer where
  | land (holder : LandPossessor)
  | work (holder : BuildingUnderRight)
  deriving Repr

def MaintenanceCustomer.name : MaintenanceCustomer → String
  | .land holder => holder.position.holder
  | .work holder => holder.position.holder

def MaintenanceCustomer.possesses (customer : MaintenanceCustomer) (damage : BuildingDamage) : Guard :=
  match customer with
  | .land holder => holder.ownerLike damage
  | .work holder => holder.substitutes damage

inductive MaintenanceTitle where
  | undertakenForThePossessor (possessor : MaintenanceCustomer) (undertaking : Occurrence)
  | dutyUnderOwnRightOfUse (title : String)
  deriving Repr

structure BuildingMaintenance where
  position : PremisesPosition
  title : MaintenanceTitle
  coversThisWorkAtTheFailureTime : Evidence := .unknown
  dueCareToPreventThisDanger : Evidence := .unknown
  deriving Repr

def BuildingMaintenance.source (maintenance : BuildingMaintenance) : String :=
  match maintenance.title with
  | .undertakenForThePossessor .. => keeperMaintenanceSource
  | .dutyUnderOwnRightOfUse _ => userMaintenanceSource

def BuildingMaintenance.compensation (maintenance : BuildingMaintenance) (damage : BuildingDamage) (asOf : Tick) : Guard :=
  let source := maintenance.source
  .all [damage.established asOf source,maintenance.position.applies damage source,
    .check "Der Ersatzanspruch richtet sich gegen eine vom Geschädigten verschiedene Person"
      (maintenance.position.holder != damage.scope.injuredPerson),
    match maintenance.title with
    | .undertakenForThePossessor possessor agreement => .all [
        .check "Die Unterhaltung wurde für eine vom Unterhaltungsverpflichteten verschiedene Person übernommen"
          (possessor.name != maintenance.position.holder),
        possessor.possesses damage,
        agreement.observed asOf "Belegte Übernahme der Unterhaltung" [source],
        chronology source [agreement,damage.failed,damage.damage],
        .check "Die Unterhaltung war beim Einsturz oder der Ablösung bereits übernommen" (agreement.atTime ≤ damage.failed.atTime)]
    | .dutyUnderOwnRightOfUse title => .check "Das ein eigenes Nutzungsrecht begründende Geschäft oder Recht ist bezeichnet" !title.isEmpty,
    fact source "Die konkrete Unterhaltungspflicht für dieses Werk galt beim Einsturz oder bei der Ablösung"
      maintenance.coversThisWorkAtTheFailureTime,
    .deny (fact currentCareSource "Die verpflichtete Unterhaltungsperson achtete auf die zur Gefahrenabwehr gebotene Sorgfalt"
      maintenance.dueCareToPreventThisDanger)]

end GermanLegalLean.BGB.TortBuildingLiability
