import GermanLegalLean.Statutes.BGB.TortEquitableCompensation
import GermanLegalLean.Statutes.BGB.TortOrganizationalLiability
import GermanLegalLean.Statutes.BGB.TortAnimalLiability
import GermanLegalLean.Statutes.BGB.TortBuildingLiability
import GermanLegalLean.Statutes.BGB.CourtExpertLiability

namespace GermanLegalLean.BGB.TortMultipleDebtors

open TortFoundations (Harm)
open TortSpecialGrounds (TortGround)
open TortAccountability (Accountability)
open TortEquitableCompensation (EquitableClaim positiveAmount)
open TortOrganizationalLiability (AssignedTask AssignmentCare DueCareDefence ContractedOrganization SupervisionDuty)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open SuretyAgreement (fact gap)
open PaidBusinessManagement (chronology)

abbrev externalSource := "bgb.840.1.1.several_tort_debtors_are_jointly_and_severally_liable"
abbrev actorSource := "bgb.840.2.1.person_who_caused_the_damage_bears_the_internal_burden"
abbrev equitySource := "bgb.840.2.1.for_liability_under_section_829_the_supervisor_bears_the_internal_burden"
abbrev thirdPartySource := "bgb.840.3.1.the_responsible_third_party_bears_the_internal_burden"

structure Loss where
  incident : String
  injured : String
  position : String
  deriving BEq, Repr

def Loss.fromHarm (harm : Harm) : Loss :=
  ⟨harm.key.incident,harm.key.injured,harm.key.loss⟩

inductive LiabilityGround where
  | generalTort | equitable | assignedTask | supervision | animalsOrStructures | officialDuty | expertReport
  deriving BEq, Repr

structure LiabilityPosition where
  loss : Loss
  damage : Occurrence
  debtor : String
  harmCausedBy : String
  ground : LiabilityGround
  assessedAt : Tick
  responsibility : Guard
  maximum : Option (String × Datum Nat) := none
  deriving Repr

def LiabilityPosition.ordinary (ground : TortGround) (capacity : Accountability) (asOf : Tick) : LiabilityPosition :=
  let harm := ground.harm
  ⟨.fromHarm harm,harm.damage,harm.key.responsible,harm.key.responsible,.generalTort,asOf,
    capacity.ordinaryCompensation ground asOf,none⟩

def LiabilityPosition.equitable (claim : EquitableClaim) (asOf : Tick) : LiabilityPosition :=
  let harm := claim.ground.harm
  ⟨.fromHarm harm,harm.damage,harm.key.responsible,harm.key.responsible,.equitable,asOf,
    positiveAmount (claim.amount asOf) TortEquitableCompensation.qualifyingTortSource "Konkreter Ersatzbetrag gemäß § 829 BGB",
    some (claim.currency,claim.amount asOf)⟩

def LiabilityPosition.assignedTask (task : AssignedTask) (care : AssignmentCare) (defence : DueCareDefence)
    (harm : Harm) (asOf : Tick) : LiabilityPosition :=
  ⟨.fromHarm harm,harm.damage,task.duty.obliged,harm.key.responsible,.assignedTask,asOf,
    task.compensation care defence harm asOf,none⟩

def LiabilityPosition.organization (record : ContractedOrganization) (task : AssignedTask) (defence : DueCareDefence)
    (harm : Harm) (asOf : Tick) : LiabilityPosition :=
  ⟨.fromHarm harm,harm.damage,record.contractor.obliged,harm.key.responsible,.assignedTask,asOf,
    record.compensation task defence harm asOf,none⟩

def LiabilityPosition.supervision (duty : SupervisionDuty) (defence : DueCareDefence) (harm : Harm) (asOf : Tick) :
    LiabilityPosition :=
  ⟨.fromHarm harm,harm.damage,duty.duty.obliged,harm.key.responsible,.supervision,asOf,
    duty.compensation defence harm asOf,none⟩

def LiabilityPosition.forKeeper (keeper : TortAnimalLiability.Keeper) (damage : TortAnimalLiability.AnimalDamage)
    (use : TortAnimalLiability.DomesticUse) (care : TortAnimalLiability.AnimalCare) (asOf : Tick) : LiabilityPosition :=
  ⟨⟨damage.key.incident,damage.key.injured,damage.key.subject⟩,damage.loss,keeper.role.byPerson,"",
    .animalsOrStructures,asOf,keeper.compensation damage use care asOf,none⟩

def LiabilityPosition.forAnimalSupervisor (record : TortAnimalLiability.AnimalSupervisor)
    (keeper : TortAnimalLiability.Keeper) (damage : TortAnimalLiability.AnimalDamage)
    (care : TortAnimalLiability.AnimalCare) (asOf : Tick) : LiabilityPosition :=
  ⟨⟨damage.key.incident,damage.key.injured,damage.key.subject⟩,damage.loss,record.role.byPerson,"",
    .animalsOrStructures,asOf,record.compensation keeper damage care asOf,none⟩

def LiabilityPosition.forLand (holder : TortBuildingLiability.LandPossessor) (damage : TortBuildingLiability.BuildingDamage)
    (substitution : TortBuildingLiability.SubstituteRecord) (asOf : Tick) : LiabilityPosition :=
  ⟨⟨damage.scope.incident,damage.scope.injuredPerson,damage.scope.loss⟩,damage.damage,holder.position.holder,"",
    .animalsOrStructures,asOf,holder.compensation damage substitution asOf,none⟩

def LiabilityPosition.forWork (holder : TortBuildingLiability.BuildingUnderRight) (damage : TortBuildingLiability.BuildingDamage)
    (asOf : Tick) : LiabilityPosition :=
  ⟨⟨damage.scope.incident,damage.scope.injuredPerson,damage.scope.loss⟩,damage.damage,holder.position.holder,"",
    .animalsOrStructures,asOf,holder.compensation damage asOf,none⟩

def LiabilityPosition.forFormerPossession (holder : TortBuildingLiability.FormerPossessor)
    (damage : TortBuildingLiability.BuildingDamage) (asOf : Tick) : LiabilityPosition :=
  ⟨⟨damage.scope.incident,damage.scope.injuredPerson,damage.scope.loss⟩,damage.damage,holder.former,"",
    .animalsOrStructures,asOf,holder.compensation damage asOf,none⟩

def LiabilityPosition.forMaintenance (holder : TortBuildingLiability.BuildingMaintenance)
    (damage : TortBuildingLiability.BuildingDamage) (asOf : Tick) : LiabilityPosition :=
  ⟨⟨damage.scope.incident,damage.scope.injuredPerson,damage.scope.loss⟩,damage.damage,holder.position.holder,"",
    .animalsOrStructures,asOf,holder.compensation damage asOf,none⟩

def LiabilityPosition.forPublicAuthority (record : OfficialDutyLiability.EntrustedPublicOffice)
    (claim : OfficialDutyLiability.OfficialClaim) (asOf : Tick) : LiabilityPosition :=
  ⟨.fromHarm claim.harm,claim.harm.damage,record.authority,record.actor,.officialDuty,asOf,
    record.publicEntityLiability claim asOf,none⟩

def LiabilityPosition.forOfficial (record : OfficialDutyLiability.EntrustedPublicOffice)
    (claim : OfficialDutyLiability.OfficialClaim) (asOf : Tick) : LiabilityPosition :=
  ⟨.fromHarm claim.harm,claim.harm.damage,record.actor,record.actor,.officialDuty,asOf,
    record.directPersonalLiability claim asOf,none⟩

def LiabilityPosition.forExpert (claim : CourtExpertLiability.ExpertClaim) (asOf : Tick) : LiabilityPosition :=
  ⟨.fromHarm claim.harm,claim.harm.damage,claim.harm.key.responsible,claim.harm.key.responsible,.expertReport,asOf,
    claim.compensation asOf,none⟩

structure JointExposure where
  loss : Loss
  damage : Occurrence
  comparedShare : Option (String × Nat)
  sameLegallyCoveredLossPosition : Evidence := .unknown
  deriving Repr

def LiabilityPosition.covers (position : LiabilityPosition) (scope : JointExposure) (asOf : Tick) : Guard :=
  .all [position.responsibility,
    .check "Die Haftung betrifft zum geprüften Stichtag gerade diese Person, Schadensposition und Ereigniskennung"
      (position.loss == scope.loss && position.damage.name == scope.damage.name && position.assessedAt == asOf),
    if position.damage.name == scope.damage.name && position.damage.established == .yes &&
        scope.damage.established == .yes then
      chronology externalSource [position.damage,scope.damage]
    else .check "Schadenseintritt und Rechtsfolge betreffen denselben Zeitpunkt"
      (position.damage.atTime == scope.damage.atTime),
    match position.maximum,scope.comparedShare with
    | none,_ => .top
    | some _,none => gap externalSource "Bezifferte gemeinsame Haftungsposition bei einer betragsbeschränkten Ersatzpflicht"
    | some (currency,amount),some (unit,share) => .all [
      .check "Geprüfter Anteil ist positiv und in derselben Währung" (0 < share && currency == unit && !unit.isEmpty),
      match amount with
      | .found max => .check s!"Der gemeinsame Anteil {share} überschreitet den Ersatzbetrag {max} nicht" (share ≤ max)
      | .unknown => gap externalSource "Höchstbetrag dieser beschränkten Ersatzpflicht"
      | .disputed => fact externalSource "Höchstbetrag dieser beschränkten Ersatzpflicht ist streitig" .disputed]]

def JointExposure.jointAndSeveral (scope : JointExposure) (first second : LiabilityPosition) (asOf : Tick) : Guard :=
  .all [.check "Mindestens zwei verschiedene Ersatzpflichtige sind voneinander und vom Geschädigten verschieden"
      (![first.debtor,second.debtor,scope.loss.injured].any String.isEmpty && first.debtor != second.debtor &&
        first.debtor != scope.loss.injured && second.debtor != scope.loss.injured),
    scope.damage.observed asOf "Festgestellter gemeinsamer Schaden" [externalSource],
    chronology externalSource [scope.damage,first.damage,second.damage],
    match scope.comparedShare with
    | none => .top
    | some (unit,amount) => .check "Ein bezifferter gemeinsamer Anteil ist positiv und seine Währung bestimmt"
        (0 < amount && !unit.isEmpty),
    fact externalSource "Beide Ersatzansprüche decken gerade denselben bezeichneten Schadensanteil"
      scope.sameLegallyCoveredLossPosition,
    first.covers scope asOf,second.covers scope asOf]

def JointExposure.actorAlone (scope : JointExposure) (organizational actor : LiabilityPosition) (asOf : Tick) : Guard :=
  .all [scope.jointAndSeveral organizational actor asOf,
    .check "Der organisatorisch Ersatzpflichtige haftet nach § 831 oder § 832 gerade für den vom anderen verursachten Schaden"
      ((organizational.ground == .assignedTask || organizational.ground == .supervision) &&
        organizational.harmCausedBy == actor.debtor),
    .check "Der Schädiger trägt für den Schadensanteil die Haftung auf einem anderen Grund als § 829"
      (actor.ground != .equitable)]

def JointExposure.supervisorAlone (scope : JointExposure) (organizational actor : LiabilityPosition) (asOf : Tick)
    (organizationQualifiesAsSupervisoryDuty : Evidence := .unknown) : Guard :=
  .all [scope.jointAndSeveral organizational actor asOf,
    .check "Die Haftung nach § 829 betrifft gerade die Person, für deren Handlung insoweit eine Aufsichtspflicht besteht"
      (actor.ground == .equitable && organizational.harmCausedBy == actor.debtor),
    match organizational.ground with
    | .supervision => .top
    | .assignedTask => fact equitySource "Die konkrete organisatorische Stellung nach § 831 wird rechtlich als Aufsichtspflicht im Sinne des § 840 Abs. 2 eingeordnet"
        organizationQualifiesAsSupervisoryDuty
    | _ => .bottom]

def JointExposure.thirdPartyAlone (scope : JointExposure) (animalOrStructure third : LiabilityPosition) (asOf : Tick)
    (isThirdPartyForThisAllocation : Evidence) : Guard :=
  .all [scope.jointAndSeveral animalOrStructure third asOf,
    .check "Die erste Ersatzpflicht beruht auf einer konkret geprüften Grundlage der §§ 833 bis 838"
      (animalOrStructure.ground == .animalsOrStructures),
    fact thirdPartySource "Die andere Person ist beim konkret geprüften Schadensanteil der Dritte im Sinne der internen Lastverteilung"
      isThirdPartyForThisAllocation]

end GermanLegalLean.BGB.TortMultipleDebtors
