import GermanLegalLean.Statutes.BGB.PaidBusinessManagement
import GermanLegalLean.Statutes.BGB.SuretyAgreement

namespace GermanLegalLean.BGB.TortAnimalLiability

open PerformanceBreach (Occurrence)
open SuretyAgreement (fact gap)
open PaidBusinessManagement (chronology)

abbrev keeperSource := "bgb.833.1.keeper_is_liable_for_actual_covered_harm_caused_by_the_animal"
abbrev keeperPrivilegeSource := "bgb.833.2.domestic_animal_for_occupation_employment_or_support_can_ground_a_defence"
abbrev caretakerSource := "bgb.834.1.contractual_supervisor_is_liable_for_the_same_kinds_of_animal_harm"
abbrev caretakerCareSource := "bgb.834.2.contractual_supervisor_can_prove_due_care"
abbrev caretakerUnavoidableSource := "bgb.834.2.contractual_supervisor_can_prove_same_damage_even_with_due_care"

inductive AnimalDamageKind where
  | death | bodilyInjury | injuryToHealth | damageToProperty
  deriving BEq, Repr

def AnimalDamageKind.text : AnimalDamageKind → String
  | .death => "Tod eines Menschen"
  | .bodilyInjury => "Verletzung des Körpers eines Menschen"
  | .injuryToHealth => "Verletzung der Gesundheit eines Menschen"
  | .damageToProperty => "Beschädigung einer Sache"

structure AnimalDamageKey where
  incident : String
  animal : String
  injured : String
  kind : AnimalDamageKind
  subject : String
  occurrence : String
  deriving BEq, Repr

structure AnimalDamage where
  key : AnimalDamageKey
  animalAct : Occurrence
  loss : Occurrence
  actualCoveredDamage : Evidence := .unknown
  qualifiesAsDamageCausedByThisAnimal : Evidence := .unknown
  pinnedLawApplies : Evidence := .unknown
  deriving Repr

def AnimalDamage.established (damage : AnimalDamage) (asOf : Tick) (source : String) : Guard :=
  .all [.check "Tier, geschädigte Person, betroffener Gegenstand und Schadensvorgang sind konkret bezeichnet"
      (!damage.key.incident.isEmpty && !damage.key.animal.isEmpty && !damage.key.injured.isEmpty &&
        !damage.key.subject.isEmpty && !damage.key.occurrence.isEmpty && damage.key.occurrence == damage.animalAct.name),
    damage.animalAct.observed asOf "Konkret festgestelltes Verhalten des Tieres" [source],
    damage.loss.observed asOf "Tatsächlich eingetretener Schaden" [source],
    chronology source [damage.animalAct,damage.loss],
    .check "Das zugeordnete Verhalten des Tieres lag spätestens bei Eintritt des Schadens"
      (damage.animalAct.atTime ≤ damage.loss.atTime),
    fact source ("Der konkret erfasste Schadentyp liegt vor " ++ damage.key.kind.text) damage.actualCoveredDamage,
    fact source "Der konkrete Schaden wurde rechtlich zurechenbar durch genau dieses Tier verursacht"
      damage.qualifiesAsDamageCausedByThisAnimal,
    fact source "Die gepinnte Fassung der Haftungsnorm ist für den Vorgang maßgeblich" damage.pinnedLawApplies]

structure AnimalRole where
  damage : AnimalDamageKey
  byPerson : String
  asActorAt : Tick
  deriving BEq, Repr

def AnimalRole.bound (role : AnimalRole) (damage : AnimalDamage) : Bool :=
  role.damage == damage.key && role.asActorAt == damage.animalAct.atTime &&
    !role.byPerson.isEmpty

structure Keeper where
  role : AnimalRole
  possessedTheLegalStatusOfKeepingThisAnimal : Evidence := .unknown
  deriving Repr

def Keeper.applies (record : Keeper) (damage : AnimalDamage) (source : String) : Guard :=
  if !record.role.bound damage then gap source "Tierhalter zur Zeit der konkret erfassten Schadensverursachung"
  else fact source "Die Person hielt genau dieses Tier im maßgeblichen Zeitpunkt"
    record.possessedTheLegalStatusOfKeepingThisAnimal

structure DomesticUse where
  keeper : AnimalRole
  legallyAnEligibleDomesticAnimal : Evidence := .unknown
  intendedToServeTheKeepersOccupation : Evidence := .unknown
  intendedToServeTheKeepersEmployment : Evidence := .unknown
  intendedToServeTheKeepersSubsistence : Evidence := .unknown
  deriving Repr

def DomesticUse.qualified (use : DomesticUse) (holder : Keeper) (damage : AnimalDamage) : Guard :=
  if use.keeper != holder.role || !use.keeper.bound damage then
    gap keeperPrivilegeSource "Privilegierter haustierbezogener Zweck gerade für diesen Halter und dieses Tier"
  else .all [fact keeperPrivilegeSource "Das Tier gehört zur rechtlich erfassten Kategorie Haustier"
      use.legallyAnEligibleDomesticAnimal,
    .any [fact keeperPrivilegeSource "Das Haustier ist dazu bestimmt, dem Beruf des Halters zu dienen" use.intendedToServeTheKeepersOccupation,
      fact keeperPrivilegeSource "Das Haustier ist dazu bestimmt, der Erwerbstätigkeit des Halters zu dienen"
        use.intendedToServeTheKeepersEmployment,
      fact keeperPrivilegeSource "Das Haustier ist dazu bestimmt, dem Unterhalt des Halters zu dienen"
        use.intendedToServeTheKeepersSubsistence]]

structure AnimalCare where
  role : AnimalRole
  concreteDutyOfCareWasSatisfied : Evidence := .unknown
  identicalLossDespiteProperCare : Evidence := .unknown
  deriving Repr

def AnimalCare.diligence (review : AnimalCare) (role : AnimalRole) (source : String) : Guard :=
  if review.role != role then gap source "Aufsicht durch genau die maßgebliche Person über dieses Tier im Zeitpunkt des Schadensvorgangs"
  else fact source "Bei der konkret erfassten Beaufsichtigung wurde die gebotene Sorgfalt beobachtet"
    review.concreteDutyOfCareWasSatisfied

def AnimalCare.unavoidable (review : AnimalCare) (role : AnimalRole) (source : String) : Guard :=
  if review.role != role then gap source "Möglicher Eintritt genau dieses Schadens bei ordnungsgemäßer Beaufsichtigung durch diese Person"
  else fact source "Derselbe Schaden wäre auch bei der gebotenen Aufsicht eingetreten"
    review.identicalLossDespiteProperCare

def Keeper.privileged (holder : Keeper) (damage : AnimalDamage) (use : DomesticUse) (care : AnimalCare) : Guard :=
  .all [holder.applies damage keeperPrivilegeSource,use.qualified holder damage,
    .any [care.diligence holder.role keeperPrivilegeSource,care.unavoidable holder.role keeperPrivilegeSource]]

def Keeper.compensation (holder : Keeper) (damage : AnimalDamage) (use : DomesticUse) (care : AnimalCare)
    (asOf : Tick) : Guard :=
  .all [damage.established asOf keeperSource,holder.applies damage keeperSource,
    .check "Anspruchstellende Person und in Anspruch genommener Halter sind verschieden" (holder.role.byPerson != damage.key.injured),
    .deny (holder.privileged damage use care)]

structure AnimalSupervisor where
  role : AnimalRole
  forKeeper : AnimalRole
  contract : Occurrence
  boundToSuperviseForThisKeeperAndAnimal : Evidence := .unknown
  injuredIsThirdPartyForThisContractualSupervision : Evidence := .unknown
  deriving Repr

def AnimalSupervisor.applies (review : AnimalSupervisor) (holder : Keeper) (damage : AnimalDamage) (asOf : Tick) : Guard :=
  if review.forKeeper != holder.role || !review.role.bound damage || review.role.byPerson == holder.role.byPerson then
    gap caretakerSource "Aufsichtsübernahme gegenüber dem wirklichen Tierhalter für das konkret bezeichnete Tier"
  else .all [damage.established asOf caretakerSource,holder.applies damage caretakerSource,
    review.contract.observed asOf "Tatsächlicher Vertrag zur Übernahme der Aufsicht über das Tier" [caretakerSource],
    chronology caretakerSource [review.contract,damage.animalAct,damage.loss],
    .check "Der Aufsichtsvertrag war bei dem Verhalten des Tieres bereits geschlossen"
      (review.contract.atTime ≤ damage.animalAct.atTime),
    fact caretakerSource "Der Vertrag überträgt gerade diesem Aufseher gegenüber dem konkreten Halter die Aufsicht im erfassten Zeitraum"
      review.boundToSuperviseForThisKeeperAndAnimal,
    .check "Der betroffene Dritte ist von der in Anspruch genommenen Aufsichtsperson verschieden"
      (review.role.byPerson != damage.key.injured),
    fact caretakerSource "Die geschädigte Person gehört rechtlich zum geschützten Kreis der Dritten in Bezug auf die konkrete Aufsicht"
      review.injuredIsThirdPartyForThisContractualSupervision]

def AnimalSupervisor.compensation (review : AnimalSupervisor) (holder : Keeper) (damage : AnimalDamage) (care : AnimalCare)
    (asOf : Tick) : Guard :=
  .all [review.applies holder damage asOf,
    .deny (.any [care.diligence review.role caretakerCareSource,care.unavoidable review.role caretakerUnavoidableSource])]

end GermanLegalLean.BGB.TortAnimalLiability
