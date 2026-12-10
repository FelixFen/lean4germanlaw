import GermanLegalLean.Statutes.BGB.TortAccountability
import GermanLegalLean.Statutes.BGB.PaidBusinessManagement

namespace GermanLegalLean.BGB.TortJointParticipation

open TortFoundations TortSpecialGrounds TortAccountability
open PerformanceBreach (Occurrence)
open SuretyAgreement (fact gap)
open PaidBusinessManagement (chronology)

abbrev jointSource := "bgb.830.1.1.each_participant_is_responsible_for_harm_from_a_jointly_committed_tort"
abbrev alternativeSource := "bgb.830.1.2.each_qualified_participant_is_responsible_when_the_actual_cause_cannot_be_identified"
abbrev instigatorSource := "bgb.830.2.1.instigator_has_same_responsibility_as_a_joint_perpetrator"
abbrev assistantSource := "bgb.830.2.1.assistant_has_same_responsibility_as_a_joint_perpetrator"

structure CommonInjuryKey where
  injury : String
  victim : String
  loss : String
  deriving BEq, Repr

structure CommonInjury where
  key : CommonInjuryKey
  damage : Occurrence
  actualLossFromThisIncident : Evidence := .unknown
  lawApplies : Evidence := .unknown
  deriving Repr

def CommonInjury.established (injury : CommonInjury) (asOf : Tick) (source : String) : Guard :=
  .all [.check "Geschädigte Person, konkreter Schadensvorgang und genau betroffener Schadensumfang sind bestimmt"
      (!injury.key.injury.isEmpty && !injury.key.victim.isEmpty && !injury.key.loss.isEmpty),
    injury.damage.observed asOf "Eintritt des gemeinsamen konkret bezeichneten Schadens" [source],
    fact source "Genau der bezeichnete Schaden ist tatsächlich entstanden" injury.actualLossFromThisIncident,
    fact source "§ 830 BGB ist in der gepinnten Fassung auf den Fall anwendbar" injury.lawApplies]

structure ParticipantPosition where
  key : CommonInjuryKey
  participant : String
  conduct : Occurrence
  conductMeetsTheTortElementsApartFromIndividualCausation : Evidence := .unknown
  belongsToTheConcreteJointTort : Evidence := .unknown
  conductCouldHaveCausedThisLoss : Evidence := .unknown
  deriving Repr

def ParticipantPosition.applies (participant : ParticipantPosition) (injury : CommonInjury) (asOf : Tick) (source : String) : Guard :=
  if participant.key != injury.key || participant.participant.isEmpty || participant.participant == injury.key.victim then
    gap source "Tatsächlich beteiligte konkrete Person mit zugeordneter Handlung in diesem Schadensvorgang"
  else .all [participant.conduct.observed asOf "Belegte Handlung des konkreten Beteiligten" [source],
    .check "Die erfasste Handlung lag spätestens beim konkret eingetretenen Schaden" (participant.conduct.atTime ≤ injury.damage.atTime),
    fact source "Die Handlung dieser Person erfüllt die sonstigen Voraussetzungen der einschlägigen unerlaubten Handlung"
      participant.conductMeetsTheTortElementsApartFromIndividualCausation]

structure Participants where
  injury : CommonInjury
  positions : List ParticipantPosition
  deriving Repr

def Participants.applies (group : Participants) (candidate : String) (asOf : Tick) (source : String) : Guard :=
  let names := group.positions.map (·.participant)
  if names.length != names.eraseDups.length then
    fact source "Für einen Beteiligten sind mehrere ungeklärte Positionen in derselben Teilnehmerakte erfasst" .disputed
  else .all [group.injury.established asOf source,
    .check "Der konkrete Beteiligte gehört zur erfassten Gruppe mehrerer verschiedener Personen"
      (2 ≤ names.length && names.contains candidate),
    chronology source (group.injury.damage :: group.positions.map (·.conduct)),
    .all (group.positions.map (fun position => position.applies group.injury asOf source))]

structure JointTort where
  participants : Participants
  commonAct : String
  lawfullyAssessedAsJointlyCommittedTort : Evidence := .unknown
  thisJointActCausedTheLoss : Evidence := .unknown
  deriving Repr

def JointTort.responsible (joint : JointTort) (candidate : String) (asOf : Tick) : Guard :=
  .all [joint.participants.applies candidate asOf jointSource,
    .check "Die rechtlich gemeinsam begangene Handlung ist bezeichnet" !joint.commonAct.isEmpty,
    fact jointSource "Der konkrete Vorgang ist als gemeinschaftlich begangene unerlaubte Handlung beurteilt"
      joint.lawfullyAssessedAsJointlyCommittedTort,
    .all (joint.participants.positions.map (fun participant => fact jointSource
      ("Nachgewiesene Beteiligung an der gemeinsamen Tat durch " ++ participant.participant)
      participant.belongsToTheConcreteJointTort)),
    fact jointSource "Die gemeinsame Tat hat den konkret geprüften Schaden verursacht" joint.thisJointActCausedTheLoss]

structure AlternativeCause where
  participants : Participants
  possibleActorsAreReliablyBoundedHere : Evidence := .unknown
  atLeastOneOfTheseActsCausedThisLoss : Evidence := .unknown
  individualCauseCannotBeDetermined : Evidence := .unknown
  identifiedIndividualCause : Evidence := .unknown
  deriving Repr

def AlternativeCause.responsible (alternative : AlternativeCause) (candidate : String) (asOf : Tick) : Guard :=
  .all [alternative.participants.applies candidate asOf alternativeSource,
    fact alternativeSource "Der Kreis der für diesen Schaden ernsthaft in Betracht kommenden Beteiligten ist im Fall belegt"
      alternative.possibleActorsAreReliablyBoundedHere,
    fact alternativeSource "Mindestens eine dieser Handlungen verursachte den konkreten Schaden"
      alternative.atLeastOneOfTheseActsCausedThisLoss,
    .all (alternative.participants.positions.map (fun participant => fact alternativeSource
      ("Konkrete Kausalität kommt für die Handlung ernsthaft in Betracht von " ++ participant.participant)
      participant.conductCouldHaveCausedThisLoss)),
    if alternative.individualCauseCannotBeDetermined == .yes && alternative.identifiedIndividualCause == .yes then
      fact alternativeSource "Zur individuellen Verursachung liegen widersprechende positive Befunde vor" .disputed
    else if alternative.identifiedIndividualCause == .yes then .bottom
    else if alternative.identifiedIndividualCause == .disputed then
      fact alternativeSource "Die Feststellung der individuellen Verursachung ist streitig" .disputed
    else fact alternativeSource "Die Einzelverursachung lässt sich nach der konkreten Beweiswürdigung nicht ermitteln"
      alternative.individualCauseCannotBeDetermined]

inductive AccessoryRole where | instigator | assistant
  deriving BEq, Repr

structure Accessory where
  appliesTo : IncidentKey
  assistedOrInducedAt : Occurrence
  participant : String
  role : AccessoryRole
  legallyQualifyingParticipationInThisTort : Evidence := .unknown
  deriving Repr

def Accessory.responsible (record : Accessory) (primary : TortGround) (participation : Harm)
    (responsibility : Accountability) (asOf : Tick) : Guard :=
  let harm := primary.harm
  let source := match record.role with
    | .instigator => instigatorSource
    | .assistant => assistantSource
  if record.appliesTo != harm.key || record.participant == harm.key.responsible ||
      participation.key.responsible != record.participant || participation.key.injured != harm.key.injured ||
      participation.key.incident != harm.key.incident || participation.key.loss != harm.key.loss ||
      participation.conduct.name != record.assistedOrInducedAt.name || participation.damage.name != harm.damage.name then
    gap source "Beitrag der konkret bezeichneten Anstifterin oder Gehilfin zu genau dieser Tat"
  else
    let attributed := {participation with legallyAttributableToThisConduct := record.legallyQualifyingParticipationInThisTort}
    .all [primary.beforeAccountability asOf,attributed.established asOf source,
      record.assistedOrInducedAt.observed asOf "Festgestellter tatsächlicher Beitrag zur Tat" [source],
      chronology source [harm.conduct,harm.damage,record.assistedOrInducedAt,participation.conduct,participation.damage],
      match record.role with
      | .instigator => .check "Der Anstiftungsbeitrag war spätestens bei der konkret erfassten Haupttathandlung bewirkt"
          (record.assistedOrInducedAt.atTime ≤ harm.conduct.atTime)
      | .assistant => .check "Der Beihilfebeitrag erfolgte vor oder bei Eintritt des geprüften Schadens"
          (record.assistedOrInducedAt.atTime ≤ harm.damage.atTime),
      fact source "Die rechtlich qualifizierte Beteiligung vermittelt die Zurechnung der festgestellten Haupttat und ihres Schadens"
        record.legallyQualifyingParticipationInThisTort,
      .deny (responsibility.excludes attributed asOf)]

end GermanLegalLean.BGB.TortJointParticipation
