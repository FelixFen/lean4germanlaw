import GermanLegalLean.Statutes.BGB.TortFoundationsCases
import GermanLegalLean.Statutes.BGB.TortJointParticipation

namespace GermanLegalLean.BGB.TortJointCases

open TortFoundationsCases (event asOf key harm injury negligence)
open TortFoundations TortSpecialGrounds TortAccountability TortJointParticipation

private def common : CommonInjury := ⟨⟨key.incident,key.injured,key.loss⟩,harm.damage,.yes,.yes⟩
private def first : ParticipantPosition := ⟨common.key,key.responsible,harm.conduct,.yes,.yes,.yes⟩
private def second : ParticipantPosition := ⟨common.key,"Xenia",event "Handlung Xenia im selben Vorgang" 101,.yes,.yes,.yes⟩
private def collected : Participants := ⟨common,[first,second]⟩
private def joint : JointTort := ⟨collected,"Konkret zusammen begangene unerlaubte Handlung",.yes,.yes⟩
private def alternative : AlternativeCause := ⟨collected,.yes,.yes,.yes,.unknown⟩
private def primary : TortGround := .right harm injury negligence
private def assist : Accessory := ⟨key,event "Unterstützende Handlung Xenia" 101,second.participant,.assistant,.yes⟩
private def supportedParticipation : Harm := {harm with
  key.responsible := second.participant
  key.conductId := assist.assistedOrInducedAt.name
  conduct := assist.assistedOrInducedAt
  legallyAttributableToThisConduct := .unknown}

private def adultFor (own : Harm) : Accountability := ⟨⟨own.key,own.conduct.atTime,.no,.no,.no⟩,.disproved .yes,
  ⟨own.key,own.conduct.atTime,.found 29,.establishedOtherwise .yes,.yes⟩⟩

private def instigation : Accessory := {assist with
  role := .instigator
  assistedOrInducedAt := event "Zeitlich vorausgehende Anstiftung Xenia" 96}
private def instigatingParticipation : Harm := {supportedParticipation with
  key.conductId := instigation.assistedOrInducedAt.name
  conduct := instigation.assistedOrInducedAt}
private def lateInstigation := {instigation with assistedOrInducedAt.atTime := 105}
private def lateParticipation := {instigatingParticipation with conduct.atTime := 105}

theorem joint_and_alternative_causation_do_not_count_an_unqualified_or_duplicated_person :
    (joint.responsible first.participant asOf).established ∧
    (joint.responsible second.participant asOf).established ∧
    (joint.responsible "Unbeteiligter" asOf).established false ∧
    (alternative.responsible second.participant asOf).established ∧
    ({alternative with participants.positions := [first,{second with conductCouldHaveCausedThisLoss := .no}]}.responsible
      second.participant asOf).established false ∧
    ({alternative with participants.positions := [first,first]}.responsible first.participant asOf).gaps.any
      (·.evidence == Evidence.disputed) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem contribution_is_attributed_via_the_qualifying_role_and_late_instigation_fails :
    (assist.responsible primary supportedParticipation (adultFor supportedParticipation) asOf).established ∧
    (instigation.responsible primary instigatingParticipation (adultFor instigatingParticipation) asOf).established ∧
    (lateInstigation.responsible primary lateParticipation (adultFor lateParticipation) asOf).established false ∧
    ({assist with legallyQualifyingParticipationInThisTort := .no}.responsible
      primary supportedParticipation (adultFor supportedParticipation) asOf).established false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

private def row (id desc : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"tort-participation-" ++ id,desc,findings,some asOf,[],[]⟩

private def fromJoint (file : JointTort) (actor : String) : Branch String :=
  ⟨"joint-tort",[jointSource],key.loss,"Die genannte Person trägt Verantwortung aus der gemeinsam begangenen unerlaubten Handlung.",
    file.responsible actor asOf,some harm.damage.atTime⟩

private def fromAlternatives (file : AlternativeCause) (actor : String) : Branch String :=
  ⟨"alternative-cause",[alternativeSource],key.loss,"Die genannte Person haftet als Beteiligte bei der konkret nachgewiesenen nicht aufklärbaren Einzelverursachung.",
    file.responsible actor asOf,some harm.damage.atTime⟩

private def fromAccessory (role : Accessory) (own : Harm) : Branch String :=
  let source := match role.role with | .instigator => instigatorSource | .assistant => assistantSource
  ⟨"accessory",[source],key.loss,"Die rechtlich qualifizierte Teilnahme trägt die Haftungsfolge für diese Person.",
    role.responsible primary own (adultFor own) asOf,some role.assistedOrInducedAt.atTime⟩

def package : Package := ⟨"tort-joint-participation","Mehrere Beteiligte und alternative Verursachung nach § 830 BGB",[
  row "joint" "Zwei konkret belegte Beiträge bilden eine gemeinsam begangene Tat."
    [fromJoint joint first.participant,fromJoint joint second.participant],
  row "not-participant" "Die konkret als Dritter bezeichnete Person gehört nicht zur erfassten Teilnehmergruppe."
    [fromJoint joint "Unbeteiligter"],
  row "alternative" "Bei zwei tatsächlich beteiligten Personen bleibt nach der Beweiswürdigung nur die Einzelverursachung ungeklärt."
    [fromAlternatives alternative first.participant,fromAlternatives alternative second.participant],
  row "individual-cause-known" "Die Einzelverursachung ist positiv festgestellt."
    [fromAlternatives {alternative with individualCauseCannotBeDetermined := .no,identifiedIndividualCause := .yes} second.participant],
  row "individual-cause-disputed" "Die Akte enthält zugleich positive Feststellungen für und gegen die Aufklärbarkeit der Einzelverursachung."
    [fromAlternatives {alternative with identifiedIndividualCause := .yes} second.participant],
  row "participant-ineligible" "Die Handlung der benannten zweiten Person konnte den konkreten Schaden erwiesenermaßen nicht verursachen."
    [fromAlternatives {alternative with participants.positions := [first,{second with conductCouldHaveCausedThisLoss := .no}]} second.participant],
  row "assistance" "Die Hilfe zur konkret ausgeführten Haupttat ist nachgewiesen. Eine individuelle Direktverursachung durch den Beitrag bleibt offen."
    [fromAccessory assist supportedParticipation],
  row "assistance-disproved" "Die konkret behauptete Hilfe ist widerlegt."
    [fromAccessory {assist with legallyQualifyingParticipationInThisTort := .no} supportedParticipation],
  row "instigation" "Die bestätigte Anstiftung geht der Haupttathandlung voraus."
    [fromAccessory instigation instigatingParticipation],
  row "late-instigation" "Die vermeintliche Anstiftung liegt nach der erfassten Haupttathandlung und vor dem daraus später eintretenden Schaden."
    [fromAccessory lateInstigation lateParticipation]
]⟩

end GermanLegalLean.BGB.TortJointCases
