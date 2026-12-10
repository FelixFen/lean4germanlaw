import GermanLegalLean.Statutes.BGB.TortJointParticipation

namespace GermanLegalLean.Verification.IndependentTortParticipation

open GermanLegalLean.BGB

open TortFoundations TortSpecialGrounds TortAccountability TortJointParticipation
open PerformanceBreach (Occurrence)

private def actor := "Fabian Diemer"
private def supporter := "Monika Walter"
private def claimant := "Greta Müller"
private def shortly (label : String) (time : Tick) : Occurrence := ⟨label,time,.yes⟩
private def loss := shortly "Konkreter einheitlicher Ertragsausfall D11" 120
private def mainAct := shortly "Tatsächlich bewirkte Haupttat G42" 100
private def incident : IncidentKey := ⟨"Schadensvorgang H20",mainAct.name,actor,claimant,"Schadensposition D11"⟩
private def primaryHarm : Harm := ⟨incident,mainAct,loss,.yes,.yes,.yes⟩
private def primaryRight : RightInjury :=
  ⟨incident,.property,shortly "Nachgewiesener Eingriff in den fremden Gegenstand E22" 105,.yes,.yes,.yes,.yes,.yes⟩
private def chief : TortGround := .right primaryHarm primaryRight ⟨incident,.right .property,100,.yes,.no⟩
private def timelyContribution := shortly "Tatsächlich belegter unterstützender Beitrag B31" 90
private def lateContribution := shortly "Erst nach abgeschlossener Hauptausführung mitgeteilte Aufforderung Q71" 110
private def harmBy (other : String) (act : Occurrence) (individual : Evidence) : Harm :=
  ⟨{incident with conductId := act.name,responsible := other},act,loss,.yes,individual,.yes⟩
private def bySupporter := harmBy supporter timelyContribution .unknown
private def byLateSpeaker := harmBy supporter lateContribution .yes
private def legallyCapable (h : Harm) : Accountability :=
  ⟨⟨h.key,h.conduct.atTime,.no,.no,.no⟩,.disproved .yes,⟨h.key,h.conduct.atTime,.found 27,.unknown,.unknown⟩⟩
private def qualifyingHelp : Accessory := ⟨incident,timelyContribution,supporter,.assistant,.yes⟩
private def tooLateToIncite : Accessory := ⟨incident,lateContribution,supporter,.instigator,.yes⟩
private def groupKey : CommonInjuryKey := ⟨"Gemeinsamer Vorgang H20",claimant,incident.loss⟩
private def theLoss : CommonInjury := ⟨groupKey,loss,.yes,.yes⟩
private def primaryMember : ParticipantPosition := ⟨groupKey,actor,mainAct,.yes,.yes,.yes⟩
private def second : ParticipantPosition := ⟨groupKey,supporter,timelyContribution,.yes,.yes,.yes⟩
private def members : Participants := ⟨theLoss,[primaryMember,second]⟩
private def coAction : JointTort := ⟨members,"Konkret als gemeinsam festgestellte Handlung",.yes,.yes⟩
private def rivals : AlternativeCause := ⟨members,.yes,.yes,.yes,.no⟩
private def openIssue (g : Guard) : Bool := !g.established && !g.established false
private def hasDispute (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

theorem joint_cause_and_investigated_alternative_causation_need_different_evidence :
    (coAction.responsible actor 150).established ∧ (coAction.responsible supporter 150).established ∧
    (coAction.responsible "Dritte, fremde Person" 150).established false ∧
    (rivals.responsible supporter 150).established ∧
    openIssue ({rivals with individualCauseCannotBeDetermined := .unknown}.responsible supporter 150) ∧
    hasDispute ({rivals with identifiedIndividualCause := .yes}.responsible supporter 150) ∧
    ({rivals with individualCauseCannotBeDetermined := .no,identifiedIndividualCause := .yes}.responsible supporter 150).established false ∧
    hasDispute ({coAction with participants.positions := [primaryMember,primaryMember]}.responsible actor 150) :=
  by decide

theorem the_qualified_assistance_itself_links_the_helper_to_the_damage_from_the_principal_act :
    (chief.beforeAccountability 150).established ∧
    (qualifyingHelp.responsible chief {bySupporter with legallyAttributableToThisConduct := .yes} (legallyCapable bySupporter) 150).established ∧
    (qualifyingHelp.responsible chief bySupporter (legallyCapable bySupporter) 150).established ∧
    ({qualifyingHelp with legallyQualifyingParticipationInThisTort := .no}.responsible chief bySupporter (legallyCapable bySupporter) 150).established false ∧
    openIssue ({qualifyingHelp with appliesTo.loss := "Ein fremder Schadensumfang"}.responsible chief bySupporter (legallyCapable bySupporter) 150) :=
  by decide

theorem an_instigation_after_the_main_act_does_not_become_timely_because_loss_occurred_later :
    (chief.beforeAccountability 150).established ∧
    (tooLateToIncite.responsible chief byLateSpeaker (legallyCapable byLateSpeaker) 150).established false ∧
    ({qualifyingHelp with role := .instigator}.responsible chief bySupporter (legallyCapable bySupporter) 150).established :=
  by decide

#print axioms joint_cause_and_investigated_alternative_causation_need_different_evidence
#print axioms the_qualified_assistance_itself_links_the_helper_to_the_damage_from_the_principal_act
#print axioms an_instigation_after_the_main_act_does_not_become_timely_because_loss_occurred_later

end GermanLegalLean.Verification.IndependentTortParticipation
