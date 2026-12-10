import GermanLegalLean.Statutes.BGB.TortSpecialGrounds

namespace GermanLegalLean.Verification.IndependentTortFoundations

open GermanLegalLean.BGB

open TortFoundations TortSpecialGrounds
open PerformanceBreach (Occurrence)

private def actor := "Jonas Richter"
private def claimant := "Leonie Franz"
private def recorded (name : String) (when : Tick) : Occurrence := ⟨name,when,.yes⟩

private def separateConduct := recorded "Abgesprochene Auslieferung blieb beim Schuldner aus" 100
private def lostOrder := recorded "Der konkret bezifferbare Auftragsausfall T32 trat ein" 110
private def key : IncidentKey := ⟨"Auftragsfall V31",separateConduct.name,actor,claimant,"Ertragsausfall aus Auftrag T32"⟩
private def loss : Harm := ⟨key,separateConduct,lostOrder,.yes,.yes,.yes⟩
private def injury : RightInjury :=
  ⟨key,.property,recorded "Nicht gestatteter Einbehalt der Anlage durch einen separaten Lagereigentümer" 106,.yes,.yes,.no,.yes,.yes⟩
private def directInjury := {injury with infringementWasCausedByThisConduct := .yes}
private def fault : Fault := ⟨key,.right .property,100,.no,.yes⟩
private def noIntentThatHurts := {fault with target := .damage}
private def protective : ProtectiveLawBreach :=
  ⟨key,"Konkret geprüfte Schutzvorschrift P18",recorded "Rechtlich qualifizierter Verstoß P19" 104,.yes,.yes,.yes,.no,.yes⟩
private def protectiveTarget := FaultTarget.protectiveNorm protective.provision
private def notAtFault : Fault := ⟨key,protectiveTarget,100,.no,.no⟩
private def independentlyNegligent : Fault := {notAtFault with wasNegligent := .yes}
private def alreadyQualified : Fault := {notAtFault with wasNegligent := .unknown}
private def independentBreach : ProtectiveLawBreach := {protective with normCanBeViolatedWithoutFault := .yes, positiveFindingOfBreachAlreadyProvesRequiredFault := .no}
private def openIssue (g : Guard) : Bool := !g.established && !g.established false
private def hasDispute (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

theorem each_of_conduct_injury_and_injury_loss_requires_its_own_causal_link :
    (loss.established 150 rightsSource).established ∧
    (injury.applies loss 150).established false ∧
    (rightInfringement loss injury fault 150).established false ∧
    (rightInfringement loss directInjury fault 150).established ∧
    openIssue (rightInfringement loss {injury with infringementWasCausedByThisConduct := .unknown} fault 150) ∧
    (rightInfringement loss {directInjury with violation.atTime := 99} fault 150).established false ∧
    (rightInfringement loss {directInjury with particularDamageFollowsThisInfringement := .no} fault 150).established false :=
  by decide

theorem a_qualified_breach_preserves_the_known_separate_conflict_in_fault :
    (protective.violationApplies loss 150).established ∧
    (notAtFault.applies loss protectiveTarget .intentOrNegligence independentFaultSource).established false ∧
    openIssue (protective.compensation loss notAtFault 150) ∧
    hasDispute (protective.compensation loss notAtFault 150) ∧
    (protective.compensation loss alreadyQualified 150).established ∧
    (protective.compensation loss {notAtFault with target := .protectiveNorm "Eine fremde Norm"} 150).established ∧
    (independentBreach.separateFaultRequired loss 150).established ∧
    (independentBreach.compensation loss independentlyNegligent 150).established ∧
    (independentBreach.compensation loss notAtFault 150).established false :=
  by decide

private def creditConduct := recorded "Weitergabe der konkreten Kreditauskunft C14" 145
private def creditKey : IncidentKey := ⟨"Auskunft C14",creditConduct.name,actor,claimant,"Kreditabsage aufgrund der veröffentlichten Aussage"⟩
private def creditLoss : Harm := ⟨creditKey,creditConduct,recorded "Ein konkret zugeordneter Finanzierungsschaden P03" 165,.yes,.yes,.yes⟩
private def creditStatement : CreditCommunication :=
  ⟨creditKey,"Konkret bezeichnete unwahre Tatsachenbehauptung", "Interne Risikoprüfung H18",.yes,.yes,.yes,.no,.yes⟩
private def creditKnowledge : SpeakerKnowledge := ⟨creditKey,creditStatement.statement,creditStatement.audience,145,.no,.yes⟩
private def interests : LegitimateInterests := ⟨creditKey,creditStatement.statement,creditStatement.audience,.yes,.no,.yes⟩
private def communication : CreditClaim := ⟨creditLoss,creditStatement,creditKnowledge,interests⟩

theorem a_recipients_own_legitimate_interest_only_privileges_a_recognisably_false_communication_without_actual_knowledge :
    (communication.oughtToKnow 200).established ∧
    (communication.privileged 200).established ∧
    (communication.compensation 200).established false ∧
    ({communication with knowledge.actuallyKnewFalsity := .yes}.compensation 200).established ∧
    openIssue ({communication with knowledge.actuallyKnewFalsity := .unknown}.compensation 200) ∧
    ({communication with interests.recipientHasLegitimateInterestInThisCommunication := .no}.compensation 200).established ∧
    openIssue ({communication with interests.audience := "Fremde Mitteilung"}.compensation 200) ∧
    ({communication with communication.thisStatementIsFalse := .no}.compensation 200).established false :=
  by decide

private def coercionConduct := recorded "Gerichtlich festgestellter Eingriff G79" 101
private def coercionKey := {key with incident := "Vorgang G79",conductId := coercionConduct.name,loss := "Konkret festgestellte Folge G81"}
private def personalDamage : Harm := ⟨coercionKey,coercionConduct,recorded "Festgestellte Folge G81" 125,.yes,.yes,.yes⟩
private def personalAct : SexualAutonomyClaim :=
  ⟨{personalDamage with damage.atTime := 124},coercionKey,recorded "Rechtlich eingeordnete betroffene Handlung G80" 109,
    .tolerated,.yes,.no,.no,.yes,.yes⟩
private def moralClaim : ImmoralDamageClaim := ⟨loss,key,.yes,⟨key,.damage,100,.yes,.no⟩⟩

theorem statutory_modes_of_inducement_are_separate_and_intent_to_damage_cannot_be_replaced_by_negligence :
    (personalAct.qualified .abuseOfDependency 150).established ∧
    (personalAct.qualified .threat 150).established false ∧
    ({personalAct with damageFollowsFromThatAct := .no}.compensation 150).established false ∧
    (moralClaim.compensation 150).established ∧
    ({moralClaim with intent := noIntentThatHurts}.compensation 150).established false ∧
    openIssue ({moralClaim with intent := fault}.compensation 150) :=
  by decide

#print axioms each_of_conduct_injury_and_injury_loss_requires_its_own_causal_link
#print axioms a_qualified_breach_preserves_the_known_separate_conflict_in_fault
#print axioms a_recipients_own_legitimate_interest_only_privileges_a_recognisably_false_communication_without_actual_knowledge
#print axioms statutory_modes_of_inducement_are_separate_and_intent_to_damage_cannot_be_replaced_by_negligence

end GermanLegalLean.Verification.IndependentTortFoundations
