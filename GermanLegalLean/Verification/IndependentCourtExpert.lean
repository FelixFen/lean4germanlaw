import GermanLegalLean.Statutes.BGB.CourtExpertLiability

namespace GermanLegalLean.Verification.IndependentCourtExpert

open GermanLegalLean.BGB

open CourtExpertLiability OfficialDutyLiability TortFoundations
open PerformanceBreach (Occurrence)

private def made : Occurrence := ⟨"Erstattetes Gutachten GM96",100,.yes⟩
private def loss : Occurrence := ⟨"Belegter Rechtsverlust des Verfahrensbeteiligten",120,.yes⟩
private def key : IncidentKey := ⟨"Sachverständigenhaftungsakte S51",made.name,"Ernannter Sachverständiger Julius Vahl","Verfahrensbeteiligte Ipek Jansen","Bezeichneter Rechtsverlust L7"⟩
private def harm : Harm := ⟨key,made,loss,.yes,.yes,.yes⟩
private def appointment : Appointment := ⟨"Verfahren AR81","Amtsgericht E36",key.responsible,"Ernennung zur Begutachtung gemeinsam geprüfter Probe",⟨"Ernennungsakt E78",81,.yes⟩,.yes⟩
private def report : ExpertReport := ⟨key,"Beweisfrage zur streitigen Ursache",made,appointment,.unknown,.yes,.yes,.no,.yes⟩
private def judicialAct : Occurrence := ⟨"Konkreter Beschluss auf dieses Gutachten",110,.yes⟩
private def decision : DecisionDamage := ⟨key,appointment.caseId,made.name,judicialAct,.unknown,.yes,.yes,.yes,.yes⟩
private def remedies : RemedyFile := ⟨key,140,[],.yes⟩
private def claim : ExpertClaim := ⟨harm,report,decision,remedies⟩
private def avoidable : LegalRemedy := ⟨key,key.injured,"Vollständig wirksamer Rechtsbehelf",.yes,.yes,.yes,.yes⟩
private def openIssue (g : Guard) : Bool := !g.established && !g.established false

theorem an_independently_proved_grossly_negligent_report_causes_the_decision_and_loss_under_the_exact_rules :
    (claim.compensation 140).established ∧
    ({claim with report.grosslyNegligentOnThisIssue := .no}.compensation 140).established false ∧
    ({claim with report.commission.appointedByThatCourt := .no}.compensation 140).established false ∧
    ({claim with decisionDamage.injuredWasLegallyAParticipantInTheProceeding := .no}.compensation 140).established false ∧
    ({claim with decisionDamage.decisionBasedOnThisIncorrectReport := .no}.compensation 140).established false ∧
    ({claim with decisionDamage.thisDecisionCausedTheParticipantLoss := .no}.compensation 140).established false ∧
    openIssue ({claim with decisionDamage.reportId := "Anderes für die Entscheidung verwendetes Gutachten"}.compensation 140) ∧
    ({claim with remedies.candidates := [avoidable]}.compensation 140).established false := by decide

private def exactChainWithoutAggregateEvidence := {claim with harm.legallyAttributableToThisConduct := .unknown}

theorem the_independently_established_statutory_links_establish_the_chain_without_an_aggregate_input :
    (exactChainWithoutAggregateEvidence.basis 140).established ∧
    (exactChainWithoutAggregateEvidence.compensation 140).established ∧
    ({exactChainWithoutAggregateEvidence with decisionDamage.thisDecisionCausedTheParticipantLoss := .no}.compensation 140).established false ∧
    openIssue ({exactChainWithoutAggregateEvidence with decisionDamage.thisDecisionCausedTheParticipantLoss := .unknown}.compensation 140) := by decide

theorem the_decision_is_linked_to_the_report_with_an_independent_order_for_equal_marks :
    ({claim with decisionDamage.decision.atTime := 99}.compensation 140).established false ∧
    openIssue ({claim with decisionDamage.decision.atTime := 100}.compensation 140) ∧
    ({claim with
      decisionDamage.decision.atTime := 100
      decisionDamage.issuedAfterReportAtEqualMark := .yes}.compensation 140).established := by decide

#print axioms an_independently_proved_grossly_negligent_report_causes_the_decision_and_loss_under_the_exact_rules
#print axioms the_independently_established_statutory_links_establish_the_chain_without_an_aggregate_input
#print axioms the_decision_is_linked_to_the_report_with_an_independent_order_for_equal_marks

end GermanLegalLean.Verification.IndependentCourtExpert
