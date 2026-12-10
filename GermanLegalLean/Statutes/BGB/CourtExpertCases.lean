import GermanLegalLean.Statutes.BGB.CourtExpertLiability
import GermanLegalLean.Statutes.BGB.TortFoundationsCases

namespace GermanLegalLean.BGB.CourtExpertCases

open TortFoundations
open TortFoundationsCases (event asOf)
open OfficialDutyLiability (LegalRemedy)
open CourtExpertLiability

private def key : IncidentKey := ⟨"Verfahren Fensterbau", "Fenstergutachten", "Eva", "Nora", "Ausgefallene Ersatzforderung"⟩
private def harm : Harm := ⟨key,event key.conductId 80,event "Forderungsausfall" 110,.yes,.unknown,.yes⟩
private def appointment : Appointment :=
  ⟨"Fensterbau 13/26","Amtsgericht Neuberg",key.responsible,"Beweisbeschluss zur Abdichtung",event "Gerichtliche Ernennung" 40,.yes⟩
private def report : ExpertReport :=
  ⟨key,"Festgestellte Abdichtung am Altfenster",harm.conduct,appointment,.unknown,.yes,.yes,.no,.yes⟩
private def decision : DecisionDamage :=
  ⟨key,appointment.caseId,report.occurrence.name,event "Entscheidung zur Ersatzforderung" 100,.unknown,.yes,.yes,.yes,.yes⟩
private def base : ExpertClaim := ⟨harm,report,decision,⟨key,asOf,[],.yes⟩⟩
private def remedy : LegalRemedy := ⟨key,key.injured,"Verfügbarer Rechtsbehelf gegen die Entscheidung",.yes,.yes,.yes,.yes⟩
private def misbound : ExpertClaim := {base with decisionDamage.reportId := "Andere Begutachtung"}
private def isOpen (guard : Guard) : Bool := !guard.established && !guard.established false

theorem independent_elements_of_the_judicial_expert_causal_chain :
    (base.compensation asOf).established ∧
    ({base with report.commission.appointedByThatCourt := .no}.compensation asOf).established false ∧
    ({base with report.grosslyNegligentOnThisIssue := .no}.compensation asOf).established false ∧
    isOpen (misbound.compensation asOf) ∧
    ({base with decisionDamage.thisDecisionCausedTheParticipantLoss := .no}.compensation asOf).established false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem corresponding_remedy_rule_has_a_separate_preclusive_effect :
    ({base with remedies.candidates := [remedy]}.basis asOf).established ∧
    ({base with remedies.candidates := [remedy]}.compensation asOf).established false ∧
    ({base with remedies.candidates := [{remedy with wouldHaveAvertedThisDamage := .no}]}.compensation asOf).established ∧
    isOpen ({base with remedies.allRelevantRemediesExamined := .unknown}.compensation asOf) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

private def finding (id source subject consequence : String) (guard : Guard) : Branch String :=
  ⟨id,[source],subject,consequence,guard,some harm.conduct.atTime⟩

private def row (id description : String) (claim : ExpertClaim) : PackageCase :=
  ⟨"court-expert-" ++ id,description,[
    finding "court-appointed-incorrect-report" appointmentSource key.responsible
      "Die gerichtliche Ernennung und das im relevanten Punkt unrichtige Gutachten sind belegt."
      (claim.report.appointedSubmission claim.harm asOf),
    finding "qualified-fault" qualifiedFaultSource key.responsible
      "Für die konkrete Unrichtigkeit ist vorsätzliches oder grob fahrlässiges Handeln belegt."
      (claim.report.qualifiedFault),
    finding "participation-and-causation" decisionSource key.injured
      "Die auf dem Gutachten beruhende Entscheidung verursachte den Schaden einer Verfahrensbeteiligten."
      (claim.decisionDamage.established claim.report claim.harm asOf),
    finding "expert-liability" decisionSource key.responsible
      "Die gerichtlich ernannte Sachverständige schuldet Ersatz für diesen Schaden."
      (claim.compensation asOf),
    finding "remedy-excludes-liability" remedySource key.injured
      "Das schuldhafte Versäumen eines tatsächlich schadensabwendenden Rechtsbehelfs schließt Ersatz entsprechend § 839 Abs. 3 BGB aus."
      (claim.remedies.precludes claim.harm asOf remedySource)
  ],some asOf,[],[]⟩

def package : Package := ⟨"court-expert-liability","Gerichtliche Sachverständigenhaftung nach § 839a BGB",[
  row "gross-negligence" "Das unrichtige Gutachten beruht auf grober Fahrlässigkeit. Die darauf gestützte Entscheidung verursacht einen Schaden."
    base,
  row "private-appointment" "Das Gutachten stammt vom selben Sachverständigen. Eine gerichtliche Ernennung ist ausdrücklich ausgeschlossen."
    {base with report.commission.appointedByThatCourt := .no},
  row "simple-negligence" "Für dasselbe Gutachten ist nur einfache Fahrlässigkeit festgestellt."
    {base with report.grosslyNegligentOnThisIssue := .no},
  row "other-report" "Die Entscheidung ist einer anderen Begutachtung zugeordnet. Die Kette zum geprüften Gutachten bleibt offen."
    misbound,
  row "second-link-refuted" "Die Entscheidung stützt sich auf dasselbe Gutachten. Sie hat den bezeichneten Ausfall erwiesenermaßen nicht verursacht."
    {base with decisionDamage.thisDecisionCausedTheParticipantLoss := .no},
  row "missed-remedy" "Ein konkret wirksamer und schuldhaft versäumter Rechtsbehelf hätte den Schaden verhindert."
    {base with remedies.candidates := [remedy]}
]⟩

end GermanLegalLean.BGB.CourtExpertCases
