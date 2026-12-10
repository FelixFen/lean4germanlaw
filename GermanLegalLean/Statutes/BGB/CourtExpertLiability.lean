import GermanLegalLean.Statutes.BGB.OfficialDutyLiability

namespace GermanLegalLean.BGB.CourtExpertLiability

open TortFoundations (Harm IncidentKey)
open OfficialDutyLiability (RemedyFile observedDamage)
open PerformanceBreach (Occurrence)
open SuretyAgreement (fact gap)
open PaidBusinessManagement (chronology ordered)

abbrev appointmentSource := "bgb.839a.1.1.court_appointed_expert_submits_an_incorrect_report"
abbrev qualifiedFaultSource := "bgb.839a.1.1.incorrect_report_is_given_intentionally_or_with_gross_negligence"
abbrev decisionSource := "bgb.839a.1.1.a_decision_based_on_the_report_causes_a_participant_damage"
abbrev remedySource := "bgb.839a.2.1.the_remedy_exclusion_applies_correspondingly"

structure Appointment where
  caseId : String
  appointingCourt : String
  expert : String
  mandate : String
  appointment : Occurrence
  appointedByThatCourt : Evidence := .unknown
  deriving Repr

structure ExpertReport where
  key : IncidentKey
  fieldOfEvidence : String
  occurrence : Occurrence
  commission : Appointment
  submittedAfterAppointmentAtEqualMark : Evidence := .unknown
  thisReportCompletesThisJudicialCommission : Evidence := .unknown
  incorrectOnTheIssueInQuestion : Evidence := .unknown
  intentionallyIncorrect : Evidence := .unknown
  grosslyNegligentOnThisIssue : Evidence := .unknown
  deriving Repr

def ExpertReport.appointedSubmission (report : ExpertReport) (harm : Harm) (asOf : Tick) : Guard :=
  let commission := report.commission
  if report.key != harm.key || report.occurrence.name != harm.conduct.name ||
      commission.expert != harm.key.responsible then
    gap appointmentSource "Gerichtliche Ernennung genau dieses Sachverständigen und das konkret beanstandete Gutachten"
  else .all [
    .check "Gericht, Verfahren, Auftrag und Beweisthema sind ausdrücklich bezeichnet"
      (![commission.appointingCourt,commission.caseId,commission.mandate,report.fieldOfEvidence].any String.isEmpty),
    commission.appointment.observed asOf "Ernennung im konkret bezeichneten gerichtlichen Verfahren" [appointmentSource],
    report.occurrence.observed asOf "Erstattung des konkret beanstandeten Gutachtens" [appointmentSource],
    chronology appointmentSource [commission.appointment,report.occurrence,harm.conduct,harm.damage],
    ordered appointmentSource "Das Gutachten wurde nach der gerichtlichen Ernennung erstattet"
      commission.appointment report.occurrence report.submittedAfterAppointmentAtEqualMark,
    fact appointmentSource "Das bezeichnete Gericht ernannte diese Person zur Gutachtenerstattung"
      commission.appointedByThatCourt,
    fact appointmentSource "Das beanstandete Gutachten ist gerade aufgrund dieses gerichtlichen Auftrags erstattet"
      report.thisReportCompletesThisJudicialCommission,
    fact appointmentSource "Das erstattete Gutachten ist im konkret geprüften Punkt unrichtig"
      report.incorrectOnTheIssueInQuestion]

def ExpertReport.qualifiedFault (report : ExpertReport) : Guard :=
  .any [
    fact qualifiedFaultSource "Das Gutachten wurde in diesem Punkt vorsätzlich unrichtig erstattet" report.intentionallyIncorrect,
    fact qualifiedFaultSource "Das Gutachten wurde in diesem Punkt in grober Fahrlässigkeit unrichtig erstattet"
      report.grosslyNegligentOnThisIssue]

structure DecisionDamage where
  key : IncidentKey
  caseId : String
  reportId : String
  decision : Occurrence
  issuedAfterReportAtEqualMark : Evidence := .unknown
  isJudicialDecisionInThisProceeding : Evidence := .unknown
  injuredWasLegallyAParticipantInTheProceeding : Evidence := .unknown
  decisionBasedOnThisIncorrectReport : Evidence := .unknown
  thisDecisionCausedTheParticipantLoss : Evidence := .unknown
  deriving Repr

def DecisionDamage.established (decision : DecisionDamage) (report : ExpertReport) (harm : Harm) (asOf : Tick) : Guard :=
  if decision.key != harm.key || decision.caseId != report.commission.caseId || decision.reportId != report.occurrence.name then
    gap decisionSource "Schaden eines Beteiligten aus gerade dem auf dem bezeichneten Gutachten beruhenden Urteil oder Beschluss"
  else .all [observedDamage harm asOf decisionSource,
    decision.decision.observed asOf "Belegte gerichtliche Entscheidung im Verfahren" [decisionSource],
    chronology decisionSource [report.occurrence,decision.decision,harm.conduct,harm.damage],
    ordered decisionSource "Diese Entscheidung erging nach dem Gutachten"
      report.occurrence decision.decision decision.issuedAfterReportAtEqualMark,
    .check "Die gerichtliche Entscheidung lag spätestens beim konkreten Schadenseintritt vor"
      (decision.decision.atTime ≤ harm.damage.atTime),
    fact decisionSource "Es liegt eine gerichtliche Entscheidung aus dem konkret zugeordneten Verfahren vor"
      decision.isJudicialDecisionInThisProceeding,
    fact decisionSource "Die geschädigte Person ist Beteiligte des konkret geprüften Verfahrens"
      decision.injuredWasLegallyAParticipantInTheProceeding,
    fact decisionSource "Die gerichtliche Entscheidung beruht auf dem im maßgeblichen Punkt unrichtigen Gutachten"
      decision.decisionBasedOnThisIncorrectReport,
    fact decisionSource "Die gerichtliche Entscheidung verursachte den konkret geprüften Schaden des Beteiligten"
      decision.thisDecisionCausedTheParticipantLoss]

structure ExpertClaim where
  harm : Harm
  report : ExpertReport
  decisionDamage : DecisionDamage
  remedies : RemedyFile
  deriving Repr

def ExpertClaim.basis (claim : ExpertClaim) (asOf : Tick) : Guard :=
  .all [claim.report.appointedSubmission claim.harm asOf,claim.report.qualifiedFault,
    claim.decisionDamage.established claim.report claim.harm asOf]

def ExpertClaim.compensation (claim : ExpertClaim) (asOf : Tick) : Guard :=
  .all [claim.basis asOf,.deny (claim.remedies.precludes claim.harm asOf remedySource)]

end GermanLegalLean.BGB.CourtExpertLiability
