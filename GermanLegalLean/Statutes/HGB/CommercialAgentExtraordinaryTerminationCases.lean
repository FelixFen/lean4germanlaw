import GermanLegalLean.Statutes.HGB.CommercialAgentExtraordinaryTermination

namespace GermanLegalLean.HGB.CommercialAgentExtraordinaryTermination.Examples

open BGB.Deadlines (Date)
open BGB.AvoidanceGrounds (Moment Observation)
open Std.Time

def agent : Review := ⟨⟨"Vertrag A",⟨date("2026-03-20"),0⟩,.yes⟩,.yes,.agent,.yes,.yes,.yes,.yes,.no,
  .occurred ⟨date("2026-03-16"),0⟩,.yes,.yes,.yes⟩
def principal := { agent with terminating := .principal }
def outsider := { agent with terminating := .stranger }
def bar := { agent with restrictiveAgreement := .yes }
def tolerable := { agent with continuationUnreasonableAfterBalancing := .no }
def noWarning := { agent with remedialStepSatisfiedOrDispensable := .no }
def delay := { agent with timelyExercise := .no }
def faultless := { agent with otherPartyResponsible := .no }
def unrelated := { agent with otherPartyConductCausedTermination := .no }
def noLoss := { agent with lossFromEarlyEnd := .no }
def noDeclaration := { agent with effectiveDeclaration := .absent }
def unresolved := { agent with essentialCircumstance := .unknown }

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem cause_required_for_either_party :
    agent.mayTerminateWithoutNotice.established ∧ principal.mayTerminateWithoutNotice.established ∧ outsider.mayTerminateWithoutNotice.established false ∧ noWarning.mayTerminateWithoutNotice.established false ∧ delay.mayTerminateWithoutNotice.established false ∧ !(unresolved.mayTerminateWithoutNotice.established || unresolved.mayTerminateWithoutNotice.established false) := by decide

theorem bar_does_not_remove_right :
    bar.restrictionIneffective.established ∧ bar.mayTerminateWithoutNotice.established ∧ agent.restrictionIneffective.established false := by decide

theorem loss_requires_fault_causation_and_termination :
    agent.terminationLossPayable.established ∧ faultless.terminationLossPayable.established false ∧ unrelated.terminationLossPayable.established false ∧ noDeclaration.terminationLossPayable.established false ∧ noLoss.terminationLossPayable.established false := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  ⟨"hgb-agent-extraordinary-termination-" ++ id,details,[
    r.assessment.finding immediateSource [immediateSource] "Der Vertrag kann aus wichtigem Grund fristlos gekündigt werden" r.mayTerminateWithoutNotice,
    r.assessment.finding mandatorySource [mandatorySource] "Die Einschränkung des außerordentlichen Kündigungsrechts ist unwirksam" r.restrictionIneffective,
    r.assessment.finding lossSource [lossSource] "Der Gegner schuldet Ersatz des Aufhebungsschadens" r.terminationLossPayable],
    r.assessment.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "agent" "Die Vertreterin kündigt aus einem vom Unternehmer zu vertretenden wichtigen Grund." agent,
  row "principal" "Beim Unternehmer sind die Voraussetzungen spiegelbildlich erfüllt." principal,
  row "outsider" "Ein Dritter versucht den Vertrag zu kündigen." outsider,
  row "bar" "Der Vertrag enthält einen Ausschluss des außerordentlichen Kündigungsrechts." bar,
  row "tolerable" "Der Vorfall macht eine Fortsetzung bis zum regulären Ende zumutbar." tolerable,
  row "noWarning" "Eine im Einzelfall gebotene Abmahnung fehlt." noWarning,
  row "delay" "Das Kündigungsrecht ist wegen unangemessenen Zuwartens nicht mehr rechtzeitig ausgeübt." delay,
  row "faultless" "Ein wichtiger Grund liegt vor, ein Vertretenmüssen des Gegners fehlt." faultless,
  row "unrelated" "Ein fremder Anlass verursacht die Vertragsbeendigung." unrelated,
  row "noLoss" "Ein Schaden gerade aus dem vorzeitigen Ende fehlt." noLoss,
  row "noDeclaration" "Die Kündigung ging dem anderen Teil noch nicht zu." noDeclaration,
  row "unresolved" "Der erhebliche Sachverhalt ist ungeklärt." unresolved
]

end GermanLegalLean.HGB.CommercialAgentExtraordinaryTermination.Examples

namespace GermanLegalLean.HGB.CommercialAgentExtraordinaryTermination

def package : BGB.Package := ⟨"agent-extraordinary-termination","Kündigung aus wichtigem Grund nach § 89a HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialAgentExtraordinaryTermination
