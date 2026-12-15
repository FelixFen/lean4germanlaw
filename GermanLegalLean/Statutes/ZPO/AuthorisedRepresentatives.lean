import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.ZPO.AuthorisedRepresentatives

open BGB (Branch Package PackageCase)

abbrev hgLawyerSource := "zpo.78.1.1.mandatory-lawyer-at-landgericht-und-oberlandesgericht"
abbrev bghLawyerSource := "zpo.78.1.3.mandatory-lawyer-admitted-at-bgh"
abbrev exceptionSource := "zpo.78.3.1.lawyer-requirement-not-for-commissioned-judge-or-clerk"
abbrev selfLawyerSource := "zpo.78.4.1.entitled-lawyer-may-represent-himself"
abbrev partyProcessSource := "zpo.79.1.1.party-may-conduct-case-where-no-lawyer-required"
abbrev lawyerAgentSource := "zpo.79.2.1.party-may-use-lawyer-as-agent"
abbrev rejectAgentSource := "zpo.79.3.1.court-rejects-unauthorised-agent"
abbrev actsUntilRejectionSource := "zpo.79.3.2.acts-of-unauthorised-agent-effective-until-rejection"
abbrev filedSource := "zpo.80.1.power-of-attorney-to-be-filed-in-writing"
abbrev laterSource := "zpo.80.2.power-may-be-filed-later-with-deadline"
abbrev scopeSource := "zpo.81.1.power-covers-all-proceedings-acts"
abbrev ancillarySource := "zpo.82.1.main-power-covers-ancillary-proceedings"
abbrev bindingSource := "zpo.85.1.1.agent-acts-bind-party"
abbrev agentFaultSource := "zpo.85.2.1.agent-fault-equals-party-fault"
abbrev survivesSource := "zpo.86.1.power-survives-death-or-change-of-capacity"
abbrev objectionSource := "zpo.88.1.1.opponent-may-object-to-lack-of-power"
abbrev oralPowerSource := "zpo.89.2.1.party-bound-by-oral-power-or-approval"

structure Representation where
  party : String
  atHigherCourtRequiringLawyer : Evidence := .unknown
  atBGH : Evidence := .unknown
  lawyerAdmittedAtBGH : Evidence := .unknown
  representedByLawyer : Evidence := .unknown
  commissionedJudgeOrClerkAct : Evidence := .unknown
  lawyerEntitledToRepresent : Evidence := .unknown
  noLawyerRequirement : Evidence := .unknown
  hasLawyerAgent : Evidence := .unknown
  agentNotEntitled : Evidence := .unknown
  agentActedBeforeRejection : Evidence := .unknown
  powerFiledInWriting : Evidence := .unknown
  powerMayBeFiledLater : Evidence := .unknown
  powerCoversAllActs : Evidence := .unknown
  ancillaryProceeding : Evidence := .unknown
  agentActsDone : Evidence := .unknown
  agentAtFault : Evidence := .unknown
  powerSurvivesChange : Evidence := .unknown
  opponentObjectsToLack : Evidence := .unknown
  oralPowerOrApproval : Evidence := .unknown
  deriving Repr

def Representation.mandatoryLawyer (r : Representation) : Guard := .all [
  .check "Die Partei ist bezeichnet" !r.party.isEmpty,
  .fact "Das Verfahren läuft vor einem Gericht mit Anwaltszwang nach § 78 Abs. 1" r.atHigherCourtRequiringLawyer [hgLawyerSource],
  .fact "Die Partei lässt sich durch einen Rechtsanwalt vertreten" r.representedByLawyer [hgLawyerSource]]

def Representation.mandatoryAtBGH (r : Representation) : Guard := .all [
  .check "Die Partei ist bezeichnet" !r.party.isEmpty,
  .fact "Das Verfahren läuft vor dem Bundesgerichtshof" r.atBGH [bghLawyerSource],
  .fact "Die Partei lässt sich durch einen Rechtsanwalt vertreten" r.representedByLawyer [bghLawyerSource],
  .fact "Der Rechtsanwalt ist bei dem Bundesgerichtshof zugelassen" r.lawyerAdmittedAtBGH [bghLawyerSource]]

def Representation.lawyerRequirementException (r : Representation) : Guard := .all [
  .fact "Die Handlung wird vor einem beauftragten oder ersuchten Richter oder vor dem Urkundsbeamten der Geschäftsstelle vorgenommen"
    r.commissionedJudgeOrClerkAct [exceptionSource]]

def Representation.lawyerSelfRepresentation (r : Representation) : Guard := .all [
  .fact "Ein zur Vertretung berechtigter Rechtsanwalt tritt für sich selbst auf" r.lawyerEntitledToRepresent [selfLawyerSource]]

def Representation.partyConducts (r : Representation) : Guard := .all [
  .check "Die Partei ist bezeichnet" !r.party.isEmpty,
  .fact "Eine Vertretung durch Rechtsanwälte ist nicht geboten" r.noLawyerRequirement [partyProcessSource]]

def Representation.lawyerAsAgent (r : Representation) : Guard := .all [
  .fact "Die Partei lässt sich durch einen Rechtsanwalt als Bevollmächtigten vertreten" r.hasLawyerAgent [lawyerAgentSource]]

def Representation.rejectUnauthorised (r : Representation) : Guard := .all [
  .fact "Der Bevollmächtigte ist nicht nach § 79 Abs. 2 vertretungsbefugt" r.agentNotEntitled [rejectAgentSource]]

def Representation.actsUntilRejection (r : Representation) : Guard := .all [
  .fact "Der nicht vertretungsbefugte Bevollmächtigte hat vor seiner Zurückweisung Prozesshandlungen vorgenommen oder Zustellungen entgegengenommen"
    r.agentActedBeforeRejection [actsUntilRejectionSource]]

def Representation.powerFiled (r : Representation) : Guard := .all [
  .fact "Die Vollmacht ist schriftlich zu den Gerichtsakten eingereicht" r.powerFiledInWriting [filedSource]]

def Representation.powerLater (r : Representation) : Guard := .all [
  .fact "Die Vollmacht kann nachgereicht werden und hierfür kann das Gericht eine Frist bestimmen" r.powerMayBeFiledLater [laterSource]]

def Representation.powerScope (r : Representation) : Guard := .all [
  .fact "Die Prozessvollmacht erstreckt sich auf alle den Rechtsstreit betreffenden Prozesshandlungen" r.powerCoversAllActs [scopeSource]]

def Representation.ancillaryCovered (r : Representation) : Guard := .all [
  .fact "Es geht um ein Verfahren zu Hauptintervention, Arrest oder einstweiliger Verfügung" r.ancillaryProceeding [ancillarySource],
  .fact "Die Prozessvollmacht wurde für den Hauptprozess erteilt" r.powerCoversAllActs [ancillarySource, scopeSource]]

def Representation.agentActsBind (r : Representation) : Guard := .all [
  .fact "Der Bevollmächtigte hat Prozesshandlungen vorgenommen" r.agentActsDone [bindingSource]]

def Representation.agentFaultEquals (r : Representation) : Guard := .all [
  .fact "Den Bevollmächtigten trifft ein Verschulden" r.agentAtFault [agentFaultSource]]

def Representation.powerSurvives (r : Representation) : Guard := .all [
  .fact "Die Vollmacht besteht trotz Todes, Veränderung der Prozessfähigkeit oder der gesetzlichen Vertretung fort" r.powerSurvivesChange [survivesSource]]

def Representation.opponentObjection (r : Representation) : Guard := .all [
  .fact "Der Gegner rügt den Mangel der Vollmacht" r.opponentObjectsToLack [objectionSource]]

def Representation.partyBoundByOralPower (r : Representation) : Guard := .all [
  .fact "Die Partei hat auch nur mündlich Vollmacht erteilt oder die Prozessführung ausdrücklich oder stillschweigend genehmigt" r.oralPowerOrApproval [oralPowerSource]]

def Representation.findings (r : Representation) : List (Branch String) := [
  ⟨"mandatory-lawyer", [hgLawyerSource], r.party, "Vertretung durch einen Rechtsanwalt ist geboten und erfolgt", r.mandatoryLawyer, none⟩,
  ⟨"mandatory-bgh", [bghLawyerSource], r.party, "Vertretung durch einen beim Bundesgerichtshof zugelassenen Rechtsanwalt", r.mandatoryAtBGH, none⟩,
  ⟨"lawyer-exception", [exceptionSource], r.party, "Anwaltszwang gilt für diese Handlung nicht", r.lawyerRequirementException, none⟩,
  ⟨"lawyer-self", [selfLawyerSource], r.party, "Der berechtigte Rechtsanwalt kann sich selbst vertreten", r.lawyerSelfRepresentation, none⟩,
  ⟨"party-conducts", [partyProcessSource], r.party, "Die Partei kann den Rechtsstreit selbst führen", r.partyConducts, none⟩,
  ⟨"lawyer-agent", [lawyerAgentSource], r.party, "Vertretung durch einen Rechtsanwalt als Bevollmächtigten", r.lawyerAsAgent, none⟩,
  ⟨"reject-agent", [rejectAgentSource], r.party, "Zurückweisung des nicht vertretungsbefugten Bevollmächtigten", r.rejectUnauthorised, none⟩,
  ⟨"acts-until-rejection", [actsUntilRejectionSource], r.party, "Handlungen und Zustellungen bis zur Zurückweisung sind wirksam", r.actsUntilRejection, none⟩,
  ⟨"power-filed", [filedSource], r.party, "Vollmacht schriftlich zu den Gerichtsakten eingereicht", r.powerFiled, none⟩,
  ⟨"power-later", [laterSource], r.party, "Nachreichung der Vollmacht, gegebenenfalls mit gerichtlich bestimmter Frist", r.powerLater, none⟩,
  ⟨"power-scope", [scopeSource], r.party, "Prozessvollmacht ermächtigt zu allen den Rechtsstreit betreffenden Prozesshandlungen", r.powerScope, none⟩,
  ⟨"ancillary-covered", [ancillarySource, scopeSource], r.party, "Vollmacht für das Nebenverfahren umfasst", r.ancillaryCovered, none⟩,
  ⟨"agent-acts-bind", [bindingSource], r.party, "Prozesshandlungen des Bevollmächtigten verpflichten die Partei", r.agentActsBind, none⟩,
  ⟨"agent-fault", [agentFaultSource], r.party, "Das Verschulden des Bevollmächtigten steht dem Verschulden der Partei gleich", r.agentFaultEquals, none⟩,
  ⟨"power-survives", [survivesSource], r.party, "Fortbestand der Prozessvollmacht trotz Veränderung", r.powerSurvives, none⟩,
  ⟨"opponent-objection", [objectionSource], r.party, "Rüge des Mangels der Vollmacht durch den Gegner", r.opponentObjection, none⟩,
  ⟨"oral-power-binding", [oralPowerSource], r.party, "Die Partei muss die Prozessführung gegen sich gelten lassen", r.partyBoundByOralPower, none⟩]

namespace Examples

def landgerichtCase : Representation := { party := "Anna Aktiv", atHigherCourtRequiringLawyer := .yes, representedByLawyer := .yes }
def bghCase : Representation := { landgerichtCase with party := "BGH Partei", atBGH := .yes, lawyerAdmittedAtBGH := .yes, representedByLawyer := .yes }
def commissionedCase : Representation := { landgerichtCase with party := "Clara Kommission", commissionedJudgeOrClerkAct := .yes }
def selfLawyerCase : Representation := { landgerichtCase with party := "Rechtsanwalt R.", lawyerEntitledToRepresent := .yes }
def partyProcessCase : Representation := { landgerichtCase with party := "Egon Eigens", noLawyerRequirement := .yes, hasLawyerAgent := .yes, atHigherCourtRequiringLawyer := .no }
def unauthorisedCase : Representation := { landgerichtCase with party := "Fritz Fremd", agentNotEntitled := .yes, agentActedBeforeRejection := .yes }
def powerFiledCase : Representation := { landgerichtCase with party := "Greta Schriftlich", powerFiledInWriting := .yes, powerMayBeFiledLater := .yes }
def scopeCase : Representation := { landgerichtCase with party := "Hans Umfang", powerCoversAllActs := .yes, ancillaryProceeding := .yes }
def bindingCase : Representation := { landgerichtCase with party := "Ida Bindung", agentActsDone := .yes, agentAtFault := .yes, powerSurvivesChange := .yes }
def lackCase : Representation := { landgerichtCase with party := "Johann Mangel", opponentObjectsToLack := .yes, oralPowerOrApproval := .yes }

theorem mandatoryLawyerChecked :
    landgerichtCase.mandatoryLawyer.established ∧ bghCase.mandatoryAtBGH.established ∧
    commissionedCase.lawyerRequirementException.established ∧ selfLawyerCase.lawyerSelfRepresentation.established ∧
    ({ bghCase with lawyerAdmittedAtBGH := .no } : Representation).mandatoryAtBGH.established = false := by
  decide

theorem partyProcessChecked :
    partyProcessCase.partyConducts.established ∧ partyProcessCase.lawyerAsAgent.established ∧
    unauthorisedCase.rejectUnauthorised.established ∧ unauthorisedCase.actsUntilRejection.established ∧
    powerFiledCase.powerFiled.established ∧ powerFiledCase.powerLater.established := by
  decide

theorem powerEffectChecked :
    scopeCase.powerScope.established ∧ scopeCase.ancillaryCovered.established ∧
    bindingCase.agentActsBind.established ∧ bindingCase.agentFaultEquals.established ∧
    bindingCase.powerSurvives.established ∧ lackCase.opponentObjection.established ∧
    lackCase.partyBoundByOralPower.established := by
  decide

private def demo (id description : String) (r : Representation) : PackageCase :=
  ⟨"zpo-" ++ id, description, r.findings, none, [], ["Gerichtszug und Vertretungsverhältnisse sind als Prämissen festgestellt."]⟩

def cases : List PackageCase := [
  demo "rep-landgericht" "Anwaltsprozess vor dem Landgericht." landgerichtCase,
  demo "rep-bgh" "Verfahren vor dem Bundesgerichtshof mit zugelassenem Rechtsanwalt." bghCase,
  demo "rep-commissioned" "Handlung vor beauftragtem Richter oder Urkundsbeamten." commissionedCase,
  demo "rep-self-lawyer" "Berechtigter Rechtsanwalt vertritt sich selbst." selfLawyerCase,
  demo "rep-party-process" "Parteiprozess ohne Anwaltszwang, zugleich anwaltlicher Bevollmächtigter." partyProcessCase,
  demo "rep-unauthorised" "Nicht vertretungsbefugter Bevollmächtigter vor Zurückweisung." unauthorisedCase,
  demo "rep-power-filed" "Schriftliche Vollmacht zu den Gerichtsakten." powerFiledCase,
  demo "rep-power-scope" "Umfang der Prozessvollmacht einschließlich Nebenverfahren." scopeCase,
  demo "rep-binding" "Wirkung und Fortbestand der Prozessvollmacht." bindingCase,
  demo "rep-lack" "Vollmachtmangel und mündliche Genehmigung." lackCase
]

end Examples

def package : Package := ⟨"authorised-representatives",
  "Prozessbevollmächtigte und Prozessvollmacht (§§ 78–89 ZPO)", Examples.cases⟩

end GermanLegalLean.ZPO.AuthorisedRepresentatives
