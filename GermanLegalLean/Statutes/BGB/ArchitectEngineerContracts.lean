import GermanLegalLean.Statutes.BGB.ConstructionContractScope
import GermanLegalLean.Statutes.BGB.ServiceContractDuration

namespace GermanLegalLean.BGB.ArchitectEngineerContracts

open AvoidanceGrounds (Moment Observation)
open ConstructionContractScope (Site)
open WorkContracts (Review WorkRef fact gap)

abbrev performanceSource := "bgb.650p.1.1.stage-dependent-performance-for-agreed-goals"
abbrev foundationSource := "bgb.650p.2.1.planning-foundation-for-unagreed-essential-goals"
abbrev submissionSource := "bgb.650p.2.2.present-foundation-and-cost-estimate-for-approval"

inductive Role where
  | architect | engineer | other | unknown | disputed
  deriving Repr

structure Project where
  review : Review
  site : Site
  role : Role
  contractCoversPlanningOrSupervisionForThisSite : Evidence := .unknown
  deriving Repr

def Project.applies (p : Project) : Guard := .all [
  p.review.scope performanceSource,p.site.mainKindGuard true performanceSource,
  (match p.role with
   | .architect | .engineer => .top
   | .other => fact performanceSource "Der Vertrag ist für das Vorhaben als Architekten- oder Ingenieurvertrag eingeordnet" .no
   | .unknown => gap performanceSource "Vertragstypische Planungs- oder Überwachungsleistungen sind eingeordnet"
   | .disputed => fact performanceSource "Einordnung des konkreten Vertrags ist streitig" .disputed),
  fact performanceSource "Der konkrete vertragliche Gegenstand ist die Planung oder Überwachung für dieses Bauwerk oder diese Außenanlage"
    p.contractCoversPlanningOrSupervisionForThisSite]

inductive GoalKind where
  | planning | supervision
  deriving Repr

structure Goal where
  contract : WorkRef
  target : String
  id : String
  kind : GoalKind
  agreement : Observation
  agreedByBothForThisProject : Evidence := .unknown
  deriving Repr

def Goal.applies (g : Goal) (p : Project) : Guard := .all [
  p.applies,
  .check "Ziel ist dem Vertrag und Vorhaben zugeordnet" (g.contract == p.review.ref && g.target == p.site.id && !g.id.isEmpty),
  g.agreement.seen p.review.asOf
    (match g.kind with | .planning => "Vereinbarung des Planungsziels" | .supervision => "Vereinbarung des Überwachungsziels")
    [performanceSource],
  fact performanceSource "Die Parteien haben gerade dieses Ziel für dieses Vorhaben vereinbart"
    g.agreedByBothForThisProject]

structure Requirement where
  contract : WorkRef
  target : String
  goal : String
  activity : String
  assessedAt : Moment
  planningStage : String
  constructionStage : String
  stagesAccurateAtAssessment : Evidence := .unknown
  necessaryForTheSpecifiedGoal : Evidence := .unknown
  deriving Repr

def Requirement.owed (r : Requirement) (g : Goal) (p : Project) : Guard := .all [
  g.applies p,
  .check "Leistungsbedarf ist demselben Ziel, Vertrag und Vorhaben zugeordnet"
    (r.contract == p.review.ref && r.target == p.site.id && r.goal == g.id && !r.activity.isEmpty),
  .check "Feststellung betrifft den für die Rechtsfrage geprüften Planungs- und Ausführungsstand"
    (r.assessedAt.noLaterThan p.review.asOf && p.review.asOf.noLaterThan r.assessedAt),
  fact performanceSource "Planungs- und Ausführungsstand sind konkret bezeichnet"
    (if r.planningStage.isEmpty || r.constructionStage.isEmpty then .unknown else .yes),
  fact performanceSource "Die bezeichneten Planungs- und Ausführungsstände treffen zum Prüfzeitpunkt zu" r.stagesAccurateAtAssessment,
  fact performanceSource "Gerade die geprüfte Leistung ist beim jeweiligen Stand zur Erreichung des bezeichneten vereinbarten Ziels erforderlich"
    r.necessaryForTheSpecifiedGoal]

structure EssentialGoal where
  id : String
  kind : GoalKind
  essentialToThisProject : Evidence := .unknown
  agreementAtAssessment : Evidence := .unknown
  deriving Repr

def EssentialGoal.stillOpen (g : EssentialGoal) : Guard := .all [
  .check "Inhalt des wesentlichen Ziels ist bezeichnet" !g.id.isEmpty,
  fact foundationSource (match g.kind with
    | .planning => "Das Planungsziel ist für das bezeichnete Vorhaben wesentlich"
    | .supervision => "Das Überwachungsziel ist für das bezeichnete Vorhaben wesentlich") g.essentialToThisProject,
  .deny (fact foundationSource "Die Parteien haben dieses Ziel zu diesem Zeitpunkt bereits vereinbart" g.agreementAtAssessment)]

structure Preliminary where
  contract : WorkRef
  target : String
  assessed : Observation
  goals : List EssentialGoal
  allEssentialGoalsConsidered : Evidence := .unknown
  deriving Repr

def Preliminary.required (n : Preliminary) (p : Project) : Guard := .all [
  p.applies,
  .check "Zielermittlung ist dem bezeichneten Vertrag und Vorhaben zugeordnet" (n.contract == p.review.ref && n.target == p.site.id),
  n.assessed.seen p.review.asOf "Stand der Zielvereinbarung ist begutachtet" [foundationSource],
  p.review.onOrAfterConclusion n.assessed foundationSource,
  .check "Die geprüften Ziele haben eindeutige Identitäten" (n.goals.map (·.id)).Nodup,
  .any (n.goals.map EssentialGoal.stillOpen ++ [
    fact foundationSource "Weitere bislang nicht vereinbarte wesentliche Ziele kommen in Betracht"
      (absentEvidence n.allEssentialGoalsConsidered)])]

def Preliminary.presentationOwed (n : Preliminary) (p : Project) : Guard := n.required p

structure Presentation where
  contract : WorkRef
  target : String
  id : String
  sender : String
  recipient : String
  foundation : String
  costEstimate : String
  provided : Observation
  goalIds : List String
  accuratelyCoversOutstandingGoals : Evidence := .unknown
  legallyQualifyingCostEstimate : Evidence := .unknown
  submittedTogetherForOwnersApproval : Evidence := .unknown
  deriving Repr

def Presentation.qualified (b : Presentation) (n : Preliminary) (p : Project) : Guard := .all [
  n.presentationOwed p,
  .check "Vorlage betrifft genau dieses Vorhaben und genau diese Vertragsparteien"
    (b.contract == p.review.ref && b.target == p.site.id && p.review.ref.customer == b.recipient &&
      p.review.ref.contractor == b.sender && !b.id.isEmpty),
  .check "Planungsgrundlage und Kosteneinschätzung sind gesondert identifiziert"
    (!b.foundation.isEmpty && !b.costEstimate.isEmpty),
  b.provided.seen p.review.asOf "Beide Unterlagen sind dem Besteller für die Zustimmung vorgelegt" [submissionSource],
  ServiceContractDuration.dates n.assessed b.provided Moment.noLaterThan submissionSource
    "Die Vorlage bezieht sich auf die vorausgegangene Zielermittlung",
  .check "Die Planungsgrundlage erfasst die konkret geprüften noch offenen wesentlichen Ziele"
    (b.goalIds.Nodup && n.goals.all (fun g => !(g.stillOpen.established) || b.goalIds.contains g.id)),
  fact submissionSource "Die Planungsgrundlage erfasst die noch offenen wesentlichen Ziele inhaltlich zutreffend"
    b.accuratelyCoversOutstandingGoals,
  fact submissionSource "Die Kosteneinschätzung ist für dieses konkrete Vorhaben rechtlich genügend"
    b.legallyQualifyingCostEstimate,
  fact submissionSource "Planungsgrundlage und Kosteneinschätzung werden zusammen zur Zustimmung vorgelegt"
    b.submittedTogetherForOwnersApproval]

end GermanLegalLean.BGB.ArchitectEngineerContracts
