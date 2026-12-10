import GermanLegalLean.Statutes.BGB.ArchitectEngineerContracts

namespace GermanLegalLean.BGB.ArchitectEngineerApplicableLaw

open ArchitectEngineerContracts (Project)
open AvoidanceGrounds (Observation)
open Obligations (Datum)
open WorkContracts (WorkRef fact gap)

abbrev generalSource := "bgb.650q.1.1.corresponding-work-law-and-specified-construction-provisions"
abbrev hoaiSource := "bgb.650q.2.1.applicable-hoai-rate-rules-for-covered-services"
abbrev fallbackSource := "bgb.650q.2.2.section-650c-for-other-services"
abbrev pinnedHOAI := "hoai-gii-xml-20260506-175753"

def chapterOne : List String :=
  ["631","632","632a","633","634","634a","635","636","637","638","639","640","641","642","643",
    "644","645","646","647","647a","648","648a","649","650"]

inductive Provision where
  | generalWorkRule (paragraph : String)
  | constructionChange | constructionMortgage | contractorSecurity | conditionReport | terminationForm
  | elsewhere (paragraph : String)
  | unknown | disputed
  deriving Repr

def Provision.number : Provision → String
  | .generalWorkRule n | .elsewhere n => n
  | .constructionChange => "650b"
  | .constructionMortgage => "650e"
  | .contractorSecurity => "650f"
  | .conditionReport => "650g"
  | .terminationForm => "650h"
  | .unknown => "offene Fundstelle"
  | .disputed => "streitige Fundstelle"

def Provision.listed (p : Provision) : Guard :=
  match p with
  | .unknown => gap generalSource "Verwiesene Vorschrift ist bestimmt"
  | .disputed => fact generalSource "Verwiesene Vorschrift ist streitig" .disputed
  | _ => .check s!"§ {p.number} gehört zum Kapitel 1 oder den in § 650q Abs. 1 genannten Einzelvorschriften"
      (chapterOne.contains p.number || ["650b","650e","650f","650g","650h"].contains p.number)

inductive SpecialRuleReview where
  | fullyReviewed (noSpecialDisplacingRule : Evidence)
  | overlapping (paragraph : String) (coversTheQuestionDifferently : Evidence)
      (otherDisplacingSpecialRulesExcluded : Evidence)
  | unknown | disputed
  deriving Repr

def SpecialRuleReview.displaces (s : SpecialRuleReview) : Guard :=
  match s with
  | .fullyReviewed noOverride =>
    fact generalSource "Eine speziellere Regel des Untertitels 2 verdrängt die bezeichnete Verweisung" (absentEvidence noOverride)
  | .overlapping paragraph coverage otherExcluded =>
    if !["650p","650q","650r","650s","650t"].contains paragraph then
      gap generalSource "Die vorrangig geprüfte Vorschrift gehört zu diesem Untertitel"
    else .any [
      fact generalSource s!"§ {paragraph} regelt gerade die geprüfte Frage für den Planungsvertrag abweichend" coverage,
      fact generalSource "Eine weitere abweichende Regel dieses Untertitels greift ein" (absentEvidence otherExcluded)]
  | .unknown => gap generalSource "Abweichende Regel des Untertitels 2 für diese Rechtsfrage"
  | .disputed => fact generalSource "Eine abweichende Regel des Untertitels 2 ist streitig" .disputed

structure Correspondence where
  contract : WorkRef
  target : String
  provision : Provision
  question : String
  specialRule : SpecialRuleReview
  circumstancesPermitCorrespondingApplication : Evidence := .unknown
  deriving Repr

def Correspondence.applies (r : Correspondence) (p : Project) : Guard := .all [
  p.applies,
  .check "Verweisung wird für eine konkret bezeichnete Frage dieses Planungsvertrags beurteilt"
    (r.contract == p.review.ref && r.target == p.site.id && !r.question.isEmpty),
  r.provision.listed,
  .deny r.specialRule.displaces,
  fact generalSource "Die auf den Planungsvertrag bezogene entsprechende Anwendung ist für diese Frage rechtlich beurteilbar"
    r.circumstancesPermitCorrespondingApplication]

/-- A corresponding § 650b(2) decision for a planning contract, where the ordinary
    construction-contract evaluator cannot require a contract under § 650a. -/
structure OrderFinding where
  contract : WorkRef
  site : String
  id : String
  effectiveAt : Observation
  dulyOrderedUnderCorrespondingSection650bTwo : Evidence := .unknown
  deriving Repr

def OrderFinding.valid (o : OrderFinding) (p : Project) : Guard := .all [
  p.applies,
  .check "Geprüfte Anordnung ist demselben Planungsvertrag mit demselben Vorhaben zugeordnet"
    (o.contract == p.review.ref && o.site == p.site.id && !o.id.isEmpty),
  o.effectiveAt.seen p.review.asOf "Wirksamwerden der Änderungsanordnung" [hoaiSource,fallbackSource],
  p.review.onOrAfterConclusion o.effectiveAt hoaiSource,
  .fact "Die einseitige Anordnung ist nach § 650b Abs. 2 in entsprechender Anwendung rechtlich wirksam"
    o.dulyOrderedUnderCorrespondingSection650bTwo
    [hoaiSource,fallbackSource,"bgb.650b.2.1.text-form-order-after-thirty-days-without-agreement"]]

inductive AffectedDirection where
  | additionallyDue | ceasesToBeDue
  deriving Repr

structure AffectedService where
  contract : WorkRef
  site : String
  order : String
  position : String
  direction : AffectedDirection
  followsFromThisOrder : Evidence := .unknown
  deriving Repr

def AffectedService.bound (s : AffectedService) (o : OrderFinding) (p : Project) : Guard := .all [
  o.valid p,
  .check "Hinzugekommene oder entfallene Leistung ist derselben Anordnung, demselben Vertrag und Bauvorhaben zugeordnet"
    (s.contract == o.contract && s.site == o.site && s.order == o.id && !s.position.isEmpty),
  .fact (match s.direction with
    | .additionallyDue => "Die Leistung ist gerade infolge dieser Anordnung zu erbringen"
    | .ceasesToBeDue => "Die Leistung entfällt gerade infolge dieser Anordnung")
    s.followsFromThisOrder [hoaiSource,fallbackSource]]

structure HOAIAssessment where
  contract : WorkRef
  site : String
  order : String
  position : String
  version : Datum String
  versionAppliesToThisOrderAndService : Evidence := .unknown
  coveredByHOAI : Evidence := .unknown
  deriving Repr

def HOAIAssessment.linked (h : HOAIAssessment) (s : AffectedService) : Guard := .all [
  .check "HOAI-Fassung und Leistungsbild werden für dieselbe Vergütungsposition beurteilt"
    (h.contract == s.contract && h.site == s.site && h.order == s.order && h.position == s.position),
  h.version.checked "Jeweils geltende HOAI-Fassung ist ermittelt" [hoaiSource,fallbackSource] fun id =>
    if id == pinnedHOAI then .top else gap hoaiSource "Die eingegebene HOAI-Fassung ist für die Prüfung archiviert",
  .fact "Die ermittelte HOAI-Fassung ist auf die betreffende Leistung und Anordnung zeitlich anwendbar"
    h.versionAppliesToThisOrderAndService [hoaiSource,fallbackSource]]

def HOAIAssessment.coverage (h : HOAIAssessment) : Guard :=
  .fact "Diese hinzukommende oder entfallende Leistung fällt in dieser Fassung unter die HOAI"
    h.coveredByHOAI [hoaiSource,fallbackSource]

def hoaiGoverns (s : AffectedService) (h : HOAIAssessment) (o : OrderFinding) (p : Project) : Guard :=
  .all [s.bound o p,h.linked s,h.coverage]

def section650cGoverns (s : AffectedService) (h : HOAIAssessment) (o : OrderFinding) (p : Project) : Guard :=
  .all [s.bound o p,h.linked s,.deny h.coverage]

end GermanLegalLean.BGB.ArchitectEngineerApplicableLaw
