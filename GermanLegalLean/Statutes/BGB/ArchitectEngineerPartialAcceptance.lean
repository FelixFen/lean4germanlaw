import GermanLegalLean.Statutes.BGB.ArchitectEngineerContracts
import GermanLegalLean.Statutes.BGB.WorkAcceptance

namespace GermanLegalLean.BGB.ArchitectEngineerPartialAcceptance

open ArchitectEngineerContracts (Project)
open AvoidanceGrounds (Moment Observation)
open Obligations (Datum)
open WorkAcceptance (Acceptance Scope)
open WorkContracts (WorkRef fact gap)

abbrev partialSource := "bgb.650s.1.claim-for-partial-acceptance-after-last-executing-contractor-acceptance"

structure ExecutionAcceptance where
  target : String
  relevantConstructionScope : Scope
  record : Datum (Option Acceptance)
  determinesLastPerformanceUnderThisConstructionContract : Evidence := .unknown
  legallyRelevantForThisPlannerCustomerDespiteDifferentConstructionCustomer : Evidence := .unknown
  deriving Repr

def ExecutionAcceptance.relatedToCustomer (a : ExecutionAcceptance) (p : Project) : Guard :=
  if a.relevantConstructionScope.context.ref.customer == p.review.ref.customer then
    .check "Bauausführung und Planungsvertrag haben denselben Besteller" true
  else
    fact partialSource "Die Abnahme im fremden Ausführungsvertrag zählt nach eigens belegtem Rechtsbezug für diesen Besteller"
      a.legallyRelevantForThisPlannerCustomerDespiteDifferentConstructionCustomer

def ExecutionAcceptance.established (a : ExecutionAcceptance) (p : Project) : Guard := .all [
  .check "Bauausführung gehört zum selben Vorhaben und zu einem vom Planungsvertrag verschiedenen Vertrag"
    (a.target == p.site.id && a.relevantConstructionScope.context.ref.id != p.review.ref.id),
  a.relatedToCustomer p,
  .check "Abnahmebefund ist bis zum Bewertungszeitpunkt erhoben"
    (a.relevantConstructionScope.context.asOf.noLaterThan p.review.asOf),
  fact partialSource "Der Befund betrifft die bauausführenden Leistungen dieses Unternehmers und deren letzte maßgebliche Abnahme"
    a.determinesLastPerformanceUnderThisConstructionContract,
  a.record.checked "Abnahme der letzten einschlägigen Leistung dieses bauausführenden Unternehmers" [partialSource] fun proof =>
    match proof with
    | some accepted => accepted.checked a.relevantConstructionScope partialSource
    | none => fact partialSource "Abnahme der letzten Leistung dieses bauausführenden Unternehmers ist erfolgt" .no]

def ExecutionAcceptance.at? (a : ExecutionAcceptance) : Option Moment := do
  let recorded ← a.record.value?
  let accepted ← recorded
  accepted.at?

structure Roster where
  designContract : WorkRef
  site : String
  executions : List ExecutionAcceptance
  coversEveryConstructionContractWithRelevantFinalAcceptance : Evidence := .unknown
  deriving Repr

def Roster.allAccepted (r : Roster) (p : Project) : Guard := .all [
  p.applies,
  .check "Abnahmeliste ist gerade diesem Planungsvertrag und diesem Vorhaben zugeordnet"
    (r.designContract == p.review.ref && r.site == p.site.id),
  fact partialSource "Liste erfasst die letzten einschlägigen Leistungen aller an diesem Vorhaben bauausführenden Unternehmer"
    (if r.coversEveryConstructionContractWithRelevantFinalAcceptance == .no then .unknown
      else r.coversEveryConstructionContractWithRelevantFinalAcceptance),
  (if r.executions.isEmpty then
    fact partialSource "Mindestens eine einschlägige bauausführende Abnahme ist belegt"
      (absentEvidence r.coversEveryConstructionContractWithRelevantFinalAcceptance)
   else if (r.executions.map (·.relevantConstructionScope.context.ref.id)).Nodup then .top
   else fact partialSource "Die Abnahmeliste wiederholt einen Ausführungsvertrag" .disputed),
  .any (r.executions.map (·.relatedToCustomer p) ++ [
    fact partialSource "Eine weitere für den Besteller einschlägige Abnahme ist belegt"
      (absentEvidence r.coversEveryConstructionContractWithRelevantFinalAcceptance)]),
  .all (r.executions.map fun e => .any [.deny (e.relatedToCustomer p),e.established p])]

def Roster.lastAcceptanceTime (r : Roster) (p : Project) : Option Moment :=
  if !(r.allAccepted p).established then none else do
    let first :: rest := r.executions.filter (fun e => (e.relatedToCustomer p).established) | none
    let initial ← first.at?
    rest.foldlM (fun current e => e.at?.map (fun next => if current.noLaterThan next then next else current)) initial

structure PlanService where
  contract : WorkRef
  site : String
  id : String
  rendered : Observation
  contractedServicePerformedByPlanner : Evidence := .unknown
  deriving Repr

def PlanService.included (s : PlanService) (r : Roster) (p : Project) : Guard := .all [
  r.allAccepted p,
  .check "Teilabnahmegegenstand ist eine bezeichnete Leistung desselben Planers und Projekts"
    (s.contract == p.review.ref && s.site == p.site.id && !s.id.isEmpty),
  s.rendered.seen p.review.asOf "Die bezeichnete Planungs- oder Überwachungsleistung ist erbracht" [partialSource],
  p.review.onOrAfterConclusion s.rendered partialSource,
  fact partialSource "Der Unternehmer hat die bezeichnete Leistung aus diesem Planungsvertrag tatsächlich erbracht"
    s.contractedServicePerformedByPlanner,
  match r.lastAcceptanceTime p,s.rendered.when? with
  | some boundary,some performed =>
    .check s!"Planerleistung ist bis zur letzten Abnahme des Bauunternehmers am {boundary.display} erbracht"
      (performed.noLaterThan boundary)
  | _,_ => gap partialSource "Zeit von Planerleistung und letzter Abnahme der Bauausführung sind verbunden"]

end GermanLegalLean.BGB.ArchitectEngineerPartialAcceptance
