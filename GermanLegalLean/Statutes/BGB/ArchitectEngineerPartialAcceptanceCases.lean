import GermanLegalLean.Statutes.BGB.ArchitectEngineerPartialAcceptance
import GermanLegalLean.Statutes.BGB.ArchitectEngineerContractCases

namespace GermanLegalLean.BGB.ArchitectEngineerPartialAcceptanceCases

open ArchitectEngineerPartialAcceptance
open ArchitectEngineerContractCases (project ref review april)
open WorkAcceptance (Scope ActualAcceptance)
open WorkContracts (WorkRef Review caseFor finding)
open Std.Time

def contractor (recordId company work : String) : Review :=
  ⟨⟨recordId,company,ref.customer,work⟩,review.asOf,.occurred (april 4),.yes,.yes,.yes⟩

def siteExecution (r : Review) (day : Day.Ordinal) : ExecutionAcceptance :=
  let scope : Scope := ⟨r,.whole,.unknown⟩
  let actual : ActualAcceptance := ⟨scope.key,r.ref.id ++ " : Schlussabnahme",r.ref.customer,.occurred (april day),.yes⟩
  ⟨project.site.id,scope,.found (some (.actual actual)),.yes,.unknown⟩

def main : ExecutionAcceptance := siteExecution (contractor "Bauvertrag R12" "Rohbau Sol" "Rohbau") 22
def finish : ExecutionAcceptance := siteExecution (contractor "Ausbauvertrag X9" "Ausbau Blume" "Ausbau") 26
def allContracts : Roster := ⟨ref,project.site.id,[main,finish],.yes⟩
def foreign : ExecutionAcceptance :=
  let initial := contractor "Fremder Bauvertrag X8" "Ausbau Blume" "Ausbau am gleichen Standort"
  siteExecution {initial with ref.customer := "Besteller anderes Ausbauvorhaben"} 26
def withForeign (relevance : Evidence) : Roster := {allContracts with executions :=
  [main,{foreign with legallyRelevantForThisPlannerCustomerDespiteDifferentConstructionCustomer := relevance}]}
def earlier : PlanService := ⟨ref,project.site.id,"Überwachung Entwässerung",.occurred (april 19),.yes⟩
def later : PlanService := ⟨ref,project.site.id,"Nachlaufende Objektbetreuung",.occurred (april 27),.yes⟩
def between : PlanService := {earlier with rendered := .occurred (april 24)}
def missingAcceptance : Roster := {allContracts with executions := [main,{finish with record := .found none}]}
def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxHeartbeats 8000000

theorem the_latest_relevant_construction_acceptance_controls_which_rendered_services_are_included :
    ((allContracts.lastAcceptanceTime project).map (·.day)) = some (april 26).day ∧
    (({allContracts with executions := [finish,main]}.lastAcceptanceTime project).map AvoidanceGrounds.Moment.day) =
      some (april 26).day ∧
    (earlier.included allContracts project).established ∧
    ({earlier with rendered := .occurred (april 26)}.included allContracts project).established ∧
    (later.included allContracts project).established false ∧
    (earlier.included missingAcceptance project).established false ∧
    openIssue (earlier.included {allContracts with coversEveryConstructionContractWithRelevantFinalAcceptance := .unknown} project) ∧
    openIssue (earlier.included {allContracts with coversEveryConstructionContractWithRelevantFinalAcceptance := .no} project) ∧
    openIssue (earlier.included {allContracts with executions := [],coversEveryConstructionContractWithRelevantFinalAcceptance := .unknown}
      project) ∧
    openIssue (earlier.included {allContracts with executions := [main,{finish with record := .unknown}]} project) :=
  by decide

theorem acceptance_for_different_customer_changes_cutoff_only_with_confirmed_legal_connection :
    ((withForeign .no).lastAcceptanceTime project).map (·.day) = some (april 22).day ∧
    (earlier.included (withForeign .no) project).established ∧
    (between.included (withForeign .no) project).established false ∧
    ((withForeign .yes).lastAcceptanceTime project).map (·.day) = some (april 26).day ∧
    (between.included (withForeign .yes) project).established ∧
    openIssue (between.included (withForeign .unknown) project) :=
  by decide

private def render (id description : String) (r : Roster) (s : PlanService) : PackageCase :=
  let event := (r.lastAcceptanceTime project).bind AvoidanceGrounds.Moment.tick?
  caseFor id description review [
    {finding review "last-acceptance-of-construction-proven" [partialSource]
      "Die letzte einschlägige Abnahme der bauausführenden Unternehmer bestimmt den Stichtag."
      (r.allAccepted project) with eventAt := event},
    {finding review "may-demand-partial-acceptance-of-this-planning-service" [partialSource]
      s!"Der Planer kann für die bis dahin erbrachte Leistung {s.id} eine Teilabnahme verlangen."
      (s.included r project) with eventAt := if (s.included r project).established then event else none}]

def cases : List PackageCase := [
  render "650s-LETZTE-ABNAHME-ZWEI-BAUUNTERNEHMER" "Rohbau und Ausbau sind wirksam abgenommen. Der Ausbau ist das zuletzt abgenommene Werk."
    allContracts earlier,
  render "650s-LEISTUNG-AM-STICHTAG" "Die Planerleistung wird bis zum selben belegten Abnahmezeitpunkt erbracht."
    allContracts {earlier with rendered := .occurred (april 26)},
  render "650s-SPAETERE-PLANERLEISTUNG" "Die Objektbetreuung erfolgte nach der letzten Abnahme der bauausführenden Unternehmer."
    allContracts later,
  render "650s-ZWEITE-ABNAHME-FEHLT" "Der Rohbau ist abgenommen. Die letzte Leistung des Ausbauunternehmers ist ausdrücklich noch nicht abgenommen."
    missingAcceptance earlier,
  render "650s-FREMDER-BESTELLER" "Die spätere Abnahme am selben Standort gehört nach vollständiger Prüfung zu einem nicht verbundenen Vertrag."
    (withForeign .no) between,
  render "650s-RECHTSBEZUG-FREMDER-AUSBAUVERTRAG" "Die Abnahme aus dem anderen Vertrag zählt aufgrund eines ausdrücklich festgestellten Rechtsbezugs für diesen Besteller."
    (withForeign .yes) between,
  render "650s-RECHTSBEZUG-OFFEN" "Ob die spätere Abnahme des fremden Bestellers für diese Planung zählt, bleibt offen."
    (withForeign .unknown) between,
  render "650s-BAUUNTERNEHMER-BESTAND-OFFEN" "Ob alle für die Abnahme maßgeblichen Bauunternehmer erfasst sind, bleibt offen."
    {allContracts with coversEveryConstructionContractWithRelevantFinalAcceptance := .unknown} earlier]

def package : Package := ⟨"architect-engineer-partial-acceptance","Teilabnahme von Planerleistungen nach § 650s BGB",cases⟩

end GermanLegalLean.BGB.ArchitectEngineerPartialAcceptanceCases
