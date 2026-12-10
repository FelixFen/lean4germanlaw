import GermanLegalLean.Statutes.BGB.ConsumerConstructionDocuments

namespace GermanLegalLean.BGB.ConsumerConstructionDocumentCases

open ConsumerConstructionDocuments
open Obligations (Datum)
open PerformanceBreach (Occurrence)

def context : ConstructionContext := ⟨
  ⟨"Verbraucherbauvertrag B83","Mara","Bauunternehmen Aue",100,.yes,.yes,.given .yes,.given .yes,.yes⟩,
  260,⟨"Neubau N15",.main .buildingOrStructure,.yes⟩,"Vollständiger Neubau",.newBuilding .yes,.yes,.workOnly⟩
def event (id : String) (time : Tick) : Occurrence := ⟨id,time,.yes⟩
def access : Part := ⟨context.contract.id,context.project.id,"Tragwerksleistung","Nachweis P3","Treppenschacht"⟩
def roof : Part := {access with portion := "Dachanschluss"}
def authority (p : Part) (phase : Phase) : Reason := .authority ⟨p,phase,"Bauaufsicht","Vorschriften zur Standsicherheit",.yes⟩
def completedPlanning : PlanningAllocation :=
  .submitted access (event "Vorgabe P5" 89) (.commissioned "Statikbüro St" .yes) .yes .yes .yes
def preAccess : Duty := ⟨access,.preparation,authority access .preparation,completedPlanning,.yes,.found 150⟩
def preRoof : Duty := ⟨roof,.preparation,authority roof .preparation,.notCovered .yes,.yes,.found 150⟩
def roofTiming : Timing := .beforeExecution roof (.found 165) (.found 150) .yes
def finished : Duty := ⟨roof,.completion,authority roof .completion,.unknown,.yes,.unknown⟩
def completionTiming : Timing := .atCompletion context.contract.id context.project.id (event "Fertigstellung F9" 240) .yes
def beforeStart : Fulfilment := ⟨roof,context.contract.business,context.contract.customer,
  event "Plan fertig" 142,event "Plannachweis übergeben" 150,.yes⟩
def finalDocuments : Fulfilment := {beforeStart with
  created := event "Ausführungsnachweis fertig" 234
  received := event "Ausführungsnachweis übergeben" 240}
def financier (p : Part) (phase : Phase) : ThirdPartyNeeds := ⟨p,phase,"Kreditgeber K26","Finanzierungsbedingung F41",
  event "Nachweisforderung der Bank" 94,event "Werbung des Unternehmers" 71,.yes,.yes,.yes⟩
def financedPreparation : Duty := {preRoof with reason := .thirdParty (financier roof .preparation)}
def financedCompletion : Duty := {finished with reason := .thirdParty (financier roof .completion)}
def noExpectation (p : Phase) : Reason :=
  let need := financier roof p
  .thirdParty {need with contractorArousedLegitimateExpectationForThisCondition := .no}
def demandUnclear : Reason :=
  let need := financier roof .preparation
  .thirdParty {need with demandedProofOfThisCondition := .unknown}
def partlyIrrelevantPlanning : PlanningAllocation :=
  .submitted roof (event "Andere Vorgabe P6" 90) (.consumer context.contract.customer) .yes .no .unknown
def latePlanning : PlanningAllocation :=
  .submitted roof (event "Verbrauchervorgabe erst nach Ablauf der rechtzeitigen Vorlaufphase" 151)
    (.consumer context.contract.customer) .yes .yes .yes
def latePlanningDuty : Duty := {preRoof with planning := latePlanning}
def repeatedHandoverEvent : Fulfilment := {beforeStart with received.name := beforeStart.created.name}
def inconsistentFinancierRequest : Reason :=
  let need := financier roof .preparation
  .thirdParty {need with expectation.name := need.demand.name}
def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxHeartbeats 7000000

theorem partial_consumer_planning_exempts_only_the_allocated_part_and_not_final_documents :
    (preAccess.exempted context).established ∧ (preAccess.owed context).established false ∧
    (preRoof.owed context).established ∧
    openIssue ({preRoof with planning := completedPlanning}.owed context) ∧
    (preAccess.inScope context).established ∧
    ({finished with planning := completedPlanning}.owed context).established ∧
    openIssue ({preRoof with planning := .notCovered .no}.owed context) ∧
    openIssue ({preRoof with planning := partlyIrrelevantPlanning}.owed context) := by decide

theorem final_document_obligation_is_independent_of_the_preliminary_planning_allocation
    (d : Duty) (p : PlanningAllocation) (c : ConstructionContext) (finalPhase : d.phase = Phase.completion) :
    ({d with planning := p}.owed c).Holds true ↔ (d.owed c).Holds true := by
  simp [Duty.owed,Duty.inScope,finalPhase]

theorem late_criteria_cannot_displace_an_earlier_obligation_and_inconsistent_event_ids_remain_open :
    (latePlanningDuty.owed context).established ∧
    (latePlanningDuty.exempted context).established false ∧
    (beforeStart.onTime latePlanningDuty roofTiming context).established ∧
    openIssue (beforeStart.onTime {latePlanningDuty with latestTimelyMomentForPlanningCriteria := .found 149}
      roofTiming context) ∧
    openIssue (repeatedHandoverEvent.onTime preRoof roofTiming context) ∧
    openIssue ({financedPreparation with reason := inconsistentFinancierRequest}.owed context) := by decide

theorem planning_and_final_documents_have_different_temporal_boundaries :
    (preRoof.owed {context with asOf := 120}).established ∧
    roofTiming.latest preRoof context = some 150 ∧
    (beforeStart.onTime preRoof roofTiming context).established ∧
    ({beforeStart with received := event "Zu spät" 151}.onTime preRoof roofTiming context).established false ∧
    openIssue (beforeStart.onTime preRoof (.beforeExecution roof (.found 165) .unknown .unknown) context) ∧
    (finished.owed context).established ∧
    completionTiming.latest finished context = some 240 ∧
    (finalDocuments.onTime finished completionTiming context).established ∧
    ({finalDocuments with received := event "Zu spät" 241}.onTime finished completionTiming context).established false ∧
    completionTiming.latest finished {context with asOf := 235} = none := by decide

theorem financial_conditions_require_the_third_party_demand_and_the_linked_legitimate_expectation :
    (financedPreparation.owed context).established ∧
    (financedCompletion.owed context).established ∧
    (finalDocuments.onTime financedCompletion completionTiming context).established ∧
    ({financedCompletion with reason := noExpectation .completion}.owed context).established false ∧
    openIssue ({financedPreparation with reason := demandUnclear}.owed context) ∧
    ({preAccess with reason := .thirdParty (financier access .preparation)}.exempted context).established := by decide

private def result (d : Duty) (id : String) (source outcome : String) (guard : Guard) (atTime : Option Tick := none) :
    Branch String :=
  ⟨id,[source],d.part.contract ++ " · " ++ d.part.document ++ " · " ++ d.part.portion,outcome,guard,atTime⟩

private def render (id description : String) (d : Duty) (t : Timing) (f : Fulfilment) : PackageCase :=
  let source := d.phase.source
  let source := match d.reason with | .thirdParty _ => thirdSource | _ => source
  {id,description,asOf := some context.asOf,findings := [
    result d "need-for-this-document-portion" source "Der bezeichnete Inhalt wird für den einschlägigen Nachweis benötigt."
      (d.inScope context),
    result d "exception-for-consumer-provided-planning" exemptionSource
      "Die gesetzliche Ausnahme betrifft den zugeordneten Teil der Planungsunterlagen." (d.exempted context),
    result d "produce-and-supply-evidence" source
      "Der Unternehmer muss den bezeichneten Inhalt erstellen und dem Verbraucher herausgeben."
      (d.owed context),
    result d "evidence-provided-on-time" source
      "Erstellung und Herausgabe für diesen Inhalt sind zum Prüfzeitpunkt rechtzeitig erfolgt."
      (f.onTime d t context) (if (f.onTime d t context).established then some f.received.atTime else none)]}

def cases : List PackageCase := [
  render "650n-PLAN-NACHWEIS-VOR-BEGINN" "Der Verbraucher benötigt den betreffenden Inhalt für die Bauaufsicht. Die rechtzeitig erstellte Planung wird übergeben."
    preRoof roofTiming beforeStart,
  render "650n-PLAN-NUR-TEILWEISE-VORGEGEBEN" "Nur der Treppenschacht ist durch wesentliche Planungsvorgaben des Verbraucherplaners abgedeckt."
    preAccess .unknown beforeStart,
  render "650n-ANDERER-PLANUNGSANTEIL-OFFEN" "Die Akte belegt einen Verbraucherplan für den Treppenschacht. Die Zuordnung zum Dachanschluss bleibt offen."
    {preRoof with planning := completedPlanning} roofTiming beforeStart,
  render "650n-VORHERIGE-UEBERGABE-VERSPAETET" "Die vorherige Planung wird noch vor Baubeginn übergeben. Die rechtlich beurteilte Frist ist gleichwohl überschritten."
    preRoof roofTiming {beforeStart with received := event "Übergabe am Folgetag" 151},
  render "650n-SPAETE-PLANUNG-KEINE-RUECKWIRKUNG" "Die Verbrauchervorgabe kommt vor Baustart, aber erst nach Ablauf des rechtzeitigen Vorlaufs. Der Unternehmer hatte bereits pünktlich erstellt und herausgegeben."
    latePlanningDuty roofTiming beforeStart,
  render "650n-UEBERGABE-KENNUNG-WIDERSPRUCH" "Dieselbe Kennung bezeichnet Erstellung und Übergabe zu verschiedenen Zeiten."
    preRoof roofTiming repeatedHandoverEvent,
  render "650n-FERTIGSTELLUNG-NACHWEIS" "Der Nachweis der tatsächlichen Ausführung wird mit Fertigstellung herausgegeben."
    finished completionTiming finalDocuments,
  render "650n-ENDNACHWEIS-VERSPAETET" "Der Ausführungsnachweis wird erst nach Fertigstellung herausgegeben."
    finished completionTiming {finalDocuments with received := event "Übergabe nach Fertigstellung" 243},
  render "650n-DRITTER-FORDERT-VORABNACHWEIS" "Der Kreditgeber verlangt einen Nachweis. Der Unternehmer hat dieselbe Erwartung berechtigt geweckt."
    financedPreparation roofTiming beforeStart,
  render "650n-DRITTER-FORDERT-ENDBELEG" "Für den Kreditgeber wird ein Beleg über die tatsächliche Ausführung benötigt."
    financedCompletion completionTiming finalDocuments,
  render "650n-DRITTER-ERWARTUNG-FEHLT" "Der Kreditgeber verlangt Nachweise. Der Unternehmer hat keine berechtigte Erwartung zu seiner Bedingung geweckt."
    {financedPreparation with reason := noExpectation .preparation} roofTiming beforeStart,
  render "650n-DRITTER-KENNUNG-WIDERSPRUCH" "Das spätere Drittverlangen und die frühere Werbung tragen dieselbe Ereigniskennung."
    {financedPreparation with reason := inconsistentFinancierRequest} roofTiming beforeStart,
  render "650n-DRITTPLAN-GLEICHE-AUSNAHME" "Der Nachweis des Dritten betrifft den vom Verbraucherplaner abgedeckten Anteil."
    {preAccess with reason := .thirdParty (financier access .preparation)} .unknown beforeStart]

def package : Package := ⟨"consumer-construction-documents","Erstellung und Herausgabe von Unterlagen nach § 650n BGB",cases⟩

end GermanLegalLean.BGB.ConsumerConstructionDocumentCases
