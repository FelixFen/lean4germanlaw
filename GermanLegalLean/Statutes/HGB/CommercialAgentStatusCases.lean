import GermanLegalLean.Statutes.HGB.CommercialAgentStatus

namespace GermanLegalLean.HGB.CommercialAgentStatus
namespace Examples



def regular : Relationship := ⟨CommercialBusiness.Examples.establishedTrade,"Werk Nord",.yes,.yes,.mediate,.yes,.yes,.no⟩
def closing : Relationship := { regular with mandate := .concludeForPrincipal }
def employee : Relationship := { regular with freedomOfTime := .no }
def controlledWork : Relationship := { regular with freedomOfActivity := .no }
def oneOff : Relationship := { regular with continuingMandate := .no }
def ownName : Relationship := { regular with mandate := .actInOwnName }
def noTrade : Relationship := { regular with operation := { regular.operation with operatesTrade := .no } }
def undetermined : Relationship := { regular with freedomOfTime := .unknown }
def subagent : Relationship := { regular with principalIsAgent := .yes }
def smallAgent : Relationship := { regular with operation := { regular.operation with requiresCommercialOrganisation := .no } }
def smallEmployee : Relationship := { smallAgent with freedomOfTime := .no }

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem independent_agent_continuously_engaged_cases :
    (regular.isCommercialAgent).established ∧
    (closing.isCommercialAgent).established ∧
    (employee.isCommercialAgent).established false ∧
    (oneOff.isCommercialAgent).established false ∧
    (ownName.isCommercialAgent).established false ∧
    (noTrade.isCommercialAgent).established false ∧
    !((undetermined.isCommercialAgent).established || (undetermined.isCommercialAgent).established false) := by decide

theorem substantial_freedom_of_activity_and_time_cases :
    (regular.independent).established ∧
    (employee.independent).established false ∧
    (controlledWork.independent).established false ∧
    !((undetermined.independent).established || (undetermined.independent).established false) := by decide

theorem employee_when_not_independent_cases :
    (employee.isEmployee).established ∧
    (regular.isEmployee).established false ∧
    (oneOff.isEmployee).established false ∧
    !((undetermined.isEmployee).established || (undetermined.isEmployee).established false) := by decide

theorem agent_may_be_principal_cases :
    (subagent.agentAsPrincipal).established ∧
    (regular.agentAsPrincipal).established false ∧
    (employee.agentAsPrincipal).established false := by decide

theorem small_business_included_cases :
    (smallAgent.smallBusinessIncluded).established ∧
    (regular.smallBusinessIncluded).established false ∧
    (smallEmployee.smallBusinessIncluded).established false := by decide

private def row (id details : String) (r : Relationship) : BGB.PackageCase :=
  let a : CompanyRegister.Assessment := r.assessment
  ⟨"hgb-commercial-agent-status-" ++ id,details,[
    a.finding statusSource [statusSource] "Die Person ist Handelsvertreter" (r.isCommercialAgent),
    a.finding independenceSource [independenceSource] "Die Tätigkeit und Arbeitszeit können im Wesentlichen frei gestaltet werden" (r.independent),
    a.finding employeeSource [employeeSource] "Die ständig beauftragte Person gilt als Angestellter" (r.isEmployee),
    a.finding principalSource [principalSource] "Der Unternehmer handelt hier selbst als Handelsvertreter und als Prinzipal eines Untervertreters" (r.agentAsPrincipal),
    a.finding smallTradeSource [smallTradeSource] "Der Abschnitt gilt auch für das Kleingewerbe des Handelsvertreters" (r.smallBusinessIncluded)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "regular" "Ein selbständiger Gewerbetreibender vermittelt ständig Geschäfte für Werk Nord." regular,
  row "closing" "Die Vertreterin schließt ständig Geschäfte im Namen des Auftraggebers ab." closing,
  row "employee" "Die Arbeitszeit ist in wesentlichen Punkten fremdbestimmt." employee,
  row "controlled-work" "Die Arbeitszeit ist frei, die Art der Tätigkeit ist wesentlich fremdbestimmt." controlledWork,
  row "one-off" "Die Beauftragung beschränkt sich auf einen einmaligen Vorgang." oneOff,
  row "own-name" "Der Gewerbetreibende schließt ausschließlich in eigenem Namen ab und vermittelt nicht." ownName,
  row "no-trade" "Die konkrete Tätigkeit wird nicht als Gewerbe betrieben." noTrade,
  row "undetermined" "Die tatsächliche Freiheit der Arbeitszeit ist ungeklärt." undetermined,
  row "subagent" "Ein selbständiger Hauptvertreter beauftragt einen Untervertreter mit der Vermittlung." subagent,
  row "small-agent" "Der Gewerbebetrieb benötigt keine kaufmännische Einrichtung." smallAgent,
  row "small-employee" "Der geringe Betriebsumfang beseitigt die tatsächliche Weisungsgebundenheit nicht." smallEmployee
]

end Examples

def package : BGB.Package :=
  ⟨"commercial-agent-status","Handelsvertreter und Angestellte nach § 84 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialAgentStatus
