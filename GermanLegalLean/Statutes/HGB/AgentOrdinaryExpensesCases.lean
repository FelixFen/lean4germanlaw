import GermanLegalLean.Statutes.HGB.AgentOrdinaryExpenses
import GermanLegalLean.Statutes.HGB.CommercialAgentStatusCases

namespace GermanLegalLean.HGB.AgentOrdinaryExpenses
namespace Examples

def agent := CommercialAgentStatus.Examples.regular
def incurred : BGB.AvoidanceGrounds.Observation := .occurred ⟨date("2026-03-01"),0⟩
def trip : Expense := ⟨"R-17",agent.operation.business.operator,agent.principal,incurred,.yes,.yes⟩

def covered : Review := ⟨agent,trip⟩
def notCustomary : Review := { covered with expense := { trip with reimbursementIsCustomary := .no } }
def outsideBusiness : Review := { covered with expense := { trip with inRegularBusiness := .no } }
def notIncurred : Review := { covered with expense := { trip with incurred := .absent } }
def unrelated : Review := { covered with expense := { trip with forPrincipal := "anderes Unternehmen" } }
def unknownCustom : Review := { covered with expense := { trip with reimbursementIsCustomary := .unknown } }
def futureExpense : Review := { covered with expense := { trip with incurred := .occurred ⟨date("2027-01-01"),0⟩ } }

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem ordinary_expenses_require_trade_usage_cases :
    (covered.ordinaryReimbursement).established ∧
    (notCustomary.ordinaryReimbursement).established false ∧
    (outsideBusiness.ordinaryReimbursement).established false ∧
    (notIncurred.ordinaryReimbursement).established false ∧
    (unrelated.ordinaryReimbursement).established false ∧
    !((unknownCustom.ordinaryReimbursement).established || (unknownCustom.ordinaryReimbursement).established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a : CompanyRegister.Assessment := r.relationship.assessment
  ⟨"hgb-agent-ordinary-expenses-" ++ id,details,[
    a.finding expenseSource [expenseSource] "Handelsüblicher Ersatz dieser regulär entstandenen Aufwendung kann verlangt werden" (r.ordinaryReimbursement)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "covered" "Eine laufende betriebliche Aufwendung aus dem Vertretervertrag ist angefallen. Der einschlägige Handelsverkehr sieht ihren Ersatz vor." covered,
  row "not-customary" "Die Vertreter dieser Branche tragen diese Kosten üblicherweise selbst." notCustomary,
  row "outside-business" "Der Unternehmer beauftragt eine einmalige Sondermaßnahme außerhalb des laufenden Vertreterbetriebs." outsideBusiness,
  row "not-incurred" "Die geplante Aufwendung wurde nicht getätigt." notIncurred,
  row "unrelated" "Der Vertreter hat den Aufwand für einen anderen Unternehmer getragen." unrelated,
  row "unknown-custom" "Zur Branchenübung liegen noch keine ausreichenden Belege vor." unknownCustom,
  row "future-expense" "Die Aufwendung fällt erst nach dem Stichtag an." futureExpense
]

end Examples

def package : BGB.Package :=
  ⟨"agent-ordinary-expenses","Ersatz regelmäßiger Aufwendungen nach § 87d HGB",Examples.cases⟩

end GermanLegalLean.HGB.AgentOrdinaryExpenses
