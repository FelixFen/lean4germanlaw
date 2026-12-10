import GermanLegalLean.Statutes.HGB.CommercialAgentStatus

namespace GermanLegalLean.HGB.AgentOrdinaryExpenses

abbrev expenseSource := "hgb.87d.1.ordinary-expenses-require-trade-usage"

open BGB.AvoidanceGrounds (Observation)

structure Expense where
  id : String
  paidOrIncurredBy : String
  forPrincipal : String
  incurred : Observation
  inRegularBusiness : Evidence
  reimbursementIsCustomary : Evidence
  deriving Repr

structure Review where
  relationship : CommercialAgentStatus.Relationship
  expense : Expense
  deriving Repr

def Review.ordinaryReimbursement (r : Review) : Guard := .all [
  r.relationship.isCommercialAgent,
  .check "Die bestimmte Aufwendung ist diesem Vertreter und diesem Unternehmer zugeordnet"
    (!r.expense.id.isEmpty && r.expense.paidOrIncurredBy == r.relationship.operation.business.operator &&
      r.expense.forPrincipal == r.relationship.principal),
  r.expense.incurred.seen r.relationship.assessment.asOf "Die konkrete Aufwendung ist entstanden" [expenseSource],
  .fact "Sie entstand im regelmäßigen Betrieb für diese Vertretertätigkeit" r.expense.inRegularBusiness [expenseSource],
  .fact "Der Ersatz dieser Aufwendungsart ist im einschlägigen Handelsverkehr üblich" r.expense.reimbursementIsCustomary [expenseSource]]

end GermanLegalLean.HGB.AgentOrdinaryExpenses
