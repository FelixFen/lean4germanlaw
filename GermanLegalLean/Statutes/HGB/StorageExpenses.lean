import GermanLegalLean.Statutes.BGB.Limitation
import GermanLegalLean.Statutes.HGB.StorageInsurance

namespace GermanLegalLean.HGB.StorageExpenses

abbrev expensesSource := "hgb.474.1.1.reimburse-necessary-expenses"

structure Expense where
  id : String
  paidBy : String
  goods : String
  cents : Nat
  incurred : Evidence
  reasonableWhenIncurred : Evidence
  deriving Repr

def Expense.reimbursable (e : Expense) (s : StorageInsurance.Storage) : Guard := .all [
  s.scope expensesSource,
  .check "Die Aufwendung ist konkret beziffert und betrifft dieses Lagergut"
    (!e.id.isEmpty && e.cents > 0 && e.goods == s.goods),
  .check "Die geltend gemachte Aufwendung stammt vom Lagerhalter" (e.paidBy == s.assessment.subject),
  .fact "Aufwendung wurde tatsächlich gemacht" e.incurred [expensesSource],
  .fact "Der Lagerhalter durfte die Aufwendung unter den damaligen Umständen für erforderlich halten"
    e.reasonableWhenIncurred [expensesSource]]

def Expense.amount (e : Expense) (s : StorageInsurance.Storage) : BGB.Limitation.Finding Nat :=
  let result := e.reimbursable s
  if result.established then .known e.cents
  else if result.established false then .absent
  else .unknown

end GermanLegalLean.HGB.StorageExpenses
