import GermanLegalLean.Statutes.HGB.StorageExpenses
import GermanLegalLean.Statutes.HGB.StorageInsuranceCases

namespace GermanLegalLean.HGB.StorageExpenses
namespace Examples

def storage := StorageInsurance.Examples.storage
def paid : Expense := ⟨"R-19",storage.assessment.subject,storage.goods,8400,.yes,.yes⟩
def luxury : Expense := { paid with reasonableWhenIncurred := .no }
def estimate : Expense := { paid with incurred := .no }
def anotherGood : Expense := { paid with goods := "Karton B" }
def thirdPartyExpense : Expense := { paid with paidBy := storage.depositor }
def contested : Expense := { paid with reasonableWhenIncurred := .disputed }

theorem only_reasonably_required_expenses_incurred_for_goods :
    (paid.reimbursable storage).established ∧ (paid.amount storage).value? = some 8400 ∧
    (luxury.reimbursable storage).established false ∧ (estimate.reimbursable storage).established false ∧
    (anotherGood.reimbursable storage).established false ∧ (thirdPartyExpense.reimbursable storage).established false ∧
    !((contested.reimbursable storage).established || (contested.reimbursable storage).established false) := by decide

private def row (id description : String) (e : Expense) : BGB.PackageCase :=
  let check := storage.assessment
  ⟨"hgb-storage-expenses-" ++ id,description,[
    check.finding expensesSource [expensesSource] "Der Lagerhalter kann Ersatz dieser konkreten Aufwendung verlangen"
      (e.reimbursable storage)],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "paid-reasonable" "Der Lagerhalter zahlte notwendige Kosten zur Rettung des konkreten Lagerguts." paid,
  row "unnecessary-expense" "Die Ausgabe war aus Sicht eines sorgfältigen Lagerhalters unnötig." luxury,
  row "estimate-only" "Für eine geplante Maßnahme liegt nur ein Angebot vor." estimate,
  row "unrelated-goods" "Die Ausgabe betraf anderes Lagergut." anotherGood,
  row "different-payer" "Die Ausgabe wurde vom Einlagerer für eigene Rechnung getragen." thirdPartyExpense,
  row "reasonableness-contested" "Die Erforderlichkeit unter den damaligen Umständen ist streitig." contested
]
end Examples

def package : BGB.Package := ⟨"storage-expenses","Ersatz erforderlicher Aufwendungen nach § 474 HGB",Examples.cases⟩
end GermanLegalLean.HGB.StorageExpenses
