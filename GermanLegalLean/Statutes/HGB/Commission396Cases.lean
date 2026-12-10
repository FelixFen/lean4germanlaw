import GermanLegalLean.Statutes.HGB.Commission396
import GermanLegalLean.Statutes.HGB.Commission383Cases

namespace GermanLegalLean.HGB.Commission396
namespace Examples

def contract := Commission383.Examples.contract
def executed : Review :=
  ⟨contract,contract.id,.occurred ⟨date("2026-07-01"),0⟩,.occurred ⟨date("2026-07-04"),0⟩,.no,.no⟩
def unexecuted : Review := { executed with businessExecuted := .absent }
def customary : Review := { unexecuted with customaryLocalDeliveryCommission := .yes }
def principalRisk : Review := { unexecuted with preventedSolelyByPrincipalRisk := .yes }
def missingConclusion : Review := { principalRisk with businessConcluded := .absent }
def disputedRisk : Review := { unexecuted with preventedSolelyByPrincipalRisk := .disputed }
def executionOpen : Review := { customary with businessExecuted := .unknown }
def foreignBusiness : Review := { executed with executionContractId := "Kommission B" }
def prematureExecution : Review := { executed with businessExecuted := .occurred ⟨date("2026-06-30"),0⟩ }
def warehouse : Expense := ⟨contract.id,.ownWarehouse,.yes,.yes⟩
def transport : Expense := { warehouse with facility := .ownTransport }
def unnecessary : Expense := { warehouse with couldDeemNecessary := .no }
def noUse : Expense := { transport with usedForBusiness := .no }
def foreignExpense : Expense := { warehouse with contractId := "Kommission B" }
def uncertainExpense : Expense := { warehouse with facility := .unresolved }

theorem execution_and_two_independent_provision_paths :
    executed.ordinaryCommission.established ∧ unexecuted.ordinaryCommission.established false ∧
    customary.deliveryCommission.established ∧ unexecuted.deliveryCommission.established false ∧
    principalRisk.commissionFromPrincipalRisk.established ∧ customary.commissionFromPrincipalRisk.established false ∧
    missingConclusion.commissionFromPrincipalRisk.established false := by decide

theorem open_or_unrelated_execution_cannot_trigger_ordinary_provision :
    foreignBusiness.ordinaryCommission.established false ∧ prematureExecution.ordinaryCommission.established false ∧
    !(executionOpen.ordinaryCommission.established || executionOpen.ordinaryCommission.established false) ∧
    !(disputedRisk.commissionFromPrincipalRisk.established || disputedRisk.commissionFromPrincipalRisk.established false) := by decide

theorem necessary_agent_warehouse_and_transport_are_reimbursable :
    (warehouse.reimbursable executed).established ∧ (transport.reimbursable unexecuted).established ∧
    (unnecessary.reimbursable executed).established false ∧ (noUse.reimbursable executed).established false ∧
    (foreignExpense.reimbursable executed).established false := by decide

private def row (id description : String) (r : Review) (expense : Expense := warehouse) : BGB.PackageCase :=
  let a := r.contract.assessment
  ⟨"hgb-commission-396-" ++ id,description,[
    a.finding executedSource [executedSource] "Die Ausführung begründet den gewöhnlichen Provisionsanspruch" r.ordinaryCommission,
    a.finding customarySource [customarySource] "Trotz ausgebliebener Ausführung besteht eine ortsübliche Auslieferungsprovision"
      r.deliveryCommission,
    a.finding riskSource [riskSource] "Die ausschließliche Risikosphäre des Kommittenten begründet Provision trotz Nichtausführung"
      r.commissionFromPrincipalRisk,
    a.finding expenseSource [expenseSource] "Die Vergütung für die Benutzung der eigenen Einrichtung gehört zum Aufwendungsersatz"
      (expense.reimbursable r)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "fulfilled-transaction" "Die Parteien haben das Ausführungsgeschäft durchgeführt. Die Lagerung im eigenen Lager war erforderlich." executed,
  row "nonexecution-no-special-ground" "Das Geschäft bleibt unausgeführt und eine Sondervoraussetzung ist ausgeschlossen." unexecuted,
  row "customary-delivery-commission" "Das Geschäft bleibt unausgeführt. Am maßgeblichen Ort ist eine Auslieferungsprovision üblich." customary,
  row "exclusive-principal-risk" "Der Vertrag ist geschlossen. Seine Ausführung scheitert ausschließlich in der Risikosphäre des Kommittenten." principalRisk,
  row "only-preliminary-negotiations" "Es fehlt an einem abgeschlossenen Ausführungsgeschäft." missingConclusion,
  row "disputed-risk" "Die Parteien bestreiten, wessen Risikosphäre allein für das Scheitern verantwortlich ist." disputedRisk,
  row "execution-unknown" "Eine Auslieferungsprovision ist üblich. Ob ausgeführt wurde, ist ungeklärt." executionOpen,
  row "another-transaction" "Der Vertragsschluss und die Ausführung betreffen einen anderen Auftrag." foreignBusiness,
  row "premature-execution" "Das behauptete Ausführungsdatum liegt vor dem Vertragsabschluss." prematureExecution,
  row "own-transport" "Das eigene Fahrzeug wird in erforderlicher Weise benutzt." unexecuted transport,
  row "unnecessary-storage" "Das Lager wird benutzt. Die Benutzung durfte nicht für erforderlich gehalten werden." executed unnecessary,
  row "no-actual-use" "Das eigene Fahrzeug war verfügbar und wurde tatsächlich nicht eingesetzt." executed noUse,
  row "expense-for-another-commission" "Der Lagerbeleg gehört zu einem anderen Auftrag." executed foreignExpense,
  row "facility-not-classified" "Die Zuordnung der benutzten Einrichtung zum Kommissionär ist ungeklärt." executed uncertainExpense
]

end Examples

def package : BGB.Package :=
  ⟨"commission-396","Provision, Auslieferungsprovision und Aufwendungsersatz nach § 396 HGB",Examples.cases⟩

end GermanLegalLean.HGB.Commission396
