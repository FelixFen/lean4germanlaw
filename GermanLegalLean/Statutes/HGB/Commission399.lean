import GermanLegalLean.Statutes.HGB.Commission397

namespace GermanLegalLean.HGB.Commission399

abbrev prioritySource := "hgb.399.1.priority-in-execution-receivables"

structure Receivable where
  id : String
  commissionId : String
  goodsId : String
  debtor : String
  fromConcludedExecution : Evidence
  forPrincipalAccount : Evidence
  payable : Evidence
  agentCanCollect : Evidence
  deriving Repr

inductive Competitor where
  | principal (id : String)
  | creditorOf (principalId : String)
  | other | unresolved
  deriving Repr

structure Review where
  contract : Commission383.Contract
  claim : Commission397.Claim
  receivable : Receivable
  competitor : Competitor
  securedClaimDue : Evidence
  deriving Repr

def Review.priority (r : Review) : Guard := .all [
  r.claim.securedCategory r.contract,
  .fact "Die eigene zu deckende Forderung ist im geprüften Umfang fällig" r.securedClaimDue [prioritySource],
  r.contract.matchingTransaction r.receivable.commissionId r.receivable.goodsId,
  .check "Die Forderung ist bezeichnet und richtet sich gegen einen Dritten"
    (!r.receivable.id.isEmpty && !r.receivable.debtor.isEmpty &&
      r.receivable.debtor != r.contract.agent && r.receivable.debtor != r.contract.principal),
  .fact "Die Forderung stammt aus einem abgeschlossenen Ausführungsgeschäft" r.receivable.fromConcludedExecution [prioritySource],
  .fact "Das Ausführungsgeschäft ist für Rechnung des Kommittenten geschlossen" r.receivable.forPrincipalAccount [prioritySource],
  .fact "Die Forderung ist zur Befriedigung verfügbar" r.receivable.payable [prioritySource],
  .fact "Der Kommissionär kann die konkrete Forderung im geprüften Umfang einziehen" r.receivable.agentCanCollect
    [prioritySource],
  match r.competitor with
  | .principal id | .creditorOf id => .check "Der Vorrang wird gegenüber dem Kommittenten oder seinem Gläubiger geprüft"
      (id == r.contract.principal)
  | .other => .bottom
  | .unresolved => .fact "Die Zuordnung des konkurrierenden Anspruchs ist ungeklärt" .unknown [prioritySource]]

end GermanLegalLean.HGB.Commission399
