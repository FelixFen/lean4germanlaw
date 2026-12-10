import GermanLegalLean.Statutes.HGB.Commission383

namespace GermanLegalLean.HGB.Commission392

abbrev debtorSource := "hgb.392.1.1.assertion-against-debtor-after-assignment"
abbrev allocationSource := "hgb.392.2.1.internal-allocation-even-before-assignment"

structure Claim where
  commission : Commission383.Contract
  claimId : String
  debtor : String
  aroseFromExecution : Evidence
  remainsExtant : Evidence
  deriving Repr

def Claim.fromExecution (c : Claim) (source : String) : Guard := .all [
  c.commission.qualifies,
  .check "Forderung und dritter Schuldner sind bestimmt"
    (!c.claimId.isEmpty && !c.debtor.isEmpty && c.debtor != c.commission.agent && c.debtor != c.commission.principal),
  .fact "Die Forderung entstammt dem für den Kommittenten abgeschlossenen Ausführungsgeschäft"
    c.aroseFromExecution [source],
  .fact "Die Forderung besteht zum Prüfzeitpunkt noch" c.remainsExtant [source]]

structure Assignment where
  claimId : String
  assignee : String
  transfer : BGB.AvoidanceGrounds.Observation
  validAndStillEffective : Evidence
  deriving Repr

def Claim.assertableAgainstDebtor (c : Claim) (a : Assignment) : Guard := .all [
  c.fromExecution debtorSource,
  .check "Abtretung erfasst dieselbe Forderung und denselben Kommittenten"
    (a.claimId == c.claimId && a.assignee == c.commission.principal),
  a.transfer.seen c.commission.assessment.asOf "Die Abtretung ist bis zum Prüfzeitpunkt erfolgt" [debtorSource],
  .fact "Die Abtretung ist zivilrechtlich wirksam und die Forderung verbleibt beim Kommittenten"
    a.validAndStillEffective [debtorSource]]

inductive CounterpartyRole where
  | agent | agentCreditor | executionDebtor | unrelated | unresolved
  deriving Repr

def Claim.allocatedToPrincipal (c : Claim) (role : CounterpartyRole) : Guard := .all [
  c.fromExecution allocationSource,
  match role with
  | .agent | .agentCreditor => .top
  | .executionDebtor | .unrelated => .bottom
  | .unresolved => .fact "Ob die Gegenpartei Kommissionär oder Gläubiger des Kommissionärs ist, bleibt offen"
      .unknown [allocationSource]]

end GermanLegalLean.HGB.Commission392
