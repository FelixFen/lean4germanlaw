import GermanLegalLean.Statutes.HGB.Commission383

namespace GermanLegalLean.HGB.Commission396

open BGB.AvoidanceGrounds (Observation)

abbrev executedSource := "hgb.396.1.1.commission-after-execution"
abbrev customarySource := "hgb.396.1.2.customary-delivery-commission"
abbrev riskSource := "hgb.396.1.2.nonexecution-solely-in-principal-sphere"
abbrev expenseSource := "hgb.396.2.1.agent-storage-and-transport-expenses"

structure Review where
  contract : Commission383.Contract
  executionContractId : String
  businessConcluded : Observation
  businessExecuted : Observation
  customaryLocalDeliveryCommission : Evidence
  preventedSolelyByPrincipalRisk : Evidence
  deriving Repr

def Review.applies (r : Review) : Guard := .all [
  r.contract.qualifies,
  r.contract.matchingTransaction r.executionContractId r.contract.subjectId]

def Review.executed (r : Review) (source : String) : Guard :=
  r.businessExecuted.seen r.contract.assessment.asOf "Das Ausführungsgeschäft ist ausgeführt" [source]

def Review.concluded (r : Review) (source : String) : Guard := .all [
  r.businessConcluded.seen r.contract.assessment.asOf "Das Ausführungsgeschäft wurde geschlossen" [source],
  match r.contract.undertaking.when?, r.businessConcluded.when? with
  | some accepted, some conclusion =>
    .check "Der Abschluss des Ausführungsgeschäfts folgt auf die Auftragsübernahme" (accepted.noLaterThan conclusion)
  | _, _ => .fact "Die Reihenfolge von Auftragsübernahme und Vertragsschluss ist ungeklärt" .unknown [source]]

def Review.ordinaryCommission (r : Review) : Guard := .all [
  r.applies,
  r.concluded executedSource,
  r.executed executedSource,
  match r.businessConcluded.when?, r.businessExecuted.when? with
  | some conclusion, some execution =>
    .check "Die Ausführung liegt zeitlich nach oder am Abschluss" (conclusion.noLaterThan execution)
  | _, _ => .fact "Die Reihenfolge von Abschluss und Ausführung ist ungeklärt" .unknown [executedSource]]

def Review.deliveryCommission (r : Review) : Guard := .all [
  r.applies,
  .deny (r.executed customarySource),
  .fact "Eine Auslieferungsprovision ist am maßgeblichen Ort üblich" r.customaryLocalDeliveryCommission [customarySource]]

def Review.commissionFromPrincipalRisk (r : Review) : Guard := .all [
  r.applies,
  r.concluded riskSource,
  .deny (r.executed riskSource),
  .fact "Die Ausführung unterbleibt allein aus der Risikosphäre des Kommittenten" r.preventedSolelyByPrincipalRisk
    [riskSource]]

inductive Facility where
  | ownWarehouse | ownTransport | thirdPartyFacility | other | unresolved
  deriving Repr

structure Expense where
  contractId : String
  facility : Facility
  usedForBusiness : Evidence
  couldDeemNecessary : Evidence
  deriving Repr

def Expense.reimbursable (e : Expense) (r : Review) : Guard := .all [
  r.contract.qualifies,
  r.contract.matchingTransaction e.contractId r.contract.subjectId,
  match e.facility with
  | .ownWarehouse | .ownTransport => .top
  | .thirdPartyFacility | .other => .bottom
  | .unresolved => .fact "Der Einsatz eigener Lagerräume oder Beförderungsmittel ist ungeklärt" .unknown [expenseSource],
  .fact "Die Einrichtung wurde für die Ausführung der Kommission benutzt" e.usedForBusiness [expenseSource],
  .fact "Der Kommissionär durfte die Benutzung den Umständen nach für erforderlich halten" e.couldDeemNecessary
    [expenseSource]]

end GermanLegalLean.HGB.Commission396
