import GermanLegalLean.Statutes.HGB.BrokerStatus

namespace GermanLegalLean.HGB.BrokerReceipt

open BGB.AvoidanceGrounds (Moment Observation)

abbrev receiptSource := "hgb.97.1.no-receipt-authority-from-brokerage"

structure Deal where
  status : BrokerStatus.Review
  id : String
  firstParty : String
  secondParty : String
  agreedPerformances : List String
  concluded : Observation
  withinBrokerage : Evidence
  deriving Repr

def Deal.isParty (d : Deal) (person : String) : Bool :=
  !person.isEmpty && (person == d.firstParty || person == d.secondParty)

def Deal.inScope (d : Deal) (source : String) : Guard := .all [
  d.status.hasBrokerStatus,
  .check "Das Geschäft und zwei verschiedene Vertragsparteien sind bestimmt"
    (!d.id.isEmpty && !d.firstParty.isEmpty && !d.secondParty.isEmpty && d.firstParty != d.secondParty),
  .fact "Das konkrete Geschäft ist der übernommenen Vermittlung zugeordnet" d.withinBrokerage [source],
  d.concluded.seen d.status.assessment.asOf "Der vermittelte Vertrag wurde geschlossen" [source]]

inductive Performance where
  | payment | delivery | service | otherContractual | declaration
  deriving BEq, Repr

structure Authority where
  creditor : String
  broker : String
  contract : String
  performance : String
  validAtReceipt : Evidence
  granted : Observation
  deriving Repr

structure Review where
  deal : Deal
  creditor : String
  creditorEntitled : Evidence
  recipient : String
  performance : String
  kind : Performance
  received : Observation
  authority : Option Authority
  deriving Repr

def Review.noAuthorityFromRole (r : Review) : Guard := .all [
  r.deal.inScope receiptSource,
  .check "Der Makler soll für den Gläubiger eine im Vermittlungsgeschäft bedungene Leistung empfangen"
    (!r.creditor.isEmpty && r.recipient == r.deal.status.assessment.subject &&
      r.recipient != r.creditor && !r.performance.isEmpty && r.deal.agreedPerformances.contains r.performance &&
      r.kind != .declaration),
  .fact "Dem geprüften Gläubiger steht der Anspruch auf diese Vertragsleistung zu"
    r.creditorEntitled [receiptSource]]

def Review.separateAuthorityAtReceipt (r : Review) : Guard :=
  match r.authority with
  | none => .bottom
  | some a => .all [
    r.noAuthorityFromRole,
    r.received.seen r.deal.status.assessment.asOf "Die Leistung wurde dem Makler übergeben" [receiptSource],
    .check "Die gesonderte Empfangsermächtigung erfasst Gläubiger, Makler, Vertrag und Leistung"
      (a.creditor == r.creditor && a.broker == r.recipient && a.contract == r.deal.id &&
        a.performance == r.performance),
    .fact "Die Empfangsermächtigung bestand bei der Leistung" a.validAtReceipt [receiptSource],
    match r.received.when? with
    | some received => .all [
      r.deal.concluded.seen received "Der Vertrag war bei der Leistung geschlossen" [receiptSource],
      a.granted.seen received "Der Gläubiger hatte die Ermächtigung bei Leistung bereits erteilt" [receiptSource]]
    | none => .fact "Zeitpunkt des Leistungsempfangs ist ungeklärt" .unknown [receiptSource]]

end GermanLegalLean.HGB.BrokerReceipt
