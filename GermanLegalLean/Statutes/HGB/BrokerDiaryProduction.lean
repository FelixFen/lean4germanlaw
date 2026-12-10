import GermanLegalLean.Statutes.HGB.BrokerStatus

namespace GermanLegalLean.HGB.BrokerDiaryProduction

open BGB.AvoidanceGrounds (Moment Observation)

abbrev productionSource := "hgb.102.1.judicial-production-of-brokers-diary"
abbrev noMotionSource := "hgb.102.1.court-may-order-comparison-without-motion"

inductive Comparator where
  | closingNote (document : String)
  | extract (document : String)
  | otherEvidence (item : String)
  | none | unresolved
  deriving Repr

def Comparator.available (c : Comparator) : Guard :=
  match c with
  | .closingNote id | .extract id | .otherEvidence id =>
    .check "Das Vergleichsmittel ist bestimmt" (!id.isEmpty)
  | .none => .bottom
  | .unresolved => .fact "Ein Vergleichsmittel für die Beweisaufnahme ist ungeklärt" .unknown [productionSource]

structure Review where
  status : BrokerStatus.Review
  caseId : String
  courtHearingCase : String
  proposingActor : String
  proceedingsStarted : Observation
  proceedingsEnded : Observation
  diaryOf : String
  diaryId : String
  comparator : Comparator
  comparisonInThisDispute : Evidence
  partyMotion : Evidence
  orderedAt : Observation
  deriving Repr

def Review.mayOrderAt (r : Review) (time : Moment) : Guard := .all [
  r.status.hasBrokerStatus, .deny r.status.retailGoods, .deny r.status.insuranceOrSavings,
  .check "Gericht, Verfahren und das zu vergleichende Tagebuch des Maklers sind bestimmt"
    (!r.caseId.isEmpty && !r.courtHearingCase.isEmpty && r.proposingActor == r.courtHearingCase &&
      r.diaryOf == r.status.assessment.subject && !r.diaryId.isEmpty),
  r.proceedingsStarted.seen time "Der Rechtsstreit hat begonnen" [productionSource],
  .deny (r.proceedingsEnded.seen time "Der Rechtsstreit ist beendet" [productionSource]),
  r.comparator.available,
  .fact "Der Vergleich des Tagebuchs mit diesem Beweismittel dient dem laufenden Rechtsstreit"
    r.comparisonInThisDispute [productionSource]]

def Review.mayOrder (r : Review) : Guard := r.mayOrderAt r.status.assessment.asOf

def Review.mayOrderWithoutMotion (r : Review) : Guard := .all [
  r.mayOrder, .deny (.fact "Eine Partei hat die Vorlegung beantragt" r.partyMotion [noMotionSource])]

def Review.orderIssuedWithinPower (r : Review) : Guard := .all [
  r.orderedAt.seen r.status.assessment.asOf "Das Gericht hat die Vorlegung tatsächlich angeordnet" [productionSource],
  match r.orderedAt.when? with
  | some ordered => r.mayOrderAt ordered
  | none => .fact "Voraussetzungen im Zeitpunkt der Anordnung sind ungeklärt" .unknown [productionSource]]

end GermanLegalLean.HGB.BrokerDiaryProduction
