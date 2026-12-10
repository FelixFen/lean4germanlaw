import GermanLegalLean.Statutes.HGB.CommercialEmployeeTerms

namespace GermanLegalLean.HGB.EmployeeCovenantWaiver

open BGB.AvoidanceGrounds (Moment Observation)

abbrev waiverSource := "hgb.75a.1.written-waiver-before-end"
abbrev releaseSource := "hgb.75a.1.compensation-ceases-after-one-year"

structure Review where
  relationship : CommercialEmployeeTerms.Relationship
  asOf : Moment
  employer : String
  employee : String
  covenantExists : Evidence
  waiverOfThisCovenant : Evidence
  writtenForm : Evidence
  received : Observation
  serviceEnds : Observation
  underlyingPayObligation : Evidence
  deriving Repr

def Review.assessment (r : Review) : CompanyRegister.Assessment :=
  ⟨r.relationship.operation.business.operator,r.asOf,r.relationship.operation.pinnedVersionApplies⟩

def Review.waiverEffective (r : Review) : Guard := .all [
  r.relationship.qualifies,
  .check "Erklärung stammt vom Prinzipal und richtet sich an seinen Handlungsgehilfen"
    (r.employer == r.assessment.subject && r.employee == r.relationship.employee),
  .fact "Ein nachvertragliches Wettbewerbsverbot besteht" r.covenantExists [waiverSource],
  .fact "Die Erklärung verzichtet auf das bezeichnete Wettbewerbsverbot" r.waiverOfThisCovenant [waiverSource],
  .fact "Die Verzichtserklärung wahrt die gesetzliche Schriftform" r.writtenForm [waiverSource],
  r.received.seen r.asOf "Die Erklärung ging dem Gehilfen zu" [waiverSource],
  match r.received.when? with
  | none => .fact "Der Zugang vor Beendigung steht noch nicht fest" .unknown [waiverSource]
  | some receipt => .deny (r.serviceEnds.seen receipt "Dienstverhältnis war beim Zugang bereits beendet" [waiverSource])]

def Review.releasedFromCompensation (r : Review) : Guard := .all [
  r.waiverEffective,
  .fact "Aus dem Wettbewerbsverbot besteht dem Grunde nach eine Entschädigungspflicht"
    r.underlyingPayObligation [releaseSource],
  match r.received.when? with
  | none => .fact "Beginn der Jahresfrist steht noch nicht fest" .unknown [releaseSource]
  | some receipt =>
    match BGB.Deadlines.periodEnd receipt.day .event (.years 1) with
    | .ok last => .check "Der letzte Kalendertag der Jahresfrist ist vollständig abgelaufen"
        (compare last.lastDay r.asOf.day == .lt)
    | .error _ => .fact "Das Ende der Jahresfrist ist ungeklärt" .unknown [releaseSource]]

end GermanLegalLean.HGB.EmployeeCovenantWaiver
