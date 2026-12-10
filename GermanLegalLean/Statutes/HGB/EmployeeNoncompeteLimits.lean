import GermanLegalLean.Statutes.HGB.EmployeeNoncompete

namespace GermanLegalLean.HGB.EmployeeNoncompeteLimits

abbrev interestSource := "hgb.74a.1.1.legitimate-interest"
abbrev hardshipSource := "hgb.74a.1.2.unreasonable-impediment"
abbrev durationSource := "hgb.74a.1.3.two-years-after-service"
abbrev minoritySource := "hgb.74a.2.1.minor-at-agreement"
abbrev honourSource := "hgb.74a.2.1.pledge-of-honour"
abbrev thirdSource := "hgb.74a.2.2.third-party-instead"
abbrev moralsSource := "hgb.74a.3.1.general-immorality"

structure Review where
  covenant : EmployeeNoncompete.Review
  /-- Die ersten fünf Merkmale betreffen nur die jeweils untersuchte Tätigkeit. -/
  legitimateBusinessInterest : Evidence
  activityThreatensInterest : Evidence
  unfairPlaceGivenCompensation : Evidence
  unfairTimeGivenCompensation : Evidence
  unfairSubjectGivenCompensation : Evidence
  endOfService : BGB.Deadlines.Date
  activityDay : BGB.Deadlines.Date
  ageAtAgreement : Option Nat
  pledgeOfHonour : Evidence
  equivalentAssurance : Evidence
  promisor : String
  takesEmployeesPlace : Evidence
  offendsGoodMorals : Evidence
  deriving Repr

def Review.assessment (r : Review) := r.covenant.assessment

def Review.unprotectedActivity (r : Review) : Guard := .all [
  r.covenant.scope,
  .deny (.all [
    .fact "Ein berechtigtes geschäftliches Interesse besteht" r.legitimateBusinessInterest [interestSource],
    .fact "Die einzelne untersuchte Tätigkeit gefährdet dieses Interesse" r.activityThreatensInterest [interestSource]])]

def Review.unfairRestriction (r : Review) : Guard := .all [r.covenant.scope, .any [
  .fact "Die örtliche Reichweite erschwert das Fortkommen trotz der Entschädigung unbillig" r.unfairPlaceGivenCompensation [hardshipSource],
  .fact "Die zeitliche Reichweite erschwert das Fortkommen trotz der Entschädigung unbillig" r.unfairTimeGivenCompensation [hardshipSource],
  .fact "Der Gegenstand erschwert das Fortkommen trotz der Entschädigung unbillig" r.unfairSubjectGivenCompensation [hardshipSource]]]

def Review.outsideTwoYears (r : Review) : Guard := .all [r.covenant.scope,
  match BGB.Deadlines.periodEnd r.endOfService .event (.years 2) with
  | .ok last => .check "Die untersuchte Tätigkeit fällt nach das Ende der zweijährigen Höchstdauer"
      (compare last.lastDay r.activityDay == .lt)
  | .error _ => .fact "Das Ende der Höchstdauer steht aus" .unknown [durationSource]]

def Review.minorAtAgreement (r : Review) : Guard := .all [r.covenant.scope,
  match r.ageAtAgreement with
  | some age => .check "Das 18. Lebensjahr war bei Vertragsschluss noch nicht vollendet" (decide (age < 18))
  | none => .fact "Das Alter bei Vertragsschluss ist offen" .unknown [minoritySource]]

def Review.honourAssurance (r : Review) : Guard := .all [r.covenant.scope, .any [
  .fact "Erfüllung auf Ehrenwort versprochen" r.pledgeOfHonour [honourSource],
  .fact "Der Prinzipal hat eine dem Ehrenwort ähnliche Versicherung verlangt und erhalten" r.equivalentAssurance [honourSource]]]

def Review.substitutePromisor (r : Review) : Guard := .all [r.covenant.scope,
  .check "Der Versprechende ist ein Dritter" (r.promisor != r.covenant.relationship.employee),
  .fact "Der Dritte übernimmt die Pflicht an Stelle des Gehilfen" r.takesEmployeesPlace [thirdSource]]

def Review.voidForImmorality (r : Review) : Guard := .all [r.covenant.scope,
  .fact "Das Rechtsgeschäft verstößt nach der gesonderten Gesamtwürdigung gegen die guten Sitten"
    r.offendsGoodMorals [moralsSource]]

def Review.voidCovenant (r : Review) : Guard :=
  .any [r.minorAtAgreement, r.honourAssurance, r.substitutePromisor, r.voidForImmorality, r.covenant.voidForMissingPromise]

def Review.employerCanRestrictActivity (r : Review) : Guard := .all [
  r.covenant.employerCanInvokeUnder74, .deny r.voidCovenant, .deny r.unprotectedActivity,
  .deny r.unfairRestriction, .deny r.outsideTwoYears,
  .check "Die Tätigkeit liegt nach dem Ende des Dienstverhältnisses" (compare r.endOfService r.activityDay == .lt)]

end GermanLegalLean.HGB.EmployeeNoncompeteLimits
