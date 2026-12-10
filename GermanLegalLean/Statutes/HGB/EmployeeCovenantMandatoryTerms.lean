import GermanLegalLean.Statutes.HGB.EmployeeNoncompete

namespace GermanLegalLean.HGB.EmployeeCovenantMandatoryTerms

open BGB.AvoidanceGrounds (Moment Observation)

abbrev departureSource := "hgb.75d.1.employer-cannot-invoke-adverse-deviation"
abbrev evasionSource := "hgb.75d.2.evasion-of-minimum-by-offset-or-other-means"

inductive Departure where
  | lowerEntitlement (statutory agreed : Nat)
  | longerRestraint (statutory agreed : Nat)
  | other (departsFromProvision : Evidence) (adverseToEmployee : Evidence)
  deriving Repr

def Departure.adverse : Departure → Guard
  | .lowerEntitlement byLaw byAgreement =>
    .check "Die Abrede vermindert den gesetzlichen Anspruch bei gleicher Bezugsgröße" (byAgreement < byLaw)
  | .longerRestraint byLaw byAgreement =>
    .check "Die Abrede verlängert die gesetzlich zulässige Bindung bei gleicher Bezugsgröße" (byLaw < byAgreement)
  | .other departs adverse => .all [
    .fact "Die Klausel weicht von der bezeichneten Vorschrift ab" departs [departureSource],
    .fact "Die Abweichung benachteiligt den Gehilfen" adverse [departureSource]]

inductive Device where
  | offset (amount : Nat)
  | other (arrangement : String)
  | none
  deriving Repr

structure Review where
  covenant : EmployeeNoncompete.Review
  claimant : String
  agreedClause : Evidence
  provision : String
  departure : Departure
  device : Device
  aimsAtAvoidingMinimum : Evidence
  deriving Repr

def Review.assessment (r : Review) := r.covenant.assessment

def Review.scope (r : Review) : Guard := .all [
  r.covenant.scope,
  .check "Gerade der Prinzipal beruft sich auf die Vereinbarung"
    (r.claimant == r.covenant.relationship.operation.business.operator),
  .fact "Die Parteien haben die zu prüfende Neben- oder Hauptabrede vereinbart"
    r.agreedClause [departureSource]]

def Review.cannotInvokeDeparture (r : Review) : Guard := .all [r.scope,
  .check "Die bezeichnete geltende Vorschrift gehört zum Schutzbereich der §§ 74 bis 75c HGB"
    (["74", "74a", "74b", "74c", "75", "75a", "75c"].contains r.provision),
  r.departure.adverse]

def Review.cannotInvokeEvasion (r : Review) : Guard := .all [r.scope,
  match r.device with
  | .none => .bottom
  | .offset amount => .check "Die Abrede sieht eine konkret bezifferte Verrechnung vor" (0 < amount)
  | .other arrangement => .check "Ein anderes Mittel der Umgehung ist konkret bezeichnet" (!arrangement.isEmpty),
  .fact "Die Abrede bezweckt die Umgehung des gesetzlichen Entschädigungsminimums"
    r.aimsAtAvoidingMinimum [evasionSource]]

def Review.cannotInvoke (r : Review) : Guard := .any [r.cannotInvokeDeparture,r.cannotInvokeEvasion]

end GermanLegalLean.HGB.EmployeeCovenantMandatoryTerms
