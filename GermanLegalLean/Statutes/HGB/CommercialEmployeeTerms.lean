import GermanLegalLean.Statutes.HGB.CommercialFirm

namespace GermanLegalLean.HGB.CommercialEmployeeTerms

abbrev employeeSource := "hgb.59.1.commercial-employee-status"
abbrev servicesSource := "hgb.59.1.local-custom-governs-missing-service-terms"
abbrev paySource := "hgb.59.1.local-custom-governs-missing-remuneration"
abbrev reasonableSource := "hgb.59.2.reasonable-terms-if-no-local-custom"

structure Relationship where
  operation : CommercialBusiness.Assessment
  merchantBasis : CommercialFirm.MerchantBasis
  employee : String
  employedByOperator : Evidence
  commercialServices : Evidence
  forRemuneration : Evidence
  deriving Repr

def Relationship.qualifies (r : Relationship) : Guard := .all [
  r.operation.identityScope employeeSource,
  r.merchantBasis.establishes r.operation employeeSource,
  .check "Der Handlungsgehilfe und sein Prinzipal sind als verschiedene Personen bezeichnet"
    (!r.employee.isEmpty && r.employee != r.operation.business.operator),
  .fact "Die Person ist beim Inhaber des Handelsgewerbes angestellt" r.employedByOperator [employeeSource],
  .fact "Die Anstellung dient der Leistung kaufmännischer Dienste" r.commercialServices [employeeSource],
  .fact "Die kaufmännischen Dienste werden gegen Entgelt geleistet" r.forRemuneration [employeeSource]]

inductive Term where
  | serviceType | serviceExtent | remuneration
  deriving Repr

def Term.source : Term → String
  | .serviceType | .serviceExtent => servicesSource
  | .remuneration => paySource

inductive TermValue where
  | duties (kind : String)
  | extent (quantity : Nat) (unit : String)
  | pay (cents : Nat) (period : String)
  deriving BEq, Repr

def TermValue.hasKind (v : TermValue) (t : Term) : Bool :=
  match v, t with
  | .duties kind, .serviceType => !kind.isEmpty
  | .extent _ unit, .serviceExtent => !unit.isEmpty
  | .pay _ period, .remuneration => !period.isEmpty
  | _, _ => false

structure TermEvidence where
  candidate : TermValue
  effectiveAgreement : Evidence
  agreedValue : Option TermValue
  localCustom : Evidence
  customaryValue : Option TermValue
  reasonableInCircumstances : Evidence
  deriving Repr

def TermEvidence.matches (e : TermEvidence) (found : Option TermValue) (term : Term) : Guard :=
  match found with
  | some value => .check "Die festgestellte Regelung erfasst die geprüfte Leistung in Art und Umfang"
      (e.candidate.hasKind term && e.candidate == value)
  | none => .fact "Der Inhalt der Regelung ist noch ungeklärt" .unknown [term.source]

structure Review where
  relationship : Relationship
  serviceType : TermEvidence
  serviceExtent : TermEvidence
  remuneration : TermEvidence
  deriving Repr

def Review.forTerm (r : Review) : Term → TermEvidence
  | .serviceType => r.serviceType
  | .serviceExtent => r.serviceExtent
  | .remuneration => r.remuneration

def Review.agreementGoverns (r : Review) (term : Term) : Guard := .all [
  r.relationship.qualifies,
  .fact "Eine besondere Vereinbarung regelt den konkret geprüften Vertragsinhalt"
    (r.forTerm term).effectiveAgreement [term.source]]

def Review.customGoverns (r : Review) (term : Term) : Guard := .all [
  r.relationship.qualifies,
  .deny (r.agreementGoverns term),
  .fact "Ein einschlägiger Ortsgebrauch besteht für den geprüften Vertragsinhalt"
    (r.forTerm term).localCustom [term.source]]

def Review.reasonableTermGoverns (r : Review) (term : Term) : Guard := .all [
  r.relationship.qualifies,
  .deny (r.agreementGoverns term),
  .deny (.fact "Ein einschlägiger Ortsgebrauch besteht für diesen Vertragsinhalt"
    (r.forTerm term).localCustom [reasonableSource])]

def Review.termApplies (r : Review) (term : Term) : Guard :=
  let facts := r.forTerm term
  .all [
    .check "Die geprüfte Leistung und ihre Bezugsgröße gehören zum jeweiligen Vertragsinhalt"
      (facts.candidate.hasKind term),
    .any [
      .all [r.agreementGoverns term, facts.matches facts.agreedValue term],
      .all [r.customGoverns term, facts.matches facts.customaryValue term],
      .all [r.reasonableTermGoverns term, .fact "Die geprüfte Leistung ist den Umständen nach angemessen"
        facts.reasonableInCircumstances [reasonableSource]]]]

end GermanLegalLean.HGB.CommercialEmployeeTerms
