import GermanLegalLean.Statutes.HGB.CommercialEmployeeTerms

namespace GermanLegalLean.HGB.NoncommercialEmployee

abbrev servicesSource := "hgb.83.1.other-services-in-a-commercial-business"
abbrev employmentSource := "hgb.83.1.continuing-application-of-employment-rules"

structure Review where
  relationship : CommercialEmployeeTerms.Relationship
  servicesWithinOperation : Evidence
  gewoApplies : Evidence
  agreedPostEmploymentRestraint : Evidence
  deriving Repr

def Review.employment (r : Review) : Guard := .all [
  .check "Die beschäftigte Person und der Arbeitgeber sind als verschiedene Personen bezeichnet"
    (!r.relationship.employee.isEmpty && !r.relationship.operation.business.operator.isEmpty &&
      r.relationship.employee != r.relationship.operation.business.operator),
  .fact "Arbeitsverhältnis mit dem Betriebsinhaber nach seinem tatsächlichen Inhalt"
    r.relationship.employedByOperator [employmentSource]]

def Review.otherServices (r : Review) : Guard :=
  let rel := r.relationship
  .all [rel.operation.identityScope servicesSource,
    .check "Die beschäftigte Person ist bezeichnet" (!rel.employee.isEmpty),
    rel.merchantBasis.establishes rel.operation servicesSource,
    .fact "Die betreffenden Dienste werden im Betrieb dieses Handelsgewerbes geleistet"
      r.servicesWithinOperation [servicesSource],
    .deny (.fact "Die tatsächlich geleisteten Dienste sind ihrem Gesamtbild nach kaufmännisch"
      rel.commercialServices [servicesSource])]

def Review.employmentLawContinues (r : Review) : Guard := .all [r.otherServices,r.employment]

/-- § 110 GewO supplies a separate reference. Its scope is independent of § 83. -/
def Review.gewoCovenantReferral (r : Review) : Guard :=
  let rel := r.relationship
  let a : CompanyRegister.Assessment := ⟨rel.employee,rel.operation.atTime,rel.operation.pinnedVersionApplies⟩
  .all [a.scope employmentSource, r.employment,
    .fact "Auf das Arbeitsverhältnis ist § 110 GewO in der geprüften Fassung anwendbar"
      r.gewoApplies [employmentSource],
    .fact "Eine Vereinbarung beschränkt die berufliche Tätigkeit für die Zeit nach dem Arbeitsverhältnis"
      r.agreedPostEmploymentRestraint [employmentSource]]

end GermanLegalLean.HGB.NoncommercialEmployee
