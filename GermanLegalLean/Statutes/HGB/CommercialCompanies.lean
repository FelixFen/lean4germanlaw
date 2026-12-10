import GermanLegalLean.Statutes.HGB.CommercialBusiness

namespace GermanLegalLean.HGB.CommercialCompanies

open BGB (Branch Package PackageCase)

abbrev companySource := "hgb.6.1.1.merchant-rules-apply-to-commercial-companies"
abbrev statutorySource := "hgb.6.2.1.statutory-merchant-rights-and-duties-preserved"

structure StatutoryClassification where
  entity : CommercialBusiness.Business
  legalBasis : String
  appliesToThisEntityAndTime : Evidence := .unknown
  grantsMerchantStatusRegardlessOfActivity : Evidence := .unknown
  deriving Repr

structure Assessment where
  operation : CommercialBusiness.Assessment
  commercialCompany : Evidence := .unknown
  statutoryClassification : Option StatutoryClassification := none
  deriving Repr

def Assessment.companyRules (a : Assessment) : Guard := .all [
  a.operation.identityScope companySource,
  .fact "Der bezeichnete Rechtsträger ist am Stichtag eine Handelsgesellschaft" a.commercialCompany [companySource]]

def Assessment.statutoryRightsAndDuties (a : Assessment) : Guard :=
  .all [a.operation.identityScope statutorySource,
    match a.statutoryClassification with
    | some status => .all [
      .check "Die gesetzliche Einordnung betrifft den bezeichneten Rechtsträger und nennt ihre Rechtsgrundlage"
        (status.entity == a.operation.business && !status.legalBasis.isEmpty),
      .fact "Die bezeichnete gesetzliche Einordnung gilt für diesen Rechtsträger und Zeitpunkt"
        status.appliesToThisEntityAndTime [statutorySource],
      .fact "Diese Vorschrift verleiht Kaufmannseigenschaft unabhängig vom Unternehmensgegenstand"
        status.grantsMerchantStatusRegardlessOfActivity [statutorySource]]
    | none => .fact "Gesetzliche Kaufmannseigenschaft unabhängig vom Unternehmensgegenstand" .unknown [statutorySource]]

def Assessment.findings (a : Assessment) : List (Branch String) :=
  let subject := a.operation.business.operator ++ " · " ++ a.operation.business.id
  let eventTime := a.operation.atTime.tick?
  let company := a.companyRules
  let statutory := a.statutoryRightsAndDuties
  [⟨"merchant-rules-for-commercial-company",[companySource],subject,"Die kaufmännischen Vorschriften gelten für diese Handelsgesellschaft",
     company,if company.established then eventTime else none⟩,
   ⟨"statutory-merchant-rights-and-duties-preserved",[statutorySource],subject,
     "Die gesetzlichen Rechte und Pflichten des Formkaufmanns gelten unabhängig von den Voraussetzungen des § 1 Abs. 2",
     statutory,if statutory.established then eventTime else none⟩]

namespace Examples

open CommercialBusiness.Examples (establishedTrade)

def enterprise : CommercialBusiness.Assessment :=
  { establishedTrade with
    business := ⟨"Gesellschaft H6","Nordhafen GmbH"⟩
    requiresCommercialOrganisation := .no }

def statutory : StatutoryClassification := ⟨enterprise.business,"§ 13 Abs. 3 GmbHG",.yes,.yes⟩
def qualified : Assessment := ⟨enterprise,.yes,some statutory⟩
def foreignBasis : Assessment :=
  { qualified with statutoryClassification := some { statutory with entity := ⟨"Gesellschaft H7","Andere GmbH"⟩ } }
def unknownBasis : Assessment := { qualified with statutoryClassification := none }
def otherPurpose : Assessment :=
  { qualified with statutoryClassification := some { statutory with grantsMerchantStatusRegardlessOfActivity := .no } }

theorem commercial_company_rules_are_independent_of_the_section_one_threshold :
    qualified.companyRules.established ∧ enterprise.commercialBusiness.established false ∧
    ({ qualified with commercialCompany := .no } : Assessment).companyRules.established false := by decide

theorem statutory_rights_require_the_matching_independent_legal_classification :
    qualified.statutoryRightsAndDuties.established ∧ enterprise.commercialBusiness.established false ∧
    foreignBasis.statutoryRightsAndDuties.established false ∧
    otherPurpose.statutoryRightsAndDuties.established false ∧
    !unknownBasis.statutoryRightsAndDuties.established ∧ !unknownBasis.statutoryRightsAndDuties.established false := by decide

private def demo (id description : String) (a : Assessment) : PackageCase :=
  ⟨"hgb-companies-" ++ id,description,a.findings,a.operation.atTime.tick?,[],
    ["Die rechtliche Gesellschaftsform und die Anwendbarkeit ihrer besonderen Rechtsgrundlage sind Fallprämissen."]⟩

def cases : List PackageCase := [
  demo "statutory-merchant" "Die gesetzliche Einordnung der Gesellschaft ist festgestellt. Der Betrieb benötigt keine kaufmännische Einrichtung." qualified,
  demo "foreign-basis" "Die vorgelegte Einordnung betrifft einen anderen Rechtsträger." foreignBasis,
  demo "classification-open" "Die Stellung als Handelsgesellschaft ist festgestellt. Die gesonderte gesetzliche Einordnung bleibt offen." unknownBasis,
  demo "dependent-classification" "Die vorgelegte Einordnung gilt nachweislich nur abhängig von der ausgeübten Tätigkeit." otherPurpose,
  demo "no-company" "Die Einordnung als Handelsgesellschaft ist ausdrücklich widerlegt."
    { unknownBasis with commercialCompany := .no }
]

end Examples

def package : Package := ⟨"commercial-companies","Handelsgesellschaften und Formkaufleute nach § 6 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialCompanies
