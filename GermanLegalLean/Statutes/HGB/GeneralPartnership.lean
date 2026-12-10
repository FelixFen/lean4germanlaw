import GermanLegalLean.Statutes.HGB.CommercialBusiness
import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.GeneralPartnership

open BGB.AvoidanceGrounds (Observation)

abbrev definitionSource := "hgb.105.1.1.general-partnership-definition"
abbrev capacitySource := "hgb.105.2.1.can-acquire-rights-and-incur-obligations"
abbrev bgbSource := "hgb.105.3.1.supplementary-bgb-partnership-rules"

structure Partner where
  id : String
  liabilityUnrestrictedTowardsCreditors : Evidence
  deriving Repr

structure Company where
  business : CommercialBusiness.Assessment
  partnershipAgreement : Observation
  firm : String
  jointFirm : Evidence
  purposeIsTrade : Evidence
  partners : List Partner
  commercialRegisterEntry : Observation
  qualifyingBasisUnder107 : Evidence
  commencedExternalActivity : Observation
  consentOfAllPartners : Evidence
  deriving Repr

def Company.assessment (c : Company) : CompanyRegister.Assessment :=
  ⟨c.business.business.operator,c.business.atTime,c.business.pinnedVersionApplies⟩

def Company.constituted (c : Company) : Guard := .all [
  c.business.identityScope definitionSource,
  c.partnershipAgreement.seen c.business.atTime "Ein wirksamer Gesellschaftsvertrag besteht" [definitionSource],
  let ids := c.partners.map Partner.id
  .check "Mindestens zwei verschiedene und bestimmte Gesellschafter gehören der Gesellschaft an"
    (ids.length ≥ 2 && ids.eraseDups.length == ids.length && ids.all (!·.isEmpty)),
  .check "Die gemeinschaftliche Firma ist bezeichnet" (!c.firm.isEmpty),
  .fact "Unter dieser gemeinschaftlichen Firma soll die Gesellschaft auftreten" c.jointFirm [definitionSource],
  .all (c.partners.map fun partner =>
    .fact ("Die Haftung gegenüber Gesellschaftsgläubigern ist unbeschränkt: " ++ partner.id)
      partner.liabilityUnrestrictedTowardsCreditors [definitionSource])]

def Company.commercialPurpose (c : Company) : Guard := .all [
  c.business.scope definitionSource,
  .fact "Der Gesellschaftszweck ist der Betrieb eines Gewerbes" c.purposeIsTrade [definitionSource],
  c.business.commercialOrganisation definitionSource]

def Company.byCommercialPurpose (c : Company) : Guard := .all [
  c.constituted,
  c.commercialPurpose]

def Company.registered (c : Company) (source : String) : Guard :=
  c.commercialRegisterEntry.seen c.business.atTime
    "Die Gesellschaft selbst ist im Handelsregister als offene Handelsgesellschaft eingetragen" [source]

def Company.byOptionalRegistration (c : Company) : Guard := .all [
  c.constituted,
  .fact "Die Gesellschaft erfüllt die sachlichen Voraussetzungen der Eintragung nach § 107 Abs. 1 HGB"
    c.qualifyingBasisUnder107 [definitionSource],
  c.registered definitionSource]

def Company.isGeneralPartnership (c : Company) : Guard :=
  .any [c.byCommercialPurpose,c.byOptionalRegistration]

def Company.legalCapacity (c : Company) : Guard := .all [
  c.isGeneralPartnership,
  .any [
    c.registered capacitySource,
    .all [
      c.byCommercialPurpose,
      c.commencedExternalActivity.seen c.business.atTime "Die Gesellschaft hat am Rechtsverkehr teilgenommen" [capacitySource],
      .fact "Sämtliche Gesellschafter stimmten dieser Teilnahme am Rechtsverkehr zu"
        c.consentOfAllPartners [capacitySource]]]]

structure SupplementaryRule where
  provision : String
  belongsToBgbPartnershipLaw : Evidence
  differentRuleInThisHgbSection : Evidence
  compatibleByAnalogy : Evidence
  deriving Repr

def SupplementaryRule.applies (rule : SupplementaryRule) (company : Company) : Guard := .all [
  company.isGeneralPartnership,
  .check "Die Vorschrift, deren ergänzende Anwendung geprüft wird, ist bezeichnet" (!rule.provision.isEmpty),
  .fact "Die Vorschrift gehört zum Gesellschaftsrecht des BGB" rule.belongsToBgbPartnershipLaw [bgbSource],
  .deny (.fact "Der Erste Abschnitt des Zweiten Buches des HGB regelt diese Frage abweichend"
    rule.differentRuleInThisHgbSection [bgbSource]),
  .fact "Die Vorschrift passt bei entsprechender Anwendung auf die Struktur der offenen Handelsgesellschaft"
    rule.compatibleByAnalogy [bgbSource]]

end GermanLegalLean.HGB.GeneralPartnership
