import GermanLegalLean.Statutes.HGB.CommercialFirm

namespace GermanLegalLean.HGB.CommercialFirm.Examples

open BGB (Branch PackageCase)
open BGB.AvoidanceGrounds (Moment)

def reviewTime : Moment := CommercialBusiness.Examples.evaluation
def adoptedAt : Moment := ⟨date("2026-03-01"),0⟩
def future : Moment := ⟨date("2027-01-03"),0⟩

def adopted : CommercialFirm.Assessment :=
  ⟨CommercialBusiness.Examples.establishedTrade,.ordinary,"Kern Maschinenbau e.K.",
    .adoption .yes (.occurred adoptedAt) .absent⟩

def renamed : CommercialFirm.Assessment :=
  { adopted with nameEvidence := .adoption .yes (.occurred adoptedAt) (.occurred reviewTime) }

def nameNotYetUsed : CommercialFirm.Assessment :=
  { adopted with nameEvidence := .adoption .yes (.occurred future) .absent }

def branding : CommercialFirm.Assessment := { adopted with name := "Kern Premium", nameEvidence := .promotionalOnly }

def privateName : CommercialFirm.Assessment :=
  { adopted with
    name := adopted.operation.business.operator
    nameEvidence := .adoption .no (.occurred adoptedAt) .absent }

def undeterminedName : CommercialFirm.Assessment := { adopted with nameEvidence := .unresolved }

def nonMerchant : CommercialFirm.Assessment := { adopted with merchantBasis := .excluded }

def unknownMerchant : CommercialFirm.Assessment := { adopted with merchantBasis := .unresolved }

def noName : CommercialFirm.Assessment := { adopted with name := "  " }

def elective : CommercialFirm.Assessment :=
  let registered := RegisteredMerchant.Examples.registered
  let entry := RegisteredMerchant.Examples.entry
  ⟨registered.operation, .elective registered.register, entry.firm, .register entry⟩

def electiveNotRegistered : CommercialFirm.Assessment :=
  { elective with merchantBasis := .elective (.absent .yes) }

def differentEntry : CommercialFirm.Assessment :=
  { elective with name := "Ein anderes Unternehmen e.K." }

def company : CommercialFirm.Assessment :=
  let classification := CommercialCompanies.Examples.qualified
  ⟨classification.operation,.company .no classification.statutoryClassification,
    classification.operation.business.operator,.adoption .yes (.occurred adoptedAt) .absent⟩

def plaintiff : ProceedingDesignation :=
  ⟨adopted,.plaintiff,adopted.name,adopted.operation.business,.yes⟩

def defendant : ProceedingDesignation := { plaintiff with side := .defendant }

def companyPlaintiff : ProceedingDesignation :=
  ⟨company,.plaintiff,company.name,company.operation.business,.yes⟩

def electiveDefendant : ProceedingDesignation :=
  ⟨elective,.defendant,elective.name,elective.operation.business,.yes⟩

def plaintiffOtherName : ProceedingDesignation :=
  { plaintiff with nameStated := adopted.operation.business.operator }

def defendantOtherName : ProceedingDesignation :=
  { defendant with nameStated := adopted.operation.business.operator }

def defendantBrand : ProceedingDesignation :=
  { defendant with firm := branding, nameStated := branding.name }

def priorOwnerAsParty : ProceedingDesignation :=
  { defendant with party := { adopted.operation.business with operator := "Frühere Inhaberin" } }

def nameDisputed : ProceedingDesignation :=
  { plaintiff with identifiesPartyFromRecord := .disputed }

def otherPartyAlreadyIdentified : ProceedingDesignation :=
  { defendant with identifiesPartyFromRecord := .no }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem a_firm_is_the_name_of_its_merchant_in_business_and_signature :
    adopted.isFirm.established ∧ elective.isFirm.established ∧ company.isFirm.established ∧
    electiveNotRegistered.isFirm.established false ∧ differentEntry.isFirm.established false ∧
    branding.isFirm.established false ∧ privateName.isFirm.established false ∧ nonMerchant.isFirm.established false ∧
    renamed.isFirm.established false ∧ nameNotYetUsed.isFirm.established false ∧ noName.isFirm.established false ∧
    !(undeterminedName.isFirm.established || undeterminedName.isFirm.established false) ∧
    !(unknownMerchant.isFirm.established || unknownMerchant.isFirm.established false) := by decide

theorem merchant_may_claim_under_current_firm_that_identifies_the_party :
    plaintiff.suesUnderFirm.established ∧ companyPlaintiff.suesUnderFirm.established ∧
    defendant.suesUnderFirm.established false ∧ plaintiffOtherName.suesUnderFirm.established false ∧
    !(nameDisputed.suesUnderFirm.established || nameDisputed.suesUnderFirm.established false) := by decide

theorem current_firm_can_designate_its_holder_as_defendant :
    defendant.suedUnderFirm.established ∧ electiveDefendant.suedUnderFirm.established ∧
    plaintiff.suedUnderFirm.established false ∧ defendantOtherName.suedUnderFirm.established false ∧
    defendantBrand.suedUnderFirm.established false ∧ priorOwnerAsParty.suedUnderFirm.established false ∧
    otherPartyAlreadyIdentified.suedUnderFirm.established false := by decide

private def row (id details source finding : String) (a : CommercialFirm.Assessment) (guard : Guard) : PackageCase :=
  let assessment : CompanyRegister.Assessment := ⟨a.operation.business.operator, a.operation.atTime, a.operation.pinnedVersionApplies⟩
  ⟨"hgb-commercial-firm-" ++ id, details, [assessment.finding source [source] finding guard],
    a.operation.atTime.tick?, [], []⟩

private def firm (id details : String) (a : CommercialFirm.Assessment) : PackageCase :=
  row id details definitionSource "Die Bezeichnung ist die Firma des bezeichneten Kaufmanns" a a.isFirm

private def action (id details : String) (p : ProceedingDesignation) : PackageCase :=
  row id details plaintiffSource "Der Unternehmensträger kann in diesem Verfahren unter seinem Firmennamen klagen"
    p.firm p.suesUnderFirm

private def defence (id details : String) (p : ProceedingDesignation) : PackageCase :=
  row id details defendantSource "Der Unternehmensträger kann in diesem Verfahren unter seinem Firmennamen verklagt werden"
    p.firm p.suedUnderFirm

def cases : List PackageCase := [
  firm "merchant-adopts-firm" "Ein Istkaufmann führt den Namen für seine Geschäfte und als Unterschriftsnamen." adopted,
  firm "registered-elective-merchant" "Der Name steht im wirksamen Registereintrag des Kannkaufmanns." elective,
  firm "statutory-company" "Die GmbH führt ihren Namen im Geschäftsverkehr und ist kraft Rechtsform ein Formkaufmann." company,
  firm "optional-registration-absent" "Die für die Kaufmannseigenschaft des Kleingewerbes notwendige Eintragung fehlt." electiveNotRegistered,
  firm "another-names-entry" "Der Registerauszug belegt eine andere Bezeichnung als die geprüfte." differentEntry,
  firm "advertising-brand" "Ein Werbekennzeichen wird ausschließlich für eine Produktlinie verwendet." branding,
  firm "civil-name-only" "Der private Name wird für diesen Betrieb nicht als Firmenname geführt." privateName,
  firm "nonmerchant-trade" "Eine Person ohne Kaufmannseigenschaft verwendet eine namensähnliche Werbebezeichnung." nonMerchant,
  firm "ceased-name" "Die bisherige Namensführung endet mit einer wirksamen Umfirmierung." renamed,
  firm "future-name" "Die wirksame Annahme der Bezeichnung erfolgt erst nach dem Stichtag." nameNotYetUsed,
  firm "empty-name" "Die vorgelegte Bezeichnung besteht aus Leerzeichen." noName,
  firm "assignment-open" "Die Bezeichnung ist bekannt, ihre Funktion im Geschäftsverkehr bleibt offen." undeterminedName,
  firm "status-open" "Die Geschäftsbezeichnung ist belegt, die Kaufmannseigenschaft bleibt offen." unknownMerchant,
  action "firm-as-plaintiff" "Der Einzelkaufmann klagt unter seiner eindeutig zugeordneten Firma." plaintiff,
  action "company-as-plaintiff" "Die GmbH klagt unter der Firma, die sie als Rechtsträger bezeichnet." companyPlaintiff,
  action "wrong-side-for-plaintiff" "Die benannte Person steht in der Klageschrift auf der Beklagtenseite." defendant,
  action "civil-name-plaintiff" "Die Klageschrift verwendet allein den bürgerlichen Namen des Einzelkaufmanns." plaintiffOtherName,
  action "plaintiff-identity-disputed" "Die Unterlagen lassen die Zuordnung der Klägerfirma zum behaupteten Unternehmensträger streitig." nameDisputed,
  defence "firm-as-defendant" "Die Klageschrift bezeichnet den eindeutig ermittelbaren Einzelkaufmann mit seiner Firma." defendant,
  defence "registered-defendant" "Der eingetragene Kannkaufmann ist unter seiner eigenen Firma bezeichnet." electiveDefendant,
  defence "wrong-side-for-defendant" "Die benannte Person steht in der Klageschrift auf der Klägerseite." plaintiff,
  defence "civil-name-defendant" "Die Klageschrift verwendet den bürgerlichen Namen des eindeutig identifizierten Einzelkaufmanns." defendantOtherName,
  defence "brand-as-defendant" "Ein bloßes Produktkennzeichen wird als Beklagtenbezeichnung verwendet." defendantBrand,
  defence "former-owner-as-defendant" "Bezeichnet ist die aktuelle Firma, der behauptete Beklagte war jedoch ihr früherer Inhaber." priorOwnerAsParty,
  defence "defendant-identified-otherwise" "Die Klageschrift samt Anlagen bezeichnet inhaltlich eine andere Person." otherPartyAlreadyIdentified
]

end GermanLegalLean.HGB.CommercialFirm.Examples

namespace GermanLegalLean.HGB.CommercialFirm

def package : BGB.Package :=
  ⟨"commercial-firm", "Handelsfirma und Parteibezeichnung nach § 17 HGB", Examples.cases⟩

end GermanLegalLean.HGB.CommercialFirm
