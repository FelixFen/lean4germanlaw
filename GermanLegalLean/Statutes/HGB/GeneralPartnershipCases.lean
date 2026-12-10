import GermanLegalLean.Statutes.HGB.GeneralPartnership

namespace GermanLegalLean.HGB.GeneralPartnership
namespace Examples

def base := CommercialBusiness.Examples.establishedTrade
def companyBusiness := { base with business := ⟨"Geschäft A", "Kern und Linden OHG"⟩ }
def dateOfEntry : BGB.AvoidanceGrounds.Moment := ⟨date("2026-02-01"),0⟩
def partners : List Partner := [⟨"Elena Kern",.yes⟩,⟨"Franz Linden",.yes⟩]
def ohg : Company :=
  ⟨companyBusiness,.occurred ⟨date("2026-01-01"),0⟩,companyBusiness.business.operator,.yes,.yes,
    partners,.occurred dateOfEntry,.no,.absent,.no⟩
def noAgreement : Company := { ohg with partnershipAgreement := .absent }
def onePartner : Company := { ohg with partners := [⟨"Elena Kern",.yes⟩] }
def samePartnerTwice : Company := { ohg with partners := [⟨"Elena Kern",.yes⟩,⟨"Elena Kern",.yes⟩] }
def limitedPartner : Company := { ohg with partners := [⟨"Elena Kern",.yes⟩,⟨"Franz Linden",.no⟩] }
def liabilityOpen : Company := { ohg with partners := [⟨"Elena Kern",.yes⟩,⟨"Franz Linden",.unknown⟩] }
def corporatePartner : Company := { ohg with partners := [⟨"Kern Verwaltung GmbH",.yes⟩,⟨"Franz Linden",.yes⟩] }
def noJointFirm : Company := { ohg with jointFirm := .no }
def noCommercialPurpose : Company := { ohg with purposeIsTrade := .no }
def unregistered : Company := { ohg with commercialRegisterEntry := .absent }
def activeBeforeEntry : Company := { unregistered with commencedExternalActivity := .occurred dateOfEntry, consentOfAllPartners := .yes }
def withoutEveryone : Company := { activeBeforeEntry with consentOfAllPartners := .no }
def consentOpen : Company := { activeBeforeEntry with consentOfAllPartners := .unknown }
def smallBusiness := { companyBusiness with requiresCommercialOrganisation := .no }
def smallWithoutEntry : Company := { activeBeforeEntry with business := smallBusiness, qualifyingBasisUnder107 := .yes }
def smallWithEntry : Company := { smallWithoutEntry with commercialRegisterEntry := .occurred dateOfEntry }
def beforeOperations := { companyBusiness with operatesTrade := .no }
def plannedTrade : Company := { unregistered with business := beforeOperations }
def supplemental : SupplementaryRule := ⟨"§ 705 Abs. 1 BGB",.yes,.no,.yes⟩
def specialHgb : SupplementaryRule := ⟨"§ 715 Abs. 3 BGB",.yes,.yes,.yes⟩
def outsidePartnershipTitle : SupplementaryRule := ⟨"§ 433 BGB",.no,.no,.no⟩
def incompatible : SupplementaryRule := ⟨"§ 740 BGB",.yes,.no,.no⟩
def ruleOpen : SupplementaryRule := { supplemental with differentRuleInThisHgbSection := .unknown }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem general_partnership_requires_commercial_purpose_joint_firm_and_unlimited_liability :
    ohg.byCommercialPurpose.established ∧ plannedTrade.byCommercialPurpose.established ∧ corporatePartner.byCommercialPurpose.established ∧
    noAgreement.byCommercialPurpose.established false ∧ onePartner.byCommercialPurpose.established false ∧
    samePartnerTwice.byCommercialPurpose.established false ∧ noJointFirm.byCommercialPurpose.established false ∧
    noCommercialPurpose.byCommercialPurpose.established false ∧ limitedPartner.byCommercialPurpose.established false ∧
    !(liabilityOpen.isGeneralPartnership.established || liabilityOpen.isGeneralPartnership.established false) := by decide

theorem existing_general_partnership_has_capacity_as_separate_legal_subject :
    ohg.legalCapacity.established ∧ activeBeforeEntry.legalCapacity.established ∧
    unregistered.legalCapacity.established false ∧ withoutEveryone.legalCapacity.established false ∧
    smallWithoutEntry.legalCapacity.established false ∧ smallWithEntry.legalCapacity.established ∧
    !(consentOpen.legalCapacity.established || consentOpen.legalCapacity.established false) := by decide

theorem bgb_partnership_law_applies_only_where_no_different_hgb_rule :
    (supplemental.applies ohg).established ∧ (supplemental.applies smallWithEntry).established ∧
    (specialHgb.applies ohg).established false ∧ (outsidePartnershipTitle.applies ohg).established false ∧
    (incompatible.applies ohg).established false ∧
    !(ruleOpen.applies ohg).established ∧ !(ruleOpen.applies ohg).established false := by decide

private def row (id details : String) (c : Company) (rule : SupplementaryRule := supplemental) : BGB.PackageCase :=
  let a := c.assessment
  ⟨"hgb-general-partnership-" ++ id,details,[
    a.finding definitionSource [definitionSource] "Die Gesellschaft erfüllt die Merkmale der offenen Handelsgesellschaft nach § 105 Abs. 1 HGB"
      c.byCommercialPurpose,
    a.finding "general-partnership-status" [definitionSource] "Die Gesellschaft hat den Status einer offenen Handelsgesellschaft"
      c.isGeneralPartnership,
    a.finding capacitySource [capacitySource] "Die Gesellschaft kann selbst Rechte erwerben und Verbindlichkeiten eingehen"
      c.legalCapacity,
    a.finding bgbSource [bgbSource] "Die bezeichnete Vorschrift des BGB-Gesellschaftsrechts ist entsprechend anzuwenden"
      (rule.applies c)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "registered" "Die eingetragene Gesellschaft betreibt ein Handelsgewerbe unter gemeinsamer Firma mit unbeschränkt haftenden Gesellschaftern." ohg,
  row "no-partnership-agreement" "Es fehlt der wirksame Gesellschaftsvertrag." noAgreement,
  row "one-partner" "Die als Gesellschaft bezeichnete Organisation hat nur einen Gesellschafter." onePartner,
  row "duplicate-partner" "Dieselbe Person wird zweimal als Gesellschafter bezeichnet." samePartnerTwice,
  row "limited-partner" "Eine Haftungsbeschränkung gegenüber den Gesellschaftsgläubigern gilt für einen Gesellschafter." limitedPartner,
  row "open-liability" "Ob ein Gesellschafter den Gläubigern unbeschränkt haftet, ist ungeklärt." liabilityOpen,
  row "corporate-partner" "Eine GmbH haftet als Gesellschafterin der OHG mit ihrem gesamten eigenen Vermögen." corporatePartner,
  row "no-common-firm" "Die Gesellschafter verfolgen den Zweck ohne gemeinsame Firma." noJointFirm,
  row "no-commercial-purpose" "Der Gesellschaftszweck erfasst kein Handelsgewerbe." noCommercialPurpose,
  row "planned-trade" "Das vereinbarte Handelsgewerbe wird vorbereitet. Die Gesellschaft ist noch nicht nach außen entstanden." plannedTrade,
  row "not-externally-established" "Es fehlen Handelsregistereintragung und Teilnahme am Rechtsverkehr." unregistered,
  row "participation-before-entry" "Alle Gesellschafter stimmen der Teilnahme am Rechtsverkehr vor Handelsregistereintragung zu." activeBeforeEntry,
  row "no-unanimous-agreement" "Die Gesellschaft nimmt vor der Eintragung ohne Zustimmung aller Gesellschafter am Rechtsverkehr teil." withoutEveryone,
  row "consent-open" "Die Zustimmung aller Gesellschafter zur vorzeitigen Teilnahme ist ungeklärt." consentOpen,
  row "small-trade-without-entry" "Die kleingewerbliche Gesellschaft erfüllt die sachlichen Voraussetzungen, wurde aber noch nicht als OHG eingetragen." smallWithoutEntry,
  row "small-trade-with-entry" "Die kleingewerbliche Gesellschaft wurde nach § 107 Abs. 1 als OHG eingetragen." smallWithEntry,
  row "special-hgb-rule" "Die OHG-Geschäftsführung ist im HGB abweichend geregelt." ohg specialHgb,
  row "not-bgb-partnership-rule" "Die genannte Vorschrift gehört zum Kaufrecht und wird nicht über § 105 Abs. 3 HGB einbezogen." ohg outsidePartnershipTitle,
  row "incompatible-bgb-rule" "Die Regel für die nicht rechtsfähige Gesellschaft passt auf eine OHG nicht entsprechend." ohg incompatible,
  row "special-rule-open" "Ob die konkrete Rechtsfrage im Ersten Abschnitt des Zweiten Buches abweichend geregelt ist, bleibt offen." ohg ruleOpen
]

end Examples

def package : BGB.Package :=
  ⟨"general-partnership","Begriff, Rechtsfähigkeit und ergänzendes BGB-Gesellschaftsrecht nach § 105 HGB",Examples.cases⟩

end GermanLegalLean.HGB.GeneralPartnership
