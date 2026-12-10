import GermanLegalLean.Statutes.HGB.PartnershipAdmissionLiability
import GermanLegalLean.Statutes.HGB.FormerHolderAfterLiabilityCases

namespace GermanLegalLean.HGB.PartnershipAdmissionLiability.Examples

open BGB (PackageCase)
open BGB.AvoidanceGrounds (Moment)
open CompanyRegister (Assessment)
open AcquirerLiabilityOnFirmContinuation (BusinessObligation)
open FormerHolderAfterLiability (ClaimReview Protection)


def review : Assessment :=
  ⟨"Eintritt in das Geschäft eines Einzelkaufmanns",⟨date("2033-12-10"),0⟩,.yes⟩
def admissionTime := AcquirerLiabilityOnFirmContinuation.Examples.acquiredAt
def take :=
  { AcquirerLiabilityOnFirmContinuation.Examples.takeover with
    assessment := review
    newHolder := "Nordlicht KG"
    takeoverAt := .occurred admissionTime
    nameAfterTakeover := "Nordlicht KG"
    publicContinuityOfFirm := .no }
def debt := AcquirerLiabilityOnFirmContinuation.Examples.debt
def receivable := AcquirerLiabilityOnFirmContinuation.Examples.receivable

def limited : Admission := ⟨take,"Andere Person",.limited,.generalPartner,.limitedPartner,.yes,.yes⟩
def enteredAsLimited : Admission := { limited with entrantRole := .limitedPartner, formerHolderRole := .generalPartner }
def general : Admission :=
  { limited with
    business := { take with newHolder := "Nordlicht OHG" }
    legalForm := .general
    formerHolderRole := .generalPartner }
def oldName : Admission :=
  { limited with business := { take with nameAfterTakeover := "Velora Maschinenhandel KG", publicContinuityOfFirm := .yes } }
def smallBusiness : Admission := { limited with formerHolderSoleMerchant := .no }
def departed : Admission := { limited with formerHolderRole := .nonpartner }
def noAdmission : Admission := { limited with entrantRole := .nonpartner }
def newCompanyWithoutBusiness : Admission := { limited with business := { take with continuedOperatingCore := .no } }
def uncertainForm : Admission := { limited with legalForm := .unresolved }
def notPartnership : Admission := { limited with legalForm := .other }
def wrongDebt := { debt with business := "Geschäft B" }

def agreementId := "Vereinbarung der Gesellschafter"
def privateTerms : ContraryTerms := ⟨agreementId,take.business,take.newHolder,.yes,.yes,none,none⟩
def memberNotice : PartnerNotice :=
  ⟨⟨agreementId,limited.entrant,debt.counterparty,.occurred admissionTime,.yes,.yes⟩,.yes⟩
def noticed : ContraryTerms := { privateTerms with notice := some memberNotice }
def nonMemberNotice : ContraryTerms :=
  { privateTerms with notice := some { memberNotice with senderIsPartner := .no } }
def unresolvedSender : ContraryTerms :=
  { privateTerms with notice := some { memberNotice with senderIsPartner := .unknown } }
def differentRecipient : ContraryTerms :=
  { privateTerms with notice := some { memberNotice with notice := { memberNotice.notice with recipient := "Fremder Gläubiger" } } }
def debtorNotified : ContraryTerms :=
  { privateTerms with notice := some { memberNotice with notice := { memberNotice.notice with recipient := receivable.counterparty } } }
def registerProof :=
  let template := AcquirerLiabilityOnFirmContinuation.Examples.registerProof
  { template with
    facts := { template.facts with factId := agreementId, partyInWhoseAffairs := take.newHolder }
    subjectId := agreementId }
def publishedTerms : ContraryTerms := { privateTerms with register := some ⟨registerProof,.yes⟩ }
def unpublishedTerms : ContraryTerms :=
  { privateTerms with register := some ⟨{ registerProof with published := .absent },.yes⟩ }
def noContract : ContraryTerms := { publishedTerms with legallyAgreed := .no }

def registeredAt : Moment := ⟨date("2026-10-27"),0⟩
def finalDay : Moment := ⟨date("2031-10-27"),86399⟩
def firstAfter : Moment := ⟨date("2031-10-28"),0⟩
def claim : ClaimReview :=
  ⟨review,debt.id,take.oldHolder,.occurred ⟨date("2030-09-10"),0⟩,.no⟩
def registration : PartnershipRegistration := ⟨take.newHolder,.occurred registeredAt,.yes,.yes⟩
def former : FormerMerchant :=
  ⟨limited,debt,.noContraryAgreement,claim,registration,{ complete := .yes },[],.yes,.none⟩
def stillGenerallyLiable : FormerMerchant :=
  { former with admission := enteredAsLimited }
def noCompanyLiability : FormerMerchant := { former with terms := .agreed noticed }
def notRegistered : FormerMerchant := { former with registration := { registration with entered := .absent } }
def anotherCompanyRegistered : FormerMerchant :=
  { former with registration := { registration with partnership := "Andere Gesellschaft" } }
def mereOldOwnerChange : FormerMerchant :=
  { former with registration := { registration with recordsFormedPartnership := .no } }
def preservation (time : Moment) : Protection := ⟨.finalJudgment,debt.id,take.oldHolder,.occurred time,.yes⟩
def preservedLastDay : FormerMerchant := { former with steps := [preservation finalDay] }
def lateTitle : FormerMerchant := { former with steps := [preservation firstAfter] }
def managing : FormerMerchant := { former with management := .managesPartnership }
def managingPartnerCompany : FormerMerchant := { former with management := .managesMember "Nordlicht Verwaltung GmbH" }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem the_partnership_assumes_eligible_business_debts_independently_of_the_name :
    (liableFor limited debt .noContraryAgreement).established ∧
    (liableFor general debt .noContraryAgreement).established ∧
    (liableFor enteredAsLimited debt .noContraryAgreement).established ∧
    (liableFor oldName debt .noContraryAgreement).established ∧
    (liableFor smallBusiness debt .noContraryAgreement).established false ∧
    (liableFor departed debt .noContraryAgreement).established false ∧
    (liableFor noAdmission debt .noContraryAgreement).established false ∧
    (liableFor newCompanyWithoutBusiness debt .noContraryAgreement).established false ∧
    (liableFor notPartnership debt .noContraryAgreement).established false ∧
    (liableFor limited wrongDebt .noContraryAgreement).established false ∧
    !((liableFor uncertainForm debt .noContraryAgreement).established ||
      (liableFor uncertainForm debt .noContraryAgreement).established false) := by decide

theorem the_receivable_fiction_benefits_the_partnership_against_the_right_debtor :
    (deemedTransferredToPartnership limited receivable .noContraryAgreement).established ∧
    (deemedTransferredToPartnership oldName receivable .noContraryAgreement).established ∧
    (deemedTransferredToPartnership limited debt .noContraryAgreement).established false ∧
    (deemedTransferredToPartnership limited receivable (.agreed noticed)).established ∧
    (deemedTransferredToPartnership limited receivable (.agreed debtorNotified)).established false := by decide

theorem an_agreement_against_the_third_party_requires_publication_or_partner_notice :
    (publishedTerms.opposable limited debt).established ∧ (noticed.opposable limited debt).established ∧
    (privateTerms.opposable limited debt).established false ∧
    (unpublishedTerms.opposable limited debt).established false ∧
    (nonMemberNotice.opposable limited debt).established false ∧
    (differentRecipient.opposable limited debt).established false ∧
    (noContract.opposable limited debt).established false ∧
    !((unresolvedSender.opposable limited debt).established || (unresolvedSender.opposable limited debt).established false) := by decide

theorem the_former_holder_must_become_limited_and_the_partnership_registration_starts_the_period :
    former.starts.established ∧ former.released.established ∧
    noCompanyLiability.starts.established false ∧ stillGenerallyLiable.starts.established false ∧
    notRegistered.starts.established false ∧ notRegistered.released.established false ∧
    anotherCompanyRegistered.starts.established false ∧ mereOldOwnerChange.starts.established false ∧
    preservedLastDay.released.established false ∧ lateTitle.released.established := by decide

theorem management_in_either_statutory_capacity_leaves_the_limitation_available :
    managing.managementDoesNotBar.established ∧ managing.released.established ∧
    managingPartnerCompany.managementDoesNotBar.established ∧ managingPartnerCompany.released.established ∧
    ({ stillGenerallyLiable with management := .managesPartnership }).managementDoesNotBar.established false := by decide

theorem relief_from_former_ownership_liability_leaves_independent_limited_partner_liability :
    former.released.established ∧ (former.limitedPartnerLiabilityPreserved .yes).established ∧
    (former.limitedPartnerLiabilityPreserved .no).established false ∧
    (stillGenerallyLiable.limitedPartnerLiabilityPreserved .yes).established false ∧
    !((former.limitedPartnerLiabilityPreserved .unknown).established ||
      (former.limitedPartnerLiabilityPreserved .unknown).established false) := by decide

private def row (id details source finding : String) (guard : Guard) : PackageCase :=
  ⟨"hgb-partner-admission-" ++ id,details,
    [review.finding source [source] finding guard],review.asOf.tick?,[],[]⟩

private def liability (id details : String) (a : Admission) (o : BusinessObligation) : PackageCase :=
  row id details debtsSource "Die Gesellschaft haftet für die konkret bezeichnete Altverbindlichkeit"
    (liableFor a o .noContraryAgreement)

private def fiction (id details : String) (a : Admission) (o : BusinessObligation) (terms : TermsEvidence) : PackageCase :=
  row id details claimsSource "Die Forderung gilt dem Schuldner gegenüber als auf die Gesellschaft übergegangen"
    (deemedTransferredToPartnership a o terms)

private def opposability (id details : String) (terms : ContraryTerms) : PackageCase :=
  row id details exclusionSource "Die abweichende Vereinbarung wirkt gegenüber diesem Dritten" (terms.opposable limited debt)

private def started (id details : String) (m : FormerMerchant) : PackageCase :=
  row id details periodSource "Die Eintragung der Gesellschaft setzt die Nachhaftungsfrist in Lauf" m.starts

private def released (id details : String) (m : FormerMerchant) : PackageCase :=
  row id details periodSource "Die frühere Inhaberhaftung endet mit der entsprechend angewendeten Frist" m.released

private def management (id details : String) (m : FormerMerchant) : PackageCase :=
  row id details managementSource "Die Nachhaftungsbegrenzung gilt trotz der beschriebenen Geschäftsführungsrolle"
    m.managementDoesNotBar

private def preserved (id details : String) (m : FormerMerchant) (underPartnerRules : Evidence) : PackageCase :=
  row id details preservedSource "Die gesondert begründete Kommanditistenhaftung besteht fort"
    (m.limitedPartnerLiabilityPreserved underPartnerRules)

def cases : List PackageCase := [
  liability "general-partner-enters-kg" "Ein persönlich haftender Gesellschafter tritt ein und die KG führt das Einzelgeschäft fort." limited debt,
  liability "partner-enters-ohg" "Der Eintritt führt zu einer offenen Handelsgesellschaft." general debt,
  liability "limited-partner-enters" "Die aufgenommene Person wird Kommanditist und der Einzelkaufmann bleibt persönlich haftend beteiligt." enteredAsLimited debt,
  liability "prior-name-retained" "Neben dem Geschäft bleibt der prägende Teil der bisherigen Firma erhalten." oldName debt,
  liability "no-merchant-before-admission" "Der bisherige Einzelunternehmer war kein Kaufmann." smallBusiness debt,
  liability "former-owner-entirely-leaves" "Der alte Inhaber übergibt den Betrieb und bleibt an der Gesellschaft unbeteiligt." departed debt,
  liability "nonpartner-joins" "Eine Person wirkt mit, wird aber nicht Gesellschafter." noAdmission debt,
  liability "irrelevant-business-assets" "Die Gesellschaft übernimmt den Kern des Einzelhandelsgeschäfts nicht." newCompanyWithoutBusiness debt,
  liability "other-entity" "Die übernehmende Gesellschaft ist keine der erfassten Personenhandelsgesellschaften." notPartnership debt,
  liability "different-debt" "Die Verbindlichkeit entstand im Betrieb eines anderen Geschäfts." limited wrongDebt,
  liability "legal-form-open" "Die erfasste handelsgesellschaftliche Rechtsform ist ungeklärt." uncertainForm debt,
  fiction "receivable-no-old-firm" "Die Forderung stammt aus dem Betrieb des Einzelkaufmanns und die Firma ändert sich." limited receivable .noContraryAgreement,
  fiction "receivable-old-firm" "Die betriebliche Forderung bleibt auch bei Beibehaltung der bisherigen Firma erfasst." oldName receivable .noContraryAgreement,
  fiction "not-a-business-receivable" "Die geprüfte Position ist eine Verbindlichkeit des Vorinhabers." limited debt .noContraryAgreement,
  fiction "notice-only-to-another-creditor" "Die abweichende Vereinbarung wurde einer anderen Person mitgeteilt." limited receivable (.agreed noticed),
  fiction "agreement-notified-to-debtor" "Der betroffene Schuldner wurde durch einen Gesellschafter über die abweichende Vereinbarung informiert." limited receivable (.agreed debtorNotified),
  opposability "registered-and-disclosed" "Die abweichende Vereinbarung ist wirksam, eingetragen und zutreffend bekannt gemacht." publishedTerms,
  opposability "notified-by-partner" "Ein Gesellschafter hat den betroffenen Dritten rechtzeitig unmittelbar informiert." noticed,
  opposability "internal-only" "Die Vereinbarung wurde intern getroffen und weder bekannt gemacht noch mitgeteilt." privateTerms,
  opposability "unpublished-entry" "Zur Registereintragung fehlt die Bekanntmachung." unpublishedTerms,
  opposability "notified-by-nonpartner" "Der Mitteilende gehört der Gesellschaft nicht an." nonMemberNotice,
  opposability "sender-status-uncertain" "Die Gesellschafterstellung der mitteilenden Person ist ungeklärt." unresolvedSender,
  opposability "notice-to-different-creditor" "Ein Gesellschafter informiert nur einen anderen Gläubiger." differentRecipient,
  opposability "publication-without-valid-agreement" "Der Registerbekanntmachung liegt keine wirksame Vereinbarung zugrunde." noContract,
  started "registered-partnership" "Die KG wird eingetragen und der frühere Inhaber ist Kommanditist." former,
  started "former-owner-remains-general-partner" "Der frühere Inhaber bleibt persönlich haftender Gesellschafter." stillGenerallyLiable,
  started "company-not-liable" "Ein wirksamer Haftungsausschluss schließt die Haftung der Gesellschaft gegenüber diesem Gläubiger aus." noCompanyLiability,
  started "company-not-registered" "Die maßgebliche Gesellschaft ist noch nicht eingetragen." notRegistered,
  started "wrong-partnership-registered" "Die Eintragung betrifft eine andere Gesellschaft." anotherCompanyRegistered,
  started "former-name-update-only" "Der Eintrag dokumentiert lediglich eine Änderung einer alten Einzelkaufmannsfirma." mereOldOwnerChange,
  released "limitation-elapsed" "Die Frist ist abgelaufen und es fehlt eine wirksame Erhaltungshandlung." former,
  released "claim-preserved-last-day" "Ein Titel gegen den früheren Inhaber liegt am letzten Tag der Frist vor." preservedLastDay,
  released "claim-title-after-expiry" "Der Titel gegen den früheren Inhaber wird erst nach Fristablauf erlangt." lateTitle,
  management "manages-kg" "Der frühere Inhaber wird Kommanditist und führt die Geschäfte der KG." managing,
  management "manages-member-company" "Der frühere Inhaber führt die Geschäfte einer an der KG beteiligten GmbH." managingPartnerCompany,
  management "manager-is-general-partner" "Der frühere Inhaber führt zwar Geschäfte, bleibt aber persönlich haftender Gesellschafter."
    { stillGenerallyLiable with management := .managesPartnership },
  preserved "limited-partner-separate-liability" "Trotz Enthaftung als früherer Inhaber besteht eine unabhängig begründete Kommanditistenhaftung." former .yes,
  preserved "no-separate-limited-partner-liability" "Nach den einschlägigen Kommanditistenregeln besteht keine gesonderte Haftung." former .no,
  preserved "separate-liability-facts-unproved" "Die Voraussetzungen einer eigenständigen Kommanditistenhaftung sind noch ungeklärt." former .unknown
]

end GermanLegalLean.HGB.PartnershipAdmissionLiability.Examples

namespace GermanLegalLean.HGB.PartnershipAdmissionLiability

def package : BGB.Package :=
  ⟨"partnership-admission-liability","Haftung bei Eintritt in das Geschäft eines Einzelkaufmanns nach § 28 HGB",Examples.cases⟩

end GermanLegalLean.HGB.PartnershipAdmissionLiability
