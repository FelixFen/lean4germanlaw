import GermanLegalLean.Statutes.HGB.AcquirerLiabilityOnFirmContinuation
import GermanLegalLean.Statutes.HGB.CommercialRegisterPublicityCases

namespace GermanLegalLean.HGB.AcquirerLiabilityOnFirmContinuation.Examples

open BGB (PackageCase)
open BGB.AvoidanceGrounds (Moment)
open CompanyRegister (Assessment)
open CommercialRegisterPublicity (RegisterEvidence)

def review : Assessment :=
  ⟨"Erwerberhaftung · Betriebsübernahme",CommercialBusiness.Examples.evaluation,.yes⟩
def acquiredAt : Moment := CommercialRegisterPublicity.Examples.entryTime
def debtAroseAt : Moment := ⟨date("2026-03-01"),0⟩
def late : Moment := ⟨date("2027-01-03"),0⟩

def takeover : BusinessTakeover :=
  ⟨review,"Maschinenhandel A","Vorinhaber","Erwerber","Velora Maschinenhandel e.K.","Velora Maschinenhandel e.K.",
    .yes,.yes,.yes,.occurred acquiredAt,.yes,.yes,.outsideOpenedInsolvency⟩

def debt : BusinessObligation :=
  ⟨"Restwerklohn",takeover.business,takeover.oldHolder,"Werkunternehmer",.owedByFormerHolder,.occurred debtAroseAt,.yes⟩
def receivable : BusinessObligation :=
  { debt with id := "Kaufpreis", counterparty := "Warenkunde", direction := .owedToFormerHolder }

def sameCoreWithSuffix : BusinessTakeover :=
  { takeover with nameAfterTakeover := "Velora Maschinenhandel Nachfolger e.K." }
def assetSale : BusinessTakeover := { takeover with continuedOperatingCore := .no }
def marketingOnly : BusinessTakeover := { takeover with previousNameUsedAsFirm := .no }
def newFirm : BusinessTakeover :=
  { takeover with nameAfterTakeover := "Firmenhandel Nord KG", publicContinuityOfFirm := .no }
def publicContinuityUnclear : BusinessTakeover := { takeover with publicContinuityOfFirm := .unknown }
def inherited : BusinessTakeover := { takeover with acquiredInterVivos := .no }
def acquiredFromEstate : BusinessTakeover := { takeover with saleContext := .insolvencyAdministrator }
def acquiredInSelfAdministration : BusinessTakeover := { takeover with saleContext := .debtorInSelfAdministration }
def openedProceedingsUnclear : BusinessTakeover := { takeover with saleContext := .unresolved }
def privateDebt : BusinessObligation := { debt with aroseInBusinessOperation := .no }
def otherBusinessDebt : BusinessObligation := { debt with business := "Geschäft B" }
def successorDebt : BusinessObligation := { debt with arose := .occurred review.asOf }

def consent : ContinuationConsent :=
  ⟨takeover.oldHolder,takeover.business,takeover.oldFirm,takeover.newHolder,.yes,.yes,.occurred acquiredAt⟩
def byHeirs : ContinuationConsent := { consent with consentingParty := "Verfügungsbefugte Erben" }
def noConsent : ContinuationConsent := { consent with permissionForSameFirm := .no }
def elsewhere : ContinuationConsent := { consent with acquirer := "Anderer Erwerber" }
def consentUnclear : ContinuationConsent := { consent with holderOrAuthorisedHeirs := .unknown }

def agreementId := "Vereinbarung über Altverbindlichkeiten"
def privateTerms : ContraryAgreement :=
  ⟨agreementId,takeover.business,takeover.oldHolder,takeover.newHolder,.yes,.yes,none,none⟩
def registerProof : RegisterEvidence :=
  let base := CommercialRegisterPublicity.Examples.register
  { base with
    facts := { base.facts with factId := agreementId, partyInWhoseAffairs := takeover.newHolder }
    subjectId := agreementId }
def publishedTerms : ContraryAgreement := { privateTerms with registerEntry := some ⟨registerProof,.yes⟩ }
def unpublishedTerms : ContraryAgreement :=
  { privateTerms with registerEntry := some ⟨{ registerProof with published := .absent },.yes⟩ }
def wrongEntry : ContraryAgreement :=
  { privateTerms with registerEntry := some ⟨{ registerProof with subjectId := "Andere Vereinbarung" },.yes⟩ }
def wrongRegisterSubject : ContraryAgreement :=
  { privateTerms with registerEntry := some ⟨{ registerProof with
      facts := { registerProof.facts with partyInWhoseAffairs := "Fremder Unternehmensträger" } },.yes⟩ }
def tooLateToPublish : ContraryAgreement := { privateTerms with registerEntry := some ⟨registerProof,.no⟩ }
def contestedTiming : ContraryAgreement := { privateTerms with registerEntry := some ⟨registerProof,.unknown⟩ }
def attemptedWithoutAgreement : ContraryAgreement := { publishedTerms with legallyAgreed := .no }

def sellerNotice : PartyNotification :=
  ⟨agreementId,takeover.oldHolder,debt.counterparty,.occurred acquiredAt,.yes,.yes⟩
def notified : ContraryAgreement := { privateTerms with directNotice := some sellerNotice }
def notifiedByBuyer : ContraryAgreement :=
  { privateTerms with directNotice := some { sellerNotice with sender := takeover.newHolder } }
def wrongCreditor : ContraryAgreement :=
  { privateTerms with directNotice := some { sellerNotice with recipient := "Anderer Gläubiger" } }
def wrongSender : ContraryAgreement :=
  { privateTerms with directNotice := some { sellerNotice with sender := "Unbeteiligter Verkäufer" } }
def noticeNotYetReceived : ContraryAgreement :=
  { privateTerms with directNotice := some { sellerNotice with received := .occurred late } }
def noticeTooLate : ContraryAgreement :=
  { privateTerms with directNotice := some { sellerNotice with communicatedInTime := .no } }
def wrongObligation : ContraryAgreement := { notified with coversObligation := .no }
def receivableNotice : ContraryAgreement :=
  { privateTerms with directNotice := some { sellerNotice with recipient := receivable.counterparty } }

def announcement : SpecialUndertaking := .announcedAssumption takeover.newHolder debt.id .yes (.occurred acquiredAt)
def sellerAnnouncement : SpecialUndertaking := .announcedAssumption takeover.oldHolder debt.id .yes (.occurred acquiredAt)
def uncustomary : SpecialUndertaking := .announcedAssumption takeover.newHolder debt.id .no (.occurred acquiredAt)
def unrelatedAnnouncement : SpecialUndertaking :=
  .announcedAssumption takeover.newHolder "Andere Schuld" .yes (.occurred acquiredAt)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem acquirer_liability_requires_actual_business_and_firm_continuity_for_legacy_debts :
    (liableFor takeover debt .noAgreement).established ∧
    (liableFor sameCoreWithSuffix debt .noAgreement).established ∧
    (liableFor assetSale debt .noAgreement).established false ∧
    (liableFor marketingOnly debt .noAgreement).established false ∧
    (liableFor inherited debt .noAgreement).established false ∧
    (liableFor acquiredFromEstate debt .noAgreement).established false ∧
    (liableFor acquiredInSelfAdministration debt .noAgreement).established false ∧
    (liableFor takeover privateDebt .noAgreement).established false ∧
    (liableFor takeover otherBusinessDebt .noAgreement).established false ∧
    (liableFor takeover successorDebt .noAgreement).established false ∧
    !((liableFor publicContinuityUnclear debt .noAgreement).established ||
      (liableFor publicContinuityUnclear debt .noAgreement).established false) := by decide

theorem the_receivable_fiction_requires_consent_for_the_business_and_acquirer :
    (deemedTransferredToAcquirer takeover receivable consent .noAgreement).established ∧
    (deemedTransferredToAcquirer takeover receivable byHeirs .noAgreement).established ∧
    (deemedTransferredToAcquirer takeover receivable noConsent .noAgreement).established false ∧
    (deemedTransferredToAcquirer takeover receivable elsewhere .noAgreement).established false ∧
    (deemedTransferredToAcquirer takeover debt consent .noAgreement).established false ∧
    (deemedTransferredToAcquirer takeover receivable consent (.agreement receivableNotice)).established false ∧
    !((deemedTransferredToAcquirer takeover receivable consentUnclear .noAgreement).established ||
      (deemedTransferredToAcquirer takeover receivable consentUnclear .noAgreement).established false) := by decide

theorem a_contrary_agreement_needs_timely_disclosure_or_notice_to_the_right_person :
    (privateTerms.effectiveAgainst takeover debt).established false ∧
    (publishedTerms.effectiveAgainst takeover debt).established ∧
    (unpublishedTerms.effectiveAgainst takeover debt).established false ∧
    (wrongEntry.effectiveAgainst takeover debt).established false ∧
    (wrongRegisterSubject.effectiveAgainst takeover debt).established false ∧
    (tooLateToPublish.effectiveAgainst takeover debt).established false ∧
    (attemptedWithoutAgreement.effectiveAgainst takeover debt).established false ∧
    (notified.effectiveAgainst takeover debt).established ∧
    (notifiedByBuyer.effectiveAgainst takeover debt).established ∧
    (wrongCreditor.effectiveAgainst takeover debt).established false ∧
    (wrongSender.effectiveAgainst takeover debt).established false ∧
    (noticeNotYetReceived.effectiveAgainst takeover debt).established false ∧
    (noticeTooLate.effectiveAgainst takeover debt).established false ∧
    (wrongObligation.effectiveAgainst takeover debt).established false ∧
    !((contestedTiming.effectiveAgainst takeover debt).established ||
      (contestedTiming.effectiveAgainst takeover debt).established false) := by decide

theorem a_separate_undertaking_can_bind_without_continuation_of_the_firm :
    (liableWithoutFirmContinuation newFirm debt announcement).established ∧
    (liableWithoutFirmContinuation newFirm debt (.otherBindingGround .yes)).established ∧
    (liableWithoutFirmContinuation newFirm debt .absent).established false ∧
    (liableWithoutFirmContinuation takeover debt announcement).established false ∧
    (liableWithoutFirmContinuation newFirm debt sellerAnnouncement).established false ∧
    (liableWithoutFirmContinuation newFirm debt uncustomary).established false ∧
    (liableWithoutFirmContinuation newFirm debt unrelatedAnnouncement).established false ∧
    !((liableWithoutFirmContinuation newFirm debt .unresolved).established ||
      (liableWithoutFirmContinuation newFirm debt .unresolved).established false) := by decide

private def row (id details source finding : String) (guard : Guard) : PackageCase :=
  ⟨"hgb-acquirer-liability-" ++ id,details,
    [review.finding source [source] finding guard],review.asOf.tick?,[],[]⟩

private def liability (id details : String) (a : BusinessTakeover) (o : BusinessObligation) : PackageCase :=
  row id details liabilitySource "Der Erwerber haftet für die konkret bezeichnete Altverbindlichkeit" (liableFor a o .noAgreement)

private def fiction (id details : String) (o : BusinessObligation) (c : ContinuationConsent)
    (terms : AgreementEvidence := .noAgreement) : PackageCase :=
  row id details claimsSource "Die Forderung gilt dem Schuldner gegenüber als übergegangen"
    (deemedTransferredToAcquirer takeover o c terms)

private def opposability (id details : String) (c : ContraryAgreement) : PackageCase :=
  row id details agreementSource "Die abweichende Vereinbarung wirkt gegenüber dem konkret betroffenen Dritten"
    (c.effectiveAgainst takeover debt)

private def undertaking (id details : String) (a : BusinessTakeover) (u : SpecialUndertaking) : PackageCase :=
  row id details specialSource "Der besondere Verpflichtungsgrund trägt die Haftung bei geänderter Firma"
    (liableWithoutFirmContinuation a debt u)

def cases : List PackageCase := [
  liability "usual-acquisition" "Der Käufer führt den bestehenden Handelsbetrieb und seine Firma tatsächlich weiter." takeover debt,
  liability "successor-suffix" "Der führende Firmenkern bleibt trotz Nachfolgezusatz im Verkehr wiedererkennbar." sameCoreWithSuffix debt,
  liability "separated-assets" "Die Übernahme einzelner Vermögensgegenstände setzt den Betrieb nicht im Kern fort." assetSale debt,
  liability "name-only-in-advertising" "Die alte Bezeichnung wird bloß werbend und nicht als Firma verwendet." marketingOnly debt,
  liability "inheritance-separate-route" "Der Betrieb geht durch Erbfolge über. Die Haftung des Erben hat ihre eigene Rechtsgrundlage." inherited debt,
  liability "opened-insolvency" "Der Kauf erfolgt aus der Masse im eröffneten Insolvenzverfahren." acquiredFromEstate debt,
  liability "opened-insolvency-in-self-administration" "Der Schuldner veräußert nach Eröffnung des Insolvenzverfahrens in Eigenverwaltung." acquiredInSelfAdministration debt,
  liability "insolvency-status-open" "Ob der Betrieb aus der Masse eines eröffneten Verfahrens erworben wurde, bleibt offen." openedProceedingsUnclear debt,
  liability "private-debt" "Der Vorinhaber begründete die Verbindlichkeit außerhalb des Handelsgeschäfts." takeover privateDebt,
  liability "other-business-debt" "Die Verbindlichkeit betrifft ein anderes Unternehmen des Vorinhabers." takeover otherBusinessDebt,
  liability "debt-arose-later" "Die Verbindlichkeit entstand erst nach dem Inhaberwechsel." takeover successorDebt,
  liability "continuity-unresolved" "Ob die gewählte Firmenführung den bisherigen Betrieb im Verkehr erkennen lässt, bleibt offen." publicContinuityUnclear debt,
  fiction "consent-to-firm-continuation" "Der bisherige Inhaber willigt für diese Fortführung ein." receivable consent,
  fiction "authorised-heirs-consent" "Die verfügungsbefugten Erben willigen für dieses Geschäft und diesen Erwerber ein." receivable byHeirs,
  fiction "no-permission" "Der frühere Inhaber hat der Fortführung nicht zugestimmt." receivable noConsent,
  fiction "different-acquirer" "Die Einwilligung betrifft einen anderen Erwerber." receivable elsewhere,
  fiction "debtor-is-target-of-fiction" "Gegenstand ist eine Schuld des Vorinhabers und keine ihm zustehende Forderung." debt consent,
  fiction "receivable-agreement-to-debtor" "Der Schuldner erhält eine wirksame abweichende Vereinbarung über die Forderung." receivable consent (.agreement receivableNotice),
  fiction "unclear-heir-authority" "Die Berechtigung der erklärenden Person ist ungeklärt." receivable consentUnclear,
  opposability "private-only" "Die Parteien vereinbaren den Ausschluss intern ohne Publizität oder Mitteilung." privateTerms,
  opposability "registered-and-published" "Die Vereinbarung ist zeitnah eingetragen und zutreffend bekannt gemacht." publishedTerms,
  opposability "registered-only" "Zum Registereintrag fehlt die gesetzliche Bekanntmachung." unpublishedTerms,
  opposability "wrong-register-entry" "Der vorgenommene Eintrag betrifft eine andere Vereinbarung." wrongEntry,
  opposability "wrong-register-holder" "Die Mitteilung im Register ist einem anderen Unternehmensträger zugeordnet." wrongRegisterSubject,
  opposability "late-registration" "Eintragung und Bekanntmachung erfolgen nach dem angemessenen zeitlichen Zusammenhang." tooLateToPublish,
  opposability "registration-timing-open" "Ob Eintragung und Bekanntmachung noch zeitnah waren, ist nicht geklärt." contestedTiming,
  opposability "entry-without-agreement" "Der bekannt gemachten Eintragung fehlt eine wirksame zugrunde liegende Vereinbarung." attemptedWithoutAgreement,
  opposability "notice-by-seller" "Der Veräußerer teilt dem Gläubiger die einschlägige Vereinbarung rechtzeitig mit." notified,
  opposability "notice-by-buyer" "Der Erwerber teilt dem Gläubiger die einschlägige Vereinbarung rechtzeitig mit." notifiedByBuyer,
  opposability "wrong-creditor-notified" "Die Mitteilung geht einem anderen Gläubiger zu." wrongCreditor,
  opposability "notice-by-stranger" "Die Mitteilung stammt ohne Zurechnung von einem Unbeteiligten." wrongSender,
  opposability "notice-in-future" "Die Mitteilung wird erst nach dem Prüfungsstichtag empfangen." noticeNotYetReceived,
  opposability "ineffectively-late-notice" "Die Mitteilung geht für diesen Gläubiger außerhalb des maßgeblichen zeitlichen Zusammenhangs ein." noticeTooLate,
  opposability "scope-omits-debt" "Die bekannt gegebene Vereinbarung nimmt diese Verbindlichkeit nicht aus." wrongObligation,
  undertaking "customary-announcement" "Bei geänderter Firma gibt der Erwerber die Übernahme dieser Schuld handelsüblich bekannt." newFirm announcement,
  undertaking "another-obligation-basis" "Bei geänderter Firma ist ein anderer besonderer Verpflichtungsgrund nachgewiesen." newFirm (.otherBindingGround .yes),
  undertaking "no-special-undertaking" "Bei geänderter Firma fehlt ein besonderer Verpflichtungsgrund." newFirm .absent,
  undertaking "firm-continued" "Die Firma wird fortgeführt, sodass Absatz 3 nicht der einschlägige Tatbestand ist." takeover announcement,
  undertaking "seller-announces" "Nur der Veräußerer gibt die Übernahme bekannt." newFirm sellerAnnouncement,
  undertaking "uncustomary-announcement" "Der Erwerber verwendet eine nicht handelsübliche Form der Kundmachung." newFirm uncustomary,
  undertaking "wrong-debt-announced" "Die Kundmachung erfasst ausschließlich eine andere Verbindlichkeit." newFirm unrelatedAnnouncement,
  undertaking "binding-ground-open" "Die Unterlagen zum besonderen Verpflichtungsgrund sind unvollständig." newFirm .unresolved
]

end GermanLegalLean.HGB.AcquirerLiabilityOnFirmContinuation.Examples

namespace GermanLegalLean.HGB.AcquirerLiabilityOnFirmContinuation

def package : BGB.Package :=
  ⟨"acquirer-liability-on-firm-continuation","Haftung und Forderungsübergang bei Geschäftserwerb nach § 25 HGB",Examples.cases⟩

end GermanLegalLean.HGB.AcquirerLiabilityOnFirmContinuation
