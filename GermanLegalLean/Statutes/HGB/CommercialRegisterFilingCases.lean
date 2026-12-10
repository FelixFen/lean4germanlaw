import GermanLegalLean.Statutes.HGB.CommercialRegisterFiling
import GermanLegalLean.Statutes.HGB.CommercialRegisterAccessCases

namespace GermanLegalLean.HGB.CommercialRegisterFiling.Examples

open BGB (Branch PackageCase)
open BGB.AvoidanceGrounds (Moment Observation)
open CompanyRegister (Assessment)

def review : Assessment :=
  { CommercialRegisterAccess.Examples.review with subject := "Handelsregister · Anmeldung und Dokumente" }

def filedAt : Moment := ⟨date("2026-03-15"),3600⟩

def filing : Filing := ⟨review,CommercialRegister.Examples.official,"Anmeldung A",.occurred filedAt,.yes⟩

def certificate (subject : String) : ElectronicCertificate := ⟨subject,.yes,.yes,.yes⟩

def videoEvidence (subject : String) : VideoAuthentication := ⟨certificate subject,.yes,.yes,.yes,.yes,.yes⟩

def standard : RegisterApplication := ⟨filing,.publicAuthentication (certificate filing.item) .yes⟩
def writtenOnly : RegisterApplication := { standard with filing := { filing with sentElectronically := .no } }
def unconfirmedDelivery : RegisterApplication := { standard with filing := { filing with sentElectronically := .unknown } }
def ordinarySignature : RegisterApplication := { standard with publicForm := .ordinarySignature }
def notarialAct : RegisterApplication := { standard with publicForm := .notarialInstrument .yes }
def video : RegisterApplication := { standard with publicForm := .videoAuthentication (videoEvidence filing.item) }
def unofficialVideo : RegisterApplication :=
  { video with publicForm := .videoAuthentication { videoEvidence filing.item with usesOfficialSystem := .no } }
def identityOpen : RegisterApplication :=
  { video with publicForm := .videoAuthentication { videoEvidence filing.item with identityVerified := .unknown } }

def authority : AuthorityFiling :=
  ⟨standard,{ filing with item := "Vollmacht A" },"Vollmacht A",.yes⟩
def wrongScope : AuthorityFiling := { authority with authorisesThisOperation := .no }
def authorityForm : PublicForm := .publicAuthentication (certificate authority.authorityId) .yes

def authorityCertificate : AuthorityFiling := { authority with attachment := { authority.attachment with item := "Notarbescheinigung A" } }
def qualifiedAuthority : NotarialAuthorityEvidence :=
  ⟨authority.authorityId,certificate authorityCertificate.attachment.item,.yes,.yes,.yes⟩
def noInspection : NotarialAuthorityEvidence := { qualifiedAuthority with notaryPreviouslyInspected := .no }
def unknownDate : NotarialAuthorityEvidence := { qualifiedAuthority with specifiesFormAndInspectionDate := .unknown }
def expandAt : Moment := ⟨date("2027-01-01"),0⟩
def endOfYear : Moment := ⟨date("2026-12-31"),86399⟩
def nextReview : Assessment := { review with asOf := ⟨date("2027-01-03"),0⟩ }
def onlineIn2027 : AuthorityFiling := {
  authority with
  application := { standard with filing := { filing with assessment := nextReview, acted := .occurred expandAt } },
  attachment := { authority.attachment with assessment := nextReview, acted := .occurred expandAt }
}
def onlineNotarial : OnlineNotarialAuthority := ⟨.occurred expandAt,.yes,.yes,.yes⟩
def beforeExpansion : OnlineNotarialAuthority := { onlineNotarial with notarised := .occurred endOfYear }

def successionProof : SuccessionEvidence := ⟨{ filing with item := "Erbschein" },.yes,.yes,.yes,.no⟩
def unsupportedSuccession : SuccessionEvidence := { successionProof with publicInstrumentSupplied := .no, substituteEvidenceSufficient := .yes }
def alternativeSuccession : SuccessionEvidence := { unsupportedSuccession with publicInstrumentPracticable := .no }
def practiceOpen : SuccessionEvidence := { alternativeSuccession with publicInstrumentPracticable := .unknown }

def scan : DocumentFiling := ⟨{ filing with item := "Eingereichte Urkunde" },.original,.yes,.yes,.yes,none,.yes⟩
def onlyImage : DocumentFiling := { scan with machineReadable := .no, searchable := .no }
def unreadable : DocumentFiling := { scan with searchable := .unknown }
def paper : DocumentFiling := { scan with filing := { scan.filing with sentElectronically := .no } }
def notarisedDocument : DocumentFiling :=
  { scan with requirement := .notarised, electronicCertificate := some (certificate scan.filing.item) }
def certifiedCopy : DocumentFiling := { notarisedDocument with requirement := .publiclyCertifiedCopy }
def withoutCertificate : DocumentFiling := { notarisedDocument with electronicCertificate := none }
def certificateOpen : DocumentFiling := { withoutCertificate with certificateRecordComplete := .unknown }
def mismatchedCertificate : DocumentFiling :=
  { notarisedDocument with electronicCertificate := some (certificate "Anderes Dokument") }

set_option maxRecDepth 8192

theorem application_separates_delivery_public_form_and_approved_video_authentication :
    standard.electronic.established ∧ standard.authenticated.established ∧ notarialAct.authenticated.established ∧
    writtenOnly.electronic.established false ∧ writtenOnly.authenticated.established ∧
    ordinarySignature.authenticated.established false ∧ video.videoAuthenticated.established ∧
    unofficialVideo.videoAuthenticated.established false ∧
    !(identityOpen.videoAuthenticated.established || identityOpen.videoAuthenticated.established false) := by decide

theorem authority_must_match_the_filing_and_a_certificate_requires_inspection_of_public_authority :
    (authority.directForm authorityForm).established ∧ (wrongScope.directForm authorityForm).established false ∧
    (authority.directForm .ordinarySignature).established false ∧
    (authorityCertificate.byNotarialCertificate qualifiedAuthority).established ∧
    (authorityCertificate.byNotarialCertificate noInspection).established false ∧
    !(authorityCertificate.byNotarialCertificate unknownDate).established ∧
    (onlineIn2027.onlineNotarialInstrument onlineNotarial).established ∧
    (onlineIn2027.onlineNotarialInstrument beforeExpansion).established false := by decide

theorem succession_uses_public_documents_when_practicable :
    successionProof.sufficient.established ∧ unsupportedSuccession.sufficient.established false ∧
    alternativeSuccession.sufficient.established ∧ !(practiceOpen.sufficient.established || practiceOpen.sufficient.established false) := by decide

theorem documentary_form_depends_on_the_required_original_document :
    scan.formatComplies.established ∧ scan.electronicRecordSuffices.established ∧ paper.electronic.established false ∧
    onlyImage.electronic.established ∧ onlyImage.formatComplies.established false ∧
    notarisedDocument.electronicRecordSuffices.established false ∧ notarisedDocument.simpleElectronicCertificateSuffices.established ∧
    certifiedCopy.simpleElectronicCertificateSuffices.established ∧ withoutCertificate.simpleElectronicCertificateSuffices.established false ∧
    mismatchedCertificate.simpleElectronicCertificateSuffices.established false ∧
    !(certificateOpen.simpleElectronicCertificateSuffices.established || certificateOpen.simpleElectronicCertificateSuffices.established false) := by decide

private def caseRow (asOf : Moment) (id details : String) (answers : List (Branch String)) : PackageCase :=
  ⟨"hgb-filing-" ++ id,details,answers,asOf.tick?,[],[]⟩

private def applicationCase (id text : String) (a : RegisterApplication) : PackageCase :=
  let assessment := a.filing.assessment
  caseRow assessment.asOf id text [
    assessment.finding "application-electronic" [electronicApplicationSource]
      "Die Anmeldung ist dem Registergericht elektronisch zugegangen" a.electronic,
    assessment.finding "application-public-form" [publicFormSource]
      "Die Anmeldung erfüllt die öffentlich beglaubigte Form" a.authenticated,
    assessment.finding "application-video-authenticated" [videoSource]
      "Die Anmeldung ist nach § 40a BeurkG mittels des vorgeschriebenen Videosystems beglaubigt" a.videoAuthenticated]

private def authorityCase (a : AuthorityFiling) (id text findingId source result : String) (guard : Guard) : PackageCase :=
  let assessment := a.attachment.assessment
  caseRow assessment.asOf id text [assessment.finding findingId [source] result guard]

private def directCase (id text : String) (a : AuthorityFiling) (form : PublicForm) : PackageCase :=
  authorityCase a id text "authority-filed-in-required-form" authorityFormSource
    "Die Vollmacht zur Anmeldung ist in der erforderlichen Form eingereicht" (a.directForm form)

private def notarialCase (id text : String) (e : NotarialAuthorityEvidence) : PackageCase :=
  authorityCase authorityCertificate id text "authority-notarial-certificate" authorityCertificateSource
    "Die notarielle Bescheinigung nach § 21 Abs. 3 BNotO ersetzt die einzureichende Vollmachtsurkunde" (authorityCertificate.byNotarialCertificate e)

private def onlineAuthorityCase (id text : String) (e : OnlineNotarialAuthority) : PackageCase :=
  authorityCase onlineIn2027 id text "authority-online-instrument" authorityFormSource
    "Die Videobeurkundung der Vollmacht erfüllt die gesondert verkündete Regel ab 1. Januar 2027" (onlineIn2027.onlineNotarialInstrument e)

private def successionCase (id text : String) (s : SuccessionEvidence) : PackageCase :=
  let assessment := s.filing.assessment
  caseRow assessment.asOf id text [assessment.finding "succession-proved" [successionSource]
    "Die Rechtsnachfolge ist nach der einschlägigen Nachweisregel belegt" s.sufficient]

private def documentCase (id text : String) (d : DocumentFiling) : PackageCase :=
  let assessment := d.filing.assessment
  caseRow assessment.asOf id text [
    assessment.finding "document-electronic" [electronicDocumentsSource] "Das Dokument wurde elektronisch eingereicht" d.electronic,
    assessment.finding "document-format" [documentFormatSource] "Das elektronische Format ist maschinenlesbar und durchsuchbar" d.formatComplies,
    assessment.finding "document-record-suffices" [electronicRecordSource] "Eine elektronische Aufzeichnung genügt für diese Vorlagepflicht" d.electronicRecordSuffices,
    assessment.finding "document-electronic-attestation" [electronicCertificateSource]
      "Das erforderliche einfache elektronische Zeugnis deckt diese notarielle Urkunde oder beglaubigte Abschrift ab" d.simpleElectronicCertificateSuffices]

def cases : List PackageCase := [
  applicationCase "ordinary-notarial-route" "Die öffentlich beglaubigte Anmeldung ist elektronisch eingegangen." standard,
  applicationCase "paper-application" "Die Erklärung ist beglaubigt. Sie ist nur auf Papier zugegangen." writtenOnly,
  applicationCase "delivery-open" "Die Beglaubigung ist vorhanden. Der elektronische Zugang steht offen." unconfirmedDelivery,
  applicationCase "signature-only" "Eine elektronisch übermittelte Anmeldung trägt nur die gewöhnliche Unterschrift." ordinarySignature,
  applicationCase "notarial-deed" "Die Anmeldung ist elektronisch eingegangen und als Erklärung notariell beurkundet." notarialAct,
  applicationCase "video-recognition" "Die qualifizierte elektronische Signatur wurde im gesetzlich vorgesehenen Videodienst anerkannt." video,
  applicationCase "ordinary-video-call" "Die Signatur wurde über einen anderen Videodienst anerkannt." unofficialVideo,
  applicationCase "video-identity-open" "Die Identitätsprüfung durch den Notar ist ungeklärt." identityOpen,
  directCase "public-power" "Die formgerechte Vollmacht deckt die konkrete Anmeldung ab." authority authorityForm,
  directCase "private-power" "Die Vollmacht wurde privatschriftlich erteilt." authority .ordinarySignature,
  directCase "wrong-mandate" "Die formgerechte Vollmacht deckt eine andere Handlung ab." wrongScope authorityForm,
  notarialCase "notarial-certificate" "Der Notar hat die öffentliche Vollmachtsurkunde geprüft und Form und Tag vermerkt." qualifiedAuthority,
  notarialCase "no-inspection" "Der Notar hat die zugrunde liegende Vollmachtsurkunde nicht eingesehen." noInspection,
  notarialCase "inspection-date-open" "Die gesetzlich geforderte Angabe des Vorlagetags ist ungeklärt." unknownDate,
  onlineAuthorityCase "post-reform-online-deed" "Die spezielle Videobeurkundung erfolgt mit Beginn des neuen Rechts." onlineNotarial,
  onlineAuthorityCase "pre-reform-online-deed" "Die Videobeurkundung liegt noch vor dem Stichtag, obwohl die Vollmacht später eingereicht wird." beforeExpansion,
  successionCase "public-succession-proof" "Der Einreichende belegt die konkrete Rechtsnachfolge durch öffentliche Urkunden." successionProof,
  successionCase "public-proof-still-practicable" "Die Erbenstellung wird anderweitig erklärt, obwohl ein öffentlicher Nachweis tunlich ist." unsupportedSuccession,
  successionCase "alternate-proof" "Ein öffentlicher Nachweis ist untunlich. Das alternative Beweismittel weist die Rechtsnachfolge ausreichend nach." alternativeSuccession,
  successionCase "practicability-open" "Die Tunlichkeit öffentlicher Urkunden ist ungeklärt." practiceOpen,
  documentCase "searchable-record" "Für die geforderte Urschrift wird ein maschinell lesbarer und durchsuchbarer Scan eingereicht." scan,
  documentCase "image-only" "Die elektronische Einreichung enthält lediglich einen nicht durchsuchbaren Bildscan." onlyImage,
  documentCase "searchability-open" "Die Durchsuchbarkeit des elektronischen Dokuments ist noch ungeklärt." unreadable,
  documentCase "paper-document" "Die Unterlage ist allein in Papierform vorgelegt worden." paper,
  documentCase "notarial-document" "Das notarielle Dokument ist mit dem einschlägigen einfachen elektronischen Zeugnis eingereicht." notarisedDocument,
  documentCase "certified-copy" "Die geforderte beglaubigte Abschrift trägt das einfache elektronische Zeugnis." certifiedCopy,
  documentCase "no-e-attestation" "Die elektronische Kopie eines notariellen Dokuments enthält im vollständig geprüften Vorgang kein Zeugnis." withoutCertificate,
  documentCase "attachment-open" "Der Vorgang ist unvollständig. Ob ein einfaches elektronisches Zeugnis vorliegt, steht offen." certificateOpen,
  documentCase "detached-wrong-attestation" "Das elektronische Zeugnis ist einem anderen Dokument zugeordnet." mismatchedCertificate
]

end GermanLegalLean.HGB.CommercialRegisterFiling.Examples

namespace GermanLegalLean.HGB.CommercialRegisterFiling

def package : BGB.Package :=
  ⟨"commercial-register-filing","Anmeldung, Vollmacht und Einreichung nach § 12 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialRegisterFiling
