import GermanLegalLean.Statutes.HGB.CommercialRegisterAccess
import GermanLegalLean.Statutes.HGB.CompanyRegisterCases

namespace GermanLegalLean.HGB.CommercialRegisterAccess.Examples

open BGB (Package PackageCase)
open BGB.AvoidanceGrounds (Moment Observation)
open CompanyRegister (Assessment)

def review : Assessment := CompanyRegister.Examples.review
def register : CommercialRegister.Assessment := CommercialRegister.Examples.official
def event : Observation := .occurred review.asOf
def requestTime : Moment := ⟨date("2026-03-15"),3600⟩
def youngFiling : Observation := .occurred ⟨date("2016-03-15"),3601⟩
def equalFiling : Observation := .occurred ⟨date("2016-03-15"),3600⟩

def entry : Material := ⟨register,"HRA 9 · Eintragung 1","HRA 9",.entry .yes⟩
def document : Material := ⟨register,"HRA 9 · eingereichte Unterlage","HRA 9",.filedDocument .paperOnly youngFiling .yes⟩
def restricted : Material := { document with content := .filedDocument .paperOnly youngFiling .no }
def ordinaryRetrieval : Retrieval := ⟨.yes,.recorded ["HRA 9"]⟩
def sameSheetRetrieval : Retrieval := ⟨.yes,.recorded ["HRA 9","HRA 9"]⟩
def collectiveRetrieval : Retrieval := ⟨.yes,.recorded ["HRA 9","HRA 10"]⟩
def purposeOpen : Retrieval := { ordinaryRetrieval with informationPurpose := .unknown }

def stateOffice : StateSystem := ⟨review,"Land A",.justiceAdministration "Land A",.yes⟩
def wrongOffice : StateSystem := { stateOffice with administration := .justiceAdministration "Land B" }
def governmentOrdinance : StateOrdinance := ⟨review,"Land A",.government "Land A",event,.yes,none⟩
def delegation : Delegation := ⟨"Land A",.yes,.yes,.occurred requestTime,.yes⟩
def delegatedOrdinance : StateOrdinance :=
  { governmentOrdinance with issuer := .justiceAdministration "Land A", delegation := some delegation }
def lateDelegation : StateOrdinance :=
  { delegatedOrdinance with delegation := some { delegation with effective := .occurred ⟨date("2026-12-11"),0⟩ } }
def jointSystem : JointSystem := ⟨review,["Land A","Land B"],.yes,.yes⟩
def duplicateJointSystem : JointSystem := { jointSystem with participatingStates := ["Land A","Land A"] }

def stateAgreement : ProcessingAgreement := ⟨review,"Land A",.anotherState "Land B" .yes,.yes,event⟩
def sameStateAgreement : ProcessingAgreement := { stateAgreement with recipient := .anotherState "Land A" .yes }
def operatorAgreement : ProcessingAgreement :=
  { stateAgreement with recipient := .companyRegister CompanyRegister.Examples.delegated .yes }

def paperRequest : CourtRequest := ⟨document,.occurred requestTime,.unknown⟩
def cutoffRequest : CourtRequest :=
  { paperRequest with material := { document with content := .filedDocument .paperOnly equalFiling .yes } }
def digitalRequest : CourtRequest :=
  { paperRequest with material := { document with content := .filedDocument .availableElectronically youngFiling .yes } }
def dateOpen : CourtRequest :=
  { paperRequest with material := { document with content := .filedDocument .paperOnly .unknown .yes } }
def leapBoundaryOpen : CourtRequest := {
  paperRequest with
  material := { document with content := .filedDocument .paperOnly (.occurred ⟨date("2016-02-29"),0⟩) .yes }
  requested := .occurred ⟨date("2026-02-28"),0⟩
}
def printRequest : CourtRequest := ⟨entry,event,.unknown⟩
def restrictedCopy : CourtRequest := ⟨restricted,event,.unknown⟩

def certificate : Certification := ⟨printRequest,register.collection.keeper,.yes,.yes,.yes⟩
def mismatch : Certification := { certificate with matchesRegisterContent := .no }
def noAuthentication : Certification := { certificate with eidasTrustService := .no }
def trustServiceOpen : Certification := { certificate with eidasTrustService := .unknown }

def noFurtherEntry : NegativeCertificate :=
  ⟨register,.noFurtherEntry "Vertretungsregelung" .yes .no,event,.yes⟩
def specificEntryAbsent : NegativeCertificate :=
  ⟨register,.specificEntryAbsent "Bestellung einer Prokuristin" .no,event,.yes⟩
def foundEntry : NegativeCertificate :=
  { specificEntryAbsent with claim := .specificEntryAbsent "Bestellung einer Prokuristin" .yes }
def recordsIncomplete : NegativeCertificate := { noFurtherEntry with completeExamination := .unknown }

def relay : CourtRelay := ⟨review,register,register.collection.keeper,.transcript,event⟩
def wrongCourt : CourtRelay := { relay with recipientCourt := "Anderes Gericht" }

def deposit : DepositRequest := ⟨CompanyRegister.Examples.deposit,.yes,event,.yes⟩
def noDepositRequest : DepositRequest := { deposit with requested := .absent }
def directDepositAccess : DepositRequest := { deposit with deliveryOfCopy := .no }

set_option maxRecDepth 8192

theorem single_retrieval_covers_qualified_material_for_information :
    (entry.publicInspection ordinaryRetrieval).established ∧
    (document.publicInspection ordinaryRetrieval).established ∧
    (document.publicInspection sameSheetRetrieval).established ∧
    (restricted.publicInspection ordinaryRetrieval).established false ∧
    (entry.publicInspection collectiveRetrieval).established false ∧
    !(entry.publicInspection purposeOpen).established ∧ !(entry.publicInspection purposeOpen).established false :=
  by decide

theorem state_competences_and_agreements_preserve_the_designated_recipient :
    stateOffice.originalCompetence.established ∧ wrongOffice.originalCompetence.established false ∧
    governmentOrdinance.authorised.established ∧ delegatedOrdinance.authorised.established ∧
    (delegation.authorises review "Land A" event).established ∧ lateDelegation.authorised.established false ∧
    jointSystem.allowed.established ∧ duplicateJointSystem.allowed.established false ∧
    stateAgreement.allowed.established ∧ sameStateAgreement.allowed.established false ∧
    operatorAgreement.allowed.established := by decide

theorem paper_transmission_and_transcript_have_distinct_age_rules :
    paperRequest.paperTransmission.established ∧ cutoffRequest.paperTransmission.established false ∧
    cutoffRequest.transcript.established ∧ cutoffRequest.print.established false ∧
    digitalRequest.transcript.established false ∧ digitalRequest.print.established ∧
    digitalRequest.paperTransmission.established false ∧ !dateOpen.paperTransmission.established ∧
    !dateOpen.paperTransmission.established false ∧
    !(leapBoundaryOpen.paperTransmission.established || leapBoundaryOpen.paperTransmission.established false) := by decide

theorem certification_and_waiver_have_separate_consequences :
    certificate.courtCertification.established ∧ certificate.authenticated.established ∧
    mismatch.courtCertification.established false ∧ noAuthentication.authenticated.established false ∧
    !trustServiceOpen.authenticated.established ∧ !trustServiceOpen.authenticated.established false ∧
    (printRequest.officialForm false .no).established ∧ (paperRequest.officialForm true .no).established ∧
    printRequest.print.established ∧ (printRequest.officialForm false .yes).established false ∧
    restrictedCopy.print.established false := by decide

theorem certificates_of_absence_require_matching_and_complete_register_results :
    noFurtherEntry.required.established ∧ specificEntryAbsent.required.established ∧ foundEntry.required.established false ∧
    !(recordsIncomplete.required.established || recordsIncomplete.required.established false) := by decide

theorem company_register_access_distinguishes_public_relay_and_deposit_requests :
    (companyInspection CompanyRegister.Examples.accounting ordinaryRetrieval).established ∧
    (companyInspection CompanyRegister.Examples.deposit ordinaryRetrieval).established false ∧
    relay.allowed.established ∧ wrongCourt.allowed.established false ∧ deposit.accessByCopy.established ∧
    noDepositRequest.accessByCopy.established false ∧ directDepositAccess.accessByCopy.established false := by decide

private def finding (id source outcome : String) (guard : Guard) : BGB.Branch String :=
  review.finding id [source] outcome guard

private def row (id description : String) (answers : List (BGB.Branch String)) : PackageCase :=
  ⟨"hgb-register-access-" ++ id,description,answers,review.asOf.tick?,[],[]⟩

private def inspect (id description : String) (m : Material) (r : Retrieval) : PackageCase :=
  row id description [finding "commercial-register-inspection" publicSource
    "Der einzelne Informationsabruf ist gestattet" (m.publicInspection r)]

private def stateRow (id description : String) (s : StateSystem) : PackageCase :=
  row id description [finding "state-competence" stateSource
    "Landesjustizverwaltung bestimmt das System und wickelt das Abrufverfahren im Rahmen ihrer Zuständigkeit ab"
    s.originalCompetence]

private def ordinance (id description : String) (s : StateOrdinance) : PackageCase :=
  row id description [
    finding "land-ordinance" ordinanceSource "Die abweichende Zuständigkeitsregel ist von der Ermächtigung erfasst" s.authorised,
    finding "land-delegation" subdelegationSource "Die Übertragung trägt den Erlass der Zuständigkeitsverordnung"
      (match s.delegation with
       | some d => d.authorises s.assessment s.state s.enacted
       | none => .fact "Übertragung durch Landesverordnung ist für diesen Fall nicht belegt" .unknown [subdelegationSource])]

private def joint (id description : String) (s : JointSystem) : PackageCase :=
  row id description [finding "joint-state-system" commonSystemSource
    "Die beteiligten Länder können das zentrale System länderübergreifend bestimmen" s.allowed]

private def agreement (id description : String) (a : ProcessingAgreement) : PackageCase :=
  row id description [finding "processing-by-agreement" agreementSource
    "Die Vereinbarung kann die bezeichneten Abwicklungsaufgaben übertragen" a.allowed]

private def documentCase (id description : String) (r : CourtRequest) (waived : Evidence) : PackageCase :=
  row id description [
    finding "electronic-transmission-paper" paperSource "Elektronische Übermittlung des Papierdokuments kann verlangt werden"
      r.paperTransmission,
    finding "print" printSource "Ausdruck des bezeichneten Registerinhalts kann verlangt werden" r.print,
    finding "paper-transcript" transcriptSource "Abschrift des nur in Papierform vorliegenden Schriftstücks kann verlangt werden"
      r.transcript,
    finding "official-print" waiverSource "Ausdruck ist als amtlicher Ausdruck zu fertigen" (r.officialForm false waived),
    finding "certified-paper-transcript" waiverSource "Abschrift ist von der Geschäftsstelle zu beglaubigen"
      (r.officialForm true waived)]

private def certificateCase (id description : String) (c : Certification) : PackageCase :=
  row id description [
    finding "court-certification" certificationSource
      "Das Gericht hat die Übereinstimmung der übermittelten Daten mit dem Registerinhalt zu beglaubigen" c.courtCertification,
    finding "eidas-authentication" eidasSource "Die Authentifizierung erfolgt durch einen einschlägigen eIDAS-Vertrauensdienst"
      c.authenticated]

private def negativeCase (id description : String) (n : NegativeCertificate) : PackageCase :=
  row id description [finding "negative-certificate" negativeSource
    "Das Gericht hat die beantragte Negativbescheinigung zu erteilen" n.required]

private def companyCase (id description : String) (d : CompanyRegister.Datum) (r : Retrieval) : PackageCase :=
  row id description [finding "company-register-inspection" companySource
    "Einsicht zu Informationszwecken durch einzelne Abrufe des Unternehmensregisters ist gestattet"
      (companyInspection d r)]

private def relayCase (id description : String) (r : CourtRelay) : PackageCase :=
  row id description [finding "request-forwarded-to-court" relaySource
    "Der Antrag kann über das Unternehmensregister an das zuständige Registergericht vermittelt werden" r.allowed]

private def depositCase (id description : String) (r : DepositRequest) : PackageCase :=
  row id description [finding "permanent-deposit-copy" depositSource
    "Einsicht in die dauerhaft hinterlegten Daten erfolgt auf Antrag durch Übermittlung einer Kopie" r.accessByCopy]

def cases : List PackageCase := [
  inspect "entry" "Einzelabruf einer Eintragung zu Informationszwecken." entry ordinaryRetrieval,
  inspect "document" "Einzelabruf eines öffentlich zugänglichen eingereichten Dokuments." document ordinaryRetrieval,
  inspect "same-sheet-bundle" "Zwei einsehbare Dokumente zu demselben Registerblatt werden zusammen abgerufen." document sameSheetRetrieval,
  inspect "restricted-document" "Das eingereichte Schriftstück fällt außerhalb der unbeschränkten Registereinsicht." restricted ordinaryRetrieval,
  inspect "bulk" "Ein gemeinsamer Abruf umfasst Daten zu zwei verschiedenen Registerblättern." entry collectiveRetrieval,
  inspect "purpose-open" "Der Informationszweck ist noch ungeklärt." entry purposeOpen,
  stateRow "assigned-state" "Die Landesjustizverwaltung des zuständigen Landes handelt in gesetzlicher Zuständigkeit." stateOffice,
  stateRow "foreign-state" "Die Landesjustizverwaltung eines anderen Landes beruft sich ohne Sonderregelung auf die Zuständigkeit." wrongOffice,
  ordinance "government-ordinance" "Landesregierung erlässt abweichende Zuständigkeitsverordnung." governmentOrdinance,
  ordinance "delegated-ordinance" "Landesjustizverwaltung erlässt Verordnung nach rechtzeitiger Übertragung." delegatedOrdinance,
  ordinance "late-delegation" "Die übertragende Verordnung wird erst nach Erlass wirksam." lateDelegation,
  joint "central-system" "Zwei Länder bestimmen ein gemeinsames zentrales Abrufsystem." jointSystem,
  joint "same-state-twice" "Die Teilnehmerliste enthält nur dasselbe Land zweimal." duplicateJointSystem,
  agreement "other-state-processing" "Vereinbarung mit der zuständigen Stelle eines anderen Landes über die Abwicklung." stateAgreement,
  agreement "same-state-processing" "Als anderes Land ist das übertragende Land selbst angegeben." sameStateAgreement,
  agreement "company-register-processing" "Vereinbarung mit dem zuständigen Betreiber des Unternehmensregisters." operatorAgreement,
  documentCase "just-under-ten" "Beim Antrag fehlen bis zum zehnten Jahrestag der Einreichung noch eine Sekunde." paperRequest .no,
  documentCase "exactly-ten" "Das nur in Papierform vorhandene Schriftstück wurde genau zehn Jahre vor Antragstellung eingereicht." cutoffRequest .no,
  documentCase "already-digital" "Die Unterlage liegt bereits elektronisch vor." digitalRequest .no,
  documentCase "filing-date-open" "Das Einreichungsdatum lässt sich bisher nicht feststellen." dateOpen .no,
  documentCase "leap-boundary-open" "Beim Schalttagsrand führen Vorwärts- und Rückvergleich zu unterschiedlichen Ergebnissen. Die rechtliche Einordnung bleibt offen." leapBoundaryOpen .no,
  documentCase "official-print" "Ausdruck der bezeichneten Eintragung ohne Beglaubigungsverzicht." printRequest .no,
  documentCase "print-waived" "Ausdruck mit ausdrücklichem Beglaubigungsverzicht." printRequest .yes,
  documentCase "restricted-copy" "Antrag betrifft ein von der unbeschränkten Registereinsicht ausgenommenes Schriftstück." restrictedCopy .no,
  certificateCase "certified-match" "Das Gericht bestätigt die Übereinstimmung mit Authentifizierung durch Vertrauensdienst." certificate,
  certificateCase "wrong-content" "Übermittelte Daten stimmen mit der Eintragung nicht überein." mismatch,
  certificateCase "missing-trust-service" "Vorgesehene Authentifizierung erfüllt die Anforderungen an den Vertrauensdienst nicht." noAuthentication,
  certificateCase "trust-service-open" "Ob ein einschlägiger Vertrauensdienst eingesetzt wurde, bleibt offen." trustServiceOpen,
  negativeCase "no-further-entry" "Vollständige Prüfung findet keine weitere Eintragung zu demselben Gegenstand." noFurtherEntry,
  negativeCase "no-specific-entry" "Vollständige Prüfung belegt, dass die konkret bezeichnete Prokura nicht eingetragen wurde." specificEntryAbsent,
  negativeCase "entry-was-found" "Die Prüfung findet genau die als fehlend bezeichnete Eintragung." foundEntry,
  negativeCase "incomplete-search" "Vollständigkeit der durchsuchten registerrechtlichen Unterlagen ist offen." recordsIncomplete,
  companyCase "company-public-access" "Einzelabruf einer offengelegten Unternehmensunterlage zu Informationszwecken."
    CompanyRegister.Examples.accounting ordinaryRetrieval,
  companyCase "company-deposit-not-public" "Die Unterlage steht ausschließlich zur dauerhaften Hinterlegung im Unternehmensregister."
    CompanyRegister.Examples.deposit ordinaryRetrieval,
  relayCase "court-relay" "Das Unternehmensregister vermittelt einen Abschriftsantrag an das zuständige Gericht." relay,
  relayCase "wrong-court-relay" "Der Antrag soll an ein unzuständiges Gericht vermittelt werden." wrongCourt,
  depositCase "copy-of-deposit" "Die dauerhaft hinterlegte Unterlage wird auf Antrag durch Übermittlung einer Kopie zugänglich gemacht." deposit,
  depositCase "no-deposit-request" "Eine Kopie der hinterlegten Unterlage soll ohne Antrag übermittelt werden." noDepositRequest,
  depositCase "deposit-without-copy" "Ein Antrag liegt vor, vorgesehen ist eine Einsicht ohne Übermittlung einer Kopie." directDepositAccess
]

end GermanLegalLean.HGB.CommercialRegisterAccess.Examples

namespace GermanLegalLean.HGB.CommercialRegisterAccess

def package : BGB.Package :=
  ⟨"commercial-register-access","Einsicht, Abschrift und Bescheinigung nach § 9 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialRegisterAccess
