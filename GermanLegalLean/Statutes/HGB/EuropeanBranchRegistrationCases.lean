import GermanLegalLean.Statutes.HGB.EuropeanBranchRegistration
import GermanLegalLean.Statutes.HGB.EuropeanRegisterNetworkCases

namespace GermanLegalLean.HGB.EuropeanBranchRegistration.Examples

open BGB (Branch PackageCase)
open BGB.AvoidanceGrounds (Moment Observation)
open CompanyRegister (Assessment)

def review : Assessment := EuropeanRegisterNetwork.Examples.review

def branch : ForeignBranch :=
  ⟨EuropeanRegisterNetwork.Examples.court,.yes,EuropeanRegisterNetwork.Examples.assignment,"Branche FR A","FR",.otherEU,.yes⟩
def eea : ForeignBranch := { branch with foreignCountryCode := "NO", jurisdiction := .otherEEA }
def thirdState : ForeignBranch := { branch with foreignCountryCode := "CH", jurisdiction := .thirdCountry }
def foreignSeat : ForeignBranch := { branch with domesticSeat := .no }
def legalFormOpen : ForeignBranch := { branch with company := { branch.company with entity := { branch.company.entity with kind := .unresolved } } }

def establishedField : ReceivedField := .event .established
def nameField : ReceivedField := .firm "Branche de la société A"
def addressField : ReceivedField := .address "1 rue Exemple, Paris" "FR"
def idField : ReceivedField := .registration "1234 B 12" ⟨"FR","RCS Paris","1234 B 12",none⟩
def badPair : ReceivedField := .registration "1234 B 12" ⟨"FR","RCS Paris","1234 B 13",none⟩
def wrongCountry : ReceivedField := .address "1 rue Exemple, Paris" "DE"

def receivedAt : Moment := ⟨date("2026-03-15"),3600⟩
def forwardedAt : Moment := ⟨date("2026-03-15"),7200⟩
def registeredAt : Moment := ⟨date("2026-03-15"),10800⟩

def incoming : NetworkNotice :=
  ⟨branch,"BRIS-Nachricht A",branch.companyIdentifier.identifier,branch.branchId,.occurred receivedAt,.yes,.yes,
    [establishedField,nameField,addressField,idField]⟩
def privateNotice : NetworkNotice := { incoming with receivedThroughBRIS := .no }
def channelOpen : NetworkNotice := { incoming with receivedThroughBRIS := .unknown }
def otherCompany : NetworkNotice := { incoming with namedCompany := some { EuropeanRegisterNetwork.Examples.properId with registryCode := "Anderes Register" } }

def forwarding : Forwarding := ⟨incoming,branch.company.entity.responsibleState,branch.company.court,.occurred forwardedAt⟩
def wrongCourt : Forwarding := { forwarding with destinationCourt := "Fremdes Registergericht" }
def wrongState : Forwarding := { forwarding with administrationState := "Land B" }
def privateForwarding : Forwarding := { forwarding with notice := privateNotice }
def apparentForwarding : Forwarding := { forwarding with notice := channelOpen }
def unrelatedForwarding : Forwarding := { forwarding with notice := otherCompany }
def reversedForwarding : Forwarding := { forwarding with notice := { incoming with received := .occurred registeredAt } }

def reply : Acknowledgment := ⟨forwarding,forwarding.destinationCourt,incoming.id,.yes,.occurred registeredAt,.yes⟩
def unrelatedReply : Acknowledgment := { reply with messageId := "Anderer Vorgang" }
def prematureReply : Acknowledgment := { reply with confirmed := .occurred receivedAt }
def lateReply : Acknowledgment := { reply with withoutCulpableDelay := .no }
def offNetworkReply : Acknowledgment := { reply with throughBRIS := .no }

def record : BranchRecord := ⟨forwarding,forwarding.destinationCourt,branch.company.entity.registerNumber,.yes,.yes⟩
def wrongSheet : BranchRecord := { record with sheet := "Blatt der ausländischen Zweigniederlassung" }
def filingDemanded : BranchRecord := { record with exOfficio := .no }
def recordOpen : BranchRecord := { record with formalDataIntegrity := .unknown }

def field (data : ReceivedField) : FieldEntry := ⟨record,data,.yes,.occurred registeredAt,.yes⟩
def unreceivedName : FieldEntry := field (.firm "Ersatzname")
def eventEntry : FieldEntry := field establishedField
def nameEntry : FieldEntry := field nameField
def addressEntry : FieldEntry := field addressField
def idEntry : FieldEntry := field idField

def messageWithField (data : ReceivedField) : FieldEntry :=
  { field data with record := { record with forwarding := { forwarding with notice := { incoming with fields := [data] } } } }

def closureEntry : FieldEntry := messageWithField (.event .ceased)
def deletionEntry : FieldEntry := messageWithField (.event .deleted)
def unrelatedEvent : FieldEntry := messageWithField (.event .changed)
def invalidAddressEntry : FieldEntry := messageWithField wrongCountry
def invalidIdEntry : FieldEntry := messageWithField badPair
def lateEntry : FieldEntry := { eventEntry with withoutCulpableDelay := .no }

set_option maxRecDepth 8192

theorem provision_covers_a_branch_in_another_eu_or_eea_state_of_a_domestic_capital_company :
    branch.inScope.established ∧ eea.inScope.established ∧ thirdState.inScope.established false ∧
    foreignSeat.inScope.established false ∧ !(legalFormOpen.inScope.established || legalFormOpen.inScope.established false) := by decide

theorem forwarding_and_acknowledgment_refer_to_the_same_registered_company_and_notice :
    forwarding.required.established ∧ (forwarding.atCourt forwardingSource).established ∧
    wrongCourt.required.established ∧ (wrongCourt.atCourt forwardingSource).established false ∧
    wrongState.required.established false ∧ privateForwarding.required.established false ∧
    unrelatedForwarding.required.established false ∧ (reversedForwarding.atCourt forwardingSource).established false ∧
    reply.complies.established ∧ unrelatedReply.complies.established false ∧
    prematureReply.complies.established false ∧ lateReply.complies.established false ∧
    offNetworkReply.complies.established false := by decide

theorem official_recording_uses_the_received_fields_and_the_company_sheet :
    record.entryRoute.established ∧ wrongSheet.entryRoute.established false ∧ filingDemanded.entryRoute.established false ∧
    !recordOpen.entryRoute.established ∧ eventEntry.enteredPromptly.established ∧ lateEntry.enteredPromptly.established false ∧
    closureEntry.required.established ∧ deletionEntry.required.established ∧ unrelatedEvent.required.established false ∧
    nameEntry.required.established ∧ unreceivedName.required.established false ∧
    addressEntry.required.established ∧ invalidAddressEntry.required.established false ∧
    idEntry.required.established ∧ invalidIdEntry.required.established false := by decide

private def caseRow (id details : String) (answers : List (Branch String)) : PackageCase :=
  ⟨"hgb-european-branch-" ++ id,details,answers,review.asOf.tick?,[],[]⟩

private def assessmentCase (id text : String) (b : ForeignBranch) : PackageCase :=
  caseRow id text [review.finding "scope" [scopeSource] "Die ausländische Zweigniederlassung fällt unter § 13a HGB" b.inScope]

private def forwardingCase (id text : String) (f : Forwarding) : PackageCase :=
  caseRow id text [
    review.finding "forwarding-required" [forwardingSource] "Die Landesjustizverwaltung muss diese BRIS-Nachricht weiterleiten" f.required,
    review.finding "forwarded-to-competent-court" [forwardingSource]
      "Dieselbe Nachricht ist beim zuständigen Gericht der Gesellschaft eingegangen" (f.atCourt forwardingSource)]

private def acknowledgmentCase (id text : String) (a : Acknowledgment) : PackageCase :=
  caseRow id text [review.finding "acknowledgment-valid" [acknowledgmentSource]
    "Das Registergericht hat den Eingang derselben BRIS-Nachricht über BRIS bestätigt" a.complies]

private def fieldCase (id text source : String) (e : FieldEntry) : PackageCase :=
  caseRow id text [
    review.finding "field-covered" [source] "Diese empfangene Zweigniederlassungsangabe wird von Amts wegen übernommen" e.required,
    review.finding "entry-unverzueglich" [registrationSource]
      "Das zuständige Registergericht trägt die empfangene Angabe unverzüglich von Amts wegen ein" e.enteredPromptly]

def cases : List PackageCase := [
  assessmentCase "eu-branch" "Die Kapitalgesellschaft mit Sitz im Inland errichtet eine Zweigniederlassung in Frankreich." branch,
  assessmentCase "eea-branch" "Die Zweigniederlassung einer inländischen Kapitalgesellschaft unterliegt norwegischem Recht." eea,
  assessmentCase "third-state" "Die Zweigniederlassung unterliegt schweizerischem Recht." thirdState,
  assessmentCase "foreign-seat" "Die Stammgesellschaft hat ihren Sitz außerhalb Deutschlands." foreignSeat,
  assessmentCase "capital-form-open" "Die Gesellschaftsform der Stammgesellschaft ist ungeklärt." legalFormOpen,
  forwardingCase "corresponding-court" "Die Landesjustizverwaltung leitet die BRIS-Nachricht an das zuständige Gericht weiter." forwarding,
  forwardingCase "unrelated-court" "Die Nachricht wird an ein anderes Gericht weitergegeben. Die Weiterleitungspflicht besteht fort." wrongCourt,
  forwardingCase "unrelated-state" "Eine unzuständige Landesjustizverwaltung wird als übermittelnde Stelle angegeben." wrongState,
  forwardingCase "private-delivery" "Der Absender hat die Information privat außerhalb des BRIS übermittelt." privateForwarding,
  forwardingCase "unknown-channel" "Ob der Eingang über BRIS erfolgte, steht offen." apparentForwarding,
  forwardingCase "different-company" "Die Nachricht nennt dieselbe Registernummer in einem anderen Register." unrelatedForwarding,
  forwardingCase "forward-before-receipt" "Der angegebene Weiterleitungszeitpunkt liegt vor dem behördlichen Eingang." reversedForwarding,
  acknowledgmentCase "confirmed-receipt" "Das zuständige Registergericht bestätigt den konkreten Nachrichteneingang über BRIS." reply,
  acknowledgmentCase "unrelated-reply" "Das Registergericht bestätigt den Eingang einer anderen Nachricht." unrelatedReply,
  acknowledgmentCase "premature-reply" "Die Rückmeldung geht dem Eingang beim zuständigen Registergericht voraus." prematureReply,
  acknowledgmentCase "late-reply" "Das zuständige Registergericht bestätigt die Errichtungsmeldung schuldhaft verspätet." lateReply,
  acknowledgmentCase "reply-outside-bris" "Das Gericht sendet die Rückmeldung außerhalb von BRIS." offNetworkReply,
  fieldCase "established" "Die eingegangene Errichtung wird unverzüglich in das Blatt der Stammgesellschaft übernommen." eventSource eventEntry,
  fieldCase "closed" "Die ausländische Registermitteilung über die Aufhebung wird übernommen." eventSource closureEntry,
  fieldCase "deleted" "Die ausländische Registermitteilung über die Löschung wird übernommen." eventSource deletionEntry,
  fieldCase "wrong-event-kind" "Eine Datenänderung wird als Errichtung, Aufhebung oder Löschung angeboten." eventSource unrelatedEvent,
  fieldCase "registered-name" "Die ausländische Nachricht nennt die einzutragende Firma." nameSource nameEntry,
  fieldCase "replacement-name" "Der beantragte Ersatzname ist nicht in den empfangenen Daten enthalten." nameSource unreceivedName,
  fieldCase "received-address" "Die ausländische Geschäftsanschrift bezeichnet auch den richtigen Staat." addressSource addressEntry,
  fieldCase "wrong-country" "Die übermittelte Geschäftsanschrift benennt einen anderen Staat." addressSource invalidAddressEntry,
  fieldCase "paired-euid" "Die Eintragungsnummer ist Bestandteil der EUID derselben Zweigniederlassung." identifiersSource idEntry,
  fieldCase "mismatched-euid" "Eintragungsnummer und EUID weisen verschiedene Eintragungsnummern aus." identifiersSource invalidIdEntry,
  fieldCase "culpable-delay" "Das richtige Gericht hat den Datensatz schuldhaft verspätet übernommen." eventSource lateEntry,
  fieldCase "wrong-register-sheet" "Das Gericht will die Daten auf einem ausländischen statt auf dem inländischen Blatt eintragen." eventSource { eventEntry with record := wrongSheet },
  fieldCase "extra-application" "Die Eintragung ist von der Anmeldung eines Beteiligten abhängig gemacht worden." eventSource { eventEntry with record := filingDemanded },
  fieldCase "formally-incomplete" "Die formelle Vollständigkeit des empfangenen Feldes bleibt offen." eventSource { eventEntry with record := recordOpen }
]

end GermanLegalLean.HGB.EuropeanBranchRegistration.Examples

namespace GermanLegalLean.HGB.EuropeanBranchRegistration

def package : BGB.Package :=
  ⟨"european-branch-registration","BRIS-Mitteilungen über europäische Zweigniederlassungen nach § 13a HGB",Examples.cases⟩

end GermanLegalLean.HGB.EuropeanBranchRegistration
