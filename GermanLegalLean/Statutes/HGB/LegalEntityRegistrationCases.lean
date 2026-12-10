import GermanLegalLean.Statutes.HGB.LegalEntityRegistration
import GermanLegalLean.Statutes.HGB.DomesticBranchRegistrationCases

namespace GermanLegalLean.HGB.LegalEntityRegistration

namespace Examples

def first : Director := ⟨"Lea Bock","einzelvertretungsberechtigt"⟩
def second : Director := ⟨"Eva Brandt","gemeinschaftlich vertretungsberechtigt"⟩

def entity : Entity :=
  ⟨CommercialRegisterFiling.Examples.review,DomesticBranchRegistration.Examples.legalPerson.ownerId,
    "Werkstiftung Leipzig","Leipzig","Betrieb eines Maschinenbauunternehmens",
    DomesticBranchRegistration.Examples.mainCourt,.yes,.businessPurpose,[first,second],.yes,"Satzung 2026",some "bis 31.12.2040"⟩

def original (item : String) : CommercialRegisterFiling.DocumentFiling :=
  { CommercialRegisterFiling.Examples.scan with filing := { CommercialRegisterFiling.Examples.filing with item := item } }

def attached (document : CommercialRegisterFiling.DocumentFiling) (person : Option String := none) : AttachedDocument :=
  ⟨CommercialRegisterFiling.Examples.standard.filing.item,entity.id,person,document⟩

def appointment (director : Director) : AttachedDocument :=
  let document := original ("Bestellung " ++ director.person)
  let certified := { document with
    requirement := .publiclyCertifiedCopy
    electronicCertificate := some (CommercialRegisterFiling.Examples.certificate document.filing.item) }
  attached certified (some director.person)

def complete : Application :=
  ⟨entity.id,CommercialRegisterFiling.Examples.standard,[first.person,second.person],.yes,
    some (attached (original entity.charterId)),[appointment first,appointment second],[first,second]⟩

def oneSigner : Application := { complete with applicants := [first.person] }
def wrongSigner : Application := { complete with applicants := [first.person,"Andere Person"] }
def ordinarySignature : Application := { complete with form := CommercialRegisterFiling.Examples.ordinarySignature }
def withoutCharter : Application := { complete with charter := none }
def wrongCharter : Application := { complete with charter := some (attached (original "Frühere Satzung")) }
def oneAppointment : Application := { complete with appointments := [appointment first] }
def simpleCopy : Application :=
  let doc := appointment first
  { complete with appointments := [{ doc with document := { doc.document with requirement := .simpleCopy } },appointment second] }
def otherApplication : Application :=
  let doc := appointment second
  { complete with appointments := [appointment first,{ doc with applicationId := "Vorgang B" }] }
def wrongAuthority : Application := { complete with declaredAuthority := [first,{ second with authority := first.authority }] }

def entry : RegisterEntry :=
  ⟨entity.id,entity.court,entity.firm,entity.seat,entity.purpose,[second,first],entity.specialDuration⟩
def wrongPurpose : RegisterEntry := { entry with purpose := "Immobilienverwaltung" }
def missingDirector : RegisterEntry := { entry with directors := [first] }
def missingDuration : RegisterEntry := { entry with duration := none }

def branch : BranchApplication :=
  ⟨entity.id,DomesticBranchRegistration.Examples.legalPersonReport,[first.person],.yes⟩
def unauthorisedBranch : BranchApplication := { branch with actingMembers := [second.person], boardRepresentationValid := .no }
def branchNotEstablished : BranchApplication :=
  { branch with report := { branch.report with occurred := .absent } }
def wrongBranch : BranchApplication := { branch with report := DomesticBranchRegistration.Examples.proposed }

def scopeOpen : Entity := { entity with ground := .unresolved }
def specialOnly : Entity := { entity with ground := .onlySpecialLegalForm }
def dueToScale : Entity := { entity with ground := .businessNatureAndScale }
def indefinite : Entity := { entity with specialDuration := none }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem all_directors_apply_even_where_one_can_represent_the_entity_alone :
    (complete.allBoardMembersFile entity).established ∧ (complete.allBoardMembersFile dueToScale).established ∧
    (oneSigner.allBoardMembersFile entity).established false ∧ (wrongSigner.allBoardMembersFile entity).established false ∧
    (ordinarySignature.allBoardMembersFile entity).established false ∧ (complete.allBoardMembersFile specialOnly).established false := by decide

theorem correctly_linked_charter_and_publicly_certified_appointments_are_required :
    (complete.attachmentsCorrect entity).established ∧ (oneAppointment.attachmentsCorrect entity).established false ∧
    (simpleCopy.attachmentsCorrect entity).established false ∧ (wrongCharter.attachmentsCorrect entity).established false ∧
    (otherApplication.attachmentsCorrect entity).established false := by decide

theorem representation_is_disclosed_separately_from_complete_register_content :
    (complete.authorityDeclared entity).established ∧ (wrongAuthority.authorityDeclared entity).established false ∧
    (entry.particulars entity).established ∧ (wrongPurpose.particulars entity).established false ∧
    (missingDirector.particulars entity).established false ∧ (entry.recordsSpecialDuration entity).established ∧
    (missingDuration.recordsSpecialDuration entity).established false ∧ (entry.recordsSpecialDuration indefinite).established false := by decide

theorem branch_registration_uses_valid_board_representation_and_letter_scope_is_corresponding :
    (branch.byBoard entity).established ∧ (wrongBranch.byBoard entity).established false ∧
    (unauthorisedBranch.byBoard entity).established false ∧ (branchNotEstablished.byBoard entity).established false ∧
    entity.lettersApply.established ∧ specialOnly.lettersApply.established false ∧
    !(scopeOpen.lettersApply.established || scopeOpen.lettersApply.established false) := by decide

private def row (id details : String) (e : Entity := entity) (a : Application := complete)
    (n : RegisterEntry := entry) (b : BranchApplication := branch) : BGB.PackageCase :=
  let assessment := e.assessment
  ⟨"hgb-legal-entity-registration-" ++ id,details,[
    assessment.finding applicationSource [applicationSource] "Sämtliche Vorstandsmitglieder haben die juristische Person formgerecht angemeldet" (a.allBoardMembersFile e),
    assessment.finding attachmentsSource [attachmentsSource] "Die Satzung und alle erforderlichen Bestellungsurkunden sind formgerecht beigefügt" (a.attachmentsCorrect e),
    assessment.finding declaredAuthoritySource [declaredAuthoritySource] "Die Anmeldung gibt die Vertretungsmacht aller Vorstandsmitglieder an" (a.authorityDeclared e),
    assessment.finding entrySource [entrySource] "Die Eintragung nennt Firma, Sitz, Unternehmensgegenstand, Vorstand und Vertretungsmacht" (n.particulars e),
    assessment.finding durationSource [durationSource] "Die besondere satzungsmäßige Bestimmung über die Zeitdauer ist eingetragen" (n.recordsSpecialDuration e),
    assessment.finding branchSource [branchSource] "Die Errichtung der Zweigniederlassung wurde durch den Vorstand angemeldet" (b.byBoard e),
    assessment.finding lettersSource [lettersSource] "Die Geschäftsbriefvorschriften des § 37a HGB gelten entsprechend" e.lettersApply],
    assessment.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "complete" "Die Anmeldung stammt vom gesamten Vorstand, Belege und Registerangaben sind vollständig.",
  row "business-scale" "Die registerpflichtige juristische Person wird nach Art und Umfang ihres Gewerbebetriebs erfasst." (e := dueToScale),
  row "special-form-only" "Die Eintragung folgt allein einem besonderen Rechtsformgesetz." (e := specialOnly),
  row "registration-ground-open" "Die Eintragungspflicht kraft Gewerbebetriebs ist noch offen." (e := scopeOpen),
  row "single-director" "Nur das einzelvertretungsberechtigte Vorstandsmitglied wirkt an der Erstanmeldung mit." (a := oneSigner),
  row "outgoing-director" "Anstelle des zweiten amtierenden Vorstandsmitglieds meldet eine andere Person an." (a := wrongSigner),
  row "ordinary-signature" "Die Erklärungen aller Vorstandsmitglieder tragen lediglich einfache Unterschriften." (a := ordinarySignature),
  row "no-charter" "Die Satzung fehlt." (a := withoutCharter),
  row "old-charter" "Die Anlage gibt eine frühere Satzung wieder." (a := wrongCharter),
  row "appointment-missing" "Eine der beiden Bestellungsurkunden fehlt." (a := oneAppointment),
  row "ordinary-copy" "Eine notwendige Bestellungsurkunde wird lediglich als einfache Abschrift eingereicht." (a := simpleCopy),
  row "document-for-other-application" "Eine Bestellungsurkunde ist einem anderen Anmeldevorgang zugeordnet." (a := otherApplication),
  row "wrong-authority" "Die Anmeldung behauptet für das zweite Vorstandsmitglied eine falsche Einzelvertretungsmacht." (a := wrongAuthority),
  row "wrong-purpose" "Die Registereintragung enthält einen falschen Gegenstand." (n := wrongPurpose),
  row "director-missing-from-entry" "In der Eintragung fehlt ein Vorstandsmitglied." (n := missingDirector),
  row "duration-not-entered" "Die in der Satzung vorgesehene Befristung fehlt in der Registereintragung." (n := missingDuration),
  row "no-special-duration" "Die Satzung enthält keine besondere Dauerbestimmung." (e := indefinite) (n := missingDuration),
  row "branch-board-without-authority" "Bei der Errichtungsanmeldung handelt ein Vorstandsmitglied ohne die erforderliche Vertretungsbefugnis." (b := unauthorisedBranch),
  row "branch-not-established" "Die Zweigniederlassung ist noch nicht errichtet." (b := branchNotEstablished),
  row "branch-different-entity" "Die vorgelegte Anmeldung betrifft die Zweigniederlassung eines anderen Inhabers." (b := wrongBranch)
]

end Examples

def package : BGB.Package :=
  ⟨"legal-entity-registration","Anmeldung und Eintragung juristischer Personen nach § 33 HGB",Examples.cases⟩

end GermanLegalLean.HGB.LegalEntityRegistration
