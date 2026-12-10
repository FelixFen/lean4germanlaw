import GermanLegalLean.Statutes.HGB.DomesticBranchRegistration
import GermanLegalLean.Statutes.HGB.CommercialRegisterFiling

namespace GermanLegalLean.HGB.LegalEntityRegistration

abbrev applicationSource := "hgb.33.1.1.all-board-members-apply"
abbrev attachmentsSource := "hgb.33.2.1.constitution-and-appointment-documents"
abbrev declaredAuthoritySource := "hgb.33.2.1.declare-board-authority"
abbrev entrySource := "hgb.33.2.2.record-firm-seat-purpose-board-and-authority"
abbrev durationSource := "hgb.33.2.3.record-special-duration"
abbrev branchSource := "hgb.33.3.1.board-reports-branch"
abbrev lettersSource := "hgb.33.4.1.business-letter-rules-apply-correspondingly"

inductive RegistrationGround where
  | businessPurpose | businessNatureAndScale | onlySpecialLegalForm | absent | unresolved
  deriving Repr

def RegistrationGround.covered : RegistrationGround → Guard
  | .businessPurpose | .businessNatureAndScale => .top
  | .onlySpecialLegalForm | .absent => .bottom
  | .unresolved => .fact "Eintragungspflicht kraft Gegenstands oder Art und Umfang des Gewerbebetriebs"
    .unknown [applicationSource]

structure Director where
  person : String
  authority : String
  deriving BEq, Repr

structure Entity where
  assessment : CompanyRegister.Assessment
  id : String
  firm : String
  seat : String
  purpose : String
  court : String
  entityExists : Evidence
  ground : RegistrationGround
  board : List Director
  boardKnown : Evidence
  charterId : String
  specialDuration : Option String
  deriving Repr

def Entity.scope (e : Entity) (source : String) : Guard := .all [
  e.assessment.scope source,
  .check "Die juristische Person und ihr Registergericht sind bezeichnet" (!e.id.isEmpty && !e.court.isEmpty),
  .fact "Der bezeichnete Unternehmensträger besteht als juristische Person" e.entityExists [source],
  e.ground.covered]

def Entity.boardProved (e : Entity) (source : String) : Guard := .all [
  .check "Die Vorstandsmitglieder sind einzeln bestimmt"
    (!e.board.isEmpty && (e.board.map (·.person)).eraseDups.length == e.board.length &&
     e.board.all (fun member => !member.person.isEmpty)),
  .fact "Die Zusammensetzung des Vorstands am Prüfzeitpunkt ist vollständig festgestellt" e.boardKnown [source]]

def Entity.lettersApply (e : Entity) : Guard := e.scope lettersSource

structure AttachedDocument where
  applicationId : String
  relatedEntity : String
  concernsDirector : Option String
  document : CommercialRegisterFiling.DocumentFiling
  deriving Repr

def AttachedDocument.accepts (d : AttachedDocument) (e : Entity) (applicationId : String) : Guard :=
  let filing := d.document.filing
  let document := { d.document with filing := { filing with assessment := e.assessment } }
  .all [
    .check "Die Anlage gehört zu dieser Anmeldung, derselben Person und demselben Registergericht"
      (d.applicationId == applicationId && d.relatedEntity == e.id && filing.register.collection.keeper == e.court),
    match d.document.requirement with
    | .original => document.electronicRecordSuffices
    | .publiclyCertifiedCopy => document.simpleElectronicCertificateSuffices
    | .notarised => document.simpleElectronicCertificateSuffices
    | .unresolved => .fact "Urschrift oder öffentlich beglaubigte Abschrift ist belegt" .unknown [attachmentsSource]
    | _ => .bottom]

structure Application where
  entityId : String
  form : CommercialRegisterFiling.RegisterApplication
  applicants : List String
  authorisedDeclarations : Evidence
  charter : Option AttachedDocument
  appointments : List AttachedDocument
  declaredAuthority : List Director
  deriving Repr

def Application.scope (a : Application) (e : Entity) (source : String) : Guard := .all [
  e.scope source,
  .check "Die Anmeldung bezeichnet die geprüfte juristische Person" (a.entityId == e.id)]

def Application.allBoardMembersFile (a : Application) (e : Entity) : Guard := .all [
  a.scope e applicationSource,
  e.boardProved applicationSource,
  .check "Die Erklärung ist sämtlichen Vorstandsmitgliedern zuzurechnen"
    (a.applicants.eraseDups.length == e.board.length && e.board.all (fun member => a.applicants.contains member.person)),
  .fact "Die Erklärungen aller Vorstandsmitglieder sind wirksam abgegeben" a.authorisedDeclarations [applicationSource],
  a.form.authenticatedReceiptAt e.assessment e.court]

def Application.attachmentsCorrect (a : Application) (e : Entity) : Guard :=
  let item := a.form.filing.item
  .all [
    a.scope e attachmentsSource, e.boardProved attachmentsSource,
    (match a.charter with
     | some d => .all [
       .check "Die Satzungsanlage gibt die maßgebliche Satzung dieser juristischen Person wieder"
         (!e.charterId.isEmpty && d.document.filing.item == e.charterId && d.concernsDirector.isNone),
       d.accepts e item]
     | none => .bottom),
    .all (e.board.map fun member =>
      .any (a.appointments.map fun d =>
        .all [.check "Bestellungsurkunde belegt dieses Vorstandsmitglied" (d.concernsDirector == some member.person),
              d.accepts e item]))]

def directorsMatch (actual expected : List Director) : Bool :=
  actual.length == expected.length && expected.all (fun member => !member.authority.isEmpty && actual.contains member)

def Application.authorityDeclared (a : Application) (e : Entity) : Guard := .all [
  a.scope e declaredAuthoritySource, e.boardProved declaredAuthoritySource,
  .check "Die Anmeldung bezeichnet die richtige Vertretungsmacht jedes Vorstandsmitglieds"
    (directorsMatch a.declaredAuthority e.board)]

structure RegisterEntry where
  entityId : String
  court : String
  firm : String
  seat : String
  purpose : String
  directors : List Director
  duration : Option String
  deriving Repr

def RegisterEntry.particulars (n : RegisterEntry) (e : Entity) : Guard := .all [
  e.scope entrySource, e.boardProved entrySource,
  .check "Eintragung der richtigen Firma, des Sitzes und des Unternehmensgegenstands"
    (n.entityId == e.id && n.court == e.court && !e.firm.isEmpty && !e.seat.isEmpty && !e.purpose.isEmpty &&
      n.firm == e.firm && n.seat == e.seat && n.purpose == e.purpose),
  .check "Die Eintragung nennt alle Vorstandsmitglieder und ihre Vertretungsmacht"
    (directorsMatch n.directors e.board)]

def RegisterEntry.recordsSpecialDuration (n : RegisterEntry) (e : Entity) : Guard := .all [
  e.scope durationSource,
  .check "Die Eintragung betrifft diese juristische Person und ihr Registergericht und enthält die besondere Dauerbestimmung"
    (n.entityId == e.id && n.court == e.court && e.specialDuration.isSome && n.duration == e.specialDuration)]

structure BranchApplication where
  entityId : String
  report : DomesticBranchRegistration.Report
  actingMembers : List String
  boardRepresentationValid : Evidence
  deriving Repr

def BranchApplication.byBoard (a : BranchApplication) (e : Entity) : Guard := .all [
  e.scope branchSource, e.boardProved branchSource,
  .check "Zweigniederlassung und Erklärungen des Vorstands gehören zu dieser juristischen Person"
    (a.entityId == e.id && a.report.branch.ownerId == e.id &&
     !a.actingMembers.isEmpty && a.actingMembers.all (fun id => (e.board.map (·.person)).contains id)),
  .fact "Der Vorstand handelt in der hierfür vorgeschriebenen Vertretungsbesetzung" a.boardRepresentationValid [branchSource],
  (match a.report.event with | .establishment => .top | _ => .bottom),
  a.report.reportable, a.report.applicationForm]

end GermanLegalLean.HGB.LegalEntityRegistration
