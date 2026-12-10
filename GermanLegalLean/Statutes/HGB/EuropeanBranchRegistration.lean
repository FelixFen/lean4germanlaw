import GermanLegalLean.Statutes.HGB.EuropeanRegisterNetwork
import GermanLegalLean.Statutes.HGB.CommercialRegisterPublication

namespace GermanLegalLean.HGB.EuropeanBranchRegistration

open BGB.AvoidanceGrounds (Moment Observation)
open EuropeanRegisterNetwork (Jurisdiction CourtFile IdentifierAssignment EUID)

abbrev scopeSource := "hgb.13a.1.1.eu-eea-branch-of-domestic-capital-company"
abbrev forwardingSource := "hgb.13a.2.1.state-forwards-to-company-register-court"
abbrev acknowledgmentSource := "hgb.13a.3.1.bris-acknowledgment"
abbrev registrationSource := "hgb.13a.3.1.prompt-official-entry"
abbrev eventSource := "hgb.13a.3.1.1.branch-establishment-closure-or-deletion"
abbrev nameSource := "hgb.13a.3.1.2.branch-firm"
abbrev addressSource := "hgb.13a.3.1.3.branch-address-and-state"
abbrev identifiersSource := "hgb.13a.3.1.4.branch-register-number-and-euid"

structure ForeignBranch where
  company : CourtFile
  domesticSeat : Evidence := .unknown
  companyIdentifier : IdentifierAssignment
  branchId : String
  foreignCountryCode : String
  jurisdiction : Jurisdiction
  belongsToCompany : Evidence := .unknown
  deriving Repr

def ForeignBranch.inScope (b : ForeignBranch) : Guard := .all [
  b.company.entity.assessment.scope scopeSource,
  .check "§ 13a gilt für Zweigniederlassungsdaten nach dem Inkrafttreten des DiRUG"
    (CommercialRegisterPublication.dirugStart.noLaterThan b.company.entity.assessment.asOf),
  match b.company.entity.kind with
  | .capitalCompany => .fact "Die Kapitalgesellschaft hat ihren Sitz im Inland" b.domesticSeat [scopeSource]
  | .unresolved => .fact "Die Gesellschaftsform der inländischen Stammgesellschaft ist geklärt" .unknown [scopeSource]
  | _ => .bottom,
  b.jurisdiction.otherContractingState scopeSource,
  .check "Ein anderer Staat und eine konkrete Zweigniederlassung sind bezeichnet"
    (!b.branchId.isEmpty && !b.foreignCountryCode.isEmpty && b.foreignCountryCode != "DE"),
  .fact "Die Zweigniederlassung wurde von genau dieser Kapitalgesellschaft errichtet"
    b.belongsToCompany [scopeSource]]

def ForeignBranch.identified (b : ForeignBranch) (identifier : Option EUID) : Guard := .all [
  b.companyIdentifier.valid,
  .check "Stammgesellschaft, Gericht und Gesellschaftskennung gehören zu demselben Registerblatt"
    (b.companyIdentifier.entity.assessment.subject == b.company.entity.assessment.subject &&
      b.companyIdentifier.entity.registerNumber == b.company.entity.registerNumber &&
      b.companyIdentifier.entity.domesticRegister.collection.id == b.company.entity.domesticRegister.collection.id &&
      b.companyIdentifier.identifier == identifier)]

inductive BranchEvent where
  | established | ceased | deleted | changed | other | unresolved
  deriving BEq, Repr

inductive ReceivedField where
  | event (value : BranchEvent)
  | firm (name : String)
  | address (address : String) (country : String)
  | registration (number : String) (identifier : EUID)
  | other
  deriving BEq, Repr

def ReceivedField.itemSource : ReceivedField → String
  | .event _ => eventSource
  | .firm _ => nameSource
  | .address .. => addressSource
  | .registration .. => identifiersSource
  | .other => registrationSource

structure NetworkNotice where
  branch : ForeignBranch
  id : String
  namedCompany : Option EUID
  namedBranch : String
  received : Observation
  companyBranchOrigin : Evidence := .unknown
  receivedThroughBRIS : Evidence := .unknown
  fields : List ReceivedField
  deriving Repr

def NetworkNotice.qualified (n : NetworkNotice) (source : String) : Guard := .all [
  n.branch.inScope,
  n.branch.identified n.namedCompany,
  .check "Die Behörde bearbeitet die bezeichnete Nachricht zur betreffenden Zweigniederlassung"
    (!n.id.isEmpty && n.namedBranch == n.branch.branchId),
  .fact "Die Daten stammen aus dem Herkunftsregister der Zweigniederlassung"
    n.companyBranchOrigin [source],
  .fact "Die konkrete Nachricht wurde über das Europäische System der Registervernetzung übertragen"
    n.receivedThroughBRIS [source],
  n.received.seen n.branch.company.entity.assessment.asOf "Die übermittelte Nachricht ist eingegangen" [source],
  match n.received.when? with
  | some arrival => .check "Die Nachricht ist seit Inkrafttreten des DiRUG eingegangen"
      (CommercialRegisterPublication.dirugStart.noLaterThan arrival)
  | none => .fact "Zeit der empfangenen Nachricht" .unknown [source]]

structure Forwarding where
  notice : NetworkNotice
  administrationState : String
  destinationCourt : String
  transferred : Observation
  deriving Repr

def Forwarding.required (f : Forwarding) : Guard := .all [
  f.notice.qualified forwardingSource,
  f.notice.branch.company.participates,
  .check "Die Landesjustizverwaltung ist für die Weiterleitung dieser Nachricht zuständig"
    (!f.administrationState.isEmpty && f.administrationState == f.notice.branch.company.entity.responsibleState)]

def Forwarding.atCourt (f : Forwarding) (source : String) : Guard := .all [
  f.required,
  .check "Die Weiterleitung richtet sich an das Registergericht der bezeichneten Gesellschaft"
    (f.destinationCourt == f.notice.branch.company.court),
  f.transferred.seen f.notice.branch.company.entity.assessment.asOf "Genau diese Nachricht wurde dem zuständigen Gericht weitergeleitet"
    [source],
  match f.notice.received.when?, f.transferred.when? with
  | some received, some sent => .check "Weiterleitung folgt auf den behördlichen Nachrichteneingang" (received.noLaterThan sent)
  | _, _ => .fact "Zeitverhältnis zwischen BRIS-Eingang und Weiterleitung" .unknown [source]]

structure Acknowledgment where
  forwarding : Forwarding
  replyingCourt : String
  messageId : String
  throughBRIS : Evidence := .unknown
  confirmed : Observation
  withoutCulpableDelay : Evidence := .unknown
  deriving Repr

def Acknowledgment.required (a : Acknowledgment) : Guard := a.forwarding.atCourt acknowledgmentSource

def Acknowledgment.complies (a : Acknowledgment) : Guard := .all [
  a.required,
  .check "Eingangsbestätigung stammt vom zuständigen Registergericht und bezeichnet dieselbe Nachricht"
    (a.replyingCourt == a.forwarding.destinationCourt && a.messageId == a.forwarding.notice.id),
  .fact "Eingangsbestätigung erfolgt über dasselbe Europäische System der Registervernetzung"
    a.throughBRIS [acknowledgmentSource],
  a.confirmed.seen a.forwarding.notice.branch.company.entity.assessment.asOf "Zeitpunkt der bestätigten Rückmeldung" [acknowledgmentSource],
  match a.forwarding.transferred.when?, a.confirmed.when? with
  | some received, some replied => .check "Bestätigung folgt auf den Empfang durch das Registergericht" (received.noLaterThan replied)
  | _, _ => .fact "Zeitverhältnis zwischen gerichtlichem Empfang und BRIS-Bestätigung" .unknown [acknowledgmentSource],
  if a.forwarding.notice.fields.any (fun field =>
      field == .event .established || field == .event .ceased || field == .event .deleted) then
    .fact "Die Bestätigung der Errichtungs- oder Aufhebungsmeldung erfolgt unverzüglich"
      a.withoutCulpableDelay [acknowledgmentSource]
  else .top]

structure BranchRecord where
  forwarding : Forwarding
  entryCourt : String
  sheet : String
  exOfficio : Evidence := .unknown
  formalDataIntegrity : Evidence := .unknown
  deriving Repr

def BranchRecord.entryRoute (r : BranchRecord) : Guard := .all [
  r.forwarding.atCourt registrationSource,
  .check "Eintragung erfolgt durch das zuständige Gericht auf dem Registerblatt der Stammgesellschaft"
    (r.entryCourt == r.forwarding.destinationCourt &&
      r.sheet == r.forwarding.notice.branch.company.entity.registerNumber),
  .fact "Die Daten werden von Amts wegen übernommen"
    r.exOfficio [registrationSource],
  .fact "Die empfangenen Daten sind im betroffenen Feld vollständig und formal widerspruchsfrei"
    r.formalDataIntegrity [registrationSource]]

def ReceivedField.legible (f : ReceivedField) (country : String) : Guard :=
  match f with
  | .event .established | .event .ceased | .event .deleted => .top
  | .event .unresolved => .fact "Registervorgang der Zweigniederlassung" .unknown [eventSource]
  | .firm name => .check "Firma der Zweigniederlassung ist in der Nachricht angegeben" (!name.isEmpty)
  | .address street state => .check "Geschäftsanschrift und Staat der Zweigniederlassung sind angegeben"
      (!street.isEmpty && state == country && !state.isEmpty)
  | .registration number assigned => .check "Eintragungsnummer und EUID betreffen dieselbe ausländische Zweigniederlassung"
      (!number.isEmpty && number == assigned.registrationNumber && assigned.country == country && !assigned.registryCode.isEmpty)
  | _ => .bottom

structure FieldEntry where
  record : BranchRecord
  field : ReceivedField
  faithfullyReceived : Evidence := .unknown
  entered : Observation := .unknown
  withoutCulpableDelay : Evidence := .unknown
  deriving Repr

def FieldEntry.required (e : FieldEntry) : Guard := .all [
  e.record.entryRoute,
  e.field.legible e.record.forwarding.notice.branch.foreignCountryCode,
  .check "Inhalt des Feldes und Wert stammen aus der weitergeleiteten Nachricht"
    (e.record.forwarding.notice.fields.contains e.field),
  .fact "Das einzutragende Feld ist Bestandteil der tatsächlich weitergeleiteten Nachricht"
    e.faithfullyReceived [e.field.itemSource]]

def FieldEntry.enteredPromptly (e : FieldEntry) : Guard := .all [
  e.required,
  e.entered.seen e.record.forwarding.notice.branch.company.entity.assessment.asOf "Dasselbe Feld wurde auf dem zuständigen Registerblatt eingetragen"
    [registrationSource],
  match e.record.forwarding.transferred.when?, e.entered.when? with
  | some received, some registered => .check "Eintragung folgt auf den gerichtlichen Empfang" (received.noLaterThan registered)
  | _, _ => .fact "Zeitverhältnis zwischen Empfang und Eintragung" .unknown [registrationSource],
  .fact "Zwischen dem Eingang beim zuständigen Gericht und der Eintragung lag keine schuldhafte Verzögerung"
    e.withoutCulpableDelay [registrationSource]]

end GermanLegalLean.HGB.EuropeanBranchRegistration
