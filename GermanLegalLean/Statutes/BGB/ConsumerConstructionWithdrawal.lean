import GermanLegalLean.Statutes.BGB.ConsumerBuildingDescription

namespace GermanLegalLean.BGB.ConsumerConstructionWithdrawal

open ConsumerBuildingDescription (ConstructionContext ConsumerDeclaration)
open LeaseNoticeEvidence (Access)
open WorkContracts (fact gap)

abbrev rightSource := "bgb.650l.1.withdrawal-right-for-consumer-building-contract"
abbrev notarialSource := "bgb.650l.1.notarial-exception"
abbrev noticeSource := "bgb.650l.2.notice-under-article-249"

inductive NotarialOccasion where
  | conclusion (atTime : Tick)
  | proposedCourse (declaration : String) (referenceTime : Tick)
  deriving BEq, Repr

structure NotarialFile where
  contract : String
  builder : String
  consumer : String
  occasion : NotarialOccasion
  notarisation : Evidence := .unknown
  deriving Repr

def NotarialFile.atOccasion (f : NotarialFile) (c : ConstructionContext)
    (occasion : NotarialOccasion) (source : String) : Guard :=
  if f.contract != c.contract.id || f.builder != c.contract.business ||
      f.consumer != c.contract.customer || f.occasion != occasion then
    gap source "Notarieller Befund gehört zu Vertrag, Beteiligten und maßgeblichem Vorgang"
  else
    let label := match occasion with
      | .conclusion _ => "Der bezeichnete Vertrag wurde notariell beurkundet"
      | .proposedCourse _ _ => "Für die bezeichnete Verbrauchererklärung ist ein notarieller Vertragsschluss vorgesehen"
    fact source label f.notarisation

def notarialException (c : ConstructionContext) (f : NotarialFile) : Guard := .all [
  c.qualifies,.deny (c.landComponent.forDevelopment notarialSource),
  f.atOccasion c (.conclusion c.contract.atTime) notarialSource]

def rightAttaches (c : ConstructionContext) (f : NotarialFile) : Guard := .all [
  c.qualifies,.deny (c.landComponent.forDevelopment rightSource),
  .deny (f.atOccasion c (.conclusion c.contract.atTime) notarialSource)]

def noticeOwed (c : ConstructionContext) (e : ConsumerDeclaration) (intended : NotarialFile) : Guard := .all [
  c.proposalForBuilding,.deny (c.landComponent.forDevelopment noticeSource),
  .check "Die geplante oder abgegebene Verbrauchererklärung ist diesem Vorhaben zugeordnet"
    (e.contract == c.contract.id && e.consumer == c.contract.customer && !e.made.name.isEmpty),
  fact noticeSource "Der bezeichnete Vorgang betrifft die für das Bauangebot maßgebliche Verbrauchererklärung"
    e.legallyTheActForThisOffer,
  .deny (intended.atOccasion c (.proposedCourse e.made.name e.made.atTime) noticeSource)]

structure OptionalContact where
  available : Evidence := .unknown
  statedCorrectly : Evidence := .unknown
  deriving Repr

def OptionalContact.sufficient (contact : OptionalContact) (kind : String) : Guard := .any [
  .deny (fact noticeSource (kind ++ " für den Widerruf ist verfügbar") contact.available),
  fact noticeSource (kind ++ " für den Widerruf wird zutreffend angegeben") contact.statedCorrectly]

structure IndividualNotice where
  clearlyDesigned : Evidence := .unknown
  rightsClearInTheSelectedMedium : Evidence := .unknown
  explainsRightToWithdraw : Evidence := .unknown
  explainsStatementToBuilderAndNoReasons : Evidence := .unknown
  statesAddresseeName : Evidence := .unknown
  statesAddressForService : Evidence := .unknown
  statesPhoneNumber : Evidence := .unknown
  fax : OptionalContact := {}
  email : OptionalContact := {}
  explainsDurationAndStart : Evidence := .unknown
  explainsTimelyDispatch : Evidence := .unknown
  explainsValueCompensationWhenReturnImpossible : Evidence := .unknown
  deriving Repr

def IndividualNotice.complete (n : IndividualNotice) : Guard := .all [
  fact noticeSource "Belehrung ist deutlich gestaltet" n.clearlyDesigned,
  fact noticeSource "Wesentliche Rechte sind im benutzten Kommunikationsmittel deutlich vermittelt" n.rightsClearInTheSelectedMedium,
  fact noticeSource "Belehrung erläutert das Widerrufsrecht" n.explainsRightToWithdraw,
  fact noticeSource "Belehrung nennt die Erklärung an den Unternehmer und ihre Unabhängigkeit von einer Begründung" n.explainsStatementToBuilderAndNoReasons,
  fact noticeSource "Name des Widerrufsempfängers ist richtig angegeben" n.statesAddresseeName,
  fact noticeSource "Ladungsfähige Anschrift ist richtig angegeben" n.statesAddressForService,
  fact noticeSource "Telefonnummer des Widerrufsempfängers ist richtig angegeben" n.statesPhoneNumber,
  n.fax.sufficient "Telefaxnummer",n.email.sufficient "E-Mail-Adresse",
  fact noticeSource "Belehrung nennt Beginn und Dauer der Widerrufsfrist" n.explainsDurationAndStart,
  fact noticeSource "Belehrung nennt die fristwahrende rechtzeitige Absendung" n.explainsTimelyDispatch,
  fact noticeSource "Belehrung erläutert Wertersatz nach § 357e für Leistungen, deren Rückgabe ihrer Natur nach ausgeschlossen ist"
    n.explainsValueCompensationWhenReturnImpossible]

structure ModelNotice where
  matchesAnnexTen : Evidence := .unknown
  completedForThisContractAndAddressee : Evidence := .unknown
  deriving Repr

def ModelNotice.complete (m : ModelNotice) : Guard := .all [
  fact noticeSource "Das übermittelte Formular entspricht Anlage 10 zum EGBGB" m.matchesAnnexTen,
  fact noticeSource "Das Formular ist für den bezeichneten Vertrag und Empfänger zutreffend ausgefüllt" m.completedForThisContractAndAddressee]

private def conflictsWithPrintedNotice (n : IndividualNotice) : Bool :=
  let contrary := fun field : Evidence => field == .no || field == .disputed
  [n.explainsRightToWithdraw,n.explainsStatementToBuilderAndNoReasons,n.statesAddresseeName,
   n.statesAddressForService,n.statesPhoneNumber,n.explainsDurationAndStart,n.explainsTimelyDispatch,
   n.explainsValueCompensationWhenReturnImpossible].any contrary ||
  (n.fax.available == .yes && contrary n.fax.statedCorrectly) ||
  (n.email.available == .yes && contrary n.email.statedCorrectly)

inductive NoticeContent where
  | individual (n : IndividualNotice)
  | model (m : ModelNotice)
  | both (n : IndividualNotice) (m : ModelNotice)
  | unknown | disputed
  deriving Repr

def NoticeContent.complete (content : NoticeContent) : Guard :=
  match content with
  | .individual n => n.complete
  | .model m => m.complete
  | .both n m =>
    if m.complete.established && conflictsWithPrintedNotice n then
      fact noticeSource "Positiver Musterbefund und geprüfte fehlende oder streitige Angaben desselben Dokuments widersprechen sich" .disputed
    else .any [n.complete,m.complete]
  | .unknown => gap noticeSource "Individualbelehrung oder zugeordnetes ausgefülltes gesetzliches Muster"
  | .disputed => fact noticeSource "Inhalt der Widerrufsbelehrung ist streitig" .disputed

structure NoticeFile where
  contract : String
  id : String
  builder : String
  consumer : String
  access : Option Access
  communicationForm : Form.DeclarationFacts
  content : NoticeContent
  deriving Repr

def NoticeFile.delivered (n : NoticeFile) (c : ConstructionContext) : Guard × Option Tick :=
  let (received,time) := Access.recorded n.access n.id c.contract.customer c.asOf noticeSource
  let matched := Guard.all [
    .check "Widerrufsbelehrung ist genau diesem Bauvorhaben und seinen Parteien zugeordnet"
      (n.contract == c.contract.id && !n.id.isEmpty && n.builder == c.contract.business && n.consumer == c.contract.customer),
    received]
  (matched,if matched.established then time else none)

def NoticeFile.complies (n : NoticeFile) (c : ConstructionContext) (e : ConsumerDeclaration)
    (intended : NotarialFile) : Guard :=
  let (received,atTime) := n.delivered c
  .all [noticeOwed c e intended,e.matched c noticeSource,received,e.informationBefore n.id atTime noticeSource,
    Form.textForm {declarations := .single n.communicationForm},n.content.complete]

end GermanLegalLean.BGB.ConsumerConstructionWithdrawal
