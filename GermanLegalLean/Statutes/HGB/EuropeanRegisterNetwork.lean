import GermanLegalLean.Statutes.HGB.CommercialRegisterAccess

namespace GermanLegalLean.HGB.EuropeanRegisterNetwork

open BGB.AvoidanceGrounds (Moment Observation)
open CompanyRegister (Assessment)

abbrev publicSource := "hgb.9b.1.1.portal-access"
abbrev stateSupplySource := "hgb.9b.1.2.commercial-register-supplies-platform"
abbrev accountingSupplySource := "hgb.9b.1.2.company-register-supplies-platform"
abbrev portalProcedureSource := "hgb.9b.1.3.eu-access-procedure"
abbrev participationSource := "hgb.9b.2.1.register-court-participation"
abbrev euidSource := "hgb.9b.2.2.european-unique-identifier"
abbrev dispatchSource := "hgb.9b.2.3.register-court-dispatch"
abbrev exchangeProcedureSource := "hgb.9b.2.4.eu-dispatch-procedure"
abbrev administrationSource := "hgb.9b.3.1.state-system-and-data-traffic"
abbrev correspondingSource := "hgb.9b.3.2.corresponding-state-arrangements"
abbrev outboundAccountingSource := "hgb.9b.4.1.outbound-accounting-amendment"
abbrev inboundAccountingSource := "hgb.9b.4.2.inbound-accounting-acknowledgment"

inductive Jurisdiction where
  | germany | otherEU | otherEEA | thirdCountry | unknown | disputed
  deriving BEq, Repr

def Jurisdiction.otherContractingState (jurisdiction : Jurisdiction) (source : String) : Guard :=
  match jurisdiction with
  | .otherEU | .otherEEA => .top
  | .germany | .thirdCountry => .bottom
  | .unknown => .fact "Gesellschaft unterliegt dem Recht eines anderen EU- oder EWR-Staats" .unknown [source]
  | .disputed => .fact "Anwendbares EU- oder EWR-Recht ist streitig" .disputed [source]

inductive EntityKind where
  | capitalCompany | branchOfCapitalCompany (parent : String) (governingLaw : Jurisdiction)
  | other | unresolved
  deriving Repr

structure Entity where
  assessment : Assessment
  kind : EntityKind
  domesticRegister : CommercialRegister.Assessment
  responsibleState : String
  registerNumber : String
  deriving Repr

def Entity.inScope (e : Entity) (source : String) : Guard := .all [
  e.assessment.scope source,
  match e.kind with
  | .capitalCompany => .top
  | .branchOfCapitalCompany parent jurisdiction => .all [
    .check "Stammgesellschaft der bezeichneten Zweigniederlassung ist identifiziert" (!parent.isEmpty),
    jurisdiction.otherContractingState source]
  | .other => .bottom
  | .unresolved => .fact "Gesellschaftsform oder Zweigniederlassungseigenschaft ist geklärt" .unknown [source]]

inductive Transformation where
  | merger | division | conversion
  deriving Repr

inductive PublicMaterial where
  | registerEntry | registerNotice | filedDocument | annualAccounts
  | certificate (kind : Transformation)
  deriving Repr

def PublicMaterial.item : PublicMaterial → String
  | .registerEntry => "1"
  | .registerNotice => "2"
  | .filedDocument => "3"
  | .annualAccounts => "4"
  | .certificate _ => "5"

def PublicMaterial.source (material : PublicMaterial) : String :=
  "hgb.9b.1.1." ++ material.item ++ ".access"

def Transformation.certificateBasis : Transformation → String
  | .merger => "§ 316 Abs. 1 Satz 4 UmwG"
  | .division => "§ 329 Satz 3 UmwG"
  | .conversion => "§ 343 Abs. 1 Satz 4 UmwG"

inductive Platform where
  | centralEuropean | other | unresolved
  deriving Repr

def Platform.central (destination : Platform) (source : String) : Guard :=
  match destination with
  | .centralEuropean => .top
  | .other => .bottom
  | .unresolved => .fact "Übermittlung über die zentrale Europäische Plattform" .unknown [source]

inductive Supplier where
  | stateJusticeAdministration (state : String) | companyRegister (operator : CompanyRegister.Operation)
  | other | unresolved
  deriving Repr

def Supplier.operatorAt (actor : Supplier) (atTime : Moment) (source : String) : Guard :=
  match actor with
  | .companyRegister operator => .all [
    .check "Zuständigkeit der betreibenden Stelle ist am selben Stichtag geprüft"
      (atTime.noLaterThan operator.assessment.asOf && operator.assessment.asOf.noLaterThan atTime),
    operator.electronicOperation]
  | .unresolved => .fact "Die das Unternehmensregister führende Stelle handelt" .unknown [source]
  | _ => .bottom

structure PortalItem where
  entity : Entity
  material : PublicMaterial
  documentId : String
  belongsToEntity : Evidence := .unknown
  fromLegalSource : Evidence := .unknown
  availableForPublicInspection : Evidence := .unknown
  euProceduresFollowed : Evidence := .unknown
  deriving Repr

def PortalItem.access (p : PortalItem) : Guard :=
  let source := p.material.source
  let provenance := match p.material with
    | .registerEntry => "Eintragung stammt aus dem Handelsregister"
    | .registerNotice => "Amtliche Registerbekanntmachung liegt vor"
    | .filedDocument => "Dokument wurde zum Handelsregister eingereicht"
    | .annualAccounts => "Rechnungslegungsunterlage nach § 325 HGB liegt vor"
    | .certificate kind => "Gerichtliche Bescheinigung nach " ++ kind.certificateBasis
  .all [
    p.entity.inScope publicSource,
    .check "Unterlage oder Information ist bestimmt" (!p.documentId.isEmpty),
    .fact "Information betrifft genau die bezeichnete Kapitalgesellschaft oder Zweigniederlassung"
      p.belongsToEntity [source],
    .fact provenance p.fromLegalSource [source],
    .fact "Information oder Unterlage unterliegt der öffentlichen Einsicht"
      p.availableForPublicInspection [source]]

def PortalItem.accessViaEUProcedure (p : PortalItem) : Guard := .all [
  p.access,
  .fact "Verfahren für die Zugänglichmachung nach Durchführungsverordnung (EU) 2021/1042 ist eingehalten"
    p.euProceduresFollowed [portalProcedureSource]]

structure OriginalDataSupply where
  item : PortalItem
  actor : Supplier
  destination : Platform
  neededForSearchServiceAccess : Evidence := .unknown
  deriving Repr

def OriginalDataSupply.required (s : OriginalDataSupply) (source : String) : Guard := .all [
  s.item.access, s.destination.central source,
  .fact "Daten werden benötigt, um über den Suchdienst Zugang zu diesen Originaldaten zu eröffnen"
    s.neededForSearchServiceAccess [source]]

def OriginalDataSupply.commercialRegister (s : OriginalDataSupply) : Guard := .all [
  s.required stateSupplySource,
  .check "Originaldaten stammen aus dem Handelsregister" (s.item.material.item != "4"),
  match s.actor with
  | .stateJusticeAdministration state => .check "Die zuständige Landesjustizverwaltung übermittelt"
      (!state.isEmpty && state == s.item.entity.responsibleState)
  | .unresolved => .fact "Zuständige Landesjustizverwaltung ist als Übermittlerin bestimmt"
      .unknown [stateSupplySource]
  | _ => .bottom]

def OriginalDataSupply.companyRegister (s : OriginalDataSupply) : Guard := .all [
  s.required accountingSupplySource,
  .check "Gegenstand sind Rechnungslegungsunterlagen nach § 325 HGB" (s.item.material.item == "4"),
  s.actor.operatorAt s.item.entity.assessment.asOf accountingSupplySource]

structure CourtFile where
  entity : Entity
  court : String
  sameRegisterSheet : Evidence := .unknown
  deriving Repr

def CourtFile.participates (c : CourtFile) : Guard := .all [
  c.entity.inScope participationSource,
  c.entity.domesticRegister.officialElectronicRegister,
  .check "Für das Registerblatt ist genau dieses Registergericht zuständig"
    (!c.court.isEmpty && c.court == c.entity.domesticRegister.collection.keeper),
  .fact "Das Gericht führt das Registerblatt derselben Gesellschaft oder Zweigniederlassung"
    c.sameRegisterSheet [participationSource]]

structure EUID where
  country : String
  registryCode : String
  registrationNumber : String
  checkDigit : Option String := none
  deriving BEq, Repr

structure IdentifierAssignment where
  entity : Entity
  identifier : Option EUID
  matchesOriginRegister : Evidence := .unknown
  identifiesOnlyThisEntity : Evidence := .unknown
  iso6523Conformity : Evidence := .unknown
  deriving Repr

def IdentifierAssignment.required (a : IdentifierAssignment) : Guard :=
  a.entity.inScope euidSource

def IdentifierAssignment.valid (a : IdentifierAssignment) : Guard := .all [
  a.required,
  match a.identifier with
  | some identifier => .all [
    .check "Kennung enthält Ländercode und Registerkennung sowie genau diese Eintragungsnummer"
      (identifier.country == "DE" && !identifier.registryCode.isEmpty &&
        !identifier.registrationNumber.isEmpty && identifier.registrationNumber == a.entity.registerNumber),
    .fact "Die Registerkennung ist dem Herkunftsregister zugeordnet" a.matchesOriginRegister [euidSource],
    .fact "Kennung identifiziert genau diese Gesellschaft oder Zweigniederlassung eindeutig"
      a.identifiesOnlyThisEntity [euidSource],
    .fact "Die Kennung folgt ISO 6523 nach Anhang Nr. 9 einschließlich einer etwaigen Prüfziffer"
      a.iso6523Conformity [euidSource]]
  | none => .fact "Zugeordnete einheitliche europäische Kennung" .unknown [euidSource]]

inductive InsolvencyEntry where
  | opened | discontinued | lifted
  deriving Repr

inductive WindingUpEntry where
  | dissolution | endedLiquidation | endedWindingUp | continuation
  deriving Repr

inductive BranchEntry where
  | established | closed
  deriving Repr

inductive ChangeField where
  | companyOrBranchName | companySeat | branchBusinessAddress | companyLegalForm
  | registrationNumber | representatives | management | supervision | control | other
  deriving BEq, Repr

inductive RegisterMessage where
  | insolvency (stage : InsolvencyEntry)
  | windingUp (stage : WindingUpEntry)
  | companyDeletion
  | certificate (kind : Transformation)
  | transformationEffective (kind : Transformation)
  | newCompanyFromDivision | divisionByAcquisition
  | branchRegistration (stage : BranchEntry)
  | dataChange (field : ChangeField) (oldEvidence : String) (newEvidence : String)
  | other
  deriving Repr

def RegisterMessage.item : RegisterMessage → String
  | .insolvency _ => "1"
  | .windingUp _ => "2"
  | .companyDeletion => "3"
  | .certificate _ | .transformationEffective _ | .newCompanyFromDivision | .divisionByAcquisition => "4"
  | .branchRegistration _ => "5"
  | .dataChange .. => "6"
  | .other => ""

def ChangeField.subitem : ChangeField → String
  | .companyOrBranchName => "a"
  | .companySeat | .branchBusinessAddress => "b"
  | .companyLegalForm => "c"
  | .registrationNumber => "d"
  | .representatives | .management | .supervision | .control => "e"
  | .other => ""

def RegisterMessage.sources (message : RegisterMessage) : List String :=
  if message.item.isEmpty then []
  else
    let item := "hgb.9b.2.3." ++ message.item
    match message with
    | .dataChange field .. =>
      if field.subitem.isEmpty then [item ++ ".dispatch"]
      else [item ++ ".dispatch", item ++ "." ++ field.subitem ++ ".dispatch"]
    | _ => [item ++ ".dispatch"]

def RegisterMessage.classified (m : RegisterMessage) : Guard :=
  match m with
  | .other => .bottom
  | .dataChange field oldValue newValue => .all [
    .check "Geänderte Angabe ist in Nr. 6 Buchst. a bis e vorgesehen" (!field.subitem.isEmpty),
    .check "Konkrete Alt- und Neufassung sind bestimmt und unterscheiden sich"
      (!oldValue.isEmpty && !newValue.isEmpty && oldValue != newValue)]
  | _ => .top

structure Dispatch where
  court : CourtFile
  identification : IdentifierAssignment
  message : RegisterMessage
  event : Observation
  concernsSubjectAndCategory : Evidence := .unknown
  destination : Platform := .unresolved
  euProcedureFollowed : Evidence := .unknown
  deriving Repr

def Dispatch.required (d : Dispatch) : Guard := .all [
  d.court.participates, d.message.classified,
  d.event.seen d.court.entity.assessment.asOf "Gesetzlich bezeichneter Registrierungsvorgang oder Bescheinigung" [dispatchSource],
  .fact "Das konkrete Ereignis betrifft denselben Rechtsträger und entspricht der in Abs. 2 genannten Kategorie"
    d.concernsSubjectAndCategory d.message.sources,
  d.destination.central dispatchSource]

def Dispatch.viaEUProcedure (d : Dispatch) : Guard := .all [
  d.required, d.identification.valid,
  .check "EUID und Mitteilung betreffen dasselbe Registerblatt desselben Rechtsträgers"
    (d.identification.entity.assessment.subject == d.court.entity.assessment.subject &&
     d.identification.entity.registerNumber == d.court.entity.registerNumber &&
     d.identification.entity.domesticRegister.collection.id == d.court.entity.domesticRegister.collection.id),
  .fact "Übermittlung entspricht der Durchführungsverordnung (EU) 2021/1042"
    d.euProcedureFollowed [exchangeProcedureSource]]

structure NetworkAdministration where
  office : CommercialRegisterAccess.StateSystem
  commercialRegisterSystem : Evidence := .unknown
  companyRegisterResponsibleForTraffic : Evidence := .unknown
  deriving Repr

def NetworkAdministration.selectSystem (a : NetworkAdministration) : Guard := .all [
  a.office.originalCompetence,
  .fact "System betrifft Zugang, Übermittlung und Empfang von Handelsregisterdaten nach Abs. 1 und 2"
    a.commercialRegisterSystem [administrationSource]]

def NetworkAdministration.manageTraffic (a : NetworkAdministration) : Guard := .all [
  a.selectSystem,
  .deny (.fact "Für diesen Datenverkehr ist die das Unternehmensregister führende Stelle nach Abs. 1 Satz 2 zuständig"
    a.companyRegisterResponsibleForTraffic [administrationSource])]

inductive StateArrangement where
  | ordinance (rule : CommercialRegisterAccess.StateOrdinance)
  | jointSystem (system : CommercialRegisterAccess.JointSystem)
  | processingAgreement (agreement : CommercialRegisterAccess.ProcessingAgreement)
  deriving Repr

def StateArrangement.corresponds (r : StateArrangement) (coversNetworkTraffic : Evidence) : Guard :=
  .all [
    .fact "Die Regelung betrifft die BRIS-Aufgaben nach § 9b Abs. 3 und wahrt die Zuständigkeit nach Abs. 1 Satz 2"
      coversNetworkTraffic [correspondingSource],
    match r with
    | .ordinance rule => rule.authorised
    | .jointSystem system => system.allowed
    | .processingAgreement agreement => agreement.allowed]

structure AccountingAmendment where
  assessment : Assessment
  registerOperator : Supplier
  companyId : String
  branchId : String
  branchBelongsToCompany : Evidence := .unknown
  companyIsCapitalCompany : Evidence := .unknown
  domesticSeat : Evidence := .unknown
  companyLaw : Jurisdiction := .unknown
  branchLaw : Jurisdiction := .unknown
  domesticBranch : Evidence := .unknown
  actuallyEstablished : Evidence := .unknown
  amendmentId : String
  changeConcernsAccounts : Evidence := .unknown
  disclosureUnderSection325 : Observation := .unknown
  networkReceipt : Observation := .unknown
  destination : Platform := .unresolved
  transmission : Observation := .unknown
  timingWithoutCulpableDelay : Evidence := .unknown
  euProcedureFollowed : Evidence := .unknown
  deriving Repr

def AccountingAmendment.scope (a : AccountingAmendment) (source : String) : Guard := .all [
  a.assessment.scope source, a.registerOperator.operatorAt a.assessment.asOf source,
  .check "Kapitalgesellschaft, Zweigniederlassung und Rechnungslegungsänderung sind identifiziert"
    (!a.companyId.isEmpty && !a.branchId.isEmpty && !a.amendmentId.isEmpty && a.companyId != a.branchId),
  .fact "Es handelt sich um eine Kapitalgesellschaft" a.companyIsCapitalCompany [source],
  .fact "Die bezeichnete Zweigniederlassung gehört zu dieser Kapitalgesellschaft"
    a.branchBelongsToCompany [source],
  .fact "Diese Zweigniederlassung ist tatsächlich errichtet" a.actuallyEstablished [source],
  .fact "Daten betreffen genau diese Änderung von Unterlagen der Rechnungslegung" a.changeConcernsAccounts [source]]

def AccountingAmendment.sendPromptly (a : AccountingAmendment) : Guard := .all [
  a.scope outboundAccountingSource,
  .fact "Kapitalgesellschaft hat ihren Sitz im Inland" a.domesticSeat [outboundAccountingSource],
  a.branchLaw.otherContractingState outboundAccountingSource,
  a.disclosureUnderSection325.seen a.assessment.asOf
    "Offenlegung der konkreten Änderung nach § 325 Abs. 1b Satz 1" [outboundAccountingSource],
  a.destination.central outboundAccountingSource]

def AccountingAmendment.sentInCompliance (a : AccountingAmendment) : Guard := .all [
  a.sendPromptly,
  a.transmission.seen a.assessment.asOf "Tatsächliche Übermittlung zur Europäischen Plattform" [outboundAccountingSource],
  match a.disclosureUnderSection325.when?, a.transmission.when? with
  | some disclosed, some sent => .check "Die konkrete Änderung wurde vor oder bei der Übermittlung offengelegt"
      (disclosed.noLaterThan sent)
  | _, _ => .fact "Zeitverhältnis zwischen Offenlegung und Übermittlung" .unknown [outboundAccountingSource],
  .fact "Übermittlung erfolgte unverzüglich" a.timingWithoutCulpableDelay [outboundAccountingSource],
  .fact "Übermittlung entsprach der Durchführungsverordnung (EU) 2021/1042" a.euProcedureFollowed [outboundAccountingSource]]

def AccountingAmendment.acknowledgeReceipt (a : AccountingAmendment) : Guard := .all [
  a.scope inboundAccountingSource,
  a.companyLaw.otherContractingState inboundAccountingSource,
  .fact "Die konkrete Zweigniederlassung ist im Inland errichtet" a.domesticBranch [inboundAccountingSource],
  a.networkReceipt.seen a.assessment.asOf
    "Daten zur Änderung dieser Rechnungslegung sind über BRIS eingegangen" [inboundAccountingSource]]

end GermanLegalLean.HGB.EuropeanRegisterNetwork
