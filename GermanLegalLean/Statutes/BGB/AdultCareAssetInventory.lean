import GermanLegalLean.Statutes.BGB.AdultCareRolesAndAcceptance
import GermanLegalLean.Statutes.BGB.AdultCareDutiesAndWishes

namespace GermanLegalLean.BGB.AdultCareAssetInventory

open AdultCareAppointment (Area CaseRef CaseEvent sameCase)
open AdultCareDutiesAndWishes (Matter)
open AdultCareRolesAndAcceptance (Member)
open KinshipAndParentage (Event)

private def registerId := "bgb.1835.1.1.inventory-as-of-appointment-and-filing"
private def incomeId := "bgb.1835.1.2.regular-income-and-expenses"
private def additionsId := "bgb.1835.1.3.subsequently-acquired-property"
private def jointId := "bgb.1835.1.4.joint-inventory-for-joint-management"
private def evidenceId := "bgb.1835.2.1.suitable-documentation"
private def helperId := "bgb.1835.3.1.assistance-in-preparing-inventory"
private def witnessId := "bgb.1835.4.1.court-selection-of-witness"
private def expensesId := "bgb.1835.4.2.witness-expenses-under-jveg"
private def enableId := "bgb.1835.4.3.caretaker-enables-witness"
private def witnessReportId := "bgb.1835.4.4.witness-report-to-court"
private def deficientId := "bgb.1835.5.1.court-orders-official-inventory-if-deficient"
private def notifyId := "bgb.1835.6.1.court-makes-inventory-known"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def before (source label : String) (a b : Option Tick) (strict : Bool := true) : Guard :=
  match a, b with
  | some x, some y =>
    if strict && x == y then gap source (label ++ " · Reihenfolge an derselben Zeitmarke")
    else .check label (if strict then x < y else x ≤ y)
  | _, _ => gap source label

private def branch (subject id : String) (sources : List String) (outcome : String) (g : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨"adult-care-asset-inventory-" ++ id, sources, subject, outcome, g, if g.established then eventAt else none⟩

structure InventoryRef where
  case : CaseRef
  inventory : String
  appointment : String
  assetScope : Area
  deriving BEq, Repr

def InventoryRef.identified (f : InventoryRef) : Guard := .all [f.case.identified,
  .check "Verzeichnis und die zugrunde liegende Bestellung sind eigenständig bezeichnet"
    (!f.inventory.isEmpty && !f.appointment.isEmpty), f.assetScope.identified registerId]

def InventoryRef.qualifiedScope (f : InventoryRef) (matter : Matter) (source : String) : Guard :=
  if !sameCase f.case matter.context || f.assetScope != matter.area || matter.question != f.inventory then
    gap source "Zugewiesene Vermögensangelegenheit ist für dieses Verzeichnis derselben betreuten Person festgestellt"
  else matter.covered source

structure InventoryDuty where
  reference : InventoryRef
  appointedAt : Matter
  scopeCoversManagement : Evidence := .unknown
  deriving Repr

def InventoryDuty.owed (f : InventoryDuty) : Guard := .all [f.reference.identified,
  f.reference.qualifiedScope f.appointedAt registerId,
  .check "Historischer Bestellungsbeleg gehört zu genau dieser bezeichneten Bestellung"
    (f.appointedAt.office.order.reference == f.reference.appointment),
  fact registerId "Aufgabenbereich umfasst gerade die Verwaltung des zu verzeichnenden Vermögens" f.scopeCoversManagement,
  match f.appointedAt.office.effectTime with
  | some t => .check "Stichtag der Vermögenserfassung entspricht der rechtlich wirksamen Bestellung"
      (t == f.appointedAt.context.asOf && t ≤ f.reference.case.asOf)
  | none => gap registerId "Wirksamkeitszeitpunkt gerade dieser Bestellung ist festgestellt"]

structure InitialFiling where
  duty : InventoryDuty
  court : String
  snapshotDate : Option Tick := none
  prepared : CaseEvent := {}
  submission : CaseEvent := {}
  inventoryScopeExactlyCoversAssignedAssets : Evidence := .unknown
  assuranceCorrectness : Evidence := .unknown
  assuranceCompleteness : Evidence := .unknown
  regularIncomeShown : Evidence := .unknown
  regularExpensesShown : Evidence := .unknown
  deriving Repr

def InitialFiling.preparedAtCorrectDate (f : InitialFiling) : Guard :=
  let duty := f.duty
  let person := duty.appointedAt.office.order.holder
  .all [duty.owed,
    before registerId "Erstellung des auf den Bestellungsstichtag bezogenen Verzeichnisses liegt frühestens beim Beginn der wirksamen Bestellung"
      duty.appointedAt.office.effectTime f.prepared.event.time false,
    f.prepared.forSubject duty.reference.case person duty.reference.inventory registerId
      "Das konkrete Vermögensverzeichnis ist erstellt" duty.reference.case.asOf,
    match f.snapshotDate, duty.appointedAt.office.effectTime with
    | some selected, some legal => .check "Erfasster Vermögensbestand bezieht sich auf den tatsächlichen Bestellungsstichtag" (selected == legal)
    | _, _ => gap registerId "Auf welchen Vermögensbestand das erstellte Verzeichnis zeitlich bezogen ist, steht fest",
    fact registerId "Das bezeichnete Verzeichnis erfasst den konkret zugewiesenen vermögensrechtlichen Umfang" f.inventoryScopeExactlyCoversAssignedAssets]

def InitialFiling.filedWithAssurance (f : InitialFiling) : Guard :=
  let r := f.duty.reference
  .all [f.preparedAtCorrectDate,
    f.submission.forSubject r.case f.duty.appointedAt.office.order.holder r.inventory registerId
      "Dasselbe Vermögensverzeichnis wurde dem Betreuungsgericht eingereicht" r.case.asOf,
    f.submission.forRecipient f.court registerId,
    before registerId "Einreichung erfolgt frühestens bei Erstellung des bezeichneten Verzeichnisses"
      f.prepared.event.time f.submission.event.time false,
    fact registerId "Richtigkeit dieses Verzeichnisses wird gegenüber dem Betreuungsgericht versichert" f.assuranceCorrectness,
    fact registerId "Vollständigkeit dieses Verzeichnisses wird gegenüber dem Betreuungsgericht versichert" f.assuranceCompleteness]

def InitialFiling.hasRegularFinances (f : InitialFiling) : Guard := .all [f.preparedAtCorrectDate,
  fact incomeId "Regelmäßige Einnahmen sind für das konkrete Verzeichnis angegeben" f.regularIncomeShown,
  fact incomeId "Regelmäßige Ausgaben sind für das konkrete Verzeichnis angegeben" f.regularExpensesShown]

def InitialFiling.findings (f : InitialFiling) : List (Branch String) :=
  let subject := f.duty.reference.inventory
  [branch subject "inventory-from-effective-appointment" [registerId]
    "Für den Umfang der zugewiesenen Vermögensverwaltung ist ein Inventar bezogen auf den wirksamen Bestellungsstichtag zu erstellen und einzureichen."
    f.duty.owed f.duty.appointedAt.office.effectTime,
   branch subject "inventory-submitted-and-certified" [registerId]
    "Das auf den maßgeblichen Bestellungszeitpunkt bezogene Verzeichnis wurde mit Versicherung der Richtigkeit und Vollständigkeit eingereicht."
    f.filedWithAssurance f.submission.event.time,
   branch subject "regular-income-and-outgoings-ought-to-be-included" [incomeId]
    "Das Verzeichnis soll die regelmäßigen Einnahmen und Ausgaben erfassen." f.duty.owed,
   branch subject "regular-income-and-outgoings-included" [incomeId]
    "Die regelmäßigen Einnahmen und Ausgaben sind im konkret erstellten Verzeichnis angegeben." f.hasRegularFinances]

structure Addition where
  duty : InventoryDuty
  currentMatter : Matter
  asset : String
  acquired : CaseEvent := {}
  acquiredByThisPersonAndManaged : Evidence := .unknown
  augmentation : CaseEvent := {}
  deriving Repr

def Addition.owed (f : Addition) : Guard :=
  let r := f.duty.reference
  .all [f.duty.owed, r.qualifiedScope f.currentMatter additionsId,
    .check "Das hinzuerworbene Vermögen ist eigenständig bestimmt und die Akte reicht bis zur Bewertung"
      (!f.asset.isEmpty && f.currentMatter.context.asOf == r.case.asOf),
    f.acquired.forSubject r.case r.case.person f.asset additionsId
      "Die betreute Person hat diese konkrete Vermögensposition hinzuerworben" r.case.asOf,
    before additionsId "Erwerb liegt nach dem Vermögensstichtag der wirksamen Bestellung"
      f.duty.appointedAt.office.effectTime f.acquired.event.time,
    fact additionsId "Neuerwerb des Betreuten fällt in die konkret zugewiesene Vermögensverwaltung" f.acquiredByThisPersonAndManaged]

def Addition.included (f : Addition) : Guard := .all [f.owed,
  f.currentMatter.carerEvent f.augmentation additionsId "Die konkrete Position ist als Ergänzung desselben Verzeichnisses bestätigt",
  before additionsId "Ergänzung liegt bei oder nach Erwerb" f.acquired.event.time f.augmentation.event.time false]

def Addition.findings (f : Addition) : List (Branch String) :=
  [branch f.asset "later-asset-augmentation-owed" [additionsId] "Die später hinzuerworbene Vermögensposition ist in dem Verzeichnis zu ergänzen."
    f.owed f.acquired.event.time,
   branch f.asset "later-asset-augmentation-registered" [additionsId] "Diese Vermögensposition wurde im zugeordneten Verzeichnis ergänzt."
    f.included f.augmentation.event.time]

structure AuthorCertification where
  reference : InventoryRef
  author : String
  appointment : String
  snapshotDate : Option Tick := none
  contribution : CaseEvent := {}
  commonInventoryAndBothAssurances : Evidence := .unknown
  deriving Repr

structure JointReview where
  duty : InventoryDuty
  jointlyManagedAt : Tick
  eligibleMembers : List Member := []
  allJointHoldersIdentified : Evidence := .unknown
  jointlyAdministerSameScope : Evidence := .unknown
  certifications : List AuthorCertification := []
  completeProofList : Evidence := .unknown
  deriving Repr

def JointReview.holders (f : JointReview) : List String := f.eligibleMembers.map (·.office.order.holder)

def JointReview.isDutyAppointment (f : JointReview) (m : Member) : Bool :=
  let requiredOffice := f.duty.appointedAt.office
  let expected := requiredOffice.order
  let actual := m.office.order
  actual.context == expected.context && actual.holder == expected.holder &&
    actual.reference == expected.reference && actual.court == expected.court &&
    actual.issued.eventId == expected.issued.eventId && actual.issued.event.time == expected.issued.event.time &&
    actual.notice.record.map (·.eventId) == expected.notice.record.map (·.eventId) &&
    actual.notice.eventTime == expected.notice.eventTime &&
    m.office.effectTime == requiredOffice.effectTime

def JointReview.sameInventoryRoster (f : JointReview) : Guard :=
  let stichtag := f.duty.appointedAt.office.effectTime
  .all [(match stichtag with
    | some t => .check "Gemeinsame Verwaltung ist genau am maßgeblichen Stichtag dieses Verzeichnisses festgestellt"
        (f.jointlyManagedAt == t)
    | none => gap jointId "Maßgeblicher Bestellungsstichtag dieses gemeinsamen Verzeichnisses ist geklärt"),
    (if f.eligibleMembers.any f.isDutyAppointment then
       .check "Der gemeinsam verwaltende Kreis enthält die konkret dem Verzeichnis zugrunde liegende Bestellung" true
     else if f.allJointHoldersIdentified == .yes then
       .check "Der gemeinsam verwaltende Kreis enthält die konkret dem Verzeichnis zugrunde liegende Bestellung" false
     else fact jointId "Es ist belegt, dass die konkret dem Verzeichnis zugrunde liegende Bestellung zu diesem Kreis gehört"
       (if f.allJointHoldersIdentified == .disputed then .disputed else .unknown))]

def JointReview.owed (f : JointReview) : Guard :=
  let r := f.duty.reference
  .all [f.duty.owed, f.sameInventoryRoster,
    (if f.holders.length == f.holders.eraseDups.length then .top
      else fact jointId "Aufgabenliste bezeichnet denselben Betreuer mehrfach" .disputed),
    (if f.holders.eraseDups.length ≥ 2 then .top else
      if f.allJointHoldersIdentified == .yes then .check "Mindestens zwei verschiedene Betreuer sind für diesen Vermögensbereich berechtigt" false
      else gap jointId "Zahl verschiedener gemeinsamer Verwalter ist vollständig festgestellt"),
    .check "Der historische gemeinsame Prüfzeitpunkt liegt im Bewertungszeitraum" (f.jointlyManagedAt ≤ r.case.asOf),
    Guard.all (f.eligibleMembers.map (·.activeIn { r.case with asOf := f.jointlyManagedAt } r.assetScope jointId)),
    fact jointId "Die zuvor identifizierten Betreuer verwalten im bezeichneten Zeitraum gerade diesen Vermögensbereich gemeinsam"
      f.jointlyAdministerSameScope]

def JointReview.contribution (f : JointReview) (who : String) : Guard :=
  let r := f.duty.reference
  .all [f.owed,
    match f.eligibleMembers.find? (fun m => m.office.order.holder == who) with
    | none =>
      if f.allJointHoldersIdentified == .yes then .check "Die bezeichnete Person gehört zu den gemeinsam bestellten Betreuern" false
      else gap jointId "Die bezeichnete Person ist dem am Stichtag gemeinsam zuständigen Kreis zugeordnet"
    | some member =>
      let candidates := f.certifications.filter (fun e => e.reference == r && e.author == who)
      let good := Guard.any (candidates.map fun e => .all [
        .check "Die Mitwirkung betrifft die für das Verzeichnis genau zugeordnete Bestellung"
          (e.appointment == member.office.order.reference),
        (match e.snapshotDate with
         | some t => .check "Die Mitwirkung ist auf denselben Vermögensstichtag bezogen" (t == f.jointlyManagedAt)
         | none => gap jointId "Vermögensstichtag der Mitwirkung und Versicherungen ist festgestellt"),
        e.contribution.forSubject r.case who r.inventory jointId "Genau dieser Betreuer wirkte am einheitlichen Verzeichnis mit" r.case.asOf,
        before jointId "Mitwirkung liegt bei oder nach Wirksamwerden der zugeordneten Bestellung"
          member.office.effectTime e.contribution.event.time false,
        before jointId "Mitwirkung am Verzeichnis liegt bei oder nach dem zugehörigen gemeinsamen Vermögensstichtag"
          (some f.jointlyManagedAt) e.contribution.event.time false,
        fact jointId "Derselbe Betreuer hat Richtigkeit und Vollständigkeit des gemeinsam erstellten Verzeichnisses versichert"
          e.commonInventoryAndBothAssurances])
      if good.established || f.completeProofList == .yes then good
      else .any [good, fact jointId "Nachweis der Mitwirkung aller zuständigen Personen ist vollständig geprüft"
          (if f.completeProofList == .disputed then .disputed else .unknown)]]

def JointReview.jointlyMade (f : JointReview) : Guard := .all [f.owed,
  fact jointId "Vollständige Liste zum gemeinsamen Vermögensbereich berechtigter Betreuer liegt vor"
    (if f.allJointHoldersIdentified == .no then .unknown else f.allJointHoldersIdentified),
  Guard.all (f.holders.map f.contribution)]

def JointReview.findings (f : JointReview) : List (Branch String) :=
  [branch f.duty.reference.inventory "joint-inventory-owed" [jointId]
    "Die konkret zugewiesene Vermögensverwaltung verpflichtet die beteiligten Betreuer zur gemeinsamen Erstellung." f.owed,
   branch f.duty.reference.inventory "matching-joint-contributions" [jointId]
    "Mitwirkung und Versicherungen aller zuständigen Betreuer sind für dasselbe Verzeichnis belegt." f.jointlyMade]

structure SupportingRecord where
  duty : InventoryDuty
  entry : String
  evidenceToThisEntry : CaseEvent := {}
  entryClaimsInThisInventory : Evidence := .unknown
  documentationIsSuitable : Evidence := .unknown
  deriving Repr

def SupportingRecord.owed (f : SupportingRecord) : Guard := .all [f.duty.owed,
  .check "Einzelangabe im Verzeichnis ist bestimmt" !f.entry.isEmpty,
  fact evidenceId "Die bezeichnete Einzelangabe gehört zu diesem Verzeichnis" f.entryClaimsInThisInventory]

def SupportingRecord.supplied (f : SupportingRecord) : Guard := .all [f.owed,
  f.evidenceToThisEntry.forSubject f.duty.reference.case f.duty.appointedAt.office.order.holder f.entry evidenceId
    "Belege sind im konkreten Verzeichnis der bezeichneten Angabe tatsächlich zugeordnet" f.duty.reference.case.asOf,
  fact evidenceId "Die ausgewählten Belege sind für genau diese konkrete Vermögensangabe geeignet" f.documentationIsSuitable]

def SupportingRecord.findings (f : SupportingRecord) : List (Branch String) :=
  [branch f.entry "suitable-documentation-owed" [evidenceId] "Die konkret bezeichnete Vermögensangabe ist geeignet zu belegen." f.owed,
   branch f.entry "suitable-documentation-supplied" [evidenceId] "Die nachgewiesenen Unterlagen belegen die konkrete Angabe in geeigneter Weise."
    f.supplied f.evidenceToThisEntry.event.time]

inductive HelperKind where
  | authority | official | notary | expert | other | unknown | disputed
  deriving BEq, Repr

def HelperKind.forCreation (f : HelperKind) (source : String) : Guard := fact source
  "Hilfe wird von einer zuständigen Betreuungsbehörde, einem zuständigen Beamten, Notar oder Sachverständigen geleistet"
  (match f with | .authority | .official | .notary | .expert => .yes
                | .other => .no | .unknown => .unknown | .disputed => .disputed)

def HelperKind.forReplacement (f : HelperKind) : Guard := fact deficientId
  "Mit behördlicher Aufnahme ist zuständige Betreuungsbehörde oder Notar befasst"
  (match f with | .authority | .notary => .yes
                | .official | .expert | .other => .no | .unknown => .unknown | .disputed => .disputed)

structure HelperReview where
  duty : InventoryDuty
  helper : String
  kind : HelperKind
  specificallyEligibleForInventory : Evidence := .unknown
  necessaryForProperCreation : Evidence := .unknown
  reasonableInLightOfAssets : Evidence := .unknown
  deriving Repr

def HelperReview.canEngage (f : HelperReview) : Guard := .all [f.duty.owed,
  .check "Für das konkrete Verzeichnis sachkundig beizuziehende Person oder Stelle ist benannt" !f.helper.isEmpty,
  f.kind.forCreation helperId,
  fact helperId "Die bezeichnete Person oder Stelle ist für diesen konkreten Einsatz rechtlich zuständig oder geeignet"
    f.specificallyEligibleForInventory,
  fact helperId "Hinzuziehung ist zur ordnungsgemäßen Erstellung erforderlich" f.necessaryForProperCreation,
  fact helperId "Hinzuziehung ist angesichts des konkreten verwalteten Vermögens angemessen" f.reasonableInLightOfAssets]

def HelperReview.findings (f : HelperReview) : List (Branch String) :=
  [branch f.duty.reference.inventory "qualified-help-may-be-engaged" [helperId]
    "Der Betreuer kann die konkret bezeichnete Person oder Stelle zur Erstellung des Verzeichnisses hinzuziehen." f.canEngage]

structure WitnessReview where
  duty : InventoryDuty
  court : String
  witness : String
  concreteIndiciaOfNeed : Evidence := .unknown
  neededToProtectAssets : Evidence := .unknown
  neededToAvoidLitigation : Evidence := .unknown
  nomination : CaseEvent := {}
  qualifiedAppointment : Evidence := .unknown
  expenseIdentifiedForThisWork : Evidence := .unknown
  placementEnabled : CaseEvent := {}
  enabledAssignedWitnessWork : Evidence := .unknown
  witnessReport : CaseEvent := {}
  reportsOnCreation : Evidence := .unknown
  physicalInspectionOccurred : Evidence := .unknown
  reportsActualInspectionResults : Evidence := .unknown
  deriving Repr

def WitnessReview.mayAppoint (f : WitnessReview) : Guard := .all [f.duty.owed,
  .check "Gericht und rechtlich eigenständiger Zeuge sind bestimmt"
    (!f.court.isEmpty && !f.witness.isEmpty && f.witness != f.duty.appointedAt.office.order.holder &&
      f.witness != f.duty.reference.case.person),
  fact witnessId "Konkrete Anhaltspunkte sprechen für erforderliche Prüfung der Richtigkeit und Vollständigkeit durch einen Dritten" f.concreteIndiciaOfNeed,
  .any [fact witnessId "Kontrolle ist zum Schutz des konkret betroffenen Vermögens erforderlich" f.neededToProtectAssets,
    fact witnessId "Kontrolle ist zur Vermeidung von Rechtsstreitigkeiten erforderlich" f.neededToAvoidLitigation]]

def WitnessReview.actuallyAppointed (f : WitnessReview) : Guard :=
  let r := f.duty.reference
  .all [f.duty.owed,
    f.nomination.forSubject r.case f.court r.inventory witnessId "Gericht hat den konkret bezeichneten Zeugen für dieses Verzeichnis hinzugezogen" r.case.asOf,
    f.nomination.forRecipient f.witness witnessId,
    fact witnessId "Hinzuziehung ist für genau diesen Zeugen und dieses Verzeichnis rechtlich belegt" f.qualifiedAppointment]

def WitnessReview.expenseRegime (f : WitnessReview) : Guard := .all [f.actuallyAppointed,
  fact expensesId "Aufwendungen sind der konkret angeordneten Zeugentätigkeit für dieses Verzeichnis zugeordnet"
    f.expenseIdentifiedForThisWork]

def WitnessReview.enabled (f : WitnessReview) : Guard :=
  let r := f.duty.reference
  .all [f.actuallyAppointed,
    f.placementEnabled.forSubject r.case f.duty.appointedAt.office.order.holder r.inventory enableId
      "Mitwirkung der konkret bestellten dritten Person wurde ermöglicht" r.case.asOf,
    f.placementEnabled.forRecipient f.witness enableId,
    before enableId "Ermöglichung liegt bei oder nach der konkreten gerichtlichen Hinzuziehung"
      f.nomination.event.time f.placementEnabled.event.time false,
    fact enableId "Die rechtlich zugewiesenen Aufgaben konnten für dieses Verzeichnis wahrgenommen werden" f.enabledAssignedWitnessWork]

def WitnessReview.reported (f : WitnessReview) : Guard :=
  let r := f.duty.reference
  .all [f.actuallyAppointed,
    f.witnessReport.forSubject r.case f.witness r.inventory witnessReportId "Bericht des Zeugen ist dem konkreten Gericht zugegangen" r.case.asOf,
    f.witnessReport.forRecipient f.court witnessReportId,
    before witnessReportId "Bericht liegt bei oder nach der konkret zugeordneten Hinzuziehung"
      f.nomination.event.time f.witnessReport.event.time false,
    fact witnessReportId "Bericht schildert die Erstellung des zugeordneten Verzeichnisses" f.reportsOnCreation,
    .any [.deny (fact witnessReportId "Inaugenscheinnahme hat in diesem Verfahren tatsächlich stattgefunden" f.physicalInspectionOccurred),
      fact witnessReportId "Bericht schildert insbesondere die Ergebnisse der erfolgten Inaugenscheinnahme" f.reportsActualInspectionResults]]

def WitnessReview.findings (f : WitnessReview) : List (Branch String) :=
  let subject := f.duty.reference.inventory
  [branch subject "court-may-appoint-witness" [witnessId] "Das Gericht kann die konkret bestimmte dritte Person als Verzeichniszeugen hinzuziehen." f.mayAppoint,
   branch subject "judicial-witness-appointed" [witnessId] "Das Gericht hat genau diesen Zeugen für das konkret bezeichnete Verzeichnis hinzugezogen."
    f.actuallyAppointed f.nomination.event.time,
   branch subject "witness-expense-rules" [expensesId] "Für die zugeordneten Aufwendungen gelten die Regeln der Zeugenentschädigung nach dem JVEG."
    f.expenseRegime,
   branch subject "enable-witness-duty" [enableId] "Der Betreuer hat diesem Zeugen die Wahrnehmung seiner Aufgaben zu ermöglichen." f.actuallyAppointed,
   branch subject "witness-enabled" [enableId] "Die Wahrnehmung der zugeordneten Zeugentätigkeit wurde ermöglicht." f.enabled f.placementEnabled.event.time,
   branch subject "witness-report-duty" [witnessReportId] "Der konkret hinzugezogene Zeuge hat dem Betreuungsgericht über die Erstellung zu berichten."
    f.actuallyAppointed,
   branch subject "witness-report-received" [witnessReportId] "Der Bericht mit den für diesen Vorgang gebotenen Angaben wurde dem Gericht vorgelegt."
    f.reported f.witnessReport.event.time]

structure ReplacementCompilation where
  reference : InventoryRef
  orderEvent : String
  compiler : String
  compilerRole : HelperKind
  document : String
  prepared : CaseEvent := {}
  courtReceipt : CaseEvent := {}
  receiptContainsThisPreparedDocument : Evidence := .unknown
  deriving Repr

inductive NoticeEdition where
  | original | replacement (document : String) | unknown | disputed
  deriving Repr

structure CourtNotification where
  duty : InventoryDuty
  court : String
  filed : CaseEvent := {}
  conditionAssessment : CaseEvent := {}
  submittedInventoryInsufficient : Evidence := .unknown
  appointedPerson : String := ""
  replacementRole : HelperKind := .unknown
  replacementLegallyQualified : Evidence := .unknown
  replacementOrder : CaseEvent := {}
  healthDisadvantageExpected : Evidence := .unknown
  obviouslyCannotUnderstandInventory : Evidence := .unknown
  accessibleToPerson : CaseEvent := {}
  replacement : Option ReplacementCompilation := none
  noticeEdition : NoticeEdition := .original
  deriving Repr

def CourtNotification.submission (f : CourtNotification) (source : String) : Guard :=
  let r := f.duty.reference
  .all [f.duty.owed,
    f.filed.forSubject r.case f.duty.appointedAt.office.order.holder r.inventory source "Dieses Vermögensverzeichnis ist dem Betreuungsgericht eingereicht" r.case.asOf,
    f.filed.forRecipient f.court source]

def CourtNotification.dueToInsufficiency (f : CourtNotification) : Guard :=
  let r := f.duty.reference
  .all [f.submission deficientId,
    f.conditionAssessment.forSubject r.case f.court r.inventory deficientId "Das Gericht hat das eingereichte Verzeichnis auf Genügen beurteilt" r.case.asOf,
    before deficientId "Beurteilung betrifft den nach Eingang der Einreichung betrachteten Stand" f.filed.event.time f.conditionAssessment.event.time false,
    fact deficientId "Das konkret eingereichte Verzeichnis ist nach rechtlicher Feststellung ungenügend" f.submittedInventoryInsufficient,
    f.replacementRole.forReplacement,
    .check "Zur Neuaufnahme konkret ausgewählte Stelle oder Person ist bezeichnet" !f.appointedPerson.isEmpty,
    fact deficientId "Bezeichnete Stelle ist für die angeordnete Aufnahme dieses Verzeichnisses rechtlich zuständig" f.replacementLegallyQualified]

def CourtNotification.replacementOrdered (f : CourtNotification) : Guard :=
  let r := f.duty.reference
  .all [f.dueToInsufficiency,
    f.replacementOrder.forSubject r.case f.court r.inventory deficientId "Gericht hat Aufnahme durch die bezeichnete Stelle angeordnet" r.case.asOf,
    f.replacementOrder.forRecipient f.appointedPerson deficientId,
    before deficientId "Anordnung liegt bei oder nach konkreter Beanstandung" f.conditionAssessment.event.time f.replacementOrder.event.time false]

def CourtNotification.replacementReceived (f : CourtNotification) : Guard :=
  let r := f.duty.reference
  match f.replacement with
  | none => gap deficientId "Die konkrete Neuaufnahme und ihr Eingang beim Betreuungsgericht sind belegt"
  | some d => .all [f.replacementOrdered,
      .check "Neuaufnahme ist demselben Verzeichnis, derselben Bestellung und demselben Vermögensumfang zugeordnet"
        (sameCase r.case d.reference.case && r.inventory == d.reference.inventory &&
          r.appointment == d.reference.appointment && r.assetScope == d.reference.assetScope),
      if d.orderEvent.isEmpty then gap deficientId "Die zugehörige gerichtliche Anordnung ist bezeichnet"
      else .check "Neuaufnahme beruht auf genau dieser gerichtlichen Anordnung" (d.orderEvent == f.replacementOrder.eventId),
      d.compilerRole.forReplacement,
      match d.compilerRole, f.replacementRole with
      | .unknown, _ | .disputed, _ | _, .unknown | _, .disputed => .top
      | actual, designated => .check "Aufnehmende Stelle hat die konkret angeordnete institutionelle Rolle" (actual == designated),
      if d.compiler.isEmpty then gap deficientId "Die tatsächlich aufnehmende Stelle ist bezeichnet"
      else .check "Neuaufnahme wurde von genau der beauftragten Stelle erstellt" (d.compiler == f.appointedPerson),
      if d.document.isEmpty then gap deficientId "Das neu aufgenommene Dokument ist eigenständig bezeichnet"
      else .check "Neuaufnahme hat eine vom ursprünglichen Dokument unterscheidbare Kennung" (d.document != r.inventory),
      d.prepared.forSubject r.case d.compiler d.document deficientId "Das bezeichnete Ersatzverzeichnis wurde tatsächlich aufgenommen" r.case.asOf,
      before deficientId "Neuaufnahme liegt bei oder nach der konkreten Anordnung"
        f.replacementOrder.event.time d.prepared.event.time false,
      d.courtReceipt.by r.case deficientId "Der Eingang des Ersatzverzeichnisses ist beim Betreuungsgericht belegt" r.case.asOf,
      if d.courtReceipt.subject.isEmpty then gap deficientId "Das eingegangene Dokument ist bezeichnet"
      else .check "Der Eingang bezeichnet das neu aufgenommene Ersatzverzeichnis" (d.courtReceipt.subject == d.document),
      d.courtReceipt.forRecipient f.court deficientId,
      fact deficientId "Der belegte Eingang enthält das von der ausgewählten Stelle tatsächlich aufgenommene Dokument"
        d.receiptContainsThisPreparedDocument,
      before deficientId "Gerichtlicher Eingang liegt bei oder nach der konkreten Neuaufnahme"
        d.prepared.event.time d.courtReceipt.event.time false]

def CourtNotification.noticeSubject (f : CourtNotification) : String :=
  match f.noticeEdition with
  | .replacement document => document
  | _ => f.duty.reference.inventory

def CourtNotification.noticeReceipt (f : CourtNotification) : Option CaseEvent :=
  match f.noticeEdition with
  | .original => some f.filed
  | .replacement _ => f.replacement.map (·.courtReceipt)
  | _ => none

def CourtNotification.receivedForNotice (f : CourtNotification) : Guard :=
  match f.noticeEdition with
  | .original => f.submission notifyId
  | .replacement document =>
    match f.replacement with
    | none => gap notifyId "Zugeordnete Neuaufnahme und Eingang des benannten Ersatzverzeichnisses sind belegt"
    | some d => .all [f.replacementReceived,
        if document.isEmpty then gap notifyId "Das für die Kenntnisgabe geprüfte Ersatzverzeichnis ist bezeichnet"
        else .check "Die Kenntnisgabe betrifft genau das eingegangene Ersatzverzeichnis" (document == d.document)]
  | .unknown => gap notifyId "Die für die Kenntnisgabe geprüfte Fassung ist bezeichnet"
  | .disputed => fact notifyId "Die Zuordnung der für die Kenntnisgabe geprüften Fassung ist streitig" .disputed

def CourtNotification.noticeException (f : CourtNotification) : Guard := .any [
  fact notifyId "Durch Information zur konkreten Vermögenslage sind erhebliche gesundheitliche Nachteile zu besorgen" f.healthDisadvantageExpected,
  fact notifyId "Die betreute Person ist offensichtlich nicht in der Lage, dieses Vermögensverzeichnis zur Kenntnis zu nehmen"
    f.obviouslyCannotUnderstandInventory]

def CourtNotification.mustNotify (f : CourtNotification) : Guard := .all [f.receivedForNotice, .deny f.noticeException]

def CourtNotification.notified (f : CourtNotification) : Guard :=
  let r := f.duty.reference
  match f.noticeEdition with
  | .unknown | .disputed => f.receivedForNotice
  | _ => .all [f.receivedForNotice,
      f.accessibleToPerson.forSubject r.case f.court f.noticeSubject notifyId "Gericht hat das konkrete Verzeichnis der betreuten Person zur Kenntnis gegeben" r.case.asOf,
      f.accessibleToPerson.forRecipient r.case.person notifyId,
      before notifyId "Kenntnisgabe liegt bei oder nach Eingang des belegt zugeordneten Verzeichnisses"
        (f.noticeReceipt.bind (·.event.time)) f.accessibleToPerson.event.time false]

def CourtNotification.findings (f : CourtNotification) : List (Branch String) :=
  let subject := f.duty.reference.inventory
  [branch subject "court-may-order-formal-compilation" [deficientId] "Bei ungenügendem eingereichten Verzeichnis kann das Gericht die Neuaufnahme durch die bezeichnete Stelle anordnen." f.dueToInsufficiency,
   branch subject "deficient-inventory-replacement-ordered" [deficientId] "Das Gericht hat die behördliche oder notarielle Neuaufnahme konkret angeordnet."
    f.replacementOrdered f.replacementOrder.event.time] ++
  (match f.replacement with
  | some d => [branch d.document "replacement-inventory-received" [deficientId]
      "Die zugeordnete Neuaufnahme ist tatsächlich beim Gericht eingegangen." f.replacementReceived d.courtReceipt.event.time]
  | none => []) ++
  [branch f.noticeSubject "court-must-inform-resident" [notifyId] "Das Gericht hat das konkrete Verzeichnis der betreuten Person zur Kenntnis zu geben."
    f.mustNotify,
   branch f.noticeSubject "court-informed-resident" [notifyId] "Zugeordnete Kenntnisgabe des Verzeichnisses an die betreute Person ist belegt."
    f.notified f.accessibleToPerson.event.time]

namespace Examples

private def ctx : CaseRef := ⟨"Betreuungsakte V16", "Mika", 130⟩
private def court := "Betreuungsgericht K"
private def carer := "Kaja"
private def area : Area := .ordinary "Vermögensverwaltung Teilbereich V16"
private def ref : InventoryRef := ⟨ctx, "Verzeichnis I4", "BESTELLUNG V1", area⟩
private def event (id actor recipient subject : String) (t : Tick) : CaseEvent :=
  ⟨ctx.docket, ctx.person, id, actor, recipient, subject, Event.known t, .yes⟩
private def office (holder reference : String) (issuedAt noticeAt reviewAt : Tick) : AdultCareAppointment.Scope.Facts :=
  let c := { ctx with asOf := reviewAt }
  let o : AdultCareAppointment.CourtOrder := {
    context := c, court := court, holder := holder, reference := reference,
    issued := event ("ERLASS " ++ reference) court "Akte" reference issuedAt, appointsThisHolderInThisCase := .yes,
    notice := .ordinary (event ("BEKANNTGABE " ++ reference) court holder reference noticeAt) }
  { order := o, assignments := [⟨area, .yes, .no⟩], completeAssignmentList := .yes,
    effectBasis := .ordinary ⟨{ c with asOf := issuedAt }, court, reference, o.issued.eventId, some 47, .yes⟩,
    stillOperativeInThisCase := .yes }
private def asMatter (office : AdultCareAppointment.Scope.Facts) : Matter := ⟨office, area, ref.inventory, "", .yes⟩
private def duty : InventoryDuty := ⟨ref, asMatter (office carer ref.appointment 25 31 31), .yes⟩
private def today : Matter := asMatter (office carer ref.appointment 25 31 ctx.asOf)
private def initial : InitialFiling := ⟨duty, court, some 31, event "VERZEICHNIS I4" carer "Akte" ref.inventory 43,
  event "EINREICHUNG I4" carer court ref.inventory 46, .yes, .yes, .yes, .yes, .yes⟩
private def wrongSnapshot : InitialFiling := { initial with snapshotDate := some 25 }
private def assuranceMissing : InitialFiling := { initial with assuranceCompleteness := .no }
private def addition : Addition := ⟨duty, today, "Vermögensposition E7",
  event "ERWERB E7" ctx.person "Akte" "Vermögensposition E7" 62, .yes,
  event "ERGÄNZUNG E7" carer "Akte" ref.inventory 65⟩
private def earlyAcquisition : Addition := { addition with acquired := event "ERWERB E0" ctx.person "Akte" addition.asset 29 }
private def member (holder reference : String) (issuedAt noticeAt recordAt : Tick) : Member :=
  ⟨office holder reference issuedAt noticeAt recordAt, .natural .yes, .regular, .yes⟩
private def joined : JointReview := ⟨duty, 31,
  [member carer ref.appointment 25 31 31, member "Robin" "BESTELLUNG R2" 28 31 31], .yes, .yes,
  [⟨ref, carer, ref.appointment, some 31, event "MITWIRKUNG V1" carer court ref.inventory 56, .yes⟩,
    ⟨ref, "Robin", "BESTELLUNG R2", some 31, event "MITWIRKUNG R2" "Robin" court ref.inventory 56, .yes⟩], .yes⟩
private def fewerProofs : JointReview := { joined with certifications := joined.certifications.take 1 }
private def incompleteRoster : JointReview := { joined with allJointHoldersIdentified := .unknown }
private def laterInventory : InventoryDuty :=
  let r : InventoryRef := { ref with inventory := "Nachfolgeverzeichnis I5", appointment := "BESTELLUNG N7" }
  ⟨r, { asMatter (office "Sam" r.appointment 101 110 110) with question := r.inventory }, .yes⟩
private def priorCohort : JointReview := { joined with
  duty := laterInventory,
  certifications := joined.certifications.map (fun cert => { cert with
    reference := laterInventory.reference,
    contribution := { cert.contribution with subject := laterInventory.reference.inventory } }) }
private def unrelatedAtCorrectDate : JointReview := { priorCohort with
  jointlyManagedAt := 110,
  eligibleMembers := [member carer ref.appointment 25 31 110, member "Robin" "BESTELLUNG R2" 28 31 110],
  certifications := priorCohort.certifications.map (fun cert => { cert with
    snapshotDate := some 110, contribution := { cert.contribution with event := Event.known 115 } }) }
private def wrongCertificationDate : JointReview := { joined with
  certifications := joined.certifications.map (fun cert =>
    if cert.author == "Robin" then { cert with snapshotDate := some 35 } else cert) }
private def wrongCertificationAppointment : JointReview := { joined with
  certifications := joined.certifications.map (fun cert =>
    if cert.author == "Robin" then { cert with appointment := "FREMDE BESTELLUNG" } else cert) }
private def beforeSharedSnapshot : JointReview :=
  let r := laterInventory.reference
  ⟨laterInventory, 110,
    [member "Sam" r.appointment 101 110 110, member "Robin" "BESTELLUNG R2" 28 31 110], .yes, .yes,
    [⟨r, "Sam", r.appointment, some 110, event "MITWIRKUNG N7" "Sam" court r.inventory 118, .yes⟩,
      ⟨r, "Robin", "BESTELLUNG R2", some 110, event "MITWIRKUNG R2" "Robin" court r.inventory 103, .yes⟩], .yes⟩
private def appropriateDocument : SupportingRecord := ⟨duty, "Einzelangabe P1",
  event "BELEG P1" carer court "Einzelangabe P1" 46, .yes, .yes⟩
private def help : HelperReview := ⟨duty, "Sachverständige S4", .expert, .yes, .yes, .yes⟩
private def witnessReview : WitnessReview := {
  duty := duty, court := court, witness := "Jona",
  concreteIndiciaOfNeed := .yes, neededToProtectAssets := .yes, neededToAvoidLitigation := .no,
  nomination := event "HINZUZIEHUNG W8" court "Jona" ref.inventory 39, qualifiedAppointment := .yes,
  expenseIdentifiedForThisWork := .yes,
  placementEnabled := event "ERMÖGLICHUNG W8" carer "Jona" ref.inventory 43, enabledAssignedWitnessWork := .yes,
  witnessReport := event "BERICHT W8" "Jona" court ref.inventory 50,
  reportsOnCreation := .yes, physicalInspectionOccurred := .yes, reportsActualInspectionResults := .yes }
private def witnessNoResult : WitnessReview := { witnessReview with reportsActualInspectionResults := .no }
private def justExpert : WitnessReview := { witnessReview with concreteIndiciaOfNeed := .no, qualifiedAppointment := .no }
private def courtProcedure : CourtNotification := {
  duty := duty, court := court, filed := initial.submission,
  conditionAssessment := event "GERICHTLICHE PRÜFUNG P8" court "Akte" ref.inventory 53,
  submittedInventoryInsufficient := .yes, appointedPerson := "Notarin N4", replacementRole := .notary,
  replacementLegallyQualified := .yes,
  replacementOrder := event "NEUAUFNAHME N4" court "Notarin N4" ref.inventory 58,
  healthDisadvantageExpected := .no, obviouslyCannotUnderstandInventory := .no,
  accessibleToPerson := event "KENNTNISGABE G3" court ctx.person ref.inventory 61 }
private def appointedWrongType : CourtNotification := { courtProcedure with replacementRole := .expert }
private def adverseHealth : CourtNotification := { courtProcedure with healthDisadvantageExpected := .yes, accessibleToPerson := {} }
private def obviousInability : CourtNotification := { courtProcedure with obviouslyCannotUnderstandInventory := .yes, accessibleToPerson := {} }
private def openException : CourtNotification := { courtProcedure with healthDisadvantageExpected := .unknown, accessibleToPerson := {} }
private def notarialDocument := "Ersatzverzeichnis N4.1"
private def compilation : ReplacementCompilation := {
  reference := ref, orderEvent := courtProcedure.replacementOrder.eventId, compiler := "Notarin N4", compilerRole := .notary,
  document := notarialDocument, prepared := event "AUFNAHME N41" "Notarin N4" "Akte" notarialDocument 72,
  courtReceipt := event "EINGANG N41" "Notarin N4" court notarialDocument 75, receiptContainsThisPreparedDocument := .yes }
private def replacementProcedure : CourtNotification := { courtProcedure with
  replacement := some compilation, noticeEdition := .replacement notarialDocument,
  accessibleToPerson := event "KENNTNISGABE N41" court ctx.person notarialDocument 79 }
private def authorityProcedure : CourtNotification :=
  let authority := "Betreuungsbehörde B7"
  let authorityCompilation := { compilation with
    compiler := authority, compilerRole := .authority, prepared := { compilation.prepared with actor := authority },
    courtReceipt := { compilation.courtReceipt with actor := "Belegte Empfangsbotin" } }
  { replacementProcedure with
    appointedPerson := authority, replacementRole := .authority,
    replacementOrder := { courtProcedure.replacementOrder with recipient := authority },
    replacement := some authorityCompilation }
private def unreceivedReplacement : CourtNotification := { replacementProcedure with
  replacement := some { compilation with courtReceipt := {} }, accessibleToPerson := {} }
private def unrelatedReplacement : CourtNotification := { replacementProcedure with
  replacement := some { compilation with orderEvent := "FREMDE ANORDNUNG" } }
private def prematureReplacementNotice : CourtNotification := { replacementProcedure with
  accessibleToPerson := event "VERFRÜHTE KENNTNISGABE N41" court ctx.person notarialDocument 73 }
private def originalNoticeOnly : CourtNotification := { replacementProcedure with accessibleToPerson := courtProcedure.accessibleToPerson }

private def yes (g : Guard) : Prop := g.established = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

theorem appointment_snapshot_filing_and_regular_cashflows_are_separate :
  yes duty.owed ∧ yes initial.filedWithAssurance ∧ yes initial.hasRegularFinances ∧
  no wrongSnapshot.filedWithAssurance ∧ no assuranceMissing.filedWithAssurance ∧
  no ({ initial with regularExpensesShown := .no } : InitialFiling).hasRegularFinances ∧
  no ({ duty with scopeCoversManagement := .no } : InventoryDuty).owed ∧
  openBy ({ initial with assuranceCompleteness := .unknown } : InitialFiling).filedWithAssurance := by decide

theorem acquisitions_and_joint_certifications_use_exact_scope_and_known_roster :
  yes addition.owed ∧ yes addition.included ∧ no earlyAcquisition.owed ∧
  no ({ addition with acquiredByThisPersonAndManaged := .no } : Addition).owed ∧
  yes joined.owed ∧ yes joined.jointlyMade ∧ no fewerProofs.jointlyMade ∧
  yes incompleteRoster.owed ∧ openBy incompleteRoster.jointlyMade ∧ yes appropriateDocument.supplied ∧
  no ({ appropriateDocument with evidenceToThisEntry := { appropriateDocument.evidenceToThisEntry with subject := "Andere Einzelangabe" } } : SupportingRecord).supplied := by decide

theorem joint_inventory_matches_the_exact_appointments_and_the_same_snapshot :
  yes laterInventory.owed ∧ yes joined.owed ∧ yes (joined.contribution "Robin") ∧
  no priorCohort.owed ∧ no priorCohort.jointlyMade ∧ no (priorCohort.contribution "Robin") ∧
  no unrelatedAtCorrectDate.owed ∧ no unrelatedAtCorrectDate.jointlyMade ∧ no (unrelatedAtCorrectDate.contribution "Robin") ∧
  yes wrongCertificationDate.owed ∧ no (wrongCertificationDate.contribution "Robin") ∧ no wrongCertificationDate.jointlyMade ∧
  yes wrongCertificationAppointment.owed ∧ no (wrongCertificationAppointment.contribution "Robin") ∧
  yes beforeSharedSnapshot.owed ∧ no (beforeSharedSnapshot.contribution "Robin") ∧ no beforeSharedSnapshot.jointlyMade := by decide

theorem expert_help_and_judicial_witness_have_distinct_grounds_and_followup :
  yes help.canEngage ∧ no ({ help with reasonableInLightOfAssets := .no } : HelperReview).canEngage ∧
  yes witnessReview.mayAppoint ∧ yes witnessReview.expenseRegime ∧ yes witnessReview.enabled ∧ yes witnessReview.reported ∧
  no justExpert.actuallyAppointed ∧ no witnessNoResult.reported ∧
  yes ({ witnessNoResult with physicalInspectionOccurred := .no } : WitnessReview).reported := by decide

theorem deficient_inventory_and_disclosure_exceptions_are_independent :
  yes courtProcedure.replacementOrdered ∧ no appointedWrongType.replacementOrdered ∧ yes courtProcedure.mustNotify ∧
  yes courtProcedure.notified ∧ no adverseHealth.mustNotify ∧ no obviousInability.mustNotify ∧ openBy openException.mustNotify ∧
  no ({ courtProcedure with accessibleToPerson := { courtProcedure.accessibleToPerson with recipient := "Fremde Person" } } : CourtNotification).notified := by decide

theorem replacement_notice_requires_its_own_compilation_receipt_and_notification :
  yes replacementProcedure.replacementReceived ∧ yes replacementProcedure.mustNotify ∧ yes replacementProcedure.notified ∧
  yes authorityProcedure.replacementReceived ∧ yes authorityProcedure.notified ∧
  yes unreceivedReplacement.replacementOrdered ∧ openBy unreceivedReplacement.replacementReceived ∧
  openBy unreceivedReplacement.mustNotify ∧ openBy unreceivedReplacement.notified ∧
  no unrelatedReplacement.replacementReceived ∧ no unrelatedReplacement.mustNotify ∧
  no ({ replacementProcedure with replacement := some { compilation with compilerRole := .authority } } : CourtNotification).replacementReceived ∧
  no ({ replacementProcedure with replacement := some { compilation with compiler := "Andere Notarin" } } : CourtNotification).replacementReceived ∧
  no ({ replacementProcedure with replacement := some { compilation with receiptContainsThisPreparedDocument := .no } } : CourtNotification).mustNotify ∧
  yes prematureReplacementNotice.mustNotify ∧ no prematureReplacementNotice.notified ∧
  yes originalNoticeOnly.mustNotify ∧ no originalNoticeOnly.notified ∧
  no ({ replacementProcedure with noticeEdition := .replacement "Fremdes Verzeichnis" } : CourtNotification).mustNotify ∧
  no ({ replacementProcedure with healthDisadvantageExpected := .yes } : CourtNotification).mustNotify ∧
  openBy ({ replacementProcedure with noticeEdition := .disputed } : CourtNotification).notified := by decide

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"VERMOEGENSVERZEICHNIS-" ++ id, description, findings, some ctx.asOf, [], []⟩

def cases : List PackageCase := [
  row "CORRECT-APPOINTMENT-DATE" "Erlass bei t25, wirksame Bestellung bei t31. Das bei t43 erstellte und bei t46 eingereichte Verzeichnis erfasst die zugewiesenen Vermögenspositionen zum Stichtag t31." initial.findings,
  row "WRONG-SNAPSHOT-DATE" "Das konkret eingereichte Verzeichnis bezieht sich auf den vor der wirksamen Bestellung liegenden Erlasszeitpunkt." wrongSnapshot.findings,
  row "MISSING-ASSURANCE-OF-COMPLETENESS" "Die Versicherung der Richtigkeit liegt vor. Eine Versicherung der Vollständigkeit ist ausdrücklich nicht mitgeteilt." assuranceMissing.findings,
  row "REGULAR-EXPENSES-OMITTED" "Das eingereichte Verzeichnis weist regelmäßige Einnahmen aus. Regelmäßige Ausgaben fehlen im konkreten Dokument." ({ initial with regularExpensesShown := .no } : InitialFiling).findings,
  row "NEWLY-ACQUIRED-ASSET" "Nach dem Bestellungsstichtag wurde Vermögen im zugewiesenen Verwaltungsbereich erworben und später ergänzt." addition.findings,
  row "ASSET-PREDATES-APPOINTMENT" "Die Vermögensposition gehört zeitlich zum Ausgangsbestand." earlyAcquisition.findings,
  row "JOINT-CERTIFICATIONS" "Die Betreuer verwalten im bezeichneten Aufgabenbereich gemeinsam und haben beide zu demselben Dokument beigetragen und die Versicherungen abgegeben." joined.findings,
  row "JOINT-CERTIFICATION-MISSING" "In der vollständigen Akte fehlt die Mitwirkung eines der beiden berechtigten Betreuer." fewerProofs.findings,
  row "JOINT-ROSTER-INCOMPLETE" "Zwei für den Umfang gemeinsam zuständige Betreuer sind bekannt. Ob weitere Mitwirkende zu berücksichtigen sind, ist noch offen." incompleteRoster.findings,
  row "EARLIER-JOINT-COHORT-DOES-NOT-ESTABLISH-LATER-INVENTORY" "Die bei t31 und t56 belegten Bestellungen und Mitwirkungen betreffen die frühere gemeinsame Verwaltung. Das geprüfte Verzeichnis bezieht sich auf die anders zugeordnete Bestellung bei t110."
    priorCohort.findings,
  row "JOINT-ROSTER-LACKS-THE-RELEVANT-APPOINTMENT" "Der angegebene Kreis stimmt zeitlich mit t110 überein. Unter den beiden aufgeführten Bestellungen fehlt die für dieses Verzeichnis maßgebliche Bestellung."
    unrelatedAtCorrectDate.findings,
  row "JOINT-CERTIFICATION-OF-ANOTHER-SNAPSHOT" "Gemeinsame Verwaltung zum Stichtag t31 ist belegt. Eine Mitwirkung und Versicherung bezieht sich auf den Vermögensbestand bei t35."
    wrongCertificationDate.findings,
  row "JOINT-CERTIFICATION-OF-ANOTHER-APPOINTMENT" "Die Mitwirkung derselben Person und derselbe Stichtag sind belegt. Das Dokument ordnet die Mitwirkung einer anderen Bestellung zu."
    wrongCertificationAppointment.findings,
  row "JOINT-CERTIFICATION-BEFORE-SHARED-SNAPSHOT" "Gemeinsame Verwaltung zum Stichtag t110 ist belegt. Ein Beitrag einer bereits früher bestellten Mitverwalterin ist dort eingetragen, wurde aber schon bei t103 erklärt."
    beforeSharedSnapshot.findings,
  row "EVIDENCE-TO-THIS-EXACT-ENTRY" "Der geeignete Beleg ist genau der betreffenden Einzelangabe des Verzeichnisses zugeordnet." appropriateDocument.findings,
  row "SUPPORTING-DOCUMENT-FOR-OTHER-ITEM" "Die Unterlage ist ausdrücklich einer anderen Einzelangabe zugeordnet." ({ appropriateDocument with evidenceToThisEntry := { appropriateDocument.evidenceToThisEntry with subject := "Andere Einzelangabe" } } : SupportingRecord).findings,
  row "NECESSARY-SUITABLE-EXPERT-ASSISTANCE" "Ein Sachverständigeneinsatz ist für die ordnungsgemäße Erstellung notwendig und angesichts des konkreten Vermögens angemessen." help.findings,
  row "UNREASONABLE-EXPERT-ASSISTANCE" "Die zusätzlichen Kosten der konkret bezeichneten Hilfe sind angesichts des Vermögens nicht angemessen." ({ help with reasonableInLightOfAssets := .no } : HelperReview).findings,
  row "JUDICIALLY-APPOINTED-WITNESS-AND-REPORT" "Konkret begründeter Zeugenbedarf, gerichtliche Hinzuziehung, Aufwendungen, ermöglichte Mitwirkung und Bericht zum selben Verzeichnis sind belegt." witnessReview.findings,
  row "WITNESS-REPORT-MISSING-INSPECTION-RESULT" "Es hat eine Inaugenscheinnahme stattgefunden. Bericht enthält ihr Ergebnis nicht." witnessNoResult.findings,
  row "DEFICIENT-INVENTORY-AND-NOTARIAL-COMPILATION" "Das Gericht hat das eingereichte Verzeichnis als ungenügend eingeordnet, die Neuaufnahme durch die zuständige Notarin angeordnet und der betreuten Person das ursprüngliche Verzeichnis zur Kenntnis gegeben." courtProcedure.findings,
  row "WRONG-PROFESSIONAL-FOR-COURT-COMMISSION" "Zur gerichtlichen Neuaufnahme ist allein ein Sachverständiger bezeichnet." appointedWrongType.findings,
  row "DIRECT-NOTARIAL-REPLACEMENT-AND-NOTICE" "Die bestellte Notarin nimmt das Ersatzverzeichnis bei t72 auf. Dasselbe Dokument geht bei t75 unmittelbar von ihr beim Gericht ein und wird bei t79 zur Kenntnis gegeben." replacementProcedure.findings,
  row "AUTHORITY-REPLACEMENT-RECEIVED-THROUGH-RELAY" "Die beauftragte Betreuungsbehörde erstellt das Ersatzverzeichnis. Der Empfangsnachweis verknüpft die übermittelte Fassung mit genau dieser Aufnahme." authorityProcedure.findings,
  row "REPLACEMENT-WITHOUT-RECEIPT-EVIDENCE" "Gerichtliche Anordnung und Neuaufnahme des Ersatzverzeichnisses sind belegt. Für dessen Eingang beim Gericht fehlt ein Zeit- und Dokumentennachweis." unreceivedReplacement.findings,
  row "REPLACEMENT-FOR-A-DIFFERENT-ORDER" "Der Eingangsbeleg betrifft ein tatsächlich erstelltes Dokument. Es ist aber einer anderen gerichtlichen Anordnung zugeordnet." unrelatedReplacement.findings,
  row "PREMATURE-REPLACEMENT-NOTICE" "Das zugeordnete Ersatzverzeichnis geht bei t75 beim Gericht ein. Die behauptete gerichtliche Kenntnisgabe soll schon bei t73 erfolgt sein." prematureReplacementNotice.findings,
  row "NOTICE-OF-ORIGINAL-ONLY" "Das Ersatzverzeichnis ist eingegangen. Die nachgewiesene gerichtliche Kenntnisgabe bezeichnet ausschließlich das ursprüngliche Verzeichnis." originalNoticeOnly.findings,
  row "HEALTH-EXCEPTION-TO-REPLACEMENT-NOTICE" "Nach Eingang des Ersatzverzeichnisses sind erhebliche gesundheitliche Nachteile durch dessen Kenntnisgabe rechtlich festgestellt. Eine Kenntnisgabe ist nicht belegt."
    ({ replacementProcedure with healthDisadvantageExpected := .yes, accessibleToPerson := {} } : CourtNotification).findings,
  row "HEALTH-EXCEPTION-TO-NOTICE" "Von der Kenntnisgabe drohen erhebliche gesundheitliche Nachteile." adverseHealth.findings,
  row "OBVIOUS-INABILITY-TO-TAKE-NOTICE" "Die betreute Person kann nach dem rechtlich festgestellten Befund das Verzeichnis offensichtlich nicht zur Kenntnis nehmen." obviousInability.findings,
  row "NOTICE-EXCEPTION-OPEN" "Ob erhebliche gesundheitliche Nachteile eintreten können, wurde bislang nicht geklärt." openException.findings]

end Examples

def package : Package := ⟨"adult-care-asset-inventory", "Vermögensverzeichnis und gerichtliche Kontrolle nach § 1835 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCareAssetInventory
