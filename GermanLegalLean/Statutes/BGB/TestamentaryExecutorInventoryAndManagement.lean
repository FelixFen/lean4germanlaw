import GermanLegalLean.Statutes.BGB.TestamentaryExecutorLitigation

namespace GermanLegalLean.BGB.TestamentaryExecutorInventoryAndManagement

open EstatePartition (Scope)
open InheritanceAcceptance (Observed)
open TestamentaryExecutorAssumption (AppointmentRef)
open TestamentaryExecutorDuties (Administration OfficeState)
open TestamentaryExecutorLitigation (HeirParty ManagementAt)

abbrev inventorySource := "bgb.2215.1.1.prompt-inventory-of-managed-assets-and-known-liabilities"
abbrev assistanceSource := "bgb.2215.1.1.assistance-with-estate-inventory"
abbrev dateSource := "bgb.2215.2.1.inventory-must-show-day-of-preparation"
abbrev signatureSource := "bgb.2215.2.1.executor-must-sign-inventory"
abbrev certificationSource := "bgb.2215.2.1.public-authentication-of-signature-on-demand"
abbrev participationSource := "bgb.2215.3.1.heir-may-demand-participation-in-preparation"
abbrev officialPermissionSource := "bgb.2215.4.1.executor-may-procure-official-preparation"
abbrev officialDutySource := "bgb.2215.4.1.executor-must-procure-official-preparation-on-heirs-demand"
abbrev costSource := "bgb.2215.5.1.inventory-preparation-and-authentication-costs-charged-to-estate"
abbrev properManagementSource := "bgb.2216.1.1.executor-owes-proper-estate-administration"
abbrev directionsSource := "bgb.2216.2.1.executor-must-follow-testamentary-administration-directions"
abbrev releaseSource := "bgb.2216.2.2.probate-court-may-set-aside-direction-that-seriously-endangers-estate"
abbrev hearingSource := "bgb.2216.2.3.hear-participants-before-decision-to-the-extent-feasible"

private def fact (label : String) (e : Evidence) (refs : List String) : Guard :=
  .fact label e refs

private def gap (label : String) (refs : List String) : Guard := fact label .unknown refs

private def emit (id subject outcome : String) (src : List String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id, src, subject, outcome, g, if g.established then time else none⟩

private def ordered (first second : Observed) (strict : Bool) (source label : String) : Guard :=
  match first.time, second.time with
  | some a, some b =>
    if strict && a == b then gap (label ++ ". Die Reihenfolge bei gleicher Zeitmarke ist ungeklärt") [source]
    else .check label (if strict then a < b else a ≤ b)
  | _, _ => gap (label ++ ". Die Zeitpunkte sind zugeordnet") [source]

private def eventEvidence (record : Observed) (reviewTime : Tick) (atEvent atReview : Evidence) :
    Evidence :=
  if record.time != some reviewTime then atEvent
  else match atEvent, atReview with
  | .disputed, _ | _, .disputed | .yes, .no | .no, .yes => .disputed
  | .unknown, other => other
  | known, _ => known

private def officeAtEvent (o : OfficeState) (event : Observed) (holdsAtEvent : Evidence)
    (source label : String) : Guard :=
  let refs := [source]
  .all [event.byTime label o.atTime refs,
    match event.time with
    | some t =>
      let incumbent := eventEvidence event o.atTime holdsAtEvent o.stillHoldsThisOfficeAtTime
      let correctTime : OfficeState := {o with atTime := t, stillHoldsThisOfficeAtTime := incumbent}
      correctTime.operative refs
    | none => gap "Die Amtsbefugnis ist zeitlich der konkreten Handlung zugeordnet" refs]

structure InventoryMatter where
  office : AppointmentRef
  inventory : String
  heir : HeirParty
  deriving Repr

def InventoryMatter.identified (i : InventoryMatter) (o : OfficeState) (source : String) : Guard := .all [
  o.context.bound [source],
  .check "Nachlassverzeichnis und Amtsstellung sind demselben Nachlass zugeordnet"
    (i.office == o.ref && !i.inventory.isEmpty)]

def InventoryMatter.inOffice (i : InventoryMatter) (o : OfficeState) (source : String) : Guard :=
  .all [i.identified o source,o.operative [source]]

def InventoryMatter.active (i : InventoryMatter) (o : OfficeState) (source : String) : Guard :=
  .all [i.inOffice o source,i.heir.bound o source]

inductive InventoryDay where
  | entered (dayIndex : Nat)
  | missing | unknown | disputed
  deriving Repr

structure InventoryRecord where
  office : AppointmentRef
  inventory : String
  prepared : Observed
  statedDay : InventoryDay
  signature : Observed
  signer : String
  listContainsAllManagedEstateItems : Evidence := .unknown
  listContainsAllKnownEstateLiabilities : Evidence := .unknown
  signatureForThisDocument : Evidence := .unknown
  executorActiveAtPreparation : Evidence := .unknown
  executorActiveAtSignature : Evidence := .unknown
  deriving Repr

def InventoryRecord.bound (d : InventoryRecord) (i : InventoryMatter) (o : OfficeState)
    (source : String) : Guard := .all [i.identified o source,
  .check "Die Aufnahme betrifft genau dieses Nachlassverzeichnis und dieselbe Amtsstellung"
    (d.office == o.ref && d.inventory == i.inventory),
  officeAtEvent o d.prepared d.executorActiveAtPreparation source
    "Dieses Verzeichnis ist bis zum Prüfzeitpunkt aufgenommen worden"]

def InventoryRecord.contents (d : InventoryRecord) (i : InventoryMatter) (o : OfficeState) :
    Guard :=
  let refs := [inventorySource]
  .all [d.bound i o inventorySource,
    fact "Das Verzeichnis enthält die konkret ermittelten Vermögensgegenstände im übertragenen Verwaltungsbereich"
      d.listContainsAllManagedEstateItems refs,
    fact "Das Verzeichnis erfasst alle bei der Aufnahme bekannten Nachlassverbindlichkeiten"
      d.listContainsAllKnownEstateLiabilities refs]

def InventoryRecord.dated (d : InventoryRecord) (i : InventoryMatter) (o : OfficeState) : Guard :=
  .all [d.bound i o dateSource,
    match d.prepared.time, d.statedDay with
    | some timestamp, .entered stated => .check "Der im Verzeichnis eingetragene Tag stimmt mit dem Aufnahmetag überein"
        (timestamp / 86400 == stated)
    | _, .missing => fact "Aufnahmetag ist im Verzeichnis angegeben" .no [dateSource]
    | _, .disputed => fact "Tagesangabe im Verzeichnis ist streitig" .disputed [dateSource]
    | _, _ => gap "Tagesangabe im Dokument und tatsächlicher Aufnahmetag sind zum Vergleich festgestellt" [dateSource]]

def InventoryRecord.signed (d : InventoryRecord) (i : InventoryMatter) (o : OfficeState) : Guard :=
  let refs := [signatureSource]
  .all [d.bound i o signatureSource,
    .check "Unterzeichnende Person ist der für das Verzeichnis zuständige Testamentsvollstrecker"
      (o.accepted.person == d.signer),
    officeAtEvent o d.signature d.executorActiveAtSignature signatureSource
      "Die Unterzeichnung des aufgenommenen Dokuments ist erfolgt",
    ordered d.prepared d.signature false signatureSource "Die Unterzeichnung folgt der Aufnahme",
    fact "Die Unterschrift gehört zu genau diesem Verzeichnis" d.signatureForThisDocument refs]

structure InventoryDelivery where
  office : AppointmentRef
  inventory : String
  executor : String
  recipient : String
  delivery : Observed
  receivedInThisCapacity : Evidence := .unknown
  withoutCulpableDelayAfterAcceptance : Evidence := .unknown
  executorActiveAtDelivery : Evidence := .unknown
  recipientWasHeirAtDelivery : Evidence := .unknown
  deriving Repr

def InventoryDelivery.fulfilled (a : InventoryDelivery) (d : InventoryRecord) (i : InventoryMatter)
    (o : OfficeState) : Guard :=
  let refs := [inventorySource]
  let heirAtDelivery := eventEvidence a.delivery o.atTime a.recipientWasHeirAtDelivery i.heir.heirOfEstateAtThisTime
  let heir := {i.heir with heirOfEstateAtThisTime := heirAtDelivery}
  .all [i.identified o inventorySource,heir.bound o inventorySource,
    d.contents i o,d.dated i o,d.signed i o,
    .check "Mitteilung erfasst das bezeichnete Verzeichnis, Amt und genau diesen Erben"
      (a.office == o.ref && a.inventory == i.inventory && a.executor == o.accepted.person &&
        a.recipient == i.heir.person),
    officeAtEvent o a.delivery a.executorActiveAtDelivery inventorySource "Mitteilung an den Erben ist erfolgt",
    ordered d.signature a.delivery false inventorySource "Die Mitteilung folgt der Unterzeichnung",
    fact "Mitteilung ist dem Erben in der rechtlich maßgeblichen Weise zugegangen" a.receivedInThisCapacity refs,
    fact "Mitteilung nach der Amtsannahme erfolgte ohne schuldhaftes Zögern" a.withoutCulpableDelayAfterAcceptance refs]

structure InventoryAssistance where
  office : AppointmentRef
  inventory : String
  heir : String
  act : String
  assistanceNecessaryForHeirsInventory : Evidence := .unknown
  deriving Repr

def InventoryAssistance.owed (a : InventoryAssistance) (i : InventoryMatter) (o : OfficeState) : Guard :=
  let refs := [assistanceSource]
  .all [i.active o assistanceSource,
    .check "Erforderliche Beihilfe betrifft dieses Amt, Verzeichnis und diesen Erben"
      (a.office == o.ref && a.inventory == i.inventory && a.heir == i.heir.person && !a.act.isEmpty),
    fact "Die bezeichnete Handlung ist sonst zur Aufnahme des Inventars erforderlich"
      a.assistanceNecessaryForHeirsInventory refs]

inductive RequestKind where
  | authenticateSignature | joinPreparation | haveOfficialPrepare
  deriving BEq, Repr

structure InventoryRequest where
  office : AppointmentRef
  inventory : String
  heir : String
  toExecutor : String
  kind : RequestKind
  received : Observed
  legallyRelevantForThisInventoryStep : Evidence := .unknown
  deriving Repr

def InventoryRequest.effective (r : InventoryRequest) (kind : RequestKind) (i : InventoryMatter)
    (o : OfficeState) (source : String) : Guard :=
  let refs := [source]
  .all [i.active o source,
    .check "Dieses Verlangen betrifft genau diese Inventarhandlung des Testamentsvollstreckers für den Erben"
      (r.office == o.ref && r.inventory == i.inventory && r.heir == i.heir.person &&
        r.toExecutor == o.accepted.person && r.kind == kind),
    r.received.byTime "Das Verlangen wurde gegenüber dem konkreten Amtsinhaber erklärt" o.atTime refs,
    ordered o.accepted.accepted r.received false source "Das Verlangen liegt seit der Amtsannahme vor",
    fact "Für diesen Erben und diese Phase des Verzeichnisses ist das Verlangen rechtlich wirksam"
      r.legallyRelevantForThisInventoryStep refs]

inductive InventoryOfficer where
  | competentAuthority (identity : String) (competence : Evidence)
  | competentCivilServant (identity : String) (competence : Evidence)
  | notary (identity : String) (competence : Evidence)
  | other | unknown | disputed
  deriving Repr

def InventoryOfficer.qualified (officer : InventoryOfficer) : Guard :=
  let refs := [officialPermissionSource]
  match officer with
  | .competentAuthority name e | .competentCivilServant name e | .notary name e =>
    .all [.check "Behörde, Beamter oder Notar ist identifiziert" !name.isEmpty,
      fact "Die amtliche oder notarielle Zuständigkeit für diese Aufnahme ist festgestellt" e refs]
  | .other => .bottom
  | .unknown => gap "Zuständiger Amtsträger für die Aufnahme ist bestimmt" refs
  | .disputed => fact "Zuständigkeit für die Aufnahme ist streitig" .disputed refs

inductive ExpenseKind where
  | preparation | authentication | other | unknown | disputed
  deriving Repr

structure InventoryExpense where
  office : AppointmentRef
  inventory : String
  id : String
  kind : ExpenseKind
  accrued : Observed
  properlyAttributableToThisInventoryActivity : Evidence := .unknown
  deriving Repr

def InventoryExpense.chargedToEstate (e : InventoryExpense) (i : InventoryMatter) (o : OfficeState) :
    Guard :=
  let refs := [costSource]
  .all [i.identified o costSource,
    o.accepted.established o.context o.accepted.person refs,
    .check "Der Aufwand ist genau diesem Verzeichnis und Nachlass zugeordnet"
      (e.office == o.ref && e.inventory == i.inventory && !e.id.isEmpty),
    e.accrued.byTime "Entstehung der konkreten Kosten ist belegt" o.atTime refs,
    ordered o.accepted.accepted e.accrued false costSource "Aufwand entstand seit der Amtsannahme",
    fact "Die Kosten sind der bezeichneten Tätigkeit bei genau diesem Verzeichnis rechtlich zurechenbar"
      e.properlyAttributableToThisInventoryActivity refs,
    match e.kind with
    | .preparation | .authentication => .top
    | .other => .bottom
    | .unknown => gap "Aufwand ist als Aufnahme oder Beglaubigung eingeordnet" refs
    | .disputed => fact "Einordnung der Kosten ist streitig" .disputed refs]

def InventoryMatter.requirements (i : InventoryMatter) (o : OfficeState)
    (a : InventoryAssistance) (r : InventoryRequest) (officer : InventoryOfficer)
    (cost : InventoryExpense) : List (Branch String) := [
  emit "2215-executor-owes-prompt-inventory-notice" i.inventory
    "Der Testamentsvollstrecker schuldet dem Erben nach der Amtsannahme unverzüglich ein Verzeichnis der verwalteten Nachlassgegenstände und der bekannten Nachlassverbindlichkeiten."
    [inventorySource] (i.active o inventorySource) o.accepted.accepted.time,
  emit "2215-executor-owes-necessary-assistance" a.act
    "Der Testamentsvollstrecker muss dem Erben die konkret erforderliche Beihilfe zur Aufnahme seines Inventars leisten."
    [assistanceSource] (a.owed i o) (some o.atTime),
  emit "2215-date-of-preparation-required" i.inventory
    "Der Tag der Aufnahme ist im Verzeichnis anzugeben."
    [dateSource] (i.inOffice o dateSource) (some o.atTime),
  emit "2215-executor-signature-required" i.inventory
    "Der Testamentsvollstrecker muss das Verzeichnis unterzeichnen."
    [signatureSource] (i.inOffice o signatureSource) (some o.atTime),
  emit "2215-public-authentication-required-on-demand" i.inventory
    "Auf dieses Verlangen muss der Testamentsvollstrecker die Unterzeichnung öffentlich beglaubigen lassen."
    [certificationSource] (r.effective .authenticateSignature i o certificationSource) r.received.time,
  emit "2215-heir-may-demand-participation" i.inventory
    "Der Erbe kann für das Verzeichnis seine Zuziehung bei der Aufnahme verlangen."
    [participationSource] (i.active o participationSource) (some o.atTime),
  emit "2215-heir-has-requested-participation" i.inventory
    "Der Erbe kann aufgrund seines wirksamen Verlangens Zuziehung zur bezeichneten Aufnahme beanspruchen."
    [participationSource] (r.effective .joinPreparation i o participationSource) r.received.time,
  emit "2215-executor-may-procure-preparation-from-a-competent-official" i.inventory
    "Der Testamentsvollstrecker darf das Verzeichnis durch diese zuständige Behörde oder Person aufnehmen lassen."
    [officialPermissionSource] (.all [i.inOffice o officialPermissionSource,officer.qualified]) (some o.atTime),
  emit "2215-executor-must-procure-official-preparation-on-heirs-demand" i.inventory
    "Auf das wirksame Verlangen des Erben muss der Testamentsvollstrecker eine zuständige Behörde, einen zuständigen Beamten oder Notar mit der Aufnahme befassen."
    [officialDutySource] (r.effective .haveOfficialPrepare i o officialDutySource) r.received.time,
  emit "2215-preparation-and-authentication-costs-are-charged-to-estate" cost.id
    "Die festgestellten Kosten der Aufnahme oder Beglaubigung fallen diesem Nachlass zur Last."
    [costSource] (cost.chargedToEstate i o) cost.accrued.time]

def InventoryMatter.compliance (i : InventoryMatter) (o : OfficeState) (d : InventoryRecord)
    (a : InventoryDelivery) : List (Branch String) := [
  emit "2215-prompt-complete-inventory-actually-received" i.inventory
    "Das mit Tag und Unterschrift versehene Verzeichnis wurde dem Erben im geprüften Umfang unverzüglich mitgeteilt."
    [inventorySource] (a.fulfilled d i o) a.delivery.time,
  emit "2215-preparation-day-is-recorded" i.inventory
    "Der Tag der Aufnahme ist zutreffend im Verzeichnis eingetragen."
    [dateSource] (d.dated i o) d.prepared.time,
  emit "2215-executor-signed-inventory" i.inventory
    "Die Unterzeichnung des bezeichneten Verzeichnisses durch den Testamentsvollstrecker ist erfolgt."
    [signatureSource] (d.signed i o) d.signature.time]


private def coversScope (m : ManagementAt) (scope : Scope) (o : OfficeState) (source : String) :
    Guard :=
  .all [m.applies o source,
    .check "Der konkret zu beurteilende Verwaltungsumfang ist bestimmt" !scope.subject.isEmpty,
    match m with
    | .entrusted assigned _ =>
      .check "Prüfung betrifft nur den gegenwärtig übertragenen Verwaltungsbereich"
        (match scope with | .entireEstate => assigned.scope == .entireEstate
                          | .asset item => assigned.scope.overlaps (.asset item))
    | _ => .top]

structure ManagementReview where
  office : AppointmentRef
  management : ManagementAt
  scope : Scope
  actualAct : String
  conductWasProperInThisScope : Evidence := .unknown
  deriving Repr

def ManagementReview.properAdministrationOwed (m : ManagementReview) (o : OfficeState) : Guard :=
  .all [.check "Die Verwaltungsaufgabe betrifft genau diese Amtsstellung" (m.office == o.ref),
    coversScope m.management m.scope o properManagementSource]

def ManagementReview.findings (m : ManagementReview) (o : OfficeState) : List (Branch String) :=
  let owed := m.properAdministrationOwed o
  let refs := [properManagementSource]
  [emit "2216-executor-owes-proper-administration" m.scope.subject
      "Der Testamentsvollstrecker schuldet ordnungsmäßige Verwaltung im konkret übertragenen Umfang."
      refs owed (some o.atTime),
   emit "2216-handling-is-proper-under-applicable-administration-standard" m.actualAct
      "Die konkrete Verwaltungsmaßnahme erfüllt im geprüften Umfang die festgestellten Anforderungen ordnungsmäßiger Verwaltung."
      refs (.all [owed,.check "Die geprüfte Verwaltungsmaßnahme ist bestimmt" !m.actualAct.isEmpty,
        fact "Die Maßnahme genügt dem rechtlichen Maßstab ordnungsmäßiger Verwaltung" m.conductWasProperInThisScope refs])
      (some o.atTime)]

structure Direction where
  office : AppointmentRef
  id : String
  testament : String
  testator : String
  made : Observed
  scope : Scope
  management : ManagementAt
  operativeTestamentaryDirectionForThisManagement : Evidence := .unknown
  deriving Repr

def Direction.identified (d : Direction) (o : OfficeState) (source : String) : Guard :=
  let refs := [source]
  .all [o.context.bound refs,
    .check "Anordnung und letztwillige Verfügung sind diesem Testamentsvollstrecker und Erblasser zugeordnet"
      (d.office == o.ref && !d.id.isEmpty && !d.testament.isEmpty && d.testator == o.context.will.testator),
    d.made.byTime "Die letztwillige Anordnung wurde zur Zeit des Erbfalls bereits getroffen" o.context.fall refs,
    ordered d.made o.context.death true source "Der Erblasser traf die Anordnung vor dem Erbfall",
    fact "Die konkrete letztwillige Anordnung ist als Verwaltungsvorgabe in diesem Bereich testamentarisch festgestellt"
      d.operativeTestamentaryDirectionForThisManagement refs]

def Direction.bound (d : Direction) (o : OfficeState) (source : String) : Guard :=
  .all [d.identified o source,coversScope d.management d.scope o source]

inductive ReliefApplicant where
  | incumbent (person : String) (lawfulIncumbentAtFiling : Evidence)
  | otherInterestedParty (person : String) (legallyInterestedForThisRequest : Evidence)
  | other | unknown | disputed
  deriving Repr

structure ReliefApplication where
  office : AppointmentRef
  id : String
  direction : String
  court : String
  filed : Observed
  applicant : ReliefApplicant
  seeksReliefFromThisExactDirection : Evidence := .unknown
  complianceWouldSeriouslyEndangerEstate : Evidence := .unknown
  deriving Repr

def ReliefApplication.filedBy (a : ReliefApplication) (d : Direction) (o : OfficeState)
    (through : Tick) (source : String) : Guard :=
  let refs := [source]
  .all [d.identified o source,
    .check "Der bezeichnete Antrag richtet sich gegen genau diese letztwillige Verwaltungsanordnung"
      (a.office == o.ref && !a.id.isEmpty && a.direction == d.id),
    o.context.courtIdentified a.court refs,
    a.filed.byTime "Der Antrag auf Außerkraftsetzung ist beim Nachlassgericht gestellt" through refs,
    ordered o.context.death a.filed true source "Der Antrag ist nach dem Erbfall gestellt",
    fact "Der konkrete gerichtliche Antrag bezweckt die Außerkraftsetzung genau dieser Anordnung"
      a.seeksReliefFromThisExactDirection refs,
    match a.applicant with
    | .incumbent person authority => .all [
      .check "Der Antrag stammt vom zuständigen Testamentsvollstrecker" (person == o.accepted.person),
      o.accepted.established o.context o.accepted.person refs,
      ordered o.accepted.accepted a.filed false source "Der Antrag folgt der Amtsannahme",
      fact "Die Amtsbefugnis bestand für diesen Antrag bei seiner Einreichung" authority refs]
    | .otherInterestedParty person e => .all [
      .check "Die andere beteiligte Person ist identifiziert und vom verstorbenen Erblasser und Amtsinhaber verschieden"
        (!person.isEmpty && person != o.context.will.testator && person != o.accepted.person),
      fact "Der Antragsteller ist für diesen Antrag ein anderer Beteiligter" e refs]
    | .other => .bottom
    | .unknown => gap "Antragsberechtigung für Außerkraftsetzung ist festgestellt" refs
    | .disputed => fact "Antragsberechtigung ist streitig" .disputed refs]

def ReliefApplication.bound (a : ReliefApplication) (d : Direction) (o : OfficeState)
    (source : String) : Guard :=
  .all [d.bound o source,a.filedBy d o o.atTime source]

def ReliefApplication.courtMaySetAside (a : ReliefApplication) (d : Direction) (o : OfficeState) :
    Guard :=
  .all [a.bound d o releaseSource,
    fact "Gerade die Befolgung dieser Anordnung würde den Nachlass erheblich gefährden"
      a.complianceWouldSeriouslyEndangerEstate [releaseSource]]

inductive ReliefOutcome where
  | setAside (effective : Observed) (legallyEffectiveForThisDirection : Evidence)
  | denies | unknown | disputed
  deriving Repr

structure ReliefOrder where
  office : AppointmentRef
  direction : String
  petition : String
  order : String
  court : String
  pronounced : Observed
  outcome : ReliefOutcome
  identifiesActualDecisionOnThisRequest : Evidence := .unknown
  deriving Repr

def ReliefOrder.identified (j : ReliefOrder) (a : ReliefApplication) (d : Direction) (o : OfficeState)
    (source : String) : Guard :=
  let refs := [source]
  .all [a.filedBy d o o.context.asOf source,
    .check "Gericht, Antrag, Amtsstellung und konkrete Anordnung sind der Entscheidung zugeordnet"
      (j.office == o.ref && j.direction == d.id && j.petition == a.id && !j.order.isEmpty && j.court == a.court),
    j.pronounced.byTime "Die Entscheidung ist bis zum Aktenstand tatsächlich ergangen" o.context.asOf refs,
    ordered a.filed j.pronounced true source "Die Entscheidung folgt auf diesen Antrag",
    fact "Es handelt sich um die ergangene Entscheidung über den konkreten Antrag"
      j.identifiesActualDecisionOnThisRequest refs]

inductive ReliefHistory where
  | noOrderThrough (checkedThrough : Tick) (complete : Evidence)
  | decision (application : ReliefApplication) (order : ReliefOrder) (historyComplete : Evidence)
  | unknown | disputed
  deriving Repr

private def verifiedAbsenceAtReview (e : Evidence) : Guard :=
  match e with
  | .yes => fact "Eine wirksame Außerkraftsetzung liegt am maßgeblichen Zeitpunkt vor" .no [releaseSource]
  | .disputed => fact "Die vollständige Prüfung früherer Außerkraftsetzungen ist streitig" .disputed [releaseSource]
  | _ => gap "Vollständigkeit der Akte über eine frühere wirksame Außerkraftsetzung ist geprüft" [releaseSource]

def ReliefHistory.setAsideAt (h : ReliefHistory) (d : Direction) (o : OfficeState) : Guard :=
  let refs := [releaseSource]
  match h with
  | .noOrderThrough t .yes =>
    if o.atTime ≤ t && t ≤ o.context.asOf then
      verifiedAbsenceAtReview .yes
    else gap "Die erfasste Entscheidungsakte deckt den Rechtszeitpunkt ab" refs
  | .noOrderThrough _ .disputed | .disputed => fact "Entscheidung über die Anordnung ist streitig" .disputed refs
  | .noOrderThrough _ _ | .unknown => gap "Rechtswirksame Außerkraftsetzung der Anordnung ist geprüft" refs
  | .decision a j complete =>
    let actual := j.identified a d o releaseSource
    if !actual.established then
      if actual.established false then gap "Entscheidungsakt und Anordnung sind rechtlich zutreffend zugeordnet" refs
      else actual
    else
      match j.outcome with
      | .setAside e .yes =>
        let occurred : Guard := .all [ordered j.pronounced e false releaseSource "Die Rechtswirkung folgt dem Ausspruch",
          e.byTime "Die gerichtliche Außerkraftsetzung ist rechtlich wirksam geworden" o.context.asOf refs]
        match e.time with
        | some t =>
          if occurred.established then
            if t ≤ o.atTime then occurred else verifiedAbsenceAtReview complete
          else if occurred.established false then gap "Angaben zur rechtlichen Wirkung dieses Beschlusses sind geklärt" refs
          else occurred
        | none => gap "Zeitpunkt der gesetzlichen Wirkung ist ermittelt" refs
      | .denies | .setAside _ .no => verifiedAbsenceAtReview complete
      | .setAside _ .disputed | .disputed => fact "Rechtswirkung der Entscheidung ist streitig" .disputed refs
      | .setAside _ .unknown | .unknown => gap "Rechtswirkung der Entscheidung auf diese Anordnung ist geklärt" refs

def Direction.owed (d : Direction) (o : OfficeState) (h : ReliefHistory) : Guard :=
  .all [d.bound o directionsSource,.deny (h.setAsideAt d o)]

structure HearingReview where
  office : AppointmentRef
  direction : String
  petition : String
  participant : String
  isParticipantInThisProcedure : Evidence := .unknown
  hearingFeasibleBeforeThisDecision : Evidence := .unknown
  heard : Observed
  actuallyHeardInThisProcedure : Evidence := .unknown
  deriving Repr

def HearingReview.forParticipant (h : HearingReview) (a : ReliefApplication) (d : Direction)
    (o : OfficeState) : Guard :=
  let refs := [hearingSource]
  .all [a.filedBy d o o.atTime hearingSource,
    .check "Anhörung dieser Person ist genau diesem Verfahren und dieser Anordnung zugeordnet"
      (h.office == o.ref && h.direction == d.id && h.petition == a.id &&
        !h.participant.isEmpty && h.participant != o.context.will.testator),
    fact "Die bezeichnete Person ist in diesem Verfahren zu beteiligen" h.isParticipantInThisProcedure refs]

def HearingReview.expected (h : HearingReview) (a : ReliefApplication) (d : Direction)
    (o : OfficeState) : Guard :=
  .all [h.forParticipant a d o,
    fact "Anhörung dieser Person vor der Entscheidung ist tunlich" h.hearingFeasibleBeforeThisDecision [hearingSource]]

def HearingReview.met (h : HearingReview) (a : ReliefApplication) (j : ReliefOrder)
    (d : Direction) (o : OfficeState) : Guard :=
  let refs := [hearingSource]
  .all [h.forParticipant a d o,j.identified a d o hearingSource,
    j.pronounced.byTime "Entscheidung ist zum konkreten Prüfzeitpunkt ergangen" o.atTime refs,
    h.heard.byTime "Die Anhörung dieser Person ist tatsächlich erfolgt" o.atTime refs,
    ordered a.filed h.heard false hearingSource "Anhörung ist diesem eingeleiteten Verfahren zeitlich nachgeordnet",
    ordered h.heard j.pronounced true hearingSource "Der Beteiligte wurde vor der Entscheidung gehört",
    fact "Die Anhörung in diesem gerichtlichen Verfahren ist rechtlich festgestellt" h.actuallyHeardInThisProcedure refs]

def Direction.findings (d : Direction) (o : OfficeState) (h : ReliefHistory)
    (a : ReliefApplication) (hearing : HearingReview) : List (Branch String) := [
  emit "2216-testamentary-management-direction-is-to-be-followed" d.id
    "Der Testamentsvollstrecker muss die letztwillige Verwaltungsanordnung in diesem Umfang befolgen."
    [directionsSource] (d.owed o h) (some o.atTime),
  emit "2216-probate-court-may-set-aside-seriously-harmful-direction" (d.id ++ " · " ++ a.id)
    "Das zuständige Nachlassgericht kann die Anordnung auf den Antrag hin wegen erheblicher Gefährdung außer Kraft setzen."
    [releaseSource] (a.courtMaySetAside d o) a.filed.time,
  emit "2216-direction-has-been-effectively-set-aside" d.id
    "Die gerichtliche Außerkraftsetzung wirkt am Prüfzeitpunkt für genau diese Anordnung."
    [releaseSource] (h.setAsideAt d o)
    (match h with | .decision _ j _ => match j.outcome with | .setAside e _ => e.time | _ => none
                  | _ => none),
  emit "2216-court-should-hear-the-participant-before-decision-if-feasible" (hearing.participant ++ " · " ++ a.id)
    "Das Nachlassgericht soll diese beteiligte Person vor seiner Entscheidung anhören, soweit dies tunlich ist."
    [hearingSource] (hearing.expected a d o) a.filed.time] ++
  match h with
  | .decision applied j _ => [emit "2216-participant-heard-in-this-proceeding-before-decision" (hearing.participant ++ " · " ++ applied.id)
      "Die Anhörung der beteiligten Person in diesem Verfahren vor der Entscheidung ist festgestellt."
      [hearingSource] (hearing.met applied j d o) hearing.heard.time]
  | _ => []

namespace Examples

open TestamentaryExecutorLitigation.Examples (office)

private def inventory : InventoryMatter :=
  ⟨office.ref, "Verzeichnis A70", ⟨office.context.key, "Melina Wolke", .yes, .unknown⟩⟩

private def recorded : InventoryRecord :=
  ⟨office.ref, inventory.inventory, Observed.at 520, .entered 0, Observed.at 530,
    office.accepted.person, .yes, .yes, .yes, .yes, .yes⟩

private def delivered : InventoryDelivery :=
  ⟨office.ref, inventory.inventory, office.accepted.person, inventory.heir.person,
    Observed.at 545, .yes, .yes, .yes, .yes⟩

private def assistance : InventoryAssistance :=
  ⟨office.ref, inventory.inventory, inventory.heir.person,
    "Einsicht in konkret bezeichnete elektronische Kontounterlagen ermöglichen", .yes⟩

private def request (kind : RequestKind) : InventoryRequest :=
  ⟨office.ref, inventory.inventory, inventory.heir.person, office.accepted.person,
    kind, Observed.at 515, .yes⟩

private def noRequest : InventoryRequest :=
  {request .haveOfficialPrepare with received := Observed.absent}

private def notary : InventoryOfficer := .notary "Notarin Riva Klein" .yes

private def cost (kind : ExpenseKind := .preparation) : InventoryExpense :=
  ⟨office.ref, inventory.inventory, "Beleg L51", kind, Observed.at 620, .yes⟩

private def required (r : InventoryRequest := noRequest) (o : OfficeState := office)
    (recipient : InventoryMatter := inventory) (officer : InventoryOfficer := notary)
    (expense : InventoryExpense := cost) : List (Branch String) :=
  recipient.requirements o assistance r officer expense

private def managedAsset := "Werkstatt W6"
private def wholeAdministration : ManagementAt := .entrusted ⟨office.ref, .entireEstate, .yes⟩ .yes

private def management : ManagementReview :=
  ⟨office.ref, wholeAdministration, .asset managedAsset, "Schutz vor anstehendem Hochwasser", .yes⟩

private def direction : Direction :=
  ⟨office.ref, "Verwaltungsanordnung L6", "Ergänzende Verfügung S6", office.context.will.testator,
    Observed.at 115, .asset managedAsset, wholeAdministration, .yes⟩

private def application : ReliefApplication :=
  ⟨office.ref, "Antrag R27", direction.id, office.context.probateCourt, Observed.at 650,
    .incumbent office.accepted.person .yes, .yes, .yes⟩

private def judgment : ReliefOrder :=
  ⟨office.ref, direction.id, application.id, "Beschluss B44", application.court, Observed.at 950,
    .setAside (Observed.at 1020) .yes, .yes⟩

private def history : ReliefHistory := .decision application judgment .yes
private def noOrder : ReliefHistory := .noOrderThrough 920 .yes
private def officeOver : OfficeState := {office 1300 with stillHoldsThisOfficeAtTime := .no}
private def ineffective := {judgment with outcome := .setAside (Observed.at 1020) .no}

private def hearing : HearingReview :=
  ⟨office.ref, direction.id, application.id, inventory.heir.person, .yes, .yes, Observed.at 790, .yes⟩

private def found (rows : List (Branch String)) (id : String) (answer : Bool := true) : Bool :=
  rows.any fun row => row.id == id && row.guard.established answer

private def openFinding (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 16000
set_option maxHeartbeats 36000000

theorem acceptance_triggers_the_inventory_duty_while_receipt_requires_date_signature_and_contents :
    let duty := "2215-executor-owes-prompt-inventory-notice"
    found (required noRequest office) duty &&
    found (required noRequest (office 450)) duty false &&
    (delivered.fulfilled recorded inventory office).established &&
    (delivered.fulfilled {recorded with statedDay := .missing} inventory office).established false &&
    (delivered.fulfilled {recorded with statedDay := .entered 1} inventory office).established false &&
    (delivered.fulfilled {recorded with signer := inventory.heir.person} inventory office).established false &&
    openFinding (delivered.fulfilled {recorded with listContainsAllKnownEstateLiabilities := .unknown} inventory office) &&
    openFinding ({delivered with withoutCulpableDelayAfterAcceptance := .unknown}.fulfilled recorded inventory office) &&
    ({delivered with recipient := "Anderer Empfänger"}.fulfilled recorded inventory office).established false := by decide

theorem necessary_assistance_requires_the_exact_activity_and_heir :
    (assistance.owed inventory office).established &&
    ({assistance with assistanceNecessaryForHeirsInventory := .no}.owed inventory office).established false &&
    ({assistance with heir := office.context.will.testator}.owed inventory office).established false &&
    openFinding ({assistance with assistanceNecessaryForHeirsInventory := .unknown}.owed inventory office) := by decide

theorem past_inventory_compliance_depends_on_office_and_heir_at_each_past_act :
    (recorded.dated inventory officeOver).established &&
    (recorded.signed inventory officeOver).established &&
    (delivered.fulfilled recorded inventory officeOver).established &&
    openFinding ({delivered with executorActiveAtDelivery := .unknown}.fulfilled recorded inventory officeOver) &&
    ({recorded with executorActiveAtSignature := .no}.signed inventory officeOver).established false &&
    ({delivered with recipientWasHeirAtDelivery := .no}.fulfilled recorded inventory officeOver).established false &&
    found (required noRequest officeOver) "2215-executor-owes-prompt-inventory-notice" false := by decide

theorem different_requests_trigger_only_their_own_obligations :
    let certify := "2215-public-authentication-required-on-demand"
    let join := "2215-heir-has-requested-participation"
    let requestOfficial := "2215-executor-must-procure-official-preparation-on-heirs-demand"
    let rightful := request .authenticateSignature
    let foreign := {rightful with heir := "Eine Person ohne Erbenstellung"}
    found (required rightful) certify && found (required rightful) join false &&
    found (required (request .joinPreparation)) join &&
    found (required (request .haveOfficialPrepare)) requestOfficial &&
    found (required noRequest) requestOfficial false &&
    found (required foreign) certify false &&
    found (required noRequest) "2215-heir-may-demand-participation" := by decide

theorem executor_may_use_a_competent_official_and_estate_bears_only_linked_costs :
    let power := "2215-executor-may-procure-preparation-from-a-competent-official"
    let expense := cost .authentication
    found (required noRequest office inventory (.competentAuthority "Amt für Nachlassaufnahme" .yes)) power &&
    found (required noRequest office inventory (.competentCivilServant "Beamter F. Dietz" .yes)) power &&
    found (required noRequest office inventory notary) power &&
    found (required noRequest office inventory .other) power false &&
    (expense.chargedToEstate inventory office).established &&
    ((cost .preparation).chargedToEstate inventory office).established &&
    ((cost .other).chargedToEstate inventory office).established false &&
    ({expense with inventory := "Fremdes Verzeichnis"}.chargedToEstate inventory office).established false &&
    (expense.chargedToEstate inventory {office with stillHoldsThisOfficeAtTime := .no}).established := by decide

theorem proper_management_duty_does_not_require_compliance_and_does_not_extend_beyond_the_mandate :
    let badConduct := {management with conductWasProperInThisScope := .no}
    let narrow := ManagementAt.entrusted ⟨office.ref, .asset managedAsset, .yes⟩ .yes
    (badConduct.properAdministrationOwed office).established &&
    found (badConduct.findings office) "2216-handling-is-proper-under-applicable-administration-standard" false &&
    ({management with management := narrow}.properAdministrationOwed office).established &&
    ({management with scope := .entireEstate, management := narrow}.properAdministrationOwed office).established false &&
    ({management with scope := .asset "Anderer Nachlassgegenstand", management := narrow}.properAdministrationOwed office).established false := by decide

theorem court_relief_needs_an_eligible_application_serious_danger_and_the_proper_court :
    let participant := {application with applicant := .otherInterestedParty inventory.heir.person .yes}
    (application.courtMaySetAside direction office).established &&
    (participant.courtMaySetAside direction office).established &&
    ({application with court := "Anderes Gericht"}.courtMaySetAside direction office).established false &&
    ({application with applicant := .other}.courtMaySetAside direction office).established false &&
    ({application with applicant := .otherInterestedParty office.context.will.testator .yes}.courtMaySetAside direction office).established false &&
    ({application with complianceWouldSeriouslyEndangerEstate := .no}.courtMaySetAside direction office).established false &&
    openFinding ({application with complianceWouldSeriouslyEndangerEstate := .unknown}.courtMaySetAside direction office) &&
    (direction.owed office noOrder).established := by decide

theorem a_court_order_changes_the_same_directions_status_only_at_its_effective_time :
    let after := office 1020
    let before := office 1019
    let despiteUnknownDanger := ReliefHistory.decision {application with complianceWouldSeriouslyEndangerEstate := .unknown} judgment .yes
    let incomplete := ReliefHistory.decision application judgment .no
    (direction.owed before history).established &&
    (history.setAsideAt direction before).established false &&
    (history.setAsideAt direction after).established &&
    (direction.owed after history).established false &&
    (despiteUnknownDanger.setAsideAt direction after).established &&
    openFinding (direction.owed before incomplete) &&
    openFinding (direction.owed after (.decision application {judgment with petition := "Anderer Antrag"} .yes)) &&
    (management.properAdministrationOwed after).established := by decide

theorem hearing_expectation_and_factual_compliance_are_separate_and_the_same_proceeding_is_required :
    let decisionTime := office 965
    (hearing.expected application direction office).established &&
    (hearing.met application judgment direction decisionTime).established &&
    ({hearing with heard := Observed.at 960}.met application judgment direction decisionTime).established false &&
    ({hearing with hearingFeasibleBeforeThisDecision := .no}.expected application direction office).established false &&
    ({hearing with hearingFeasibleBeforeThisDecision := .no}.met application judgment direction decisionTime).established &&
    ({hearing with petition := "Anderes Verfahren"}.expected application direction office).established false &&
    (hearing.met application judgment direction officeOver).established &&
    openFinding ({hearing with hearingFeasibleBeforeThisDecision := .unknown}.expected application direction office) := by decide

theorem definitive_ineffectiveness_preserves_the_direction_only_with_a_complete_relief_history :
    let after := office 1080
    let complete := ReliefHistory.decision application ineffective .yes
    let incomplete := ReliefHistory.decision application ineffective .no
    (complete.setAsideAt direction after).established false &&
    (direction.owed after complete).established &&
    openFinding (direction.owed after incomplete) := by decide

private def demo (id description : String) (o : OfficeState) (rows : List (Branch String)) : PackageCase :=
  ⟨"TEI-" ++ id, description, rows, some o.atTime, [],
    ["Daten, Bekanntheit der Verbindlichkeiten, Angemessenheit der Verwaltung und gesetzliche Zuständigkeit werden für das bezeichnete Amt und den konkreten Zeitpunkt festgestellt."]⟩

def cases : List PackageCase := [
  demo "INVENTORY" "Nach Amtsannahme ist das mit dem Aufnahmetag und der Unterschrift versehene vollständige Verzeichnis unverzüglich zugegangen."
    office (required ++ inventory.compliance office recorded delivered),
  demo "BEFORE-ACCEPTANCE" "Die geprüfte Zeit liegt vor der Annahme des Amts."
    (office 450) (required noRequest (office 450)),
  demo "MISSING-DATE" "Das Verzeichnis fehlt in einer konkreten Angabe, obwohl die Pflicht zur Mitteilung fortbesteht."
    office (required ++ inventory.compliance office {recorded with statedDay := .missing} delivered),
  demo "UNKNOWN-DEBTS" "Die vollständige Aufnahme bekannter Verbindlichkeiten ist offen."
    office (inventory.compliance office {recorded with listContainsAllKnownEstateLiabilities := .unknown} delivered),
  demo "INVENTORY-AFTER-OFFICE" "Die Amtszeit ist beendet. Die Belege zeigen Aufnahme, Unterschrift und Zugang im damaligen Amt."
    officeOver (required noRequest officeOver ++ inventory.compliance officeOver recorded delivered),
  demo "NO-ASSISTANCE-NEEDED" "Die vorgeschlagene Hilfe ist nach geprüftem Befund nicht erforderlich."
    office (inventory.requirements office {assistance with assistanceNecessaryForHeirsInventory := .no} noRequest notary cost),
  demo "CERTIFICATION" "Der Erbe verlangt Beglaubigung der Unterzeichnung."
    office (required (request .authenticateSignature)),
  demo "PARTICIPATION" "Der Erbe verlangt ausdrücklich Zuziehung zur Aufnahme."
    office (required (request .joinPreparation)),
  demo "OFFICIAL-PREPARATION" "Der Erbe verlangt amtliche Aufnahme. Der bestätigte Aufwand gehört zum Nachlass."
    office (required (request .haveOfficialPrepare)),
  demo "UNRELATED-OFFICE-AND-EXPENSE" "Die bezeichnete Person ist kein zuständiger Amtsträger. Der sonstige Aufwand ist keine Aufnahme oder Beglaubigung."
    office (required noRequest office inventory .other (cost .other)),
  demo "ADMINISTRATION" "Die ordnungsmäßige Verwaltung bleibt geschuldet, obwohl die Maßnahme im konkreten Fall den Maßstab verfehlt."
    office ({management with conductWasProperInThisScope := .no}.findings office),
  demo "ALLOWED-RELIEF" "Erhebliche Gefährdung und Antrag eröffnen die gerichtliche Befugnis. Die Anordnung bleibt bis zu einer wirksamen Entscheidung zu befolgen."
    office (direction.findings office noOrder application hearing),
  demo "INELIGIBLE-APPLICATION" "Der Antrag kommt von einem Dritten ohne einschlägige Beteiligtenstellung."
    office (direction.findings office noOrder {application with applicant := .other} hearing),
  demo "ORDER-NOT-EFFECTIVE-YET" "Die Akte enthält bereits den Beschluss. Der Stichtag liegt vor seiner Wirkung."
    (office 1019) (direction.findings (office 1019) history application hearing),
  demo "ORDER-EFFECTIVE" "Ab dem belegten Wirksamkeitszeitpunkt entfällt die Befolgungspflicht. Die Anhörung erfolgte vor der gerichtlichen Entscheidung."
    (office 1020) (direction.findings (office 1020) history application hearing),
  demo "INEFFECTIVE-ORDER" "Der ergangene Beschluss setzt die Anordnung nach geprüfter, vollständiger Akte nicht wirksam außer Kraft."
    (office 1080) (direction.findings (office 1080) (.decision application ineffective .yes) application hearing),
  demo "HEARING-AFTER-OFFICE" "Am späteren Stichtag ist das Amt beendet. Die frühere Anhörung vor dem Beschluss ist belegt."
    officeOver (direction.findings officeOver history application hearing),
  demo "HEARING-UNKNOWN" "Für diese Person ist die Tunlichkeit der Anhörung ungeklärt."
    office (direction.findings office noOrder application {hearing with hearingFeasibleBeforeThisDecision := .unknown})]

end Examples

def package : Package :=
  ⟨"testamentary-executor-inventory-and-management", "Nachlassverzeichnis und Verwaltungspflichten (§§ 2215–2216 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryExecutorInventoryAndManagement
