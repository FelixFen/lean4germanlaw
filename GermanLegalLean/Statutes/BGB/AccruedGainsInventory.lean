import GermanLegalLean.Statutes.BGB.AccruedGainsAccounting
import GermanLegalLean.Statutes.BGB.UsufructEstablishmentAndDuties

namespace GermanLegalLean.BGB.AccruedGainsInventory

open FamilySupport AccruedGainsValuation AccruedGainsAccounting
open MarriageImpediments (Key)
open KinshipAndParentage (Event)
open UsufructEstablishmentAndDuties (InventoryRequestKind)

abbrev correctInventorySource := "bgb.1377.1.1.joint-inventory-presumed-correct-between-spouses"
abbrev cooperationSource := "bgb.1377.2.1.spouse-may-demand-cooperation-in-inventory"
abbrev usufructSource := "bgb.1377.2.2.apply-1035-to-preparation-of-inventory"
abbrev valuationByExpertsSource := "bgb.1377.2.3.spouse-may-use-experts-at-own-expense"
abbrev missingInventorySource := "bgb.1377.3.1.ending-assets-presumed-to-be-gains-without-inventory"

structure InventorySubject where
  scope : Scope
  id : String
  extent : String
  extentCoversRelevantInitialPositionsAndAdditions : Evidence := .unknown
  coversEntireInitialInventory : Evidence := .unknown
  deriving Repr

def InventorySubject.bound (i : InventorySubject) (s : Schedule) (source : String) : Guard := .all [
  s.start source,
  .check "Das Verzeichnis und sein sachlicher Umfang sind dem bezeichneten Ehegatten in dieser Ehe zugeordnet"
    (i.scope == s.scope && !i.id.isEmpty && !i.extent.isEmpty),
  fact source "Gegenstand des Verzeichnisses sind die hierfür bezeichneten Teile des Anfangsvermögens und der hinzuzurechnenden Gegenstände"
    i.extentCoversRelevantInitialPositionsAndAdditions]

def InventorySubject.subject (i : InventorySubject) : String :=
  i.scope.marriage.marriage ++ " / " ++ i.scope.person ++ " / " ++ i.id ++ " / " ++ i.extent

structure JointInventory where
  subject : InventorySubject
  madeAt : Event
  sharedIdentificationOfTheComposition : Evidence := .unknown
  sharedDeterminationOfTheValue : Evidence := .unknown
  deriving Repr

def JointInventory.presumedCorrect (i : JointInventory) (s : Schedule) (relations : Key) : Guard := .all [
  i.subject.bound s correctInventorySource,
  .check "Die gesetzliche Vermutung wird im Verhältnis der beiden Ehegatten derselben Ehe geprüft"
    (relations == i.subject.scope.marriage),
  i.madeAt.byCutoff correctInventorySource "Verzeichnis zur Aufnahme von Bestand und Wert liegt bis zum Prüfzeitpunkt vor"
    s.regime.marriage.asOf,
  fact correctInventorySource "Beide Ehegatten haben den Bestand für dieses Verzeichnis gemeinsam festgestellt"
    i.sharedIdentificationOfTheComposition,
  fact correctInventorySource "Beide Ehegatten haben den Wert für dieses Verzeichnis gemeinsam festgestellt"
    i.sharedDeterminationOfTheValue]

def JointInventory.rule (i : JointInventory) (s : Schedule) (relations : Key) : Branch String :=
  emit "vermutung-der-richtigkeit-des-gemeinsamen-verzeichnisses" i.subject.subject
    "Im Verhältnis dieser Ehegatten wird die Richtigkeit des für den bezeichneten Umfang gemeinsam festgestellten Verzeichnisses vermutet."
    [correctInventorySource] (i.presumedCorrect s relations) i.madeAt.time

inductive InventoryAvailability where
  | documented (inventory : JointInventory) (coversThisExtent : Evidence)
  | noMatchingRecord (determinationComplete : Evidence)
  | remainingUnrecordedExtent (partialInventory : JointInventory) (noRecordForSeparateExtent : Evidence)
  | unknown | disputed
  deriving Repr

def InventoryAvailability.absent (status : InventoryAvailability) (i : InventorySubject) (s : Schedule) : Guard :=
  let source := missingInventorySource
  .all [i.bound s source,match status with
    | .documented a extent => .all [
      a.subject.bound s source,
      a.madeAt.byCutoff source "Das tatsächlich aufgenommene Verzeichnis liegt im Prüfzeitraum vor" s.regime.marriage.asOf,
      (match extent with
      | .yes => fact source "Für den geprüften Umfang fehlt ein aufgenommenes Verzeichnis" .no
      | .disputed => fact source "Umfang des Verzeichnisses ist streitig" .disputed
      | _ => gap source "Die Prüfung weiterer Verzeichnisse und des verbleibenden Umfangs ist abgeschlossen")]
    | .noMatchingRecord .yes => fact source "Nach vollständiger Prüfung wurde für diesen Umfang kein Verzeichnis aufgenommen" .yes
    | .noMatchingRecord .disputed | .disputed => fact source "Aufnahme oder Umfang eines Verzeichnisses ist streitig" .disputed
    | .noMatchingRecord _ | .unknown => gap source "Ein fehlendes Verzeichnis für diesen Umfang ist nach vollständiger Prüfung festgestellt"
    | .remainingUnrecordedExtent inventory reviewed => .all [
      inventory.subject.bound s source,
      inventory.madeAt.byCutoff source "Ein tatsächlich aufgenommenes Teilverzeichnis liegt vor"
        s.regime.marriage.asOf,
      .check "Das aufgenommene Teilverzeichnis deckt einen gesondert bezeichneten Umfang ab"
        (inventory.subject.id != i.id && inventory.subject.extent != i.extent),
      (match inventory.subject.coversEntireInitialInventory,i.coversEntireInitialInventory with
      | .no,.no => .top
      | .yes,_ | _,.yes | .disputed,_ | _,.disputed =>
        fact source "Teilaufnahme und beanspruchter Umfang des Fehlbestands sind widersprüchlich zugeordnet" .disputed
      | _,_ => gap source "Die fehlende Aufnahme betrifft einen vom erfassten Teil getrennten Teilumfang"),
      fact source "Für diesen verbleibenden Umfang ist kein Verzeichnis aufgenommen" reviewed]]

def InventoryAvailability.amountBasis (status : InventoryAvailability) (i : InventorySubject)
    (g : GainFile) : Guard :=
  let source := missingInventorySource
  .all [status.absent i g.schedule,
    (match i.coversEntireInitialInventory with
      | .yes => fact source "Die gesetzliche Vermutung erfasst hier den Gesamtumfang des Anfangsvermögens" .yes
      | .disputed => fact source "Der Umfang der Vermutung ist streitig" .disputed
      | _ => gap source "Für eine Vermutungsrechnung aus dem Gesamtbetrag ist der erfasste Umfang gesondert zu bestimmen"),
    g.checkedClosing.measured g.schedule .closing,g.closingContributions]

def InventoryAvailability.presumptionAmount (status : InventoryAvailability) (i : InventorySubject)
    (g : GainFile) : Option Int :=
  if (status.amountBasis i g).established then g.closingBalance else none

def InventoryAvailability.presumptionRules (status : InventoryAvailability) (i : InventorySubject)
    (g : GainFile) : List (Branch String) :=
  let source := missingInventorySource
  let absent := status.absent i g.schedule
  let observation := status.presumptionAmount i g
  let amount := match observation with
    | some v =>
      if v < 0 then "Der maßgebliche Endbestand ist negativ. Aus der Vermutung folgt hier kein positiver Zugewinnbetrag."
      else s!"Aus dem festgestellten Endvermögen einschließlich der gesetzlichen Hinzurechnungen ergibt sich eine Vermutungsbasis von {v} {g.schedule.scope.comparisonUnit}."
    | none => "Der Betrag des Endvermögens bleibt offen."
  [emit "endvermoegen-als-zugewinn-vermutet" i.subject
    "Für den bezeichneten Umfang fehlt ein aufgenommenes Verzeichnis. Das Endvermögen bildet insoweit die gesetzliche Vermutungsgrundlage für den Zugewinn."
    [source] absent g.schedule.closingAt,
   emit "ende-als-vermutungsbezogener-betrag" i.subject amount [source]
    (status.amountBasis i g) g.schedule.closingAt]

structure InventoryParty where
  context : InventorySubject
  claimant : String
  other : String
  deriving Repr

def InventoryParty.bound (p : InventoryParty) (s : Schedule) (source : String) : Guard := .all [
  p.context.bound s source,
  .check "Anspruchsteller und anderer Ehegatte sind für dieselbe Aufnahme bezeichnet"
    (p.context.scope.marriage.contains p.claimant && p.context.scope.marriage.contains p.other &&
      p.claimant != p.other)]

def InventoryParty.cooperation (p : InventoryParty) (s : Schedule) : Branch String :=
  emit "anspruch-auf-mitwirkung-am-verzeichnis" (p.context.subject ++ " / " ++ p.claimant)
    "Der Antragsteller kann die Mitwirkung des anderen Ehegatten bei der Aufnahme dieses Verzeichnisses verlangen."
    [cooperationSource] (p.bound s cooperationSource) none

structure InventoryExecution where
  subject : InventorySubject
  taken : Event
  recordedDay : Option String := none
  recordedDayMatchesTaking : Evidence := .unknown
  signedByFirstSpouse : Evidence := .unknown
  signedBySecondSpouse : Evidence := .unknown
  deriving Repr

def InventoryExecution.executed (i : InventoryExecution) (s : Schedule) : Guard := .all [
  i.subject.bound s usufructSource,
  i.taken.byCutoff usufructSource "Die konkret bezeichnete Aufnahme liegt im Prüfzeitraum vor" s.regime.marriage.asOf,
  match i.recordedDay with
  | some date => .all [.check "Der Aufnahmetag ist angegeben" !date.isEmpty,
    fact usufructSource "Der im Verzeichnis angegebene Tag entspricht dem tatsächlichen Aufnahmetag" i.recordedDayMatchesTaking]
  | none => gap usufructSource "Der eingetragene Aufnahmetag liegt zur Prüfung vor",
  fact usufructSource "Der erste Ehegatte hat gerade dieses Verzeichnis unterzeichnet" i.signedByFirstSpouse,
  fact usufructSource "Der zweite Ehegatte hat gerade dieses Verzeichnis unterzeichnet" i.signedBySecondSpouse]

def InventoryExecution.rule (i : InventoryExecution) (s : Schedule) : Branch String :=
  emit "aufnahmetag-und-unterschriften-nach-1035" i.subject.subject
    "Zum Verzeichnis gehören nach der entsprechenden Anwendung von § 1035 der Aufnahmetag und die Unterschriften beider Ehegatten."
    [usufructSource] (i.executed s) i.taken.time

def inventoryServiceQualifies : InventoryRequestKind → Guard
  | .certifySignatures => .top
  | .officialRecording _ name e => .all [
    .check "Aufnehmende Stelle oder Person ist konkret bezeichnet" !name.isEmpty,
    fact usufructSource "Aufnehmende Stelle oder Person ist nach § 1035 für diese Aufnahme zuständig" e]

structure ServiceRequest where
  party : InventoryParty
  request : String
  madeAt : Event
  service : InventoryRequestKind
  requestedInThisMatter : Evidence := .unknown
  deriving Repr

def ServiceRequest.permitted (q : ServiceRequest) (s : Schedule) : Guard := .all [
  q.party.bound s usufructSource,
  .check "Das Begehren ist für die konkrete Aufnahme bezeichnet" !q.request.isEmpty,
  inventoryServiceQualifies q.service]

def ServiceRequest.requested (q : ServiceRequest) (s : Schedule) : Guard := .all [
  q.permitted s,
  q.madeAt.byCutoff usufructSource "Das konkret bezeichnete Verlangen wurde bis zum Prüfzeitpunkt erklärt" s.regime.marriage.asOf,
  (match q.madeAt.time with
  | some date => .check "Das Verlangen wurde seit der konkret zugeordneten Eheschließung gestellt" (s.regime.marriedAt ≤ date)
  | none => gap usufructSource "Der Zeitpunkt des Verlangens ist der Eheschließung gegenüber zeitlich abgegrenzt"),
  fact usufructSource "Der konkret bezeichnete Ehegatte hat die Aufnahme oder Beglaubigung verlangt" q.requestedInThisMatter]

def ServiceRequest.rules (q : ServiceRequest) (s : Schedule) : List (Branch String) :=
  let who := q.party.context.subject ++ " / " ++ q.party.claimant ++ " / " ++ q.request
  let choice := match q.service with
    | .certifySignatures => "Dieser Ehegatte kann die öffentliche Beglaubigung der Unterzeichnung verlangen."
    | .officialRecording .authority .. => "Dieser Ehegatte kann die Aufnahme durch die konkret zuständige Behörde verlangen."
    | .officialRecording .officer .. => "Dieser Ehegatte kann die Aufnahme durch den konkret zuständigen Beamten verlangen."
    | .officialRecording .notary .. => "Dieser Ehegatte kann die Aufnahme durch den konkret zuständigen Notar verlangen."
  [emit "wahlrecht-auf-verzeichnisleistung-nach-1035" who choice
    [usufructSource] (q.permitted s) none,
   emit "kosten-und-vorschuss-der-verzeichnisleistung" who
    "Der Ehegatte, der diese Aufnahme oder Beglaubigung verlangt, trägt ihre Kosten und schießt sie vor."
    [usufructSource] (q.requested s) q.madeAt.time]

inductive ExpertTarget where
  | asset (position : String)
  | liability (position : String)
  deriving Repr

def ExpertTarget.id : ExpertTarget → String
  | .asset position | .liability position => position

structure ExpertReview where
  party : InventoryParty
  target : ExpertTarget
  qualifiedValuationOfThisPosition : Evidence := .unknown
  deriving Repr

def ExpertReview.available (e : ExpertReview) (s : Schedule) : Guard := .all [
  e.party.bound s valuationByExpertsSource,
  .check "Der konkret zu bewertende Vermögensgegenstand oder die Verbindlichkeit ist bezeichnet"
    !e.target.id.isEmpty,
  fact valuationByExpertsSource "Der Gegenstand der Beauftragung fällt in die bezeichnete Vermögensaufnahme"
    e.qualifiedValuationOfThisPosition]

def ExpertReview.rule (e : ExpertReview) (s : Schedule) : Branch String :=
  emit "sachverstaendigenbewertung-auf-eigene-kosten" (e.party.context.subject ++ " / " ++ e.party.claimant ++ " / " ++ e.target.id)
    "Dieser Ehegatte kann den Wert der bezeichneten Position auf eigene Kosten durch Sachverständige feststellen lassen."
    [valuationByExpertsSource] (e.available s) none

end GermanLegalLean.BGB.AccruedGainsInventory
