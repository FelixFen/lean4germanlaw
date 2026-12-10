import GermanLegalLean.Statutes.BGB.PartnershipDissolutionGrounds

namespace GermanLegalLean.BGB.PartnershipDissolutionTransition

open PartnershipFormationAndSeat (Company Members)
open PartnershipDissolutionGrounds (AdditionalGround GroundKey CompanyEvent agreedSource)
open PaidBusinessManagement (chronology fact gap ordered)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev noticeSource := "bgb.730.1.1.heir-must-promptly-notify-other-partners"
abbrev heirDutySource := "bgb.730.1.2.provisional-duty-of-the-heir-if-delay-is-dangerous"
abbrev inheritedPowerSource := "bgb.730.1.3.deceaseds-contractual-management-and-representation-continue"
abbrev partnersSource := "bgb.730.1.4.other-partners-entitled-and-obliged"
abbrev memberInsolvencySource := "bgb.730.2.1.corresponding-powers-and-duties-of-other-partners-on-member-insolvency"

inductive Trigger where
  | death | memberInsolvency
  deriving BEq, Repr

structure Transition where
  company : Company
  ground : AdditionalGround
  partnersAtTrigger : Members
  membershipImmediatelyBeforeTrigger : Evidence := .unknown
  deriving Repr

def Transition.key (t : Transition) : GroundKey := t.ground.event.key .contractual

def Transition.member (t : Transition) : Option String :=
  match t.ground.cause with
  | .death name _ | .memberInsolvency name _ => some name
  | _ => none

def Transition.basedOn (t : Transition) (which : Trigger) (source : String) : Guard := .all [
  t.ground.effective t.company,
  match which,t.ground.cause with
  | .death, .death _ _ | .memberInsolvency, .memberInsolvency _ _ => .top
  | _,_ => fact source "Der behauptete gesetzliche Übergangsweg passt zum vertraglich bestimmten Auflösungsereignis" .no]

def Transition.completeRecipients (t : Transition) (source : String) : Guard := .all [
  t.partnersAtTrigger.matches t.company.formation t.key.time source,
  fact source "Die bezeichnete Mitgliederliste ist dem Bestand unmittelbar vor Eintritt des Auflösungsgrunds zugeordnet"
    t.membershipImmediatelyBeforeTrigger,
  .check "Genau die vom Tod oder von der Insolvenzeröffnung betroffene Person gehört zu diesem Bestand"
    (t.member.any t.partnersAtTrigger.people.contains)]

def Transition.otherPartners (t : Transition) : List String :=
  match t.member with
  | none => []
  | some affected => t.partnersAtTrigger.people.filter (· != affected)

structure Heir where
  trigger : GroundKey
  inheritedFrom : String
  legalHeirOrJointEstate : String
  isExactlyTheHeirOrJointEstateOfThisMember : Evidence := .unknown
  deriving Repr

def Heir.applies (h : Heir) (t : Transition) (source : String) : Guard := .all [
  .check "Der Erbfall, der Erblasser und die Erbperson oder Erbengemeinschaft sind genau zugeordnet"
    (h.trigger == t.key && t.member == some h.inheritedFrom && !h.legalHeirOrJointEstate.isEmpty &&
      h.legalHeirOrJointEstate != h.inheritedFrom),
  fact source "Die bezeichnete Person oder Gemeinschaft ist im konkreten Erbfall Erbe dieses Gesellschafters"
    h.isExactlyTheHeirOrJointEstateOfThisMember]

def Heir.owesNotification (h : Heir) (t : Transition) : Guard := .all [t.basedOn .death noticeSource,h.applies t noticeSource]

structure NoticeReceipt where
  trigger : GroundKey
  sender : String
  recipient : String
  access : Occurrence
  legallyEffectiveDeathNotificationByThisHeir : Evidence := .unknown
  withoutCulpableDelayInThisCase : Evidence := .unknown
  afterDeathAtSharedTime : Evidence := .unknown
  deriving Repr

def NoticeReceipt.checked (r : NoticeReceipt) (h : Heir) (t : Transition) (recipient : String) : Guard := .all [
  .check "Anzeige derselben Erbschaft durch genau diesen Erben an den betreffenden anderen Gesellschafter"
    (r.trigger == t.key && r.sender == h.legalHeirOrJointEstate && r.recipient == recipient && !r.access.name.isEmpty),
  r.access.observed t.company.formation.asOf "Tatsächlicher rechtlicher Zugang der Anzeige" [noticeSource],
  ordered noticeSource "Die tatsächliche Todesanzeige ist zeitlich nach dem Todesfall zugeordnet" t.ground.event.occurrence
    r.access r.afterDeathAtSharedTime,
  fact noticeSource "Der Tod dieses Gesellschafters wurde dem bezeichneten Adressaten wirksam vom Erben angezeigt"
    r.legallyEffectiveDeathNotificationByThisHeir,
  fact noticeSource "Die Zeit dieses konkreten Zugangs ist angesichts der Fallumstände als unverzüglich beurteilt"
    r.withoutCulpableDelayInThisCase]

structure NoticeRecord where
  receipts : List NoticeReceipt
  allRelevantReceiptsIncluded : Evidence := .unknown
  deriving Repr

def NoticeRecord.relevant (r : NoticeRecord) (h : Heir) (t : Transition) : List NoticeReceipt :=
  r.receipts.filter fun r => r.trigger == t.key && r.sender == h.legalHeirOrJointEstate && t.otherPartners.contains r.recipient

private def opposing (first second : Evidence) : Bool :=
  (first == .yes && second == .no) || (first == .no && second == .yes)

def NoticeRecord.coherent (r : NoticeRecord) (h : Heir) (t : Transition) : Guard :=
  let relevant := r.relevant h t
  .all [chronology noticeSource (t.ground.event.occurrence :: (relevant.map (·.access))),
    if relevant.any fun x => relevant.any fun y =>
        x.access.name == y.access.name && x.recipient == y.recipient &&
        (opposing x.access.established y.access.established ||
         opposing x.legallyEffectiveDeathNotificationByThisHeir y.legallyEffectiveDeathNotificationByThisHeir ||
         opposing x.withoutCulpableDelayInThisCase y.withoutCulpableDelayInThisCase) then
      fact noticeSource "Zum rechtlichen Zugang derselben Anzeige bei derselben Person liegen gegensätzliche Feststellungen vor" .disputed
    else .top]

def Heir.notifiedEveryonePromptly (h : Heir) (t : Transition) (notices : Datum NoticeRecord) : Guard := .all [
  h.owesNotification t,t.completeRecipients noticeSource,
  notices.checked "Todesanzeigen und tatsächlicher Zugang bei den anderen Gesellschaftern" [noticeSource] fun record =>
    let related := record.relevant h t
    let otherPossibility (actor : String) := .deny (fact noticeSource
      s!"Alle konkret maßgeblichen Zugänge für {actor} sind in der Fallakte enthalten" record.allRelevantReceiptsIncluded)
    let validFor (actor : String) := .any ((related.filter (·.recipient == actor)).map (fun r => r.checked h t actor) ++
       [if record.allRelevantReceiptsIncluded == .no then gap noticeSource s!"Weitere Anzeige für {actor} bleibt zu klären"
        else otherPossibility actor])
    .all [record.coherent h t,.all (t.otherPartners.map validFor)]]

def Heir.notificationCompletion (h : Heir) (t : Transition) (notices : Datum NoticeRecord) : Option Tick := do
  if !(h.notifiedEveryonePromptly t notices).established then none
  else
    let record ← notices.value?
    let relevant := record.relevant h t
    t.otherPartners.foldlM (fun last actor => do
      let first ← (relevant.filter (fun r => r.recipient == actor && (r.checked h t actor).established)).foldl
        (fun (current : Option Tick) r => some (min (current.getD r.access.atTime) r.access.atTime)) none
      pure (max last first)) t.key.time

inductive DangerTarget where
  | company | companyAssets
  deriving Repr

inductive Capacity where
  | management | representation
  deriving BEq, Repr

structure PendingMeasure where
  trigger : GroundKey
  business : String
  review : Occurrence
  riskTarget : DangerTarget
  inProgressAtTrigger : Evidence := .unknown
  delayingThisMeasureEndangersTarget : Evidence := .unknown
  measureLimitedToAvertingTheActualDanger : Evidence := .unknown
  afterTriggerAtSharedTime : Evidence := .unknown
  deriving Repr

inductive InterimEnd where
  | notYetPossible (through : Tick) (exactJointProvisionCouldNotYetBeMade : Evidence)
  | able (event : Occurrence) (allResponsibleCanNowMakeOtherProvisionTogether : Evidence)
  deriving Repr

structure Interim where
  trigger : GroundKey
  business : String
  availability : Datum InterimEnd
  beforeAlternativeCareAtSharedTime : Evidence := .unknown
  afterTriggerAtSharedTime : Evidence := .unknown
  deriving Repr

def Interim.stillOpen (i : Interim) (t : Transition) (m : PendingMeasure) (source : String) : Guard := .all [
  .check "Die Möglichkeit anderweitiger Fürsorge bezieht sich auf dasselbe Auflösungsereignis und laufende Geschäft"
    (i.trigger == t.key && i.business == m.business),
  i.availability.checked "Zeit der ersten möglichen gemeinsamen anderweitigen Fürsorge" [source] fun
    | .notYetPossible through established => .all [
      .check "Der Prüfzeitpunkt der konkreten Fortführung ist vom Befund bis dahin erfasst" (m.review.atTime ≤ through && through ≤ t.company.formation.asOf),
      fact source "Die im konkreten Sonderweg Verantwortlichen können bis zum abgedeckten Zeitpunkt noch keine andere gemeinsame Fürsorge treffen" established]
    | .able possible identified => .all [
      possible.observed t.company.formation.asOf "Möglichkeit der konkreten anderweitigen gemeinsamen Fürsorge" [source],
      .check "Die maßgebliche Möglichkeit der Fürsorge ist als bestimmter Vorgang identifiziert" !possible.name.isEmpty,
      ordered source "Möglichkeit zur gemeinsamen anderweitigen Fürsorge entsteht im Übergang nach dem Auflösungsereignis"
        t.ground.event.occurrence possible i.afterTriggerAtSharedTime,
      fact source "Zum angegebenen Zeitpunkt können die konkret zuständigen Personen zusammen für genau dieses Geschäft anderweitig sorgen" identified,
      ordered source "Die Durchführungszeit des beurteilten laufenden Geschäfts liegt vor der möglichen gemeinsamen anderweitigen Fürsorge"
        m.review possible i.beforeAlternativeCareAtSharedTime]]

def PendingMeasure.qualifies (m : PendingMeasure) (t : Transition) (i : Interim) (source : String) : Guard := .all [
  .check "Die konkret beurteilte Maßnahme betrifft dieselbe Auflösung und ein bestimmtes laufendes Geschäft"
    (m.trigger == t.key && !m.business.isEmpty && !m.review.name.isEmpty),
  m.review.observed t.company.formation.asOf "Beurteilte konkrete vorläufige Handlungssituation" [source],
  ordered source "Laufende Fortführung wird nach Auflösung geprüft" t.ground.event.occurrence m.review m.afterTriggerAtSharedTime,
  fact source "Die bezeichnete Maßnahme gehört zum beim Auflösungsereignis laufenden Geschäft" m.inProgressAtTrigger,
  fact source (match m.riskTarget with
    | .company => "Der konkrete Aufschub gefährdet die Gesellschaft selbst"
    | .companyAssets => "Der konkrete Aufschub gefährdet das Gesellschaftsvermögen") m.delayingThisMeasureEndangersTarget,
  fact source "Die konkrete vorläufige Maßnahme bleibt auf die Abwehr dieser Gefahr begrenzt" m.measureLimitedToAvertingTheActualDanger,
  i.stillOpen t m source]

def Heir.owesContinuation (h : Heir) (t : Transition) (m : PendingMeasure) (i : Interim) : Guard := .all [
  t.basedOn .death heirDutySource,h.applies t heirDutySource,m.qualifies t i heirDutySource]

structure Grant where
  trigger : GroundKey
  holder : String
  contractualClause : String
  business : String
  power : Capacity
  specificallyHeldAtTrigger : Evidence := .unknown
  matchedIndividualScope : Evidence := .unknown
  deriving Repr

def Grant.applies (g : Grant) (t : Transition) (m : PendingMeasure) (holder : String) (power : Capacity) (source : String) : Guard := .all [
  .check "Gesellschaftsvertrag, bisheriger Befugnisinhaber, überprüfter Umfang und Art der Befugnis passen genau"
    (g.trigger == t.key && g.holder == holder && g.business == m.business && g.power == power && !g.contractualClause.isEmpty),
  fact source "Die konkrete Befugnis war dem bezeichneten Mitglied nach dem Gesellschaftsvertrag beim Auslöser übertragen" g.specificallyHeldAtTrigger,
  fact source "Das konkrete laufende Geschäft liegt innerhalb dieses geprüften Geschäftsführungs- oder Vertretungsumfangs" g.matchedIndividualScope]

def Heir.retainsPower (h : Heir) (t : Transition) (m : PendingMeasure) (i : Interim) (g : Grant) (power : Capacity) : Guard :=
  .all [t.basedOn .death inheritedPowerSource,h.applies t inheritedPowerSource,m.qualifies t i inheritedPowerSource,
    g.applies t m h.inheritedFrom power inheritedPowerSource]

structure OtherPartner where
  name : String
  stillPartnerAtMeasure : Evidence := .unknown
  deriving Repr

def otherSource : Trigger → String
  | .death => partnersSource
  | .memberInsolvency => memberInsolvencySource

def OtherPartner.transitionQualifies (p : OtherPartner) (t : Transition) (why : Trigger) (m : PendingMeasure)
    (i : Interim) (previousInsolvencyScope : Option Grant) : Guard :=
  let source := otherSource why
  .all [t.basedOn why source,
    .check "Die handelnde Person ist bezeichnet und ist eine andere Person als der verstorbene oder insolvente Gesellschafter"
      (!p.name.isEmpty && t.member != some p.name),
    fact source "Genau diese andere Person ist zum beurteilten Fortführungszeitpunkt weiterhin Gesellschafter" p.stillPartnerAtMeasure,
    m.qualifies t i source,
    match why with
    | .death => .top
    | .memberInsolvency =>
      match previousInsolvencyScope with
      | some g => g.applies t m p.name g.power source
      | none => gap source "Für die entsprechende Anwendung bei Insolvenz ist der konkrete vorbestehende gesellschaftsvertragliche Befugnisumfang festzustellen"]

def OtherPartner.owesContinuation (p : OtherPartner) (t : Transition) (why : Trigger) (m : PendingMeasure)
    (i : Interim) (previousInsolvencyScope : Option Grant := none) : Guard :=
  p.transitionQualifies t why m i previousInsolvencyScope

def OtherPartner.entitledToContinue (p : OtherPartner) (t : Transition) (why : Trigger) (m : PendingMeasure)
    (i : Interim) (previousInsolvencyScope : Option Grant := none) : Guard :=
  p.transitionQualifies t why m i previousInsolvencyScope

structure StatutoryScope where
  trigger : GroundKey
  partner : String
  business : String
  capacity : Capacity
  theApplicableLegalRegimeProvidesThisPowerInTheExactCase : Evidence := .unknown
  deriving Repr

inductive BasisOfAuthority where
  | contractual (grant : Grant)
  | statutory (scope : StatutoryScope)
  deriving Repr

def BasisOfAuthority.qualified (a : BasisOfAuthority) (t : Transition) (m : PendingMeasure) (p : OtherPartner)
    (source : String) (power : Capacity) : Guard :=
  match a with
  | .contractual g => g.applies t m p.name power source
  | .statutory s => .all [
    .check "Belegte gesetzliche Befugnis erfasst diese Person, dieses Auflösungsereignis, Befugnisart und Geschäft"
      (s.trigger == t.key && s.partner == p.name && s.business == m.business && s.capacity == power),
    fact source "Die konkret geltende gesetzliche Geschäftsführungs- oder Vertretungsregel erstreckt sich auf die Maßnahme dieser Person"
      s.theApplicableLegalRegimeProvidesThisPowerInTheExactCase]

def OtherPartner.mayExercise (p : OtherPartner) (t : Transition) (why : Trigger) (m : PendingMeasure)
    (i : Interim) (power : Capacity) (basis : BasisOfAuthority) (previousInsolvencyScope : Option Grant := none) : Guard :=
  let earlier := match basis with
    | .contractual g => some g
    | .statutory _ => previousInsolvencyScope
  .all [p.entitledToContinue t why m i earlier,
  basis.qualified t m p (otherSource why) power]

def OtherPartner.dutyAndAuthority (p : OtherPartner) (t : Transition) (why : Trigger) (m : PendingMeasure)
    (i : Interim) (g : Grant) (power : Capacity) : Guard :=
  p.mayExercise t why m i power (.contractual g)

end GermanLegalLean.BGB.PartnershipDissolutionTransition
