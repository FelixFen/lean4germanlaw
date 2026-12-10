import GermanLegalLean.Statutes.BGB.PartnershipInternalEnding
import GermanLegalLean.Statutes.BGB.PartnershipLiquidationAccounting

namespace GermanLegalLean.BGB.PartnershipInternalEffects

open PartnershipFormationAndSeat (Company Ref followsOrSameEvent)
open PartnershipLiquidationBasis (MemberAt)
open PartnershipInternalScope (InternalContext)
open PartnershipInternalEnding
open PartnershipQualifiedResolutions (Motion Regime)
open PartnershipLiquidationOperations (SettlementStage PendingTask LinkedNewBusiness)
open PartnershipLiquidationAccounting (CreditorPosition CreditorTreatment CreditorStageClosed ContributionPosition Ledger DistributionReady AllocationWeights UncollectibleShare)
open PaidBusinessManagement (chronology fact gap ordered)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open Std.Internal (Rat)

abbrev settlementSource := "bgb.740b.1.1.settlement-between-members-after-ending"
abbrev operatingSource := "bgb.740b.2.1.section-736d-paragraph-2-applies-to-internal-settlement"
abbrev prioritySource := "bgb.740b.2.1.section-736d-paragraph-4-applies-to-internal-settlement"
abbrev repaymentSource := "bgb.740b.2.1.section-736d-paragraph-5-applies-to-internal-settlement"
abbrev distributionSource := "bgb.740b.2.1.section-736d-paragraph-6-applies-to-internal-settlement"
abbrev internalDeficitSource := "bgb.740b.2.1.section-737-applies-to-internal-settlement"

structure InterimNotice where
  ending : EndingKey
  deceased : String
  heir : String
  other : MemberAt
  legallyAssignedHeirOfThisMember : Evidence := .unknown
  sentAndReceived : Datum Occurrence := .unknown
  promptInTheCircumstances : Evidence := .unknown
  receivedAfterDeathAtSharedMarker : Evidence := .unknown
  deriving Repr

def InterimNotice.mustAdvise (r : InterimNotice) (e : EndingCase) (c : Company) (asOf : Tick) : Guard := .all [
  e.endedOnThisGround c asOf,r.other.atMarker c e.key.atTime analogous730Source,
  .check "Erbe und anderer Gesellschafter gehören genau zu diesem tatsächlichen Todes- und Beendigungsfall"
    (r.ending == e.key && e.key.reason == .death && e.ground.affected == some r.deceased && r.other.person != r.deceased &&
      !r.heir.isEmpty && r.heir != r.deceased),
  fact analogous730Source "Die bezeichnete Person ist im tatsächlich maßgeblichen Erbfall Erbe gerade dieses verstorbenen Mitglieds"
    r.legallyAssignedHeirOfThisMember]

def InterimNotice.advisedPromptly (r : InterimNotice) (e : EndingCase) (c : Company) (asOf : Tick) : Guard := .all [
  r.mustAdvise e c asOf,
  r.sentAndReceived.checked "Tatsächlich zugegangene Anzeige des Todes an diesen konkret anderen Gesellschafter" [analogous730Source] fun receipt => .all [
    .check "Zugang der Anzeige ist konkret identifiziert" !receipt.name.isEmpty,
    receipt.observed asOf "Die Anzeige ist vom tatsächlich zugeordneten Erben an den vorgesehenen anderen Gesellschafter bereits zugegangen" [analogous730Source],
    chronology analogous730Source [c.formation.founded,e.ground.event,receipt],
    ordered analogous730Source "Die Anzeige folgt auf genau diesen Erbfall" e.ground.event receipt r.receivedAfterDeathAtSharedMarker,
    fact analogous730Source "Der Zugang dieser Anzeige war angesichts der konkreten Umstände unverzüglich" r.promptInTheCircumstances]]

inductive InterimActor where
  | heir (deceased : String) (heirOfThisMember : Evidence)
  | otherMember (membershipAtEnd : MemberAt)
  deriving Repr

inductive InterimLimit where
  | stillNotPossibleThrough (through : Tick) (positivelyEstablished : Evidence)
  | firstAlternativeProvision (possible : Occurrence) (noEarlierOpportunity : Evidence) (operationalHereAtSharedMarker : Evidence)
  | unknown | disputed
  deriving Repr

structure EarlierInternalAuthority where
  ending : EndingKey
  holder : String
  business : String
  extent : String
  granted : Occurrence
  heldImmediatelyBeforeEnding : Evidence := .unknown
  coversThisVeryMeasure : Evidence := .unknown
  grantedBeforeEndingAtSharedMarker : Evidence := .unknown
  deriving Repr

structure InterimProtection where
  ending : EndingKey
  person : String
  role : InterimActor
  business : String
  atRisk : String
  action : Occurrence
  pendingBusinessActuallyNeedsProtection : Evidence := .unknown
  delayEndangersThisConcreteInternalInterest : Evidence := .unknown
  afterEndingAtSharedMarker : Evidence := .unknown
  alternativeCare : InterimLimit
  otherRemainsMemberForThisMeasure : Evidence := .unknown
  priorInsolvencyAuthority : Datum EarlierInternalAuthority := .unknown
  deriving Repr

def InterimProtection.stillTemporary (r : InterimProtection) (e : EndingCase) (c : Company) : Guard :=
  match r.alternativeCare with
  | .stillNotPossibleThrough through ok => .all [
    .check "Belegte Zeit ohne anderweitige Fürsorge umfasst gerade die geprüfte Maßnahme"
      (through ≥ r.action.atTime && through ≤ c.formation.asOf),
    fact analogous730Source "Die konkret zuständigen Personen können bis dahin noch nicht gemeinsam anders für diese Angelegenheit sorgen" ok]
  | .firstAlternativeProvision available first atShared => .all [
    .check "Tatsächliche Möglichkeit anderer Fürsorge ist der konkret geprüften Angelegenheit zugeordnet" !available.name.isEmpty,
    available.observed c.formation.asOf "Erstmals tatsächlich mögliche anderweitige Fürsorge ist datiert" [analogous730Source],
    chronology analogous730Source [e.ground.event,available,r.action],
    .check "Anderweitige Fürsorge liegt nach dem festgestellten Beendigungsvorgang" (available.atTime ≥ e.key.atTime),
    (if available.atTime == r.action.atTime then .deny (fact analogous730Source
      "Die andere Fürsorge war im Prüfzeitpunkt bei gemeinsamer Marke bereits rechtlich möglich" atShared)
    else .check "Die konkret zu beurteilende Maßnahme liegt vor dem erstmaligen Einsetzen anderer Fürsorge"
      (r.action.atTime < available.atTime)),
    fact analogous730Source "Die konkret beteiligten Personen konnten erstmals zum bezeichneten Zeitpunkt anderweitig gemeinsam Fürsorge treffen" first]
  | .unknown => gap analogous730Source "Zeitpunkt der erstmals möglichen gemeinsamen anderweitigen Fürsorge ist offen"
  | .disputed => fact analogous730Source "Zeitpunkt der erstmals möglichen gemeinsamen anderweitigen Fürsorge ist streitig" .disputed

private def EarlierInternalAuthority.covers (a : EarlierInternalAuthority) (r : InterimProtection) (e : EndingCase) (c : Company) : Guard :=
  if a.ending != e.key || a.holder != r.person || a.business != r.business then
    gap analogous730Source "Frühere Befugnis betrifft genau diesen übrigen Gesellschafter und die bezeichnete Angelegenheit"
  else .all [
    .check "Umfang und Vorgang der bereits zuvor bestehenden Innenbefugnis sind bezeichnet" (!a.extent.isEmpty && !a.granted.name.isEmpty),
    a.granted.observed e.key.atTime "Frühere genau bezeichnete Befugnis wurde bereits begründet" [analogous730Source],
    chronology analogous730Source [c.formation.founded,e.ground.event,r.action,a.granted],
    (if a.granted.name == e.ground.event.name then
      fact analogous730Source "Frühere Befugniserteilung ist mit derselben Ereigniskennung wie die nachfolgende Insolvenzeröffnung belegt" .disputed
    else ordered analogous730Source "Begründung der vorherigen Befugnis liegt vor der Eröffnung des Insolvenzverfahrens"
      a.granted e.ground.event a.grantedBeforeEndingAtSharedMarker),
    fact analogous730Source "Die konkrete Befugnis dieses übrigen Gesellschafters galt unmittelbar vor der Eröffnung des Insolvenzverfahrens"
      a.heldImmediatelyBeforeEnding,
    fact analogous730Source "Diese einstweilige Maßnahme liegt gerade innerhalb der zuvor bestehenden Innenbefugnis"
      a.coversThisVeryMeasure]

private def InterimProtection.qualifies (r : InterimProtection) (e : EndingCase) (c : Company) : Guard := .all [
  e.endedOnThisGround c r.action.atTime,
  .check "Betroffene Person, laufende Angelegenheit und gefährdetes internes Interesse sind konkret zugeordnet"
    (r.ending == e.key && !r.person.isEmpty && !r.business.isEmpty && !r.atRisk.isEmpty && !r.action.name.isEmpty),
  r.action.observed c.formation.asOf "Konkrete einstweilige Maßnahme oder ihr tatsächlich geprüfter Zeitpunkt sind festgestellt" [analogous730Source],
  chronology analogous730Source [c.formation.founded,e.ground.event,r.action],
  followsOrSameEvent analogous730Source "Die Maßnahme betrifft den Zeitpunkt des rechtlich einschlägigen Übergangs"
    e.ground.event r.action r.afterEndingAtSharedMarker,
  (match r.role with
  | .heir deceased isHeir => .all [
    .check "Der konkret festgestellte Erbe betrifft den Beendigungsfall durch Tod dieses Gesellschafters"
      (e.key.reason == .death && e.ground.affected == some deceased && r.person != deceased),
    fact analogous730Source "Diese Person ist im konkret zugeordneten Erbfall der Erbe des betroffenen Gesellschafters" isHeir]
  | .otherMember membership => .all [
    .check "Der andere Gesellschafter ist vom Tod oder der Insolvenz des Mitglieds im konkret erfassten Fall betroffen"
      (membership.person == r.person && e.ground.affected != some r.person && (e.key.reason == .death || e.key.reason == .memberInsolvency)),
    membership.atMarker c e.key.atTime analogous730Source,
    fact analogous730Source "Die Person nimmt in der Übergangsphase gerade für diese Maßnahme weiterhin die Stellung eines übrigen Gesellschafters ein"
      r.otherRemainsMemberForThisMeasure,
    if e.key.reason == .memberInsolvency then
      r.priorInsolvencyAuthority.checked "Konkrete vorherige Innenbefugnis des übrigen Gesellschafters" [analogous730Source] (·.covers r e c)
    else .top]),
  fact analogous730Source "Die konkret zugeordnete laufende Angelegenheit bedarf derzeit einer einstweiligen Weiterführung"
    r.pendingBusinessActuallyNeedsProtection,
  fact analogous730Source "Der Aufschub gefährdet in dieser Lage gerade das rechtlich beachtliche Interesse in der konkreten Innenbeziehung"
    r.delayEndangersThisConcreteInternalInterest,
  r.stillTemporary e c]

def InterimProtection.mustActForNow (r : InterimProtection) (e : EndingCase) (c : Company) : Guard :=
  r.qualifies e c

def InterimProtection.otherMayActForNow (r : InterimProtection) (e : EndingCase) (c : Company) : Guard :=
  match r.role with
  | .otherMember _ => r.qualifies e c
  | .heir .. => fact analogous730Source "Diese gesetzliche Befugnis der übrigen Gesellschafter betrifft hier einen Erben in dieser Eigenschaft" .no

structure TemporaryInternalPower where
  ending : EndingKey
  governingBusiness : String
  holderBeforeDeath : String
  specifiedInternalPower : String
  assignedAt : Occurrence
  powerStillHeldBeforeDeath : Evidence := .unknown
  originallyAppliesInThisInternalRelationship : Evidence := .unknown
  assignedBeforeDeathAtSharedMarker : Evidence := .unknown
  deriving Repr

def TemporaryInternalPower.preserved (a : TemporaryInternalPower) (r : InterimProtection) (e : EndingCase) (c : Company) : Guard := .all [
  r.mustActForNow e c,
  (match r.role with
  | .heir deceased _ => .check "Die gesetzliche Fortgeltung der konkreten früheren Befugnis wird für den ausgewiesenen Erben geprüft"
      (deceased == a.holderBeforeDeath)
  | .otherMember _ => fact analogous730Source "Diese Fortgeltung der dem Erblasser erteilten Befugnis betrifft hier einen übrigen Gesellschafter" .no),
  .check "Frühere Befugnis ist genau für die laufende Angelegenheit dieser Innenbeziehung und den verstorbenen früheren Zuständigen ermittelt"
    (a.ending == e.key && a.governingBusiness == r.business && e.key.reason == .death && e.ground.affected == some a.holderBeforeDeath &&
      !a.specifiedInternalPower.isEmpty && !a.assignedAt.name.isEmpty),
  a.assignedAt.observed e.key.atTime "Frühere konkrete Geschäftsführungs- oder interne Ausübungsbefugnis wurde tatsächlich übertragen" [analogous730Source],
  chronology analogous730Source [c.formation.founded,e.ground.event,r.action,a.assignedAt],
  (if a.assignedAt.name == e.ground.event.name then
    fact analogous730Source "Frühere vertragliche Befugniserteilung hat dieselbe Ereigniskennung wie der nachfolgende Erbfall" .disputed
  else ordered analogous730Source "Die konkrete Befugnis wurde vor dem Erbfall zugewiesen"
    a.assignedAt e.ground.event a.assignedBeforeDeathAtSharedMarker),
  fact analogous730Source "Die frühere konkrete Befugnis galt beim Erbfall und stand dem Erblasser kraft wirksamer Abrede zu"
    a.powerStillHeldBeforeDeath,
  fact analogous730Source "Der erfasste Umfang der Befugnis gilt gerade in den Rechtsbeziehungen der betroffenen Gesellschafter untereinander"
    a.originallyAppliesInThisInternalRelationship]

inductive RemovedCause where
  | earlierIndependentAct (removed : Occurrence) (afterEndingAtSharedMarker : Evidence) (beforeMotionAtSharedMarker : Evidence)
  | sameContinuanceMotion (actuallyRemovesThisGround : Evidence)
  deriving Repr

structure ContinuanceDecision where
  ending : EndingKey
  contextAtMotion : InternalContext
  motion : Motion
  rules : Regime
  causeRemoved : RemovedCause
  legallyEffectiveRemovalOfAllReasons : Evidence := .unknown
  internalCloseoutIsNotFinallyCompleted : Evidence := .unknown
  motionAfterEndingAtSharedMarker : Evidence := .unknown
  deriving Repr

def ContinuanceDecision.continues (r : ContinuanceDecision) (e : EndingCase) (c : Company) (atTime : Tick) : Guard := .all [
  e.endedOnThisGround c atTime,
  .check "Die innergesellschaftliche Fortsetzung trifft genau das tatsächlich beendete Gesellschaftsverhältnis" (r.ending == e.key),
  r.motion.vote.adopted.observed atTime "Tatsächlich gefasster Fortsetzungsbeschluss dieser konkret beendeten Gesellschaft" [analogous734Source],
  chronology analogous734Source [c.formation.founded,e.ground.event,r.motion.vote.adopted],
  ordered analogous734Source "Der konkrete Fortsetzungsbeschluss folgt auf den rechtlich eingetretenen Beendigungsvorgang"
    e.ground.event r.motion.vote.adopted r.motionAfterEndingAtSharedMarker,
  (match r.causeRemoved with
  | .earlierIndependentAct removed after before => .all [
    .check "Vorgelagerte Beseitigung aller rechtlich erheblichen Gründe ist ein individuell bestimmter Vorgang" !removed.name.isEmpty,
    removed.observed r.motion.vote.adopted.atTime "Beseitigung liegt vor dem Fortsetzungsbeschluss tatsächlich vor" [analogous734Source],
    chronology analogous734Source [e.ground.event,removed,r.motion.vote.adopted],
    ordered analogous734Source "Die Beseitigung folgt auf den eingetretenen Beendigungsgrund" e.ground.event removed after,
    ordered analogous734Source "Die Beseitigung ist bereits vor dem Fortsetzungsbeschluss wirksam" removed r.motion.vote.adopted before]
  | .sameContinuanceMotion effect => fact analogous734Source
      "Die konkret beschlossene Fortsetzung beseitigt in diesem wirksamen Akt den bestehenden Anlass selbst rechtlich" effect),
  fact analogous734Source "Sämtliche konkret einschlägigen Beendigungsgründe sind im Zeitpunkt der rechtlichen Fortsetzung beseitigt"
    r.legallyEffectiveRemovalOfAllReasons,
  fact analogous734Source "Die konkrete Innenauseinandersetzung ist noch nicht endgültig rechtlich beendet"
    r.internalCloseoutIsNotFinallyCompleted,
  adoptedWithinInterior r.motion c r.contextAtMotion .continuation r.rules]

structure InteriorSettlement where
  ending : EndingCase
  atTime : Tick
  affectedMembersIdentifiedForActualSettlement : Evidence := .unknown
  deriving Repr

def InteriorSettlement.stage (s : InteriorSettlement) : SettlementStage :=
  ⟨s.ending.key.company,s.ending.ground.event,s.atTime⟩

def InteriorSettlement.owedBetweenMembers (s : InteriorSettlement) (c : Company) : Guard := .all [
  s.ending.endedOnThisGround c s.atTime,
  fact settlementSource "Die rechtlich betroffenen bisherigen Gesellschafter der konkret beendeten Innengesellschaft sind bestimmt"
    s.affectedMembersIdentifiedForActualSettlement]

inductive SettlementRule where | windingUpTasks | priority | repayment | surplus | deficit
  deriving BEq, Repr

def SettlementRule.source : SettlementRule → String
  | .windingUpTasks => operatingSource | .priority => prioritySource | .repayment => repaymentSource
  | .surplus => distributionSource | .deficit => internalDeficitSource

structure CorrespondingSettlement where
  settlement : InteriorSettlement
  rule : SettlementRule
  assessedAt : Tick
  projectedQuestion : String
  counterparties : List String
  correspondsToThisPrivateHoldingAndLiability : Evidence := .unknown
  legalDefaultAppliesForThisSpecificQuestion : Evidence := .unknown
  deriving Repr

def CorrespondingSettlement.applies (r : CorrespondingSettlement) (c : Company) (expected : SettlementRule) : Guard :=
  let s := expected.source
  .all [r.settlement.owedBetweenMembers c,
    .check "Anschluss betrifft genau die private Beteiligtenbeziehung, Rechtsfrage und Zeit der Innenauseinandersetzung"
      (r.rule == expected && r.assessedAt == r.settlement.atTime && !r.projectedQuestion.isEmpty && !r.counterparties.isEmpty &&
        !r.counterparties.contains c.formation.ref.company && PartnershipFormationAndSeat.distinctPeople r.counterparties),
    fact s "Die konkret geprüfte Pflicht oder vermögensrechtliche Position ist den rechtlich berechtigten privaten Beteiligten zuzuordnen"
      r.correspondsToThisPrivateHoldingAndLiability,
    fact s "Für die konkret geprüfte entsprechende Anwendung gilt die rechtlich zugeordnete gesetzliche Grundlage"
      r.legalDefaultAppliesForThisSpecificQuestion]

def CorrespondingSettlement.ongoingTask (r : CorrespondingSettlement) (c : Company) (task : PendingTask) : Guard := .all [
  r.applies c .windingUpTasks,.check "Aufgabe ist genau das in dieser Akte abgegrenzte Geschäft oder der zu verwertende Gegenstand" (r.projectedQuestion == task.id),
  task.recognizedAt c r.settlement.stage.trigger r.settlement.atTime]

def CorrespondingSettlement.relatedNewBusiness (r : CorrespondingSettlement) (c : Company) (task : PendingTask) (new : LinkedNewBusiness) : Guard := .all [
  r.applies c .windingUpTasks,.check "Betroffener Vorgang gehört genau zur in der Akte bestimmten Aufgabe" (r.projectedQuestion == task.id),
  new.qualifies task c r.settlement.stage.trigger r.settlement.atTime]

def CorrespondingSettlement.privateCreditorPriority (r : CorrespondingSettlement) (c : Company) (position : CreditorPosition)
    (treatment : CreditorTreatment) (next : Nat → Guard) : Guard := .all [
  r.applies c .priority,.check "Eingegebene Gläubigerposition ist gerade die in dieser Akte erfasste private Forderung"
    (r.projectedQuestion == position.debt && r.counterparties.contains position.creditor),
  position.hasPriorityTreatment c r.settlement.stage treatment next]

def CorrespondingSettlement.privateReimbursement (r : CorrespondingSettlement) (c : Company) (position : ContributionPosition)
    (creditors : CreditorStageClosed) (next : Nat → Guard) : Guard := .all [
  r.applies c .repayment,.check "Eingegebener Beitrag ist genau der in dieser Akte erfasste individuelle Beitrag"
    (r.projectedQuestion == position.position && r.counterparties.contains position.partner),
  position.withReimbursement creditors c r.settlement.stage next]

def CorrespondingSettlement.privateSurplus (r : CorrespondingSettlement) (c : Company) (ledger : Ledger) (ready : DistributionReady)
    (weights : AllocationWeights) (member : String) (next : Rat → Guard) : Guard :=
  let s := r.settlement.stage
  .all [r.applies c .surplus,
    .check "Schlussrechnung und zu verteilender Anspruch betreffen genau diese private Auseinandersetzung"
      (r.projectedQuestion == ledger.id && r.counterparties.contains member),
    weights.assigned c s ledger distributionSource,ready.afterPriorSteps ledger c s,
    ledger.withSurplus c s (fun amount => weights.withShare member amount distributionSource next)]

def CorrespondingSettlement.privateDeficit (r : CorrespondingSettlement) (c : Company) (ledger : Ledger)
    (weights : AllocationWeights) (member : String) (next : Rat → Guard) : Guard :=
  let s := r.settlement.stage
  .all [r.applies c .deficit,
    .check "Schlussrechnung und Ausgleich betreffen genau diese private Auseinandersetzung"
      (r.projectedQuestion == ledger.id && r.counterparties.contains member),
    weights.assigned c s ledger internalDeficitSource,
    ledger.withDeficit c s (fun amount => weights.withShare member amount internalDeficitSource next)]

def CorrespondingSettlement.redistributePrivateDeficit (r : CorrespondingSettlement) (c : Company) (ledger : Ledger) (missing : UncollectibleShare)
    (ratios : AllocationWeights) (member : String) (next : Rat → Rat → Guard) : Guard := .all [
  r.applies c .deficit,
  .check "Die private Ausgleichsrechnung und die vom tatsächlich belegten Ausfall betroffenen Personen sind eindeutig zugeordnet"
    (r.projectedQuestion == ledger.id && r.counterparties.contains member && r.counterparties.contains missing.member),
  ledger.reallocateUncollectibleShare missing ratios c r.settlement.stage member next]

end GermanLegalLean.BGB.PartnershipInternalEffects
