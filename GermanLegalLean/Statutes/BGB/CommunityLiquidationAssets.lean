import GermanLegalLean.Statutes.BGB.CommunityLiquidation
import GermanLegalLean.Statutes.BGB.AssignmentDebtorProtection

namespace GermanLegalLean.BGB.CommunityLiquidationAssets

open FamilySupport CommunityAssetHoldings CommunityLiquidation
open AssignmentDebtorProtection
open ClaimReleaseAndAssignment (ClaimFrame)
open KinshipAndParentage (Event)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev rightSource := "bgb.1473.1.1.acquisition-based-on-pool-right"
abbrev replacementSource := "bgb.1473.1.1.acquisition-as-compensation-for-loss-damage-or-deprivation"
abbrev transactionSource := "bgb.1473.1.1.acquisition-by-transaction-relating-to-the-pool"
abbrev debtorSource := "bgb.1473.2.1.pool-attribution-opposable-after-positive-knowledge"
abbrev analogySource := "bgb.1473.2.1.corresponding-406-to-408"
abbrev defaultSource := "bgb.1474.1.settlement-under-1475-to-1481-absent-agreement"

inductive PoolTitle where
  | heldBeforeEnd (original : Classification)
  | laterAcquisition (acquired : Event) (identifiedBasis : String) (becamePartOfThisPool : Evidence)
  | unknown | disputed
  deriving Repr

structure ExistingAsset where
  agreement : String
  item : String
  legallyHeldAt : Tick
  title : PoolTitle
  belongedImmediatelyBeforeRelevantEvent : Evidence := .unknown
  deriving Repr

def ExistingAsset.membership (r : ExistingAsset) (c : SettlementContext) (event : Event) (source : String) : Guard :=
  let prior := c.undivided.prior
  if r.agreement != c.review.agreement.contract.id || r.item.isEmpty || event.time != some r.legallyHeldAt then
    gap source "Der Ursprungsgegenstand ist der konkreten ungeteilten Masse und dem maßgeblichen Vorgang zugeordnet"
  else .all [
    fact source "Der konkret bezeichnete Gegenstand gehörte unmittelbar vor dem geprüften Erwerb oder Ersatzgrund zu dieser Masse"
      r.belongedImmediatelyBeforeRelevantEvent,
    match r.title with
    | .heldBeforeEnd f =>
      let former := f.community
      if f.asset.id == r.item && former.marriage == prior.marriage && former.agreement.contract.id == prior.agreement.contract.id &&
          former.agreement.begins.time == prior.agreement.begins.time && former.reviewedAt == prior.reviewedAt then
        f.currentCommunityAsset
      else gap source "Die Feststellung vor der Beendigung behandelt genau denselben Ursprungsgegenstand und dieselbe eheliche Gütergemeinschaft"
    | .laterAcquisition acquired identified qualified => .all [
      .check "Der spätere Erwerbsgrund des konkret bezeichneten ursprünglichen Gegenstands ist identifiziert" !identified.isEmpty,
      acquired.byCutoff source "Der ursprüngliche Gegenstand wurde vor dem zugeordneten neuen Vorgang erworben" r.legallyHeldAt,
      (match acquired.time,c.undivided.ended.time with
      | some actual,some ending => .check "Der spätere Erwerb gehört zeitlich zur ungeteilten Masse nach der Beendigung"
          (ending ≤ actual)
      | _,_ => gap source "Der frühere Erwerb und die Beendigung sind für dieselbe Masse eingeordnet"),
      fact source "Der spätere Erwerb führte beim konkret bezeichneten Gegenstand zur Zugehörigkeit zu dieser Masse" qualified]
    | .unknown => gap source "Rechtsgrund der Zugehörigkeit des Ursprungsgegenstands zur Masse ist geprüft"
    | .disputed => fact source "Zugehörigkeit des Ursprungsgegenstands zur Masse ist streitig" .disputed]

inductive LossKind where
  | destroyed | damaged | takenAway
  deriving Repr

def LossKind.label : LossKind → String
  | .destroyed => "Zerstörung des Gegenstands"
  | .damaged => "Beschädigung des Gegenstands"
  | .takenAway => "Entziehung des Gegenstands"

inductive Basis where
  | heldRight (origin : ExistingAsset) (isActuallyARightOfPool : Evidence)
  | compensation (origin : ExistingAsset) (loss : LossKind) (event : Event) (qualifiesAsThisLoss : Evidence)
  | transaction (act : String) (happened : Event) (concernsExactlyThisPool : Evidence)
  | unknown | disputed
  deriving Repr

def Basis.source : Basis → String
  | .heldRight .. => rightSource
  | .compensation .. => replacementSource
  | .transaction .. => transactionSource
  | _ => transactionSource

inductive AcquiredKind where
  | asset
  | receivable (debtor : String)
  deriving Repr

structure Acquisition where
  settlement : SettlementContext
  id : String
  kind : AcquiredKind
  obtained : Event
  basis : Basis
  actuallyAcquiredInLaw : Evidence := .unknown
  arisesExactlyFromThisBasis : Evidence := .unknown
  deriving Repr

def SettlementContext.occursInTransition (c : SettlementContext) (event : Event) (source : String) : Guard := .all [
  event.byCutoff source "Der konkrete Vorgang ist bis zum Prüfzeitpunkt festgestellt" c.review.reviewedAt,
  match c.undivided.ended.time,event.time with
  | some ending,some actual => .check "Der Vorgang gehört zum Zeitraum nach der Beendigung dieser Gütergemeinschaft" (ending ≤ actual)
  | _,_ => gap source "Der Vorgang und die Beendigung genau dieser Gütergemeinschaft sind zeitlich zugeordnet"]

def Acquisition.cause (r : Acquisition) : Guard :=
  let source := r.basis.source
  let c := r.settlement
  match r.basis with
  | .heldRight origin qualifies => .all [origin.membership c r.obtained source,
    fact source "Rechtlicher Erwerbsgrund ist gerade das schon zur Masse gehörende Recht" qualifies]
  | .compensation origin loss event qualifies => .all [SettlementContext.occursInTransition c event source,
    origin.membership c event source,
    (match event.time,r.obtained.time with
    | some lossAt,some acquiredAt =>
      .check "Der Ersatz wurde beim oder nach dem konkret zugeordneten Schadensvorgang erworben" (lossAt ≤ acquiredAt)
    | _,_ => gap source "Der Schadensvorgang und der tatsächliche Erwerb des Ersatzes sind zeitlich eingeordnet"),
    fact source (loss.label ++ " und Erwerb als Ersatz hierfür sind rechtlich zugeordnet") qualifies]
  | .transaction act event assigned => .all [
    .check "Das dem Erwerb zugrunde liegende Rechtsgeschäft ist genau bezeichnet" !act.isEmpty,
    SettlementContext.occursInTransition c event source,
    (match event.time,r.obtained.time with
    | some transacted,some acquired => .check "Der Erwerb erfolgt beim oder nach dem zugeordneten Rechtsgeschäft" (transacted ≤ acquired)
    | _,_ => gap source "Rechtsgeschäft und dadurch bewirkter Erwerb sind zeitlich eingeordnet"),
    fact source "Das konkret zugeordnete Rechtsgeschäft betrifft im rechtlichen Sinne gerade die bezeichnete Gesamtgutsmasse" assigned]
  | .unknown => gap source "Der Erwerbsgrund ist einem der drei gesetzlichen Ersetzungstatbestände zugeordnet"
  | .disputed => fact source "Der Erwerbsgrund der konkret bezeichneten Position ist streitig" .disputed

def Acquisition.addsToPool (r : Acquisition) : Guard :=
  let source := r.basis.source
  .all [r.settlement.phase source,
    .check "Der erworbene Gegenstand oder das erlangte Recht ist bezeichnet" !r.id.isEmpty,
    SettlementContext.occursInTransition r.settlement r.obtained source,
    fact source "Der Erwerb gerade dieses Gegenstands oder dieser Rechtsposition hat stattgefunden" r.actuallyAcquiredInLaw,
    r.cause,
    fact source "Der tatsächliche Erwerb beruht gerade auf dem konkret bezeichneten Erwerbsgrund" r.arisesExactlyFromThisBasis]

def Acquisition.rule (r : Acquisition) : Branch String :=
  emit "erworbener-ersatz-gehoert-zur-ungeteilten-gesamtgutsmasse" (r.id ++ " / " ++ r.settlement.review.agreement.contract.id)
    "Die konkret erworbene Rechtsposition gehört seit ihrem Erwerb zum ungeteilten Gesamtgut."
    [r.basis.source] r.addsToPool r.obtained.time

inductive DebtorKnowledge where
  | observed (claim debtor : String) (learned : Event) (earliestEstablished : Evidence)
  | noneThrough (claim debtor : String) (through : Tick) (complete : Evidence)
  | unknown | disputed
  deriving Repr

structure DebtorReview where
  acquisition : Acquisition
  debtor : String
  knowledge : DebtorKnowledge
  deriving Repr

def DebtorReview.scope (r : DebtorReview) : Guard := .all [
  r.acquisition.addsToPool,
  .check "Der bezeichnete Schuldner gehört zu genau dieser rechtsgeschäftlich erworbenen Forderung"
    (!r.debtor.isEmpty && (match r.acquisition.kind,r.acquisition.basis with
      | .receivable debtor,.transaction .. => debtor == r.debtor
      | _,_ => false))]

def DebtorReview.knowsAt (r : DebtorReview) (time : Tick) (orderedAtCommonTime : Evidence := .yes) : Guard :=
  let source := debtorSource
  let last := r.acquisition.settlement.review.reviewedAt
  match r.knowledge,r.acquisition.obtained.time with
  | .observed claim debtor learning earliest,some acquired =>
    if claim != r.acquisition.id || debtor != r.debtor then
      gap source "Die Kenntnis betrifft den konkret bezeichneten Schuldner und dieselbe Forderung"
    else match learning.time,learning.occurred with
    | some earliestKnown,.yes =>
      if earliestKnown < acquired then
        fact source "Die behauptete erste Kenntnis liegt vor der tatsächlichen Zuordnung dieser Forderung zur Masse" .disputed
      else if last < earliestKnown then
        gap source "Der Kenntnisbeleg ist auf den konkreten Bewertungszeitpunkt bezogen"
      else if earliestKnown == time then
        fact source "Die Kenntnis bestand bei dem konkret beurteilten Vorgang innerhalb derselben Zeitmarke bereits" orderedAtCommonTime
      else if earliestKnown < time || earliest == .yes then
        .check "Erste positive Kenntnis der Zugehörigkeit liegt zum maßgeblichen Zeitpunkt vor" (earliestKnown ≤ time)
      else if earliest == .disputed then fact source "Der erste Zeitpunkt der Kenntniserlangung ist streitig" .disputed
      else gap source "Der spätere Kenntnisbeleg legt den ersten Kenntniserwerb noch nicht fest"
    | _,.disputed => fact source "Der Kenntniserwerb der konkret bezeichneten Forderung ist streitig" .disputed
    | _,_ => gap source "Die erste positive Kenntnis der Forderungszugehörigkeit ist zeitlich festgestellt"
  | .noneThrough claim debtor through .yes,_ =>
    if claim == r.acquisition.id && debtor == r.debtor && time ≤ through && through ≤ last then
      fact source "Nach vollständig belegter Akte kannte der Schuldner die konkrete Forderungszugehörigkeit bis zum Vergleichszeitpunkt nicht" .no
    else gap source "Der negative Kenntnisbeleg deckt gerade diese Forderung und den maßgeblichen Zeitpunkt ab"
  | .noneThrough _ _ _ .disputed,_ | .disputed,_ =>
    fact source "Die positive Kenntnis der konkreten Forderungszugehörigkeit ist streitig" .disputed
  | _,_ => gap source "Positive Kenntnis des Schuldners von der Zugehörigkeit dieser Forderung ist geprüft"

def DebtorReview.opposable (r : DebtorReview) : Guard :=
  .all [r.scope,r.knowsAt r.acquisition.settlement.review.reviewedAt]

def DebtorReview.rule (r : DebtorReview) : Branch String :=
  emit "zugehoerigkeit-der-erworbenen-forderung-ist-gegenueber-schuldner-wirksam"
    (r.acquisition.id ++ " / " ++ r.debtor)
    "Nach der festgestellten Kenntnis muss der bezeichnete Schuldner die Zugehörigkeit der konkret erworbenen Forderung zur Masse gegen sich gelten lassen."
    [debtorSource] r.opposable (some r.acquisition.settlement.review.reviewedAt)

structure CreditorRoles where
  transferId : String
  apparentCreditor : String
  collectiveCreditorPosition : String
  comparableLegalRolesForThisClaim : Evidence := .unknown
  deriving Repr

structure DebtorProtection where
  review : DebtorReview
  claim : ClaimFrame
  roles : CreditorRoles
  deriving Repr

def DebtorProtection.bound (r : DebtorProtection) : Guard :=
  let source := analogySource
  let c := r.review.acquisition.settlement
  .all [r.review.scope,r.claim.scope source,
    .check "Forderungsanteil, Schuldner und Bewertungszeitpunkt betreffen die konkrete Zuordnung zur Gesamtgutsmasse"
      (r.claim.claim.id == r.review.acquisition.id && r.claim.claim.debtor == r.review.debtor &&
        r.claim.asOf == c.review.reviewedAt && !r.roles.transferId.isEmpty &&
        !r.roles.apparentCreditor.isEmpty && !r.roles.collectiveCreditorPosition.isEmpty),
    fact source "Die bezeichnete Person und die Gläubigerstellung am Gesamtgut entsprechen für diesen Schuldnerschutz den Rollen der §§ 406 bis 408"
      r.roles.comparableLegalRolesForThisClaim]

def DebtorProtection.asAttribution (r : DebtorProtection) : Option Transfer :=
  match r.review.acquisition.obtained.time with
  | some acquired =>
    some (.byAttribution ⟨r.claim,⟨r.claim.portion,r.roles.transferId,r.roles.apparentCreditor,r.roles.collectiveCreditorPosition⟩,
      ⟨r.review.acquisition.id,acquired,r.review.acquisition.obtained.occurred⟩,
      "§ 1473 Absatz 2 Satz 2 BGB",r.roles.comparableLegalRolesForThisClaim⟩)
  | none => none

def DebtorProtection.knowledgePoint (r : DebtorProtection) (transfer : Transfer) (time : Tick)
    (sameTick : Evidence) : KnowledgeAt :=
  let guard := r.review.knowsAt time sameTick
  let status := if guard.established then Evidence.yes
    else if guard.established false then .no
    else if guard.gaps.any (fun p => p.evidence == .disputed) then .disputed else .unknown
  ⟨transfer.key,r.review.debtor,time,status⟩

def DebtorProtection.firstKnowledge (r : DebtorProtection) (f : Transfer) : FirstKnowledge :=
  match r.review.knowledge with
  | .observed _ _ event earliest =>
    match event.time with
    | some learned =>
      let k := r.knowledgePoint f learned .yes
      if k.knewAssignment == .yes then .acquired k earliest
      else if k.knewAssignment == .disputed then .disputed else .uncertain
    | none => .uncertain
  | .noneThrough claim debtor through verified =>
    if claim == r.review.acquisition.id && debtor == r.review.debtor then .unacquiredThrough through verified
    else .uncertain
  | .unknown => .uncertain
  | .disputed => .disputed

structure SetOffEvidence where
  attribution : TransferKey
  attributedAt : Tick
  current : SetOff.Position
  counterclaimAcquired : Occurrence
  counterclaimAcquisitionCorrectlyBound : Evidence := .unknown
  counterclaimMaturity : Datum Tick := .unknown
  assignedClaimMaturity : Datum Tick := .unknown
  knowledgeBeforeMaturityAtSharedTime : Evidence := .unknown
  maturitiesOrderedAtSharedTime : Evidence := .unknown
  heldCounterclaimAgainstFormer : Evidence := .unknown
  otherSetOffRequirements : Evidence := .unknown
  deriving Repr

def SetOffEvidence.forAttribution (record : SetOffEvidence) (r : DebtorProtection) (f : Transfer)
    (sameTick : Evidence) : SetOffFacts := {
  assignment := f
  current := record.current
  counterclaimAcquired := record.counterclaimAcquired
  counterclaimAcquisitionCorrectlyBound := record.counterclaimAcquisitionCorrectlyBound
  knowledgeAtAcquisition := some (r.knowledgePoint f record.counterclaimAcquired.atTime sameTick)
  firstKnowledge := r.firstKnowledge f
  counterclaimMaturity := record.counterclaimMaturity
  assignedClaimMaturity := record.assignedClaimMaturity
  knowledgeBeforeMaturityAtSharedTime := record.knowledgeBeforeMaturityAtSharedTime
  maturitiesOrderedAtSharedTime := record.maturitiesOrderedAtSharedTime
  heldCounterclaimAgainstFormer := record.heldCounterclaimAgainstFormer
  otherSetOffRequirements := record.otherSetOffRequirements
}

structure DebtorAction where
  transfer : TransferKey
  id : String
  debtor : String
  other : String
  kind : ActKind
  performedOrPending : Occurrence
  legallyAssignedAct : Evidence := .unknown
  occurredAfterTransferAtSharedTime : Evidence := .unknown
  judgment : Option FinalJudgment := none
  filing : Option Filing := none
  deriving Repr

def DebtorAction.forAttribution (act : DebtorAction) (r : DebtorProtection) (f : Transfer)
    (sameTick : Evidence) : Action :=
  ⟨act.transfer,act.id,act.debtor,act.other,act.kind,act.performedOrPending,act.legallyAssignedAct,
    act.occurredAfterTransferAtSharedTime,some (r.knowledgePoint f act.performedOrPending.atTime sameTick),act.judgment,act.filing⟩

def DebtorProtection.setOffProtected (r : DebtorProtection) (record : SetOffEvidence) (sameTick : Evidence) : Guard :=
  .all [r.bound,
    match r.asAttribution with
    | some f =>
      if record.attribution != f.key || record.attributedAt != f.boundary.atTime then
        gap analogySource "Die Aufrechnungslage ist genau dieser Forderungszuordnung und ihrem maßgeblichen Zeitpunkt zugeordnet"
      else (record.forAttribution r f sameTick).protectedRight
    | none => gap analogySource "Der Zeitpunkt der Zuordnung der Forderung ist festgestellt"]

def DebtorProtection.actionProtected (r : DebtorProtection) (act : DebtorAction) (sameTick : Evidence) : Guard :=
  .all [r.bound,
    match r.asAttribution with
    | some f => (act.forAttribution r f sameTick).protectedAgainstAcquirer f
    | none => gap analogySource "Der Zeitpunkt der Zuordnung der Forderung ist festgestellt"]

def DebtorProtection.laterActionProtected (r : DebtorProtection) (later : LaterAct)
    (act : DebtorAction) (sameTick : Evidence) : Guard :=
  .all [r.bound,
    match r.asAttribution with
    | some f => later.protectedAgainstEarlierAcquirer (act.forAttribution r f sameTick) f
    | none => gap analogySource "Der Zeitpunkt der Zuordnung der Forderung ist festgestellt"]

def DebtorProtection.setOffRule (r : DebtorProtection) (facts : SetOffEvidence) (sameTick : Evidence) : Branch String :=
  emit "aufrechnung-ist-der-masse-entsprechend-406-entgegenhaltbar" (r.review.acquisition.id ++ " / " ++ r.review.debtor)
    "Der Schuldner kann die konkret zugeordnete Gegenforderung in entsprechender Anwendung des § 406 zur Aufrechnung gegenüber der Masse verwenden."
    [analogySource,setOffSource] (r.setOffProtected facts sameTick) (some facts.current.atTime)

def DebtorProtection.actionRule (r : DebtorProtection) (act : DebtorAction) (sameTick : Evidence) : Branch String :=
  let outcome := match act.kind with
    | .performance => "Die dem bezeichneten anderen Beteiligten bewirkte Leistung muss die Gesamtgutsseite entsprechend § 407 berücksichtigen."
    | .transaction => "Das konkret zugeordnete Rechtsgeschäft muss die Gesamtgutsseite entsprechend § 407 berücksichtigen."
    | .courtJudgment => "Die Gesamtgutsseite muss das konkret zugeordnete rechtskräftige Urteil entsprechend § 407 gelten lassen."
  let time := if act.kind == .courtJudgment then act.judgment.map (·.finalAt.atTime) else some act.performedOrPending.atTime
  emit "schuldnervorgang-wirkt-entsprechend-407-gegen-masse" (r.review.acquisition.id ++ " / " ++ act.id)
    outcome [analogySource,act.kind.source] (r.actionProtected act sameTick) time

def DebtorProtection.laterActionRule (r : DebtorProtection) (later : LaterAct) (act : DebtorAction) (sameTick : Evidence) : Branch String :=
  let time := if act.kind == .courtJudgment then act.judgment.map (·.finalAt.atTime) else some act.performedOrPending.atTime
  emit "schuldnervorgang-gegen-dritten-wirkt-entsprechend-408-gegen-masse" (r.review.acquisition.id ++ " / " ++ act.id)
    "Die Gesamtgutsseite muss den im konkret zugeordneten späteren Erwerb geschützten Schuldnervorgang entsprechend § 408 gelten lassen."
    [analogySource,later.basis.source,act.kind.source] (r.laterActionProtected later act sameTick) time

inductive SettlementIssue where
  | paymentOfPoolLiabilities
  | divisionOfSurplus
  | formOfPartition
  | specialRuleAfterDivorce
  | calculationDateAfterJudicialTermination
  | liabilityAfterPartition
  | liabilityBetweenSpouses
  deriving BEq, Repr

def SettlementIssue.paragraph : SettlementIssue → Nat
  | .paymentOfPoolLiabilities => 1475
  | .divisionOfSurplus => 1476
  | .formOfPartition => 1477
  | .specialRuleAfterDivorce => 1478
  | .calculationDateAfterJudicialTermination => 1479
  | .liabilityAfterPartition => 1480
  | .liabilityBetweenSpouses => 1481

structure SettlementAgreement where
  id : String
  community : String
  effective : Event
  areas : List SettlementIssue
  legallyOperativeForThisMass : Evidence := .unknown
  coversListedAreasCompletely : Evidence := .unknown
  deriving Repr

def SettlementAgreement.departureFor (r : SettlementAgreement) (c : SettlementContext) (issue : SettlementIssue) : Guard :=
  let source := defaultSource
  if r.community != c.review.agreement.contract.id || r.id.isEmpty then
    gap source "Die konkret geprüfte Vereinbarung ist derselben Gesamtgutsmasse zugeordnet"
  else .all [
    r.effective.byCutoff source "Die Vereinbarung ist zum Bewertungszeitpunkt getroffen und rechtlich wirksam geworden" c.review.reviewedAt,
    fact source "Die betreffenden Beteiligten haben für genau diese ungeteilte Masse eine wirksame abweichende Vereinbarung geschlossen"
      r.legallyOperativeForThisMass,
    if r.areas.contains issue then
      fact source "Die abweichende Vereinbarung erfasst gerade den konkret geprüften Teil der Auseinandersetzung" .yes
    else match r.coversListedAreasCompletely with
    | .yes => fact source "Die vollständig erschlossene abweichende Vereinbarung erfasst gerade diesen Teil der Auseinandersetzung nicht" .no
    | .disputed => fact source "Der Umfang der abweichenden Vereinbarung ist streitig" .disputed
    | _ => gap source "Der Umfang der abweichenden Vereinbarung ist für diesen Teil der Auseinandersetzung geprüft"]

inductive SettlementSubject where
  | poolDebt (id debtor creditor : String)
  | divisionObject (item : String)
  deriving BEq, Repr

def SettlementSubject.label : SettlementSubject → String
  | .poolDebt id _ creditor => id ++ " / " ++ creditor
  | .divisionObject item => item

inductive AgreementFile where
  | identified (agreement : SettlementAgreement) (fileComplete : Evidence)
  | limitedTo (agreement : SettlementAgreement) (subjects : List SettlementSubject) (fileComplete : Evidence)
  | noDeparture (verified : Evidence)
  | unknown | disputed
  deriving Repr

structure SettlementPlan where
  context : SettlementContext
  issue : SettlementIssue
  alternatives : AgreementFile
  deriving Repr

def SettlementPlan.departureFor (r : SettlementPlan) (subject : Option SettlementSubject) : Guard :=
  let source := defaultSource
  let absent := fun verification => match verification with
    | .yes => .bottom
    | .disputed => fact source "Vollständigkeit der konkret zugeordneten Vereinbarungen ist streitig" .disputed
    | _ => gap source "Vollständigkeit der abweichenden Vereinbarungen für diesen Teil der Auseinandersetzung ist geprüft"
  match r.alternatives with
  | .identified agreement complete => .any [agreement.departureFor r.context r.issue,absent complete]
  | .limitedTo agreement subjects complete =>
    let subjectScope := match subject with
      | some selected =>
        if subjects.contains selected then .top else absent complete
      | none => gap source "Die Prüfung einer Teilvereinbarung nennt ihre Wirkung für den konkreten Teilgegenstand"
    .any [.all [agreement.departureFor r.context r.issue,subjectScope],absent complete]
  | .noDeparture verified => absent verified
  | .unknown => gap source "Eine abweichende Vereinbarung für diesen Teil der Auseinandersetzung ist geprüft"
  | .disputed => fact source "Eine abweichende Vereinbarung für diesen Teil der Auseinandersetzung ist streitig" .disputed

def SettlementPlan.departure (r : SettlementPlan) : Guard := r.departureFor none

def SettlementPlan.statutoryFor (r : SettlementPlan) (subject : Option SettlementSubject) : Guard :=
  .all [r.context.settlementObligation,.deny (r.departureFor subject)]

def SettlementPlan.statutoryProcedure (r : SettlementPlan) : Guard := r.statutoryFor none

def SettlementContext.sameMassAt (c d : SettlementContext) (source : String) : Guard := .all [
  .check "Beide Akten betreffen dieselbe Ehe, denselben Vertrag, denselben Beginn und denselben Bewertungszeitpunkt"
    (c.review.marriage == d.review.marriage && c.review.agreement.contract.id == d.review.agreement.contract.id &&
      c.review.agreement.begins.time == d.review.agreement.begins.time && c.review.reviewedAt == d.review.reviewedAt),
  match c.undivided.ended.time,d.undivided.ended.time with
  | some left,some right =>
    if left == right then .top
    else if (c.phase source).established && (d.phase source).established then
      fact source "Für dieselbe Gütergemeinschaft sind verschiedene Beendigungszeitpunkte belegt" .disputed
    else gap source "Beide Akten sind demselben rechtlichen Ende der Gütergemeinschaft zugeordnet"
  | _,_ => gap source "Beide Akten sind demselben rechtlichen Ende der Gütergemeinschaft zugeordnet"]

def SettlementPlan.rulesFor (r : SettlementPlan) (selected : Option SettlementSubject) : List (Branch String) :=
  let subject := r.context.review.agreement.contract.id ++ " / § " ++ toString r.issue.paragraph ++
    (selected.map (fun scope => " / " ++ scope.label)).getD ""
  let time := some r.context.review.reviewedAt
  [emit "gesetzlicher-auseinandersetzungsweg-fuer-diesen-teil" subject
    s!"Für den bezeichneten Teil der Auseinandersetzung ist § {r.issue.paragraph} als gesetzlicher Weg anwendbar."
    [defaultSource] (r.statutoryFor selected) time,
   emit "abweichende-vereinbarung-fuer-diesen-teil-der-auseinandersetzung" subject
    "Die konkret wirksame abweichende Vereinbarung bestimmt diesen Teil der Auseinandersetzung."
    [defaultSource] (.all [r.context.settlementObligation,r.departureFor selected]) time]

def SettlementPlan.rules (r : SettlementPlan) : List (Branch String) := r.rulesFor none

end GermanLegalLean.BGB.CommunityLiquidationAssets
