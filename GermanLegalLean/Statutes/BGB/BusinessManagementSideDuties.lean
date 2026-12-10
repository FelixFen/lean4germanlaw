import GermanLegalLean.Statutes.BGB.BusinessManagementWithoutMandate
import GermanLegalLean.Statutes.BGB.MandateExpenses

namespace GermanLegalLean.BGB.BusinessManagementSideDuties

open BusinessManagementWithoutMandate
open PerformanceBreach (Occurrence)
open PaidBusinessManagement (fact gap chronology)
open Obligations (Datum)

abbrev noticeSource := "bgb.681.0.1.notifying-takeover-as-soon-as-feasible"
abbrev waitingSource := "bgb.681.0.1.wait-for-principals-decision-unless-delay-endangers"
abbrev informationSource := "bgb.681.0.2.apply-mandate-information-and-accounting-correspondingly"
abbrev surrenderSource := "bgb.681.0.2.apply-mandate-surrender-of-assets-correspondingly"
abbrev interestSource := "bgb.681.0.2.apply-mandate-interest-on-money-used-for-oneself-correspondingly"

/-- Messages are factual events. The assessment of receipt by the actual principal includes
    any independently established representative or other receiving authority. -/
structure Message where
  ref : Ref
  contentId : String
  sender : String
  addressed : String
  forParty : String
  received : Occurrence
  legallyAttributableToParty : Evidence := .unknown
  actualContentMatches : Evidence := .unknown
  deriving Repr

def Message.bound (a : Message) (m : Management) (senderParty target expected source : String) : Guard := .all [
  .check "Beleg betrifft genau das Geschäft, die erklärende Person, den rechtlichen Adressaten und den Inhalt der Mitteilung"
    (a.ref == m.ref && a.sender == senderParty && a.forParty == target && a.contentId == expected &&
      !a.addressed.isEmpty && !expected.isEmpty),
  ({ref := a.ref,event := a.received} : Point).bound m.ref m.asOf source "Mitteilung ist der tatsächlich bestimmten Person zugegangen",
  fact source "Zugang beim bezeichneten Adressaten wirkt rechtlich für den konkret betroffenen Empfänger" a.legallyAttributableToParty,
  fact source "Belegte Mitteilung betrifft inhaltlich genau die konkret bezeichnete Geschäftsführung" a.actualContentMatches]

structure NoticeOpportunity where
  ref : Ref
  earliestFeasible : Occurrence
  canReasonablyGiveNoticeAtThisPoint : Evidence := .unknown
  belongsAfterTakeoverAtSharedMark : Evidence := .unknown
  deriving Repr

def NoticeOpportunity.owed (f : NoticeOpportunity) (m : Management) (r : Route) : Guard := .all [
  r.applies m .ancillary681 noticeSource,
  ({ref := f.ref,event := f.earliestFeasible} : Point).bound m.ref m.asOf noticeSource "Konkreter Zeitpunkt der tunlichen Anzeige der Geschäftsübernahme",
  chronology noticeSource [m.undertook,f.earliestFeasible],
  earlierOrSame noticeSource "Tunliche Anzeige ist der konkret übernommenen Geschäftsführung zeitlich zugeordnet"
    m.undertook f.earliestFeasible f.belongsAfterTakeoverAtSharedMark,
  fact noticeSource "Zu genau diesem Zeitpunkt ist die Anzeige der Übernahme für den Geschäftsführer unter diesen Umständen tunlich"
    f.canReasonablyGiveNoticeAtThisPoint]

def NoticeOpportunity.fulfilled (f : NoticeOpportunity) (m : Management) (r : Route) (notice : Message)
    (promptAfterFeasibility fromTakeoverAtSharedMark : Evidence) : Guard :=
  let protectsEarliest := f.owed m r
  let legallyReached := notice.bound m m.ref.manager m.ref.principal m.ref.operation noticeSource
  if protectsEarliest.established && legallyReached.established && notice.received.atTime < f.earliestFeasible.atTime then
    fact noticeSource "Ein rechtlich belegter früherer Zugang widerspricht dem behaupteten frühestmöglichen Anzeigezeitpunkt" .disputed
  else .all [protectsEarliest,legallyReached,
    chronology noticeSource [m.undertook,f.earliestFeasible,notice.received],
    earlierOrSame noticeSource "Der tatsächliche Zugang der Anzeige betrifft die bereits konkret übernommene Geschäftsführung"
      m.undertook notice.received fromTakeoverAtSharedMark,
    fact noticeSource "Unter diesen Umständen wurde die Übernahme angezeigt, sobald dies tunlich war" promptAfterFeasibility]

structure Waiting where
  ref : Ref
  continuationId : String
  decisionPhase : Occurrence
  noDangerFromDelayForThisStep : Evidence := .unknown
  afterTakeoverAtSharedMark : Evidence := .unknown
  deriving Repr

def Waiting.owed (w : Waiting) (m : Management) (r : Route) : Guard := .all [
  r.applies m .ancillary681 waitingSource,
  .check "Die zurückzustellende Weiterführung der Geschäftsangelegenheit ist bezeichnet" !w.continuationId.isEmpty,
  ({ref := w.ref,event := w.decisionPhase} : Point).bound m.ref m.asOf waitingSource "Über weitere Geschäftsführung war in der bezeichneten Phase zu entscheiden",
  chronology waitingSource [m.undertook,w.decisionPhase],
  earlierOrSame waitingSource "Das Abwarten betrifft eine Entscheidung in der konkret übernommenen Geschäftsführung"
    m.undertook w.decisionPhase w.afterTakeoverAtSharedMark,
  fact waitingSource "Beim Aufschub der genau vorgesehenen Maßnahme bis zur Entscheidung besteht keine Gefahr" w.noDangerFromDelayForThisStep]

inductive ContinuationReview where
  | actual (next : Point) (decision : Message) (decisionBeforeActionAtSameMark : Evidence)
  | notYetContinued (noRelevantContinuationThroughAssessment : Evidence)
  | unknown | disputed
  deriving Repr

def Waiting.fulfilled (w : Waiting) (m : Management) (r : Route) (a : ContinuationReview) : Guard := .all [
  w.owed m r,
  match a with
  | .actual next decision shared => .all [
    next.bound m.ref m.asOf waitingSource "Die konkret überprüfte Fortführung ist tatsächlich belegt",
    .check "Fortführung betrifft gerade die aufzuschiebende Maßnahme" (next.event.name == w.continuationId),
    decision.bound m m.ref.principal m.ref.manager w.continuationId waitingSource,
    chronology waitingSource [m.undertook,w.decisionPhase,next.event,decision.received],
    .check "Die Fortführung liegt in oder nach der tatsächlich bestätigten Entscheidungsphase"
      (w.decisionPhase.atTime ≤ next.event.atTime),
    PaidBusinessManagement.ordered waitingSource "Die nachweisliche Entschließung des richtigen Geschäftsherrn ging der konkreten Fortführung voraus"
      decision.received next.event shared]
  | .notYetContinued closed => fact waitingSource "Bis zum Bewertungszeitpunkt wurde keine der konkret aufzuschiebenden Maßnahmen begonnen" closed
  | .unknown => gap waitingSource "Entschließung und tatsächliche Fortführung, gegebenenfalls vollständiger Stand der noch nicht fortgeführten Maßnahmen"
  | .disputed => fact waitingSource "Warten auf die Entscheidung des Geschäftsherrn ist streitig" .disputed]

inductive InformationGround where
  | neededUpdate (neededForThisBusiness : Evidence)
  | statusDemand (request : Message)
  | completed (completion : Point) (completionAfterTakeoverAtSameMark : Evidence)
  | unknown | disputed
  deriving Repr

structure Information where
  ref : Ref
  topic : String
  ground : InformationGround
  deriving Repr

def Information.owed (i : Information) (m : Management) (r : Route) : Guard := .all [
  r.applies m .ancillary681 informationSource,
  .check "Nachricht, Auskunft oder Rechenschaft betrifft genau die bezeichnete Geschäftsführung" (i.ref == m.ref && !i.topic.isEmpty),
  match i.ground with
  | .neededUpdate needed => fact MandatePerformance.updateSource "Konkrete für diese Geschäftsführung erforderliche Nachricht an den tatsächlichen Geschäftsherrn" needed
  | .statusDemand request => .all [
    request.bound m m.ref.principal m.ref.manager i.topic MandatePerformance.statusSource,
    chronology informationSource [m.undertook,request.received],
    .check "Auskunftsverlangen betrifft den bereits begonnenen Vorgang" (m.undertook.atTime ≤ request.received.atTime)]
  | .completed completion shared => .all [
    completion.bound m.ref m.asOf MandatePerformance.accountSource "Erledigung der konkreten Geschäftsführung als Auslöser der Rechenschaft",
    chronology informationSource [m.undertook,completion.event],
    earlierOrSame informationSource "Die Erledigung gehört zur konkret übernommenen Geschäftsführung" m.undertook completion.event shared]
  | .unknown => gap informationSource "Erforderlichkeit der Nachricht, tatsächliches Auskunftsverlangen oder nachgewiesener Abschluss"
  | .disputed => fact informationSource "Grund der konkreten Informationspflicht ist streitig" .disputed]

def Information.fulfilled (i : Information) (m : Management) (r : Route) (reply : Message) (afterTriggerAtSharedMark : Evidence) : Guard :=
  let origin := match i.ground with
    | .statusDemand request => request.received
    | .completed completion _ => completion.event
    | _ => m.undertook
  .all [i.owed m r,reply.bound m m.ref.manager m.ref.principal i.topic informationSource,
    chronology informationSource [m.undertook,origin,reply.received],
    earlierOrSame informationSource "Die tatsächliche Auskunft wurde nach Eintritt ihres konkreten Grunds gegeben"
      origin reply.received afterTriggerAtSharedMark]

inductive AssetOrigin where
  | receivedForExecution (assignedToThisActualManagement : Evidence)
  | acquiredFromManagement (causallyFromPreciselyThisManagement : Evidence)
  | unrelated (verified : Evidence)
  | unknown | disputed
  deriving Repr

structure AssetReceipt where
  obtained : Point
  asset : String
  recipient : String
  origin : AssetOrigin
  afterTakeoverAtSharedMark : Evidence := .unknown
  deriving Repr

def AssetReceipt.owed (a : AssetReceipt) (m : Management) (r : Route) : Guard := .all [
  r.applies m .ancillary681 surrenderSource,
  .check "Der Gegenstand ist konkret bezeichnet und dem Geschäftsführer tatsächlich zugeflossen" (!a.asset.isEmpty && a.recipient == m.ref.manager),
  a.obtained.bound m.ref m.asOf surrenderSource "Geschäftsführer erhielt oder erwarb diesen konkreten Gegenstand",
  chronology surrenderSource [m.undertook,a.obtained.event],
  match a.origin with
  | .receivedForExecution assigned => fact MandatePerformance.entrustedSource
      "Der tatsächlich erhaltene Gegenstand ist zur Ausführung genau dieser Geschäftsführung bestimmt" assigned
  | .acquiredFromManagement assigned => .all [
    earlierOrSame surrenderSource "Gegenstand wurde durch die bereits begonnene oder gleichzeitig übernommene konkrete Geschäftsführung erworben"
      m.undertook a.obtained.event a.afterTakeoverAtSharedMark,
    fact MandatePerformance.acquiredSource "Geschäftsführer hat genau den bezeichneten Gegenstand aus dieser Geschäftsführung erlangt" assigned]
  | .unrelated known =>
    if known == .yes then .deny (fact surrenderSource "Gegenstand steht feststehend in keinem Zusammenhang mit dieser Geschäftsführung" known)
    else if known == .disputed then fact surrenderSource "Geschäftsbezogene Herkunft des Gegenstands streitig" known
    else gap surrenderSource "Geschäftsbezogene Zuordnung des konkret empfangenen Gegenstands"
  | .unknown => gap surrenderSource "Empfang zur Ausführung oder Erwerb aus der konkreten Geschäftsführung"
  | .disputed => fact surrenderSource "Geschäftsbezogene Herkunft dieses Gegenstands ist streitig" .disputed]

structure AssetReturn where
  handover : Point
  asset : String
  recipient : String
  fulfillsReturnOfThisPreciseItem : Evidence := .unknown
  afterReceiptAtSharedMark : Evidence := .unknown
  deriving Repr

def AssetReturn.fulfilled (r : AssetReturn) (m : Management) (route : Route) (item : AssetReceipt) : Guard := .all [
  item.owed m route,
  .check "Übergabe betrifft genau die geschuldete Sache und den tatsächlichen Geschäftsherrn"
    (r.asset == item.asset && r.recipient == m.ref.principal),
  r.handover.bound m.ref m.asOf surrenderSource "Der konkrete Gegenstand wurde tatsächlich herausgegeben",
  chronology surrenderSource [m.undertook,item.obtained.event,r.handover.event],
  PaidBusinessManagement.ordered surrenderSource "Herausgabe folgt dem tatsächlichen Empfang oder Erwerb"
    item.obtained.event r.handover.event r.afterReceiptAtSharedMark,
  fact surrenderSource "Konkrete Übergabe erfüllt die Herausgabepflicht gegenüber dem tatsächlichen Geschäftsherrn" r.fulfillsReturnOfThisPreciseItem]

structure OwnUse where
  previouslyReceived : AssetReceipt
  use : Point
  portion : String
  assetFromWhichTheMoneyWasUsed : String
  ownUser : String
  cents : Datum Nat
  thisPortionQualifiesAsMoney : Evidence := .unknown
  concretelyUsedForOneself : Evidence := .unknown
  dutyToSurrenderExistingAtUse : Evidence := .unknown
  dutyToUseForPrincipalExistingAtUse : Evidence := .unknown
  afterReceiptAtSharedMark : Evidence := .unknown
  afterTakeoverAtSharedMark : Evidence := .unknown
  usedPortionWasPartOfThisExactMoney : Evidence := .unknown
  deriving Repr

def OwnUse.interestOwed (u : OwnUse) (m : Management) (r : Route) : Guard := .all [
  u.previouslyReceived.owed m r,
  .check "Verwendung ist dem konkret erhaltenen Geldanteil und diesem Geschäftsführer zugeordnet"
    (!u.portion.isEmpty && u.ownUser == m.ref.manager && u.assetFromWhichTheMoneyWasUsed == u.previouslyReceived.asset),
  u.use.bound m.ref m.asOf interestSource "Eine tatsächliche Verwendung des exakt identifizierten Geldes ist belegt",
  chronology interestSource [m.undertook,u.previouslyReceived.obtained.event,u.use.event],
  earlierOrSame interestSource "Verwendung gehört zeitlich in die konkret übernommene Geschäftsführung"
    m.undertook u.use.event u.afterTakeoverAtSharedMark,
  PaidBusinessManagement.ordered interestSource "Das zur Geschäftsführung gehörende Geld war bereits erhalten"
    u.previouslyReceived.obtained.event u.use.event u.afterReceiptAtSharedMark,
  fact interestSource "Bezeichneter Vermögenswert ist Geld" u.thisPortionQualifiesAsMoney,
  fact interestSource "Verwendeter, gegebenenfalls nur teilweiser Geldbetrag gehört genau zu diesem tatsächlich empfangenen Geld"
    u.usedPortionWasPartOfThisExactMoney,
  fact interestSource "Der Geschäftsführer verwendete den konkret erfassten Geldanteil für sich selbst" u.concretelyUsedForOneself,
  .any [fact interestSource "Genau dieses Geld war bei Verwendung an den Geschäftsherrn herauszugeben" u.dutyToSurrenderExistingAtUse,
    fact interestSource "Genau dieses Geld war bei Verwendung für den Geschäftsherrn zu verwenden" u.dutyToUseForPrincipalExistingAtUse],
  (match u.cents with
  | .found 0 => fact interestSource "Feststehender verwendeter Betrag ist Null und trägt keine Geldnutzung" .no
  | .disputed => fact interestSource "Umfang der eigenen Geldverwendung streitig" .disputed
  | _ => .top)]

def OwnUse.interestStart (u : OwnUse) (m : Management) (r : Route) : Option Tick :=
  if (u.interestOwed m r).established then some u.use.event.atTime else none

def OwnUse.withInterestBase (u : OwnUse) (m : Management) (r : Route) (next : Nat → Guard) : Guard := .all [
  u.interestOwed m r,u.cents.checked "Tatsächlich für sich verwendeter Geldanteil in Euro-Cent" [interestSource] next]

inductive RestrictedGround where
  | tort (statutoryBasis : String) (independentlyEstablishedForThisEvent : Evidence)
  | enrichment (statutoryBasis : String) (independentlyEstablishedForThisEvent : Evidence)
  | other | unknown | disputed
  deriving Repr

def CapacityAt.onlyTortOrEnrichment (a : CapacityAt) (m : Management) (r : Route) (act : Point)
    (afterTakeoverAtSharedMark : Evidence) : Guard := .all [
  r.applies m .restricted682 incapacitySource,
  act.bound m.ref m.asOf incapacitySource "Beurteilte Verantwortung betrifft eine konkret belegte Geschäftsführungshandlung",
  chronology incapacitySource [m.undertook,act.event],
  earlierOrSame incapacitySource "Geschäftsfähigkeit wird für die konkret relevante Handlung derselben Geschäftsführung beurteilt"
    m.undertook act.event afterTakeoverAtSharedMark,
  a.restricted m act.event incapacitySource]

def CapacityAt.responsibleOnRestrictedGround (a : CapacityAt) (m : Management) (r : Route) (act : Point)
    (afterTakeoverAtSharedMark : Evidence) (basis : RestrictedGround) : Guard := .all [
  CapacityAt.onlyTortOrEnrichment a m r act afterTakeoverAtSharedMark,
  match basis with
  | .tort underlying established => .all [.check "Gesonderte deliktische Rechtsgrundlage ist bezeichnet" !underlying.isEmpty,
    fact incapacitySource "Eigener deliktischer Tatbestand einschließlich individueller Verantwortlichkeit ist unabhängig für die konkrete Handlung erfüllt" established]
  | .enrichment underlying established => .all [.check "Gesonderte bereicherungsrechtliche Rechtsgrundlage ist bezeichnet" !underlying.isEmpty,
    fact incapacitySource "Eigener Bereicherungstatbestand ist unabhängig für die konkrete Handlung und ihren Vorteil erfüllt" established]
  | .other => .check "Die geltend gemachte Verantwortlichkeit ist weder deliktisch noch bereicherungsrechtlich" false
  | .unknown => gap incapacitySource "Eigenständiges Vorliegen deliktischer oder bereicherungsrechtlicher Verantwortlichkeit"
  | .disputed => fact incapacitySource "Zulässige eigenständige Grundlage der Verantwortlichkeit ist streitig" .disputed]

end GermanLegalLean.BGB.BusinessManagementSideDuties
