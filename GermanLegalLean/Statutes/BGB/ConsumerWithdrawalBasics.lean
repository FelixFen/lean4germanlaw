import GermanLegalLean.Statutes.BGB.ConsumerConstructionWithdrawal
import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Obligations
import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.ConsumerWithdrawalBasics

open AvoidanceGrounds (Moment)
open ConsumerContractScope (Contract)
open LeaseNoticeEvidence (Access)
open Obligations (Datum)
open PerformanceBreach (Occurrence)
open WorkContracts (fact gap)

abbrev releaseSource := "bgb.355.1.1.release-from-binding-declarations"
abbrev recipientSource := "bgb.355.1.2.declaration-to-the-business"
abbrev claritySource := "bgb.355.1.3.unambiguous-withdrawal"
abbrev reasonsSource := "bgb.355.1.4.no-reasons-required"
abbrev dispatchSource := "bgb.355.1.5.timely-dispatch"
abbrev durationSource := "bgb.355.2.1.ordinary-fourteen-day-period"
abbrev startSource := "bgb.355.2.2.ordinary-start-at-conclusion"
abbrev returnSource := "bgb.355.3.1.return-received-performance-without-undue-delay"
abbrev returnStartSource := "bgb.355.3.2.return-deadline-start-for-each-party"
abbrev returnDispatchSource := "bgb.355.3.3.consumer-dispatch-of-returned-goods"
abbrev riskSource := "bgb.355.3.4.business-bears-return-transit-risk"

structure Context where
  contract : Contract
  asOf : Tick
  originalDeclaration : Occurrence
  originalDeclarationForThisContract : Evidence := .unknown
  deriving Repr

def Context.contractFacts (c : Context) : ConsumerContractScope.Facts :=
  {contract := c.contract,asOf := c.asOf}

def Context.namedDeclaration (c : Context) : Guard := .all [
  c.contractFacts.base,c.contractFacts.roles,
  .check "Die ursprüngliche Vertragserklärung des Verbrauchers ist bezeichnet" !c.originalDeclaration.name.isEmpty,
  c.originalDeclaration.observed c.asOf "Abgabe der ursprünglichen Vertragserklärung" [releaseSource],
  fact releaseSource "Die ursprüngliche Erklärung des Verbrauchers richtet sich auf genau diesen Vertrag"
    c.originalDeclarationForThisContract,
  if c.contract.concluded == .yes && c.originalDeclaration.atTime > c.contract.atTime then
    fact releaseSource "Die zum Vertragsschluss führende Erklärung und der festgestellte Abschluss sind widersprüchlich datiert"
      .disputed
  else .top]

structure RightFinding where
  contract : String
  consumer : String
  business : String
  citation : String
  reviewedAt : Tick
  grantsRightUnderSection355 : Evidence := .unknown
  deriving Repr

inductive RightBasis where
  | separatelyAssessed (finding : RightFinding)
  | consumerConstruction (construction : ConsumerConstructionContracts.Context)
      (notarial : ConsumerConstructionWithdrawal.NotarialFile)
  deriving Repr

def RightBasis.applies (b : RightBasis) (c : Context) : Guard := .all [
  c.namedDeclaration,
  match b with
  | .separatelyAssessed f =>
    if f.contract != c.contract.id || f.consumer != c.contract.customer || f.business != c.contract.business ||
        f.reviewedAt != c.asOf || f.citation.isEmpty then
      gap releaseSource "Gesetzlicher Widerrufsgrund ist genau dieser Verbrauchererklärung und diesem Vertrag zugeordnet"
    else fact releaseSource ("Das gesetzliche Widerrufsrecht nach § 355 beruht hier auf " ++ f.citation)
      f.grantsRightUnderSection355
  | .consumerConstruction work notarial =>
    if work.contract.id != c.contract.id || work.contract.customer != c.contract.customer ||
        work.contract.business != c.contract.business || work.contract.atTime != c.contract.atTime ||
        work.contract.concluded != c.contract.concluded || work.asOf != c.asOf then
      gap releaseSource "Bauvertrag und Widerruf betreffen denselben Vertrag, dieselben Parteien und Zeitpunkte"
    else ConsumerConstructionWithdrawal.rightAttaches work notarial]

structure DeliveryDispatch where
  declaration : String
  sender : String
  recipient : String
  sent : Occurrence
  deriving Repr

structure Notice where
  contract : String
  sourceDeclaration : String
  made : Occurrence
  consumer : String
  business : String
  clearlyWithdrawsThisDeclaration : Evidence := .unknown
  gaveReasons : Evidence := .unknown
  delivery : Option Access := none
  dispatch : Option DeliveryDispatch := none
  deriving Repr

def Notice.addressed (n : Notice) (c : Context) : Guard := .all [
  c.namedDeclaration,
  .check "Widerruf bezeichnet denselben Verbraucher, Unternehmer, Vertrag und die frühere Erklärung"
    (n.contract == c.contract.id && n.consumer == c.contract.customer &&
      n.business == c.contract.business && n.sourceDeclaration == c.originalDeclaration.name &&
      !n.made.name.isEmpty && n.made.name != c.originalDeclaration.name),
  n.made.observed c.asOf "Abgabe der an den Unternehmer gerichteten Widerrufserklärung" [recipientSource],
  .check "Die Widerrufserklärung folgt auf die ursprüngliche Vertragserklärung"
    (c.originalDeclaration.atTime ≤ n.made.atTime)]

def Notice.statement (n : Notice) (c : Context) : Guard := .all [
  n.addressed c,
  fact claritySource "Die Erklärung bringt den Entschluss zum Widerruf dieses Vertrags eindeutig zum Ausdruck"
    n.clearlyWithdrawsThisDeclaration]

def Notice.received (n : Notice) (c : Context) : Guard × Option Tick :=
  let (access,atTime) := Access.recorded n.delivery n.made.name n.business c.asOf recipientSource
  let stamp : Option Stamp := match n.delivery with
    | some (.assessed f) =>
      if f.declaration == n.made.name && f.addressee == n.business &&
          f.assignmentLegallyEstablished == Evidence.yes && f.stamp.occurred == Evidence.yes then some f.stamp
      else none
    | some (.fromReceipt f) =>
      if f.asOf ≤ c.asOf then f.toStamp? n.made.name n.business else none
    | none => none
  let same := match stamp with
    | some value =>
      if value.madeAt == n.made.atTime then .top
      else fact recipientSource "Abgabe der Widerrufserklärung ist in Erklärung und Zugangsakte widersprüchlich datiert"
        .disputed
    | none => gap recipientSource "Zugangsakte ist mit der Abgabe dieser Erklärung verbunden"
  let qualified := Guard.all [n.addressed c,access,same]
  (qualified,if qualified.established then atTime else none)

private def Notice.dispatchAssigned (n : Notice) (post : DeliveryDispatch) : Bool :=
  post.declaration == n.made.name && post.sender == n.consumer &&
    post.recipient == n.business && !post.sent.name.isEmpty

private def Notice.transportConsistent (n : Notice) (c : Context) (received : Option Tick)
    (source : String) : Guard :=
  match n.dispatch with
  | some post =>
    if n.dispatchAssigned post && post.sent.established == .yes && post.sent.atTime ≤ c.asOf then
      if post.sent.atTime < n.made.atTime ||
          received.any (fun time => time < post.sent.atTime) ||
          (post.sent.name == n.made.name && post.sent.atTime != n.made.atTime) then
        fact source "Belege zu Abgabe, Absendung und Zugang desselben Übermittlungswegs widersprechen sich" .disputed
      else .top
    else .top
  | none => .top

def Notice.sent (n : Notice) (c : Context) : Guard × Option Tick :=
  match n.dispatch with
  | none => (gap dispatchSource "Absendung gerade der Widerrufserklärung ist geprüft",none)
  | some post =>
    if !n.dispatchAssigned post then
      (gap dispatchSource "Absendungsbeleg ist dieser konkreten Übermittlung und beiden Beteiligten zugeordnet",none)
    else
      let qualified := Guard.all [
        n.addressed c,post.sent.observed c.asOf "Absendung an den Unternehmer" [dispatchSource],
        n.transportConsistent c (n.received c).2 dispatchSource]
      (qualified,if qualified.established then some post.sent.atTime else none)

inductive Start where
  | conclusion (conclusion : Moment) (noSpecialStartRule : Evidence)
  | special (day : Moment) (legalBasis : String) (establishedForThisRight : Evidence)
  | unknown | disputed
  deriving Repr

def Start.checked (s : Start) (c : Context) : Guard × Option Moment :=
  let (g,when) := match s with
    | .conclusion instant ordinary =>
      let applies := Guard.all [
        c.contractFacts.closed,
        fact startSource "Der Fristbeginn richtet sich in diesem Fall nach der gesetzlichen Grundregel" ordinary,
        if instant.tick? == some c.contract.atTime then .top
        else fact startSource "Der festgestellte Vertragsschluss und die Kalenderakte sind widersprüchlich datiert" .disputed]
      (applies,some instant)
    | .special instant citation legal =>
      (Guard.all [.check "Einschlägige gesetzliche Sonderregel ist bezeichnet" !citation.isEmpty,
        fact startSource "Gesondert geprüfter gesetzlicher Fristbeginn ist dem Vertrag und dem Widerrufsrecht zugeordnet" legal,
        .check "Der besondere Fristbeginn lässt sich als Kalendertag und Zeitmarke darstellen" instant.tick?.isSome],
        some instant)
    | .unknown => (gap startSource "Der für diesen Widerruf rechtlich maßgebliche Fristbeginn ist geprüft",none)
    | .disputed => (fact startSource "Fristbeginn ist streitig" .disputed,none)
  (g,if g.established then when else none)

inductive CalendarRule where
  | ordinaryEnd (checked : Evidence)
  | postponed (lastDay : Deadlines.Date) (legallyEstablished : Evidence)
  | unknown | disputed
  deriving Repr

inductive Period where
  | fourteenDays (start : Start) (calendar : CalendarRule) (appliesToThisRight : Evidence)
  | separatelyAssessed (citation : String) (lastInclusive : Tick) (legallyEstablished : Evidence)
  | unknown | disputed
  deriving Repr

structure Deadline where
  contract : String
  interpretation : Period
  deriving Repr

private def ordinaryLastDay (start : Moment) : Option Deadlines.Date :=
  match Deadlines.periodEnd start.day .event (.days 14) with
  | .ok finished => some finished.lastDay
  | .error _ => none

private def lastTick (lastDay : Deadlines.Date) : Option Tick :=
  (⟨lastDay,86399⟩ : Moment).tick?

private def asOpenDeadline (candidate : Guard) : Guard :=
  if candidate.established false then
    .any [candidate,gap durationSource "Anstelle der ausgeschlossenen Frist ist die tatsächlich einschlägige Widerrufsfrist noch zu bestimmen"]
  else candidate

def Deadline.bound (f : Deadline) (c : Context) : Guard × Option Tick :=
  if f.contract != c.contract.id then
    (gap durationSource "Die Fristakte muss genau den bezeichneten Vertrag betreffen",none)
  else
  let (basis,latest) := match f.interpretation with
    | .fourteenDays start calendar applies =>
      let (startGuard,first) := start.checked c
      let ordinary := first.bind ordinaryLastDay
      let (calendarGuard,last) := match ordinary,calendar with
        | some day,.ordinaryEnd approved =>
          (fact durationSource "Vierzehn-Tages-Frist endet am zuvor rechtlich geprüften gewöhnlichen Kalendertag" approved,some day)
        | some day,.postponed actual approved =>
          if approved == Evidence.yes && !(⟨day,0⟩ : Moment).noLaterThan ⟨actual,0⟩ then
            (fact durationSource "Die als Verschiebung festgestellte Frist endet vor dem belegten gewöhnlichen letzten Tag"
              .disputed,none)
          else (
            fact durationSource "Ein abweichender letzter Tag ist für diesen Vertrag und Erklärungsort rechtlich geprüft"
              approved,some actual)
        | _,.disputed => (fact durationSource "Kalenderberechnung der Widerrufsfrist ist streitig" .disputed,none)
        | _,_ => (gap durationSource "Letzter einschlägiger Kalendertag der Vierzehn-Tages-Frist",none)
      (Guard.all [startGuard,calendarGuard,
        fact durationSource "Die gesetzliche Vierzehn-Tages-Frist ist für den konkreten Widerruf einschlägig" applies],
        last.bind lastTick)
    | .separatelyAssessed citation last legal =>
      (Guard.all [
        .check "Gesetzliche Sondervorschrift zur Dauer oder Höchstgrenze ist bezeichnet" !citation.isEmpty,
        fact durationSource "Der abweichende letzte rechtlich zulässige Zeitpunkt ist gesondert festgestellt" legal],some last)
    | .unknown => (gap durationSource "Einschlägige Widerrufsfrist ist geprüft",none)
    | .disputed => (fact durationSource "Widerrufsfrist ist streitig" .disputed,none)
  let result := Guard.all [asOpenDeadline basis,
    if latest.isSome then .top else gap durationSource "Der Fristablauf ist in Zeitmarken darstellbar"]
  (result,if result.established then latest else none)

def Deadline.timely (f : Deadline) (c : Context) (atTime : Tick) : Guard :=
  let exact := f.bound c
  let byExact := .all [exact.1,match exact.2 with
    | some last => .check "Zeitpunkt liegt spätestens am rechtlich bestimmten Fristende" (atTime ≤ last)
    | none => gap durationSource "Letzter rechtlich zulässiger Zeitpunkt für diesen Widerruf"]
  let byOrdinaryMinimum := match f.interpretation with
    | .fourteenDays start calendar applies =>
      let needsEnd := match calendar with
        | .unknown | .ordinaryEnd .unknown | .ordinaryEnd .no
        | .postponed _ .unknown | .postponed _ .no => true
        | _ => false
      if !needsEnd || f.contract != c.contract.id then .bottom else
      let (checked,first) := start.checked c
      match (first.bind ordinaryLastDay).bind lastTick with
      | some last => .all [checked,
          fact durationSource "Die Vierzehn-Tages-Frist ist für dieses Widerrufsrecht einschlägig" applies,
          .check "Zeitpunkt liegt innerhalb der gewöhnlichen Frist unabhängig von einer möglichen Verlängerung"
            (atTime ≤ last)]
      | none => .bottom
    | _ => .bottom
  .any [byExact,byOrdinaryMinimum]

private def dispatchedBy (sent : Guard × Option Tick) (f : Deadline) (c : Context) : Guard :=
  .all [sent.1,match sent.2 with
    | some when => f.timely c when
    | none => gap dispatchSource "Zeitpunkt der konkreten Absendung ist bestimmt"]

def Notice.timelyDispatch (n : Notice) (c : Context) (right : RightBasis) (f : Deadline) : Guard :=
  .all [right.applies c,n.statement c,dispatchedBy (n.sent c) f c]

def Notice.relief (n : Notice) (c : Context) (right : RightBasis) (f : Deadline) : Guard :=
  let received := n.received c
  let direct := match received.2 with
    | some when => f.timely c when
    | none => gap releaseSource "Zugang ist zeitlich bestimmt"
  .all [right.applies c,n.statement c,received.1,n.transportConsistent c received.2 releaseSource,
    .any [direct,dispatchedBy (n.sent c) f c]]

def Notice.withoutReasons (n : Notice) (c : Context) (right : RightBasis) (f : Deadline) : Guard := .all [
  n.relief c right f,
  .deny (fact reasonsSource "Der Verbraucher hat eine Begründung mitgeteilt" n.gaveReasons)]

inductive Returner where
  | consumer | business
  deriving Repr, BEq

def Returner.parties (p : Returner) (c : Context) : String × String :=
  match p with
  | .consumer => (c.contract.customer,c.contract.business)
  | .business => (c.contract.business,c.contract.customer)

structure PerformanceReceipt where
  contract : String
  item : String
  receiver : String
  giver : String
  arrival : Occurrence
  performanceUnderThisContract : Evidence := .unknown
  isGoods : Evidence := .unknown
  deriving Repr

def PerformanceReceipt.bound (p : PerformanceReceipt) (c : Context) (side : Returner) : Guard := .all [
  .check "Der konkret empfangene Leistungsgegenstand und beide Vertragsbeteiligten sind bezeichnet"
    (p.contract == c.contract.id && !p.item.isEmpty && !p.arrival.name.isEmpty &&
      (p.receiver,p.giver) == side.parties c),
  p.arrival.observed c.asOf "Empfang der bezeichneten Leistung" [returnSource],
  fact returnSource "Die Partei hat die Leistung für diesen Vertrag tatsächlich erhalten" p.performanceUnderThisContract]

private def occurrenceCoherence (a b : Occurrence) (asOf : Tick) (source label : String) : Guard :=
  if a.established == .yes && b.established == .yes && a.atTime ≤ asOf && b.atTime ≤ asOf &&
      !a.name.isEmpty && a.name == b.name && a.atTime != b.atTime then fact source label .disputed
  else .top

private def Notice.coherentOccurrence (n : Notice) (c : Context) (event : Occurrence)
    (source : String) : Guard := .all [
  occurrenceCoherence event c.originalDeclaration c.asOf source
    "Dasselbe bezeichnete Ereignis hat in Leistungsakte und ursprünglicher Vertragserklärung verschiedene Zeitpunkte",
  occurrenceCoherence event n.made c.asOf source
    "Dasselbe bezeichnete Ereignis hat in Leistungsakte und Widerrufserklärung verschiedene Zeitpunkte",
  match n.dispatch with
  | some post =>
    if n.dispatchAssigned post then occurrenceCoherence event post.sent c.asOf source
      "Dasselbe bezeichnete Ereignis hat in Leistungsakte und Absendungsakte verschiedene Zeitpunkte"
    else .top
  | none => .top]

def PerformanceReceipt.returnWithoutUndueDelay (p : PerformanceReceipt) (c : Context) (side : Returner)
    (n : Notice) (right : RightBasis) (f : Deadline) : Guard := .all [
  n.relief c right f,p.bound c side,n.coherentOccurrence c p.arrival returnSource]

structure ReturnDeadline where
  contract : String
  side : Returner
  statutoryCitation : String
  appliesToThisReturn : Evidence := .unknown
  recordedStart : Option Tick := none
  lastInclusive : Option Tick := none
  lastCalculatedForStart : Evidence := .unknown
  deriving Repr

def ReturnDeadline.starts (w : ReturnDeadline) (c : Context) (n : Notice) (right : RightBasis)
    (f : Deadline) : Guard × Option Tick :=
  let trigger := match w.side with
    | .consumer => some n.made.atTime
    | .business => (n.received c).2
  let g := Guard.all [
    n.relief c right f,
    .check "Rückgewährakte betrifft denselben Vertrag und eine bezeichnete gesetzliche Höchstfrist"
      (w.contract == c.contract.id && !w.statutoryCitation.isEmpty),
    fact returnStartSource "Das Gesetz bestimmt im konkreten Fall eine Höchstfrist für diese Rückgewähr"
      w.appliesToThisReturn]
  (g,if g.established then trigger else none)

structure GoodsReturn where
  contract : String
  item : String
  consumer : String
  business : String
  sent : Occurrence
  dispatchReturnsThisItem : Evidence := .unknown
  deriving Repr

def GoodsReturn.meetsDeadlineByDispatch (r : GoodsReturn) (p : PerformanceReceipt) (w : ReturnDeadline)
    (c : Context) (n : Notice) (right : RightBasis) (f : Deadline) : Guard :=
  let (legal,start) := w.starts c n right f
  .all [
    p.returnWithoutUndueDelay c .consumer n right f,
    fact returnDispatchSource "Die empfangene und zurückzugewährende Leistung ist eine Ware" p.isGoods,
    legal,
    .check "Der Versand betrifft dieselbe Ware, die Beteiligten und eine Rückgewährfrist des Verbrauchers"
      (r.contract == c.contract.id && r.item == p.item && r.consumer == c.contract.customer &&
        r.business == c.contract.business && w.side == .consumer && !r.sent.name.isEmpty),
    r.sent.observed c.asOf "Absendung der Ware an den Unternehmer" [returnDispatchSource],
    n.coherentOccurrence c r.sent returnDispatchSource,
    (let coherent := occurrenceCoherence p.arrival r.sent c.asOf returnDispatchSource
      "Empfang und Rücksendung sind unter derselben Ereigniskennung widersprüchlich datiert"
     if coherent.established then
       .check "Die Rücksendung liegt beim oder nach Empfang der Ware" (p.arrival.atTime ≤ r.sent.atTime)
     else coherent),
    fact returnDispatchSource "Die tatsächliche Absendung ist die Rücksendung genau dieser Ware"
      r.dispatchReturnsThisItem,
    fact returnDispatchSource "Letzter zulässiger Rücksendetermin ist für den rechtlichen Fristbeginn berechnet"
      w.lastCalculatedForStart,
    match start,w.recordedStart,w.lastInclusive with
    | some actual,some supplied,some last =>
      if actual != supplied then
        fact returnStartSource "Die Fristakte und der Beginn der Rückgewährfrist sind widersprüchlich datiert" .disputed
      else .all [.check "Gesetzliche Höchstfrist endet beim oder nach ihrem Beginn" (actual ≤ last),
        .check "Ware spätestens beim Ende der Höchstfrist abgesandt" (r.sent.atTime ≤ last)]
    | _,_,_ => gap returnDispatchSource "Gesetzlicher Beginn und Ende der konkreten Rückgewährfrist"]

def PerformanceReceipt.businessBearsReturnRisk (p : PerformanceReceipt) (c : Context) (n : Notice)
    (right : RightBasis) (f : Deadline) : Guard := .all [
  p.returnWithoutUndueDelay c .consumer n right f,
  fact riskSource "Die empfangene und zurückzugewährende Leistung ist eine Ware" p.isGoods]

end GermanLegalLean.BGB.ConsumerWithdrawalBasics
