import GermanLegalLean.Statutes.BGB.PostDivorceCare

namespace GermanLegalLean.BGB.PostDivorcePast

open FamilySupport
open PostDivorceCare (ClaimKey Review)
open KinshipAndParentage (Event)

abbrev specialSource := "bgb.1585b.1.1.past-maintenance-for-irregular-exceptionally-high-special-need"
abbrev specialLimitSource := "bgb.1585b.1.1.special-needs-one-year-and-earlier-default-or-pendency"
abbrev disclosureSource := "bgb.1585b.2.1.past-maintenance-from-the-bound-financial-disclosure-request"
abbrev defaultSource := "bgb.1585b.2.1.past-maintenance-from-legally-effective-default"
abbrev pendingSource := "bgb.1585b.2.1.past-maintenance-from-pendency-of-the-same-claim"
abbrev monthSource := "bgb.1585b.2.1.reach-to-first-of-trigger-month-if-underlying-entitlement-existed"
abbrev longPastSource := "bgb.1585b.3.1.more-than-one-year-before-pendency-requires-intentional-evasion"

inductive TriggerKind where
  | disclosure | default | pendency
  deriving BEq, Repr

def TriggerKind.source : TriggerKind → String
  | .disclosure => disclosureSource
  | .default => defaultSource
  | .pendency => pendingSource

def TriggerKind.code : TriggerKind → String
  | .disclosure => "disclosure"
  | .default => "default"
  | .pendency => "pendency"

def TriggerKind.description : TriggerKind → String
  | .disclosure => "Auskunftsaufforderung zu Einkommen und Vermögen zur Geltendmachung dieses Unterhalts"
  | .default => "Rechtlich eingetretener Verzug mit diesem Unterhalt"
  | .pendency => "Rechtshängigkeit gerade dieses Unterhaltsanspruchs"

structure TriggerMonth where
  begins : Tick
  nextBegins : Tick
  datesLegallyDetermined : Evidence := .unknown
  entitlementExistedInPrincipleAtMonthStart : Evidence := .unknown
  deriving Repr

structure Trigger where
  key : ClaimKey
  reference : String
  kind : TriggerKind
  effective : Event
  legallyQualifiesForThisClaim : Evidence := .unknown
  month : Option TriggerMonth := none
  deriving Repr

def Trigger.qualifies (a : Trigger) (r : Review) : Guard :=
  let source := a.kind.source
  if a.key != r.key || a.reference.isEmpty then
    gap source "Verzugs-, Prozess- oder Auskunftsakte betrifft genau diesen Unterhalt und beide Beteiligte"
  else .all [a.effective.byCutoff source a.kind.description r.divorce.examinedAt,
    fact source "Die konkrete Maßnahme hat die gesetzlich vorausgesetzte Wirkung für diesen Anspruch"
      a.legallyQualifiesForThisClaim]

def Trigger.fromEvent (a : Trigger) (r : Review) : Guard := .all [a.qualifies r,
  match a.effective.time with
  | some date => .check "Der historisch begehrte Unterhalt fällt nicht vor das gesetzlich relevante Ereignis" (date ≤ r.claimedAt)
  | none => gap a.kind.source "Der Eintritt des konkret maßgeblichen Ereignisses ist zeitlich bestimmt"]

def Trigger.fromMonth (a : Trigger) (r : Review) : Guard := .all [a.qualifies r,
  match a.effective.time,a.month with
  | some date,some m => .all [
    fact monthSource "Die rechtlich zutreffenden Grenzen des Kalendermonats dieses Ereignisses stehen fest"
      (if m.datesLegallyDetermined == .no then .unknown else m.datesLegallyDetermined),
    (if m.datesLegallyDetermined != .yes then .top
     else if m.begins ≤ date && date < m.nextBegins then .top
     else fact monthSource "Das zugeordnete Ereignis fällt nach den bestätigten Grenzen in einen anderen Kalendermonat" .disputed),
    fact monthSource "Der Unterhaltsanspruch bestand dem Grunde nach schon am Ersten des Ereignismonats"
      m.entitlementExistedInPrincipleAtMonthStart,
    (if m.datesLegallyDetermined == .yes then
      .check "Der historische Unterhaltszeitpunkt liegt innerhalb des Ereignismonats und vor dem Ereignis"
        (m.begins ≤ r.claimedAt && r.claimedAt < date)
     else .top)]
  | some date,none =>
    if date ≤ r.claimedAt then .check "Eine Rückanknüpfung vor das Ereignis wird hier gesondert geprüft" false
    else gap monthSource "Der Erste dieses Ereignismonats und der dort bereits bestehende Anspruchsgrund sind geklärt"
  | _,_ => gap monthSource "Das qualifizierte Ereignis ist einem rechtlich bestimmten Kalendermonat zugeordnet"]

private def opposing (a b : Evidence) : Bool :=
  (a == .yes && b == .no) || (a == .no && b == .yes)

def Trigger.contradictsEvent (a b : Trigger) : Bool :=
  opposing a.effective.occurred b.effective.occurred ||
  opposing a.legallyQualifiesForThisClaim b.legallyQualifiesForThisClaim ||
  (a.effective.occurred == .yes && b.effective.occurred == .yes &&
    (match a.effective.time,b.effective.time with
     | some first,some second => first != second
     | _,_ => false))

def Trigger.contradictsMonth (a b : Trigger) : Bool :=
  match a.month,b.month with
  | some first,some second =>
    first.datesLegallyDetermined == .yes && second.datesLegallyDetermined == .yes &&
      (first.begins != second.begins || first.nextBegins != second.nextBegins ||
        opposing first.entitlementExistedInPrincipleAtMonthStart second.entitlementExistedInPrincipleAtMonthStart)
  | _,_ => false

def reconcileTrigger (group : List Trigger) (source : String) (test : Trigger → Guard)
    (forMonth : Bool := false) : Guard :=
  if group.any (fun a => group.any (fun b => a.contradictsEvent b ||
      (forMonth && a.contradictsMonth b))) then
    fact source "Dieselbe bezeichnete Auskunfts-, Verzugs- oder Prozessakte enthält widersprechende zeitliche oder rechtliche Feststellungen"
      .disputed
  else .any (group.map test)

structure TriggerHistory where
  key : ClaimKey
  enumerated : List Trigger
  legallyRelevantEventsForThisClaimCompletelyChecked : Evidence := .unknown
  deriving Repr

def TriggerHistory.groups (h : TriggerHistory) (r : Review) (pick : Trigger → Bool) :
    List ((TriggerKind × String) × List Trigger) :=
  if h.key != r.key then []
  else
    let relevant := h.enumerated.filter (fun a => a.key == r.key && pick a)
    let keys := (relevant.map (fun a => (a.kind,a.reference))).eraseDups
    keys.map (fun k => (k,relevant.filter (fun a => (a.kind,a.reference) == k)))

def TriggerHistory.candidates (h : TriggerHistory) (r : Review) (pick : Trigger → Bool)
    (check : List Trigger → Guard) (source : String) : Guard :=
  if h.key != r.key then gap source "Die Ereignisakte gehört zu genau dem geprüften Unterhalt"
  else
    let coverage := match h.legallyRelevantEventsForThisClaimCompletelyChecked with
      | .yes => .check "Alle einschlägigen Ereignisse dieser Akte sind erfasst" false
      | .disputed => fact source "Die Vollständigkeit der Ereignisakte ist streitig" .disputed
      | _ => gap source "Weitere rechtlich einschlägige Ereignisse sind möglich"
    .any (((h.groups r pick).map (fun entry => check entry.2)) ++ [coverage])

def TriggerHistory.regular (h : TriggerHistory) (r : Review) : Guard :=
  h.candidates r (fun _ => true)
    (fun group => .any [reconcileTrigger group disclosureSource (·.fromEvent r),
      reconcileTrigger group monthSource (·.fromMonth r) true]) disclosureSource

def Trigger.protectsSpecialNeedBy (a : Trigger) (r : Review) (created lastDay : Tick) : Guard :=
  .all [a.qualifies r, match a.effective.time with
    | some date =>
      .check "Verzug oder Rechtshängigkeit dieses Sonderbedarfs ist spätestens bis zum maßgeblichen ersten Jahresfristende eingetreten"
        (created ≤ date && date ≤ lastDay)
    | none => gap specialLimitSource "Der Zeitpunkt von Verzug oder Rechtshängigkeit ist der Jahresfrist des Sonderbedarfs zugeordnet"]

structure SpecialNeed where
  key : ClaimKey
  position : String
  creation : Event
  irregular : Evidence := .unknown
  exceptionallyHighForThisClaim : Evidence := .unknown
  lastPermissibleDayWithoutMeetingException : Option Tick := none
  expiryLegallyDeterminedFromThisCreation : Evidence := .unknown
  deriving Repr

def SpecialNeed.character (s : SpecialNeed) (r : Review) : Guard :=
  if s.key != r.key || s.position.isEmpty then gap specialSource "Die Sonderbedarfslage ist diesem Unterhaltsteil zugeordnet"
  else .all [s.creation.byCutoff specialSource "Der konkrete Sonderbedarf ist tatsächlich entstanden" r.divorce.examinedAt,
    (match s.creation.time with
     | some date => .check "Der Einzelbedarf ist genau dem historischen Unterhaltszeitpunkt zugeordnet" (date == r.claimedAt)
     | none => gap specialSource "Entstehungsdatum des bezeichneten Sonderbedarfs ist bekannt"),
    fact specialSource "Der Bedarf ist unregelmäßig" s.irregular,
    fact specialSource "Der Bedarf ist außergewöhnlich hoch" s.exceptionallyHighForThisClaim]

structure Assertion where
  key : ClaimKey
  atTime : Tick
  exactPastPortionAssertedAtThatTime : Evidence := .unknown
  deriving Repr

def Assertion.bind (a : Assertion) (r : Review) : Guard :=
  if a.key != r.key then gap specialLimitSource "Die Geltendmachung betrifft diesen Sonderbedarf"
  else .all [
    .check "Der Zeitpunkt der Geltendmachung liegt ab Entstehung und bis zur Prüfung"
      (r.claimedAt ≤ a.atTime && a.atTime ≤ r.divorce.examinedAt),
    fact specialLimitSource "Geltendmachung und rechtlicher Bezugszeitpunkt sind dem konkreten früheren Unterhalt zugeordnet"
      a.exactPastPortionAssertedAtThatTime]

def SpecialNeed.withinFirstYear (s : SpecialNeed) (r : Review) (a : Assertion) (h : TriggerHistory) : Guard := .all [
  a.bind r,
  match s.creation.time,s.lastPermissibleDayWithoutMeetingException with
  | some created,some endAt => .all [
    fact specialLimitSource "Das rechtlich maßgebliche Ende der Jahresfrist ist für genau diesen Sonderbedarf bestimmt"
      (if s.expiryLegallyDeterminedFromThisCreation == .no then .unknown else s.expiryLegallyDeterminedFromThisCreation),
    if s.expiryLegallyDeterminedFromThisCreation == .yes && endAt < created then
      fact specialLimitSource "Das bestätigte Fristende liegt vor der Entstehung des Sonderbedarfs" .disputed
    else .any [
      .check "Die Geltendmachung liegt noch innerhalb der Frist für Sonderbedarf" (a.atTime ≤ endAt),
      h.candidates r (fun t => t.kind != .disclosure)
        (fun group => reconcileTrigger group specialLimitSource (·.protectsSpecialNeedBy r created endAt)) specialLimitSource]]
  | _,_ => gap specialLimitSource "Fristende und Entstehung sind derselben Sonderbedarfsposition zugeordnet"]

/-- A bound, legally calculated annual cut-off. It must come from actual pendency, not from filing alone. -/
structure PendencyHorizon where
  trigger : Trigger
  firstDateNotMoreThanYearBeforePendency : Tick
  exactCutoffLegallyEstablishedForThisPendency : Evidence := .unknown
  deliberatelyEvadedThisPastPerformance : Evidence := .unknown
  deriving Repr

def PendencyHorizon.permits (p : PendencyHorizon) (r : Review) : Guard := .all [
  .check "Der Jahresvergleich ist an die Rechtshängigkeit des konkreten Anspruchs gebunden" (p.trigger.kind == .pendency),
  p.trigger.qualifies r,
  fact longPastSource "Die rechtlich ermittelte Jahresgrenze vor genau dieser Rechtshängigkeit ist belegt"
    (if p.exactCutoffLegallyEstablishedForThisPendency == .no then .unknown else p.exactCutoffLegallyEstablishedForThisPendency),
  match p.trigger.effective.time with
  | some date =>
    if p.exactCutoffLegallyEstablishedForThisPendency != .yes then .top
    else if date ≤ p.firstDateNotMoreThanYearBeforePendency then
      fact longPastSource "Die bestätigte Jahresgrenze liegt nicht vor dem Eintritt der Rechtshängigkeit" .disputed
    else .any [
      .check "Der begehrte Zeitraum liegt höchstens ein Jahr vor der Rechtshängigkeit"
        (p.firstDateNotMoreThanYearBeforePendency ≤ r.claimedAt),
      fact longPastSource "Für den weiter zurückliegenden Zeitraum ist anzunehmen, dass der Verpflichtete sich absichtlich der Leistung entzog"
        p.deliberatelyEvadedThisPastPerformance]
  | none => gap longPastSource "Der Zeitpunkt der zugeordneten Rechtshängigkeit ist bestimmt"]

inductive Relief where
  | fulfillment | damagesForNonperformance
  deriving BEq, Repr

structure Assessment where
  history : TriggerHistory
  assertion : Assertion
  special : Option SpecialNeed := none
  specialNeedClosedAbsent : Evidence := .unknown
  pendency : Option PendencyHorizon := none
  relief : Relief
  underlyingPastPerformanceOrDamageGround : Evidence := .unknown
  deriving Repr

def Assessment.scope (a : Assessment) (r : Review) : Guard := .all [
  r.scope disclosureSource,
  .check "Der historisch geforderte Unterhaltszeitpunkt liegt vor dem aktuellen Prüfzeitpunkt" (r.claimedAt < r.divorce.examinedAt),
  fact disclosureSource "Die konkret gewählte Erfüllungs- oder Schadensersatzgrundlage ist für diesen historischen Unterhaltsabschnitt gesondert vorhanden"
    a.underlyingPastPerformanceOrDamageGround]

def Assessment.combinedHistory (a : Assessment) : TriggerHistory :=
  {a.history with enumerated := a.history.enumerated ++ a.pendency.toList.map (·.trigger)}

def Assessment.specialRoute (a : Assessment) (r : Review) : Guard :=
  match a.special with
  | some s => .all [a.scope r,
    .check "Der besondere Sonderbedarfspfad betrifft Erfüllung des Unterhaltsanspruchs" (a.relief == .fulfillment),
    s.character r,s.withinFirstYear r a.assertion a.combinedHistory]
  | none => .deny (fact specialSource "Gesondert vollständige Negativprüfung schließt Sonderbedarf für diesen Anspruch aus" a.specialNeedClosedAbsent)

def Assessment.regularRoute (a : Assessment) (r : Review) : Guard := .all [a.scope r,a.combinedHistory.regular r]

def Assessment.horizon (a : Assessment) (r : Review) : Guard :=
  match a.pendency with
  | some p =>
    let evidence := a.combinedHistory.enumerated.filter
      (fun t => t.key == p.trigger.key && t.kind == .pendency && t.reference == p.trigger.reference)
    if evidence.any (p.trigger.contradictsEvent ·) || evidence.any (fun t => evidence.any (t.contradictsEvent ·)) then
      fact longPastSource "Für dieselbe Rechtshängigkeit liegen widersprechende rechtliche Feststellungen oder Eintrittsdaten vor" .disputed
    else p.permits r
  | none => gap longPastSource "Rechtshängigkeit des konkreten Anspruchs und gesetzlicher Jahresvergleich sind noch offen"

def Assessment.recover (a : Assessment) (r : Review) : Guard := .all [
  a.scope r,.any [a.specialRoute r,a.regularRoute r],a.horizon r]

def Assessment.rules (a : Assessment) (r : Review) : List (Branch String) :=
  let subject := r.key.portion
  let date := some r.claimedAt
  let records := a.combinedHistory.groups r (fun _ => true)
  let ordinary := records.flatMap (fun ((kind,reference),group) => [
    emit ("post-divorce-past-trigger-" ++ kind.code ++ "-" ++ reference) subject
      "Der nach Art und Zeit bezeichnete Auslöser trägt das Unterhaltsbegehren für diesen Zeitpunkt."
      [kind.source] (.all [a.scope r,reconcileTrigger group kind.source (·.fromEvent r)])
      ((group.find? (fun t => (t.fromEvent r).established)).bind (·.effective.time)),
    emit ("post-divorce-retroactive-trigger-month-" ++ kind.code ++ "-" ++ reference) subject
      "Der entsprechend angewandte § 1613 Abs. 1 S. 2 trägt hier die Rückanknüpfung bis zum Ersten des Ereignismonats."
      [kind.source,monthSource] (.all [a.scope r,reconcileTrigger group monthSource (·.fromMonth r) true])
      ((group.find? (fun t => (t.fromMonth r).established)).bind (fun t => t.month.map (·.begins)))])
  ordinary ++
    [emit "post-divorce-special-need-ground" subject
      "Der konkrete Sonderbedarf erfüllt die entsprechend geprüfte Sonderbedarfsfrist oder ihre Ausnahme."
      [specialSource,specialLimitSource] (a.specialRoute r) date,
     emit "post-divorce-past-maintenance-ordinary-time-gateway" subject
      "Für diesen Unterhaltsabschnitt trägt mindestens eine konkret gebundene Zeitvoraussetzung des § 1613 Abs. 1."
      [disclosureSource,defaultSource,pendingSource,monthSource] (a.regularRoute r) date,
     emit "post-divorce-past-more-than-year-before-pendency" subject
      "Die zeitliche Beschränkung vor Rechtshängigkeit steht diesem Unterhaltsbegehren nach § 1585b Abs. 3 nicht entgegen."
      [longPastSource] (.all [a.scope r,a.horizon r]) date,
     emit "post-divorce-past-recovery-scope" subject
      "Die gesetzlich geprüften zeitlichen Voraussetzungen für das bezeichnete rückwirkende Begehren sind erfüllt."
      [specialSource,specialLimitSource,disclosureSource,defaultSource,pendingSource,monthSource,longPastSource]
      (a.recover r) date]

end GermanLegalLean.BGB.PostDivorcePast
