import GermanLegalLean.Statutes.BGB.InheritanceAcceptance
import Std.Internal.Rat

namespace GermanLegalLean.BGB.InheritanceAvoidance

open GermanLegalLean.BGB.InheritanceAcceptance
  (Action ActionEvent BasisKind Ground NominalPeriod Observed Terminal)
open Std.Internal (Rat mkRat)

abbrev Dossier := InheritanceAcceptance.Facts
abbrev ProbateContext := InheritanceAcceptance.Context

private def partBanId := "bgb.1950.1.no-partial-decision"
private def partInvalidId := "bgb.1950.2.partial-decision-invalid"
private def splitBasisId := "bgb.1951.1.1.different-grounds"
private def sameBasisId := "bgb.1951.2.1.same-ground-extension"
private def multipleInstrumentsId := "bgb.1951.2.2.same-ground-several-instruments"
private def permittedSplitId := "bgb.1951.3.1.testator-permits-split"
private def inheritableId := "bgb.1952.1.1.inheritable-renunciation-right"
private def inheritedLimitId := "bgb.1952.2.1.deadline-minimum"
private def sharesOfSuccessorsId := "bgb.1952.3.1.successor-share"
private def noDevolutionId := "bgb.1953.1.1.devolution-deemed-not-to-occur"
private def nextHeirId := "bgb.1953.2.1.heir-as-if-renouncer-predeceased"
private def priorEffectId := "bgb.1953.2.1.effect-at-death"
private def notifyDeclineId := "bgb.1953.3.1.notify-successor"
private def inspectDeclineId := "bgb.1953.3.2.inspection-on-legal-interest"
private def sixWeeksId := "bgb.1954.1.1.six-weeks"
private def triggerId := "bgb.1954.2.1.coercion-ends-or-knowledge"
private def relativeProtectionId := "bgb.1954.2.2.suspension-reference"
private def sixMonthsId := "bgb.1954.3.1.six-months-abroad"
private def outsideLimitId := "bgb.1954.4.1.thirty-year-limit"
private def avoidanceRecipientId := "bgb.1955.1.probate-court"
private def avoidanceFormId := "bgb.1955.2.section-1945-form"
private def lapseTargetId := "bgb.1956.1.avoidance-of-lapse"
private def renunciationFictionId := "bgb.1957.1.1.avoidance-as-renunciation"
private def acceptanceFictionId := "bgb.1957.1.1.avoidance-as-acceptance"
private def notifyAvoidanceId := "bgb.1957.2.1.notify-former-successor"
private def inspectAvoidanceId := "bgb.1957.2.2.inspection-reference"

private def sourceDecisionRefs := ["bgb.1942.1.1.devolution-and-renunciation", "bgb.1943.1.renunciation-bar",
  "bgb.1943.1.deemed-acceptance", "bgb.1949.2.1.default-known-grounds"]
private def calendarRefs := ["bgb.186.1.scope", "bgb.187.1.1.event-day", "bgb.188.2.1.weeks-and-months", "bgb.193.1.next-working-day"]
private def protectionRefs := [relativeProtectionId, "bgb.206.1.force-majeure", "bgb.210.1.1.capacity-minimum",
  "bgb.210.1.2.shorter-period", "bgb.210.2.1.procedural-capacity", "bgb.211.1.estate-minimum",
  "bgb.211.2.shorter-period"]
private def probateFormRefs := [avoidanceFormId, "bgb.1945.1.1.declaration-form", "bgb.1945.2.1.recording-procedure",
  "bgb.1945.3.1.certified-power", "bgb.1945.3.2.production-of-power", "bgb.1945.3.3.notarial-certificate"]

structure Link where
  context : ProbateContext
  original : Dossier
  basisId : String
  scopeOtherwiseValid : Evidence := .unknown
  deriving Repr

def Link.matches (l : Link) : Bool :=
  let c := l.context
  let source := l.original.context
  c.estate == source.estate && c.decedent == source.decedent && c.heir == source.heir &&
    c.fallAt == source.fallAt && c.asOf == source.asOf

def Link.ground (l : Link) : Option Ground := l.original.grounds.find? (·.id == l.basisId)

def Link.guard (l : Link) : Guard := .all [l.context.death,
  .check "Erbfall, Nachlass, Erbe und Bewertungszeit stimmen mit der Berufungsakte überein" l.matches,
  .check "Genau ein Berufungsgrund für diese Folge bezeichnet" l.ground.isSome,
  l.original.common]

def Link.event (l : Link) (id : String) : Option ActionEvent := l.original.events.find? (·.id == id)

def Link.terms (l : Link) (id : String) (action : Action) : List Terminal :=
  l.original.replay.filter (fun t => t.event.id == id && t.event.kind == action && t.ground == l.basisId)

def Link.decision (l : Link) (id : String) (action : Action) : Guard := .all [l.guard,
  .fact "Wirksamkeitsvoraussetzungen des Ausgangsakts im Übrigen einschließlich seines Umfangs geprüft"
    l.scopeOtherwiseValid sourceDecisionRefs,
  match l.event id with
  | none => .fact s!"Ursprüngliches Erbschaftsereignis {id} belegt" .unknown sourceDecisionRefs
  | some e => .all [e.address l.context,
    .check "Ausgewähltes Ereignis hat die erwartete Entscheidungsart" (e.kind == action),
    .any ((l.terms id action).map (·.enabled))]]

def Link.deemedAcceptance (l : Link) : Guard := .all [l.guard,
  match l.ground with
  | none => .fact "Berufungsgrund der behaupteten Fristversäumung bezeichnet" .unknown sourceDecisionRefs
  | some g => l.original.deemed g l.original.replay]

def Link.deemedTime (l : Link) : Option Tick := l.ground.bind (·.finalBoundary l.original.context)

private def packageCase (c : ProbateContext) (findings : List (Branch String))
    (additional : List Premise := []) (issues : List String := []) : PackageCase :=
  let premises := ((findings.flatMap (·.guard.premises)) ++ additional).eraseDups
  let issues := issues ++ if premises.any (·.evidence == .disputed) then
    ["Mindestens eine Fallprämisse ist widersprüchlich belegt."] else []
  ⟨c.id, c.description, findings, some c.asOf, premises, issues⟩

namespace Shares

inductive Source where
  | statutory | testament (instrument : String) | bindingContract (instrument : String) (parties : List String)
  | unspecified
  deriving Repr

structure Share where
  id : String
  basisId : String
  source : Source
  designated : Evidence := .unknown
  fallsAt : Option Tick := none
  deriving Repr

structure Facts where
  link : Link
  eventId : String
  action : Action
  first : Share
  additional : Option Share := none
  slicedWithinShare : Evidence := .unknown
  knownSameGround : Evidence := .unknown
  testatorPermittedSplit : Evidence := .unknown
  successorFractionUnder1952 : Evidence := .unknown
  deriving Repr

private def uniqueIds (xs : List String) : Bool := xs.all (!·.isEmpty) && xs.eraseDups.length == xs.length

def Source.documentedSameGround (original other : Source) : Guard := match original, other with
  | .testament a, .testament b =>
    .check "Beide Erbteile sind in bezeichneten Testamenten angeordnet" (!a.isEmpty && !b.isEmpty)
  | .bindingContract a partiesA, .bindingContract b partiesB => .check
    "Zwei vertragsmäßige Zuweisungen in bezeichneten Erbverträgen derselben eindeutig bestimmten Personen"
    (!a.isEmpty && !b.isEmpty && uniqueIds partiesA && uniqueIds partiesB &&
      1 < partiesA.length && partiesA.length == partiesB.length && partiesA.all (· ∈ partiesB))
  | .unspecified, _ | _, .unspecified => .fact "Testaments- oder Erbvertragszuordnung belegt" .unknown [multipleInstrumentsId]
  | _, _ => .bottom

def Source.appointed : Source → Guard
  | .testament _ | .bindingContract _ _ => .top
  | .statutory => .bottom
  | .unspecified => .fact "Einsetzung durch Verfügung von Todes wegen belegt" .unknown [permittedSplitId]

def Facts.pair (f : Facts) (other : Share) : Guard := .all [f.link.guard,
  .check "Zwei verschiedene volle Erbteile stehen zur Prüfung"
    (!f.first.id.isEmpty && !other.id.isEmpty && f.first.id != other.id && f.first.basisId == f.link.basisId),
  .fact "Der erste Erbteil ist dem bezeichneten Erben zugewiesen" f.first.designated [splitBasisId, sameBasisId],
  .fact "Der weitere Erbteil ist dem bezeichneten Erben zugewiesen" other.designated [splitBasisId, sameBasisId]]

def Facts.sameGround (f : Facts) (other : Share) : Guard := .any [
  .fact "Die Berufungen beruhen nach gesonderter Rechtsprüfung auf demselben Grund" f.knownSameGround [sameBasisId],
  f.first.source.documentedSameGround other.source]

def Facts.splitPermission (f : Facts) (other : Share) : Guard := .all [f.first.source.appointed, other.source.appointed,
  .fact "Erblasser hat die Trennung dieser beiden eingesetzten Erbteile durch Verfügung von Todes wegen zugelassen"
    f.testatorPermittedSplit [permittedSplitId]]

def Facts.actualRecord (f : Facts) : Guard := .all [f.link.guard,
  match f.link.event f.eventId with
  | some e => .all [e.address f.link.context, .check "Erklärte Entscheidungsart stimmt überein" (e.kind == f.action)]
  | none => .fact "Erklärung über den gewählten Erbteil tatsächlich abgegeben" .unknown [partBanId, partInvalidId]]

def Facts.partialDeclaration (f : Facts) : Guard := .all [f.actualRecord,
  .check "Ausgewählter Erbteil ist dem bezeichneten Berufungsgrund zugeordnet"
    (!f.first.id.isEmpty && f.first.basisId == f.link.basisId),
  .fact "Der Erbteil ist dem Erben zugewiesen" f.first.designated [partBanId],
  .fact "Erklärung will nur einen Teil innerhalb des geprüften Erbteils erfassen" f.slicedWithinShare [partBanId, partInvalidId]]

def Facts.successorException (f : Facts) : Guard := .all [
  .check "Die Erklärung ist eine Ausschlagung" (f.action == .disclaim),
  .fact "Der bezeichnete Bruchteil ist der zulässige Miterbenanteil nach § 1952 Abs. 3"
    f.successorFractionUnder1952 [sharesOfSuccessorsId]]

def Facts.partialInvalid (f : Facts) : Guard := .all [f.partialDeclaration, .deny f.successorException]

def Facts.shareRules (f : Facts) (other : Share) : List (Branch String) :=
  let c := f.link.context
  let pair := f.pair other
  let same := f.sameGround other
  let method := f.first.source.documentedSameGround other.source
  let time := (f.link.event f.eventId).map (·.time)
  let valid := f.link.decision f.eventId f.action
  let full := Guard.deny (.fact "Erklärung bleibt unzulässig auf einen Bruchteil des ausgewählten Erbteils beschränkt"
    f.slicedWithinShare [partBanId])
  let effectTime := match time, other.fallsAt with
    | some t, some later => some (max t later)
    | _, _ => none
  [c.branch "different-grounds-can-separate" other.id
    "Die ganzen Erbteile können wegen verschiedener Berufungsgründe unterschiedlich behandelt werden."
    [splitBasisId] (.all [pair, .deny same]),
   c.branch "same-ground-by-instruments" other.id
    "Verschiedene Testamente oder vertragsmäßige Erbverträge derselben Personen begründen hier denselben Berufungsgrund."
    [multipleInstrumentsId] (.all [pair, method]),
   c.branch "testator-allows-separate-decisions" other.id
    "Die Verfügung des Erblassers lässt getrennte Annahme oder Ausschlagung der eingesetzten Erbteile zu."
    [permittedSplitId] (.all [pair, f.splitPermission other]),
   c.branch "same-ground-extension" other.id
    (if f.action == .accept then "Die wirksame Annahme erfasst auch den weiteren Erbteil desselben Grundes, auch bei späterem Anfall."
      else "Die wirksame Ausschlagung erfasst auch den weiteren Erbteil desselben Grundes, auch bei späterem Anfall.")
    [sameBasisId, multipleInstrumentsId, permittedSplitId]
    (.all [pair, same, .deny (f.splitPermission other), valid, full]) effectTime]

def Facts.findings (f : Facts) : List (Branch String) :=
  let c := f.link.context
  [c.branch "part-of-one-share-not-permitted" f.first.id
    "Annahme und Ausschlagung dürfen im geprüften Fall nicht auf einen Teil des ausgewählten Erbteils beschränkt werden."
    [partBanId] f.partialInvalid,
   c.branch "partial-decision-invalid" f.first.id
    "Die Erklärung nur zu diesem unzulässigen Teil des Erbteils ist unwirksam."
    [partInvalidId, partBanId] f.partialInvalid (f.link.event f.eventId |>.map (·.time)),
   c.branch "partial-renunciation-within-successor-share" f.first.id
    "§ 1952 Abs. 3 erlaubt, die Ausschlagung auf den eigenen Anteil am vererbten Ausschlagungsrecht zu beschränken."
    [sharesOfSuccessorsId] (.all [f.partialDeclaration, f.successorException])
    (f.link.event f.eventId |>.map (·.time))] ++
  f.additional.elim [] f.shareRules

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.link.context f.findings

end Shares

namespace InheritedRight

structure Facts where
  link : Link
  intermediaryDeath : Observed := {}
  secondary : Dossier
  secondaryBasisId : String
  heirOfIntermediary : Evidence := .unknown
  severalSecondaryHeirs : Evidence := .unknown
  secondaryShare : Option Rat := none
  deriving Repr

def Facts.secondaryGround (f : Facts) : Option Ground :=
  f.secondary.grounds.find? (·.id == f.secondaryBasisId)

def Facts.successor (f : Facts) : Guard :=
  let c := f.link.context
  .all [f.intermediaryDeath.byTime "Tod des zunächst berufenen Erben" c.asOf [inheritableId],
    .check "Zweiter Erbfall betrifft den zuerst berufenen Erben und eine andere Erbschaft"
      (f.secondary.context.decedent == c.heir && f.secondary.context.estate != c.estate &&
        f.secondary.context.asOf == c.asOf && f.intermediaryDeath.time == some f.secondary.context.fallAt &&
        c.fallAt < f.secondary.context.fallAt),
    .fact "Bezeichneter Nachfolger ist tatsächlich Erbe des zuerst Berufenen" f.heirOfIntermediary [inheritableId],
    match f.secondaryGround with
    | some g => f.secondary.called g f.secondary.replay c.asOf
    | none => .fact "Berufungsgrund des Erben im zweiten Erbfall bezeichnet" .unknown [inheritableId]]

def Facts.stillOpen (f : Facts) : Guard := .all [f.link.guard, f.successor,
  match f.link.ground, f.intermediaryDeath.time with
  | some g, some t => .all [f.link.original.called g f.link.original.replay t,
    .deny (f.link.original.treasuryBan g),
    f.link.original.noPriorDecision g f.link.original.replay t,
    .deny (g.expiredBy f.link.original.context t)]
  | _, _ => .fact "Fortbestehendes Recht zur Ausschlagung im Todeszeitpunkt belegt" .unknown [inheritableId]]

def Facts.originalEnd (f : Facts) : Option Tick := f.link.ground.bind (·.finalBoundary f.link.original.context)
def Facts.secondaryEnd (f : Facts) : Option Tick := f.secondaryGround.bind (·.finalBoundary f.secondary.context)

def Facts.finalEnd (f : Facts) : Option Tick := do
  if !f.stillOpen.established then none else
    let original ← f.originalEnd
    let successor ← f.secondaryEnd
    some (max original successor)

def Facts.findings (f : Facts) : List (Branch String) :=
  let c := f.link.context
  let successor := f.secondary.context.heir
  let minimum := match f.secondaryEnd with
    | none => .fact "Ablauf der Ausschlagungsfrist im zweiten Erbfall rechtlich festgestellt" .unknown [inheritedLimitId]
    | some endTime => .check s!"Frist im zweiten Erbfall endet bei t={endTime}" true
  let share := match f.secondaryShare with
    | none => .fact "Anteil des Miterben im zweiten Erbfall festgestellt" .unknown [sharesOfSuccessorsId]
    | some q => .check s!"Belegter Anteil des Miterben: {q}" (0 < q ∧ q < 1)
  let endText := (f.finalEnd.map toString).getD "offen"
  [c.branch "renunciation-right-inherited" successor "Das fortbestehende Ausschlagungsrecht des zuerst Berufenen ist auf den bezeichneten Erben vererblich."
    [inheritableId] f.stillOpen f.intermediaryDeath.time,
   c.branch "second-estate-expiry-floor" successor
    s!"Die Frist endet nicht vor Ablauf der Ausschlagungsfrist der zweiten Erbschaft. Endgültige Marke im Modell: {endText}."
    [inheritedLimitId] (.all [f.stillOpen, minimum]) f.secondaryEnd,
   c.branch "coheir-may-renounce-own-fraction" successor
    s!"Der bezeichnete Miterbe kann den seinem Erbteil {f.secondaryShare} entsprechenden Teil der ursprünglichen Erbschaft ausschlagen."
    [sharesOfSuccessorsId, partBanId] (.all [f.stillOpen,
      .fact "Nachlass des zuerst Berufenen hat mehrere Erben" f.severalSecondaryHeirs [sharesOfSuccessorsId], share])]

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.link.context f.findings

end InheritedRight

structure Successor where
  id : String
  calledIfRenouncerPredeceased : Evidence := .unknown
  deriving Repr

def Successor.qualified (s : Successor) (c : ProbateContext) : Guard := .all [
  .check "Nachrückende Person ist bezeichnet und vom Ausschlagenden verschieden"
    (!s.id.isEmpty && s.id != c.heir && s.id != c.decedent),
  .fact "Person wäre gesetzlich oder gewillkürt berufen, wenn der Ausschlagende den Erbfall nicht erlebt hätte"
    s.calledIfRenouncerPredeceased [nextHeirId]]

structure Notice where
  recipient : String := ""
  sentByCourt : Evidence := .unknown
  concernsSelectedDeclaration : Evidence := .unknown
  sent : Observed := {}
  deriving Repr

structure Inspection where
  requester : String := ""
  legalInterestMadeCredible : Evidence := .unknown
  deriving Repr

def Notice.delivered (n : Notice) (to : String) (after : Option Tick) (c : ProbateContext) (refs : List String) : Guard := .all [
  (if n.recipient.isEmpty then .fact "Empfänger der gerichtlichen Mitteilung festgestellt" .unknown refs
    else .check "Empfänger der Mitteilung ist die bezeichnete nachrückende Person" (!to.isEmpty && n.recipient == to)),
  .fact "Nachlassgericht ist Absender der Mitteilung" n.sentByCourt refs,
  .fact "Mitteilung betrifft die gewählte Ausscheidens- oder Anfechtungserklärung" n.concernsSelectedDeclaration refs,
  n.sent.byTime "Gerichtliche Mitteilung tatsächlich erfolgt" c.asOf refs,
  match n.sent.time, after with
  | some t, some earlier => .check "Mitteilung erfolgt nach oder bei Wirksamwerden der Erklärung" (earlier ≤ t)
  | _, _ => .fact "Reihenfolge der Entscheidung und der Mitteilung festgestellt" .unknown refs]

def Inspection.eligible (i : Inspection) (refs : List String) : Guard := .all [
  .check "Interessierte Person bezeichnet" (!i.requester.isEmpty),
  .fact "Person hat ihr rechtliches Interesse an der Einsicht glaubhaft gemacht" i.legalInterestMadeCredible refs]

private def legalTransfer (c : ProbateContext) (trigger : Option Tick) (enabled : Guard) (successor : Successor)
    (label : String) : List (Branch String) :=
  let qualified := Guard.all [enabled, successor.qualified c]
  [c.branch (label ++ "-devolution-deemed-absent") c.heir
     "Anfall an den Ausschlagenden gilt für diesen Berufungsgrund als nicht erfolgt."
     [noDevolutionId] enabled (some c.fallAt),
   c.branch (label ++ "-successor-appointed") successor.id
     "Die Erbschaft fällt der im geprüften Ausfallvergleich berufenen Person an."
     [nextHeirId] qualified trigger,
   c.branch (label ++ "-successor-effect-at-fall") successor.id
     "Der Anfall an die nachrückende Person gilt als mit dem Erbfall erfolgt."
     [priorEffectId, nextHeirId] qualified (some c.fallAt)]

namespace Transfer

structure Facts where
  link : Link
  disclaimerId : String
  successor : Successor
  notice : Notice := {}
  inspection : Inspection := {}
  deriving Repr

def Facts.findings (f : Facts) : List (Branch String) :=
  let c := f.link.context
  let declarationAt := (f.link.event f.disclaimerId).map (·.time)
  let witnessed := f.link.decision f.disclaimerId .disclaim
  let qualified := Guard.all [witnessed, f.successor.qualified c]
  [c.branch "actual-renunciation-observed" c.heir "Wirksame tatsächliche Ausschlagung in der bezeichneten Erbschaftsspur belegt."
      sourceDecisionRefs witnessed declarationAt] ++
  legalTransfer c declarationAt witnessed f.successor "actual-renunciation" ++
  [c.branch "notify-renunciation-successor" f.successor.id
      "Nachlassgericht soll dem durch die Ausschlagung berufenen Erben die Ausschlagung mitteilen."
      [notifyDeclineId] qualified declarationAt,
   c.branch "renunciation-notice-observed" f.successor.id
      "Die gerichtliche Mitteilung der Ausschlagung an den bezeichneten Nachrücker ist als Ereignis belegt."
      [notifyDeclineId] (.all [qualified, f.notice.delivered f.successor.id declarationAt c [notifyDeclineId]]) f.notice.sent.time,
   c.branch "inspect-renunciation" f.inspection.requester
      "Nachlassgericht hat die Einsicht in diese Ausschlagungserklärung bei glaubhaft gemachtem rechtlichen Interesse zu gestatten."
      [inspectDeclineId] (.all [witnessed, f.inspection.eligible [inspectDeclineId]])]

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.link.context f.findings

end Transfer

namespace Avoidance

inductive Target where
  | acceptance (eventId : String) | disclaimer (eventId : String) | deemedByLapse
  deriving BEq, DecidableEq, Repr

def Target.label : Target → String
  | .acceptance _ => "ursprüngliche Annahme"
  | .disclaimer _ => "ursprüngliche Ausschlagung"
  | .deemedByLapse => "Versäumung der Ausschlagungsfrist mit gesetzlicher Annahmefiktion"

def Target.originalDisclaimer : Target → Bool
  | .disclaimer _ => true
  | _ => false

def Target.expiryFiction : Target → Bool
  | .deemedByLapse => true
  | _ => false

inductive Cause where
  | coercion | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure RelativeClock where
  legalCause : Cause := .unknown
  coercionEnded : Observed := {}
  knowledgeOfCause : Observed := {}
  decedentLastDomicileOnlyAbroad : Evidence := .unknown
  personAbroadAtStart : Evidence := .unknown
  stayAssessedAt : Option Tick := none
  calendarStart : Option Tick := none
  calendarPeriod : Option NominalPeriod := none
  regularFirstAfterEnd : Option Tick := none
  regularKnown : Evidence := .unknown
  forceMajeureProtection : Evidence := .unknown
  capacityProtection : Evidence := .unknown
  estateProtection : Evidence := .unknown
  protectedFirstAfterEnd : Option Tick := none
  protectedKnown : Evidence := .unknown
  deriving Repr

structure AbsoluteClock where
  anchor : Option Tick := none
  firstAfterThirtyYears : Option Tick := none
  legallyDetermined : Evidence := .unknown
  deriving Repr

def RelativeClock.trigger (clock : RelativeClock) (t : Tick) : Guard :=
  match clock.legalCause with
  | .coercion => clock.coercionEnded.byTime "Zwangslage bei Anfechtung wegen Drohung beendet" t [triggerId]
  | .other => clock.knowledgeOfCause.byTime "Anfechtungsberechtigter kennt konkreten Anfechtungsgrund" t [triggerId]
  | .unknown => .fact "Maßgeblicher Anfechtungsgrund und Zeitpunkt des Fristbeginns festgestellt" .unknown [triggerId]
  | .disputed => .fact "Maßgeblicher Anfechtungsgrund und Zeitpunkt des Fristbeginns festgestellt" .disputed [triggerId]

def RelativeClock.start (clock : RelativeClock) (c : ProbateContext) : Option Tick :=
  if (clock.trigger c.asOf).established then
    match clock.legalCause with
    | .coercion => clock.coercionEnded.time
    | .other => clock.knowledgeOfCause.time
    | .unknown | .disputed => none
  else none

def RelativeClock.abroad (clock : RelativeClock) (c : ProbateContext) : Guard := .any [
  .fact "Erblasser hatte seinen letzten Wohnsitz nur im Ausland" clock.decedentLastDomicileOnlyAbroad [sixMonthsId],
  match clock.start c, clock.stayAssessedAt with
  | some date, some assessed =>
    if date == assessed then .fact s!"Erbe hielt sich beim Anfechtungsfristbeginn t={date} im Ausland auf"
      clock.personAbroadAtStart [sixMonthsId]
    else .fact "Aufenthalt des Erben beim maßgeblichen Fristbeginn belegt" .unknown [sixMonthsId]
  | _, _ => .fact "Aufenthalt des Erben beim maßgeblichen Fristbeginn belegt" .unknown [sixMonthsId]]

def RelativeClock.period (clock : RelativeClock) (c : ProbateContext) : Option NominalPeriod :=
  let abroad := clock.abroad c
  if abroad.established then some .sixMonths
  else if abroad.established false then some .sixWeeks
  else none

def RelativeClock.regularEnd (clock : RelativeClock) (c : ProbateContext) : Option Tick := do
  let start ← clock.start c
  let period ← clock.period c
  let boundary ← clock.regularFirstAfterEnd
  if clock.regularKnown == .yes && clock.calendarStart == some start && clock.calendarPeriod == some period && start < boundary then
    some boundary else none

def RelativeClock.protection (clock : RelativeClock) : Guard := .any [
  .fact "Entsprechende Hemmung nach § 206 ist auf die Anfechtungsfrist geprüft" clock.forceMajeureProtection protectionRefs,
  .fact "Entsprechender Ablauf- oder Vertretungsschutz nach § 210 ist einschlägig" clock.capacityProtection protectionRefs,
  .fact "Entsprechender Ablaufsschutz des Nachlasses nach § 211 ist einschlägig" clock.estateProtection protectionRefs]

def RelativeClock.finalEnd (clock : RelativeClock) (c : ProbateContext) : Option Tick := do
  let regular ← clock.regularEnd c
  if clock.protection.established false then some regular
  else if clock.protection.established && clock.protectedKnown == .yes then
    clock.protectedFirstAfterEnd.filter (regular ≤ ·)
  else none

def RelativeClock.expiredBy (clock : RelativeClock) (c : ProbateContext) (time : Tick) : Guard := .all [clock.trigger time,
  match clock.finalEnd c with
  | some endTime => .check s!"Relative gesetzliche Anfechtungsfrist bei t={endTime} abgelaufen" (endTime ≤ time)
  | none => match clock.regularEnd c with
    | some regular =>
      if time < regular then .bottom else .fact "Endgültiger Fristablauf nach möglichen Schutzwirkungen bestimmt" .unknown
        (protectionRefs ++ calendarRefs)
    | none => .fact "Reguläres und endgültiges Ende der Anfechtungsfrist beurteilt" .unknown
        (triggerId :: sixWeeksId :: sixMonthsId :: calendarRefs)]

def AbsoluteClock.boundary (clock : AbsoluteClock) (targetTime : Option Tick) : Option Tick :=
  match clock.anchor, targetTime, clock.firstAfterThirtyYears with
  | some anchor, some original, some endTime =>
    if clock.legallyDetermined == .yes && anchor == original && original < endTime then some endTime else none
  | _, _, _ => none

def AbsoluteClock.expiredBy (clock : AbsoluteClock) (targetTime : Option Tick) (time : Tick) : Guard :=
  match clock.boundary targetTime with
  | some boundary => .check s!"Dreißig Jahre sind bei t={time} verstrichen (erste Marke t={boundary})" (boundary ≤ time)
  | none => .fact "Maßgebliche Dreißigjahresgrenze zum richtigen Ausgangsvorgang rechtlich belegt"
    (if clock.legallyDetermined == .disputed then .disputed else .unknown) [outsideLimitId]

structure Facts where
  link : Link
  target : Target
  declaration : ActionEvent
  targetsOriginalAct : Evidence := .unknown
  voidableGround : Evidence := .unknown
  authorizedToAvoid : Evidence := .unknown
  relative : RelativeClock := {}
  absolute : AbsoluteClock := {}
  previousSuccessor : Successor := ⟨"", .unknown⟩
  successorAfterFiction : Successor := ⟨"", .unknown⟩
  notice : Notice := {}
  inspection : Inspection := {}
  deriving Repr

def Facts.original (f : Facts) : Guard := match f.target with
  | .acceptance id => f.link.decision id .accept
  | .disclaimer id => f.link.decision id .disclaim
  | .deemedByLapse => f.link.deemedAcceptance

def Facts.originalTime (f : Facts) : Option Tick := match f.target with
  | .acceptance id | .disclaimer id => (f.link.event id).map (·.time)
  | .deemedByLapse => f.link.deemedTime

def Facts.proxy (f : Facts) : Guard :=
  let e := f.declaration
  let c := f.link.context
  let p := e.proxy
  match e.actor with
  | .heir | .legalRepresentative => .top
  | .unknown => .fact "Rolle der handelnden Person bei der Anfechtung belegt" .unknown probateFormRefs
  | .disputed => .fact "Rolle der handelnden Person bei der Anfechtung belegt" .disputed probateFormRefs
  | .authorizedAgent =>
    let mode := match p.kind with
      | .powerDocument | .notarialCertificate => .yes
      | .unknown => .unknown
      | .disputed => .disputed
    .all [.fact "Öffentlich beglaubigte Anfechtungsvollmacht des Bevollmächtigten" p.authorityPubliclyCertified probateFormRefs,
      .fact "Eignung des Vollmachtsdokuments oder der notariellen Bescheinigung" p.acceptableProof probateFormRefs,
      .fact "Ein zulässiger Vollmachtsnachweis ist bezeichnet" mode probateFormRefs,
      match p.produced.time with
      | some atTime =>
        if c.asOf < atTime then .fact "Vollmachtsnachweis bis zum Bezugspunkt eingereicht" .unknown probateFormRefs
        else .all [p.produced.byTime "Vollmachtsnachweis beim Nachlassgericht vorgelegt" c.asOf probateFormRefs,
          .any [.all [.fact "Vollmachtsnachweis beigefügt" p.attached probateFormRefs,
            .check "Nachweis gemeinsam mit der Anfechtung beim Nachlassgericht" (atTime == e.time)],
            .all [.check "Nachweis nach Eingang der Anfechtung nachgebracht" (e.time < atTime),
              .deny (f.relative.expiredBy c atTime)]]]
      | none => .fact "Beifügung oder rechtzeitige Nachreichung des Vollmachtsnachweises erfasst" .unknown probateFormRefs]

def Facts.form (f : Facts) : Guard := .all [
  .check "Anfechtungserklärung betrifft genau den bezeichneten Nachlass und Erben"
    (!f.declaration.id.isEmpty && f.declaration.estate == f.link.context.estate && f.declaration.heir == f.link.context.heir),
  .check "Abgabe und Eingang der Anfechtung sind bis zum Bezugspunkt eingetragen"
    (f.declaration.declaredAt ≤ f.declaration.time ∧ f.declaration.time ≤ f.link.context.asOf),
  .fact "Anfechtungserklärung tatsächlich abgegeben und dem Erben zurechenbar"
    f.declaration.happened [avoidanceRecipientId],
  .fact "Handelnde Person kann die konkrete Anfechtung wirksam erklären"
    f.declaration.actorAuthorized [avoidanceRecipientId],
  .fact "Diese Anfechtungserklärung bezeichnet den ausgewählten Ausgangsvorgang"
    f.targetsOriginalAct [avoidanceRecipientId],
  .fact "Anfechtungserklärung dem zuständigen Nachlassgericht rechtlich zugegangen"
    f.declaration.toProbateCourt [avoidanceRecipientId],
  f.declaration.probateForm, f.proxy]

def Facts.eligible (f : Facts) : Guard := .all [f.original, f.form,
  .fact "Der geprüfte Anfechtungsgrund macht die ausgewählte Erklärung oder Fristversäumung anfechtbar"
    f.voidableGround [sixWeeksId, lapseTargetId],
  .fact "Die handelnde Person ist zu dieser Anfechtung berechtigt" f.authorizedToAvoid [sixWeeksId],
  match f.originalTime with
  | some t =>
    if t == f.declaration.declaredAt then
      .fact "Reihenfolge der gleich datierten Erklärungen festgestellt" .unknown [outsideLimitId, avoidanceRecipientId]
    else .check s!"Anfechtung erklärt nach dem angefochtenen Vorgang t={t}" (t < f.declaration.declaredAt)
  | none => .fact "Ausgangszeitpunkt des angefochtenen Vorgangs festgestellt" .unknown [outsideLimitId, lapseTargetId],
  .deny (f.relative.expiredBy f.link.context f.declaration.time),
  .deny (f.absolute.expiredBy f.originalTime f.declaration.time)]

theorem Facts.absoluteExpiryRefutes (f : Facts)
    (expired : (f.absolute.expiredBy f.originalTime f.declaration.time).Holds true) :
    f.eligible.Holds false :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr expired)))))

def Facts.findings (f : Facts) : List (Branch String) :=
  let c := f.link.context
  let e := f.declaration
  let a := some e.time
  let time := f.relative.start c
  let outcome := if f.target.originalDisclaimer then "Anfechtung der Ausschlagung gilt als Annahme."
    else "Anfechtung der Annahme oder gleichgestellten Fristversäumung gilt als Ausschlagung."
  let fictionSource := if f.target.originalDisclaimer then acceptanceFictionId else renunciationFictionId
  let special := if f.target.expiryFiction then [lapseTargetId] else []
  let bar := f.absolute.expiredBy f.originalTime e.time
  let eligible := f.eligible
  let recipient := f.previousSuccessor
  let former := Guard.all [eligible, .check "Ursprüngliche tatsächliche Ausschlagung angefochten" f.target.originalDisclaimer,
    recipient.qualified c]
  let fictionTransfer := if f.target.originalDisclaimer then [] else
    legalTransfer c a eligible f.successorAfterFiction "avoidance-fiction"
  [c.branch "identified-avoidance-object" c.estate s!"Geprüftes Ausgangsereignis: {f.target.label}."
    (sourceDecisionRefs ++ special) f.original f.originalTime,
   c.branch "avoidance-relative-start" c.heir
    "Beginn der Anfechtungsfrist nach Ende der Zwangslage oder Kenntnis vom maßgeblichen Grund festgestellt."
    [triggerId] (.all [f.original, f.relative.trigger c.asOf]) time,
   c.branch "avoidance-six-weeks" c.heir "Reguläre Anfechtungsfrist beträgt sechs Wochen."
    [sixWeeksId, sixMonthsId] (.all [f.original, .deny (f.relative.abroad c)]) time,
   c.branch "avoidance-six-months" c.heir "Maßgeblicher Auslandsbezug verlängert die reguläre Anfechtungsfrist auf sechs Monate."
    [sixMonthsId] (.all [f.original, f.relative.abroad c]) time,
   c.branch "avoidance-relative-protection" c.heir
    "Entsprechende Anwendung von §§ 206, 210 und 211 ist in der ermittelten Ablaufgrenze berücksichtigt."
    (protectionRefs ++ calendarRefs) (.all [f.original, f.relative.protection,
      match f.relative.finalEnd c with
      | some boundary => .check s!"Endgültiger Ablauf nach Fristschutz t={boundary} ermittelt" true
      | none => .fact "Endgültige Schutzfrist rechtlich bestimmt" .unknown protectionRefs]) (f.relative.finalEnd c),
   c.branch "avoidance-after-absolute-limit" c.heir "Die Dreißigjahresgrenze schließt die Anfechtung aus."
    (outsideLimitId :: special) (.all [f.original, bar]) f.absolute.firstAfterThirtyYears,
   c.branch "avoidance-declared-to-court" c.estate "Die Anfechtung ist dem Nachlassgericht in der vorgeschriebenen Form erklärt."
    (avoidanceRecipientId :: probateFormRefs) f.form a,
   c.branch "avoidance-effective" c.estate s!"Wirksame Anfechtung der bezeichneten {f.target.label}."
    ([sixWeeksId, triggerId, sixMonthsId, outsideLimitId, avoidanceRecipientId, avoidanceFormId] ++ special) eligible a,
   c.branch "avoidance-fictions" c.heir outcome (fictionSource :: special) eligible a,
   c.branch "notify-avoidance-former-successor" recipient.id
    "Nachlassgericht soll dem durch die frühere Ausschlagung berufenen Erben die Anfechtung der Ausschlagung mitteilen."
    [notifyAvoidanceId] former a,
   c.branch "avoidance-notice-observed" recipient.id
    "Die Mitteilung der Anfechtung der Ausschlagung an den vorherigen Nachrücker ist zeitlich belegt."
    [notifyAvoidanceId] (.all [former, f.notice.delivered recipient.id a c [notifyAvoidanceId]]) f.notice.sent.time,
   c.branch "inspect-avoidance" f.inspection.requester
    "Nachlassgericht hat die Einsicht in die Ausschlagungsanfechtung bei glaubhaft gemachtem rechtlichen Interesse zu gestatten."
    [inspectAvoidanceId, inspectDeclineId] (.all [eligible,
      .check "Anfechtung einer ursprünglichen Ausschlagung" f.target.originalDisclaimer,
      f.inspection.eligible [inspectAvoidanceId, inspectDeclineId]])] ++ fictionTransfer

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.link.context f.findings

end Avoidance

namespace Examples

private def ctx (id description : String) : ProbateContext :=
  ⟨id, description, "E", "Nachlass N", "H", 2, 30, .yes, .yes⟩

private def ground (id : String) (kind : BasisKind := .statutory) (beginning : Tick := 4)
    (boundary : Tick := 16) : Ground := {
  id
  kind
  directlyCalled := .yes
  knewDevolution := .at beginning
  knewBasis := .at beginning
  courtNotificationOfThisDisposition := if kind == .statutory then .absent else .at beginning
  decedentLastDomicileOnlyAbroad := .no
  heirAbroadAtStart := .no
  stayAssessedAt := some beginning
  deadline := {
    appliesFrom := some beginning
    period := some .sixWeeks
    firstAfterRegularEnd := some boundary
    regularBoundaryEstablished := .yes
    forceMajeureProtection := .no
    incapacityProtection := .no } }

private def declaration (id : String) (action : Action) (time : Tick) (basis : String) : ActionEvent := {
  id
  estate := "Nachlass N"
  heir := "H"
  kind := action
  declaredAt := time
  time
  scope := .specified [basis]
  happened := .yes
  actor := .heir
  actorAuthorized := .yes
  conditioned := .no
  fixedToTime := .no
  mistakeAsToGround := .no
  toProbateCourt := .yes
  form := .probateRecord
  courtRecordUnderBeurkG := .yes }

private def act (id description : String) (g : Ground) (history : List ActionEvent) : Link :=
  let c := ctx id description
  { context := c
    original := {
      context := c
      grounds := [g]
      events := history
      groundsClosed := .yes
      eventsClosed := .yes
      treasuryAsRecipient := .no }
    basisId := g.id
    scopeOtherwiseValid := .yes }

private def statutory : Ground := ground "S"
private def will : Ground := ground "T" .testament
private def contract : Ground := ground "V" .inheritanceContract
private def accepted : ActionEvent := declaration "A" .accept 8 "S"
private def renounced : ActionEvent := declaration "R" .disclaim 8 "S"

private def relabel (l : Link) (id description : String) : Link := { l with context := ctx id description }

private def partialDecision : Shares.Facts := {
  link := { (act "E1950-partial" "Der Erbe will nur die Hälfte seines einzelnen bezeichneten Erbteils annehmen." statutory [accepted]) with
    scopeOtherwiseValid := .no }
  eventId := "A"
  action := .accept
  first := ⟨"Anteil 1", "S", .statutory, .yes, some 2⟩
  slicedWithinShare := .yes
  successorFractionUnder1952 := .no }

private def protectedFraction : Shares.Facts := { partialDecision with
  link := act "E1950-successor-portion" "Der Miterbe schlägt den ersten Nachlass hinsichtlich seines eigenen Anteils am vererbten Ausschlagungsrecht aus." statutory [renounced]
  eventId := "R"
  action := .disclaim
  successorFractionUnder1952 := .yes }

private def fractionAcceptance : Shares.Facts := { partialDecision with
  link := relabel partialDecision.link "E1950-successor-acceptance" "Der Miterbe erklärt stattdessen eine Annahme nur für denselben Bruchteil."
  successorFractionUnder1952 := .yes }

private def differentGrounds : Shares.Facts := {
  link := act "E1951-different" "Zwei ganze Erbteile aufgrund testamentarischer und hiervon verschiedener gesetzlicher Berufung." will
    [declaration "A" .accept 8 "T"]
  eventId := "A"
  action := .accept
  first := ⟨"Anteil 1", "T", .testament "Testament 1", .yes, some 2⟩
  additional := some ⟨"Anteil 2", "S", .statutory, .yes, some 15⟩
  knownSameGround := .no
  slicedWithinShare := .no
  testatorPermittedSplit := .no }

private def twoWills : Shares.Facts := { differentGrounds with
  link := relabel differentGrounds.link "E1951-two-wills" "Zwei testamentarische Erbteile. Der zweite fällt später an. Der Erblasser gestattet keine getrennte Behandlung."
  additional := some ⟨"Anteil 2", "T", .testament "Testament 2", .yes, some 22⟩
  knownSameGround := .unknown }

private def sameContractingParties : Shares.Facts := { twoWills with
  link := act "E1951-same-contract-parties" "Zwei vertragsmäßig zugewiesene Erbteile aus Verträgen derselben Personen in unterschiedlicher Reihenfolge." contract
    [declaration "A" .accept 8 "V"]
  first := ⟨"Anteil 1", "V", .bindingContract "Erbvertrag A" ["E", "H"], .yes, some 2⟩
  additional := some ⟨"Anteil 2", "V", .bindingContract "Erbvertrag B" ["H", "E"], .yes, some 18⟩ }

private def possibleDifferentParties : Shares.Facts := { sameContractingParties with
  link := relabel sameContractingParties.link "E1951-other-parties-open" "Erbverträge mit verschiedenen Beteiligten. Die weitere rechtliche Gleichheit des Berufungsgrundes ist offen."
  additional := some ⟨"Anteil 2", "V", .bindingContract "Erbvertrag B" ["E", "D"], .yes, some 18⟩ }

private def permission : Shares.Facts := { twoWills with
  link := relabel twoWills.link "E1951-testators-permission" "Obwohl beide Erbteile auf demselben Berufungsgrund beruhen, erlaubt der Erblasser ihre getrennte Behandlung."
  testatorPermittedSplit := .yes }

private def secondary (death beginning boundary : Tick) : Dossier := {
  context := ⟨"Zweitfall", "H verstirbt und U ist gesetzlicher Erbe.", "H", "Nachlass H", "U", death, 30, .yes, .yes⟩
  grounds := [ground "Z" .statutory beginning boundary]
  groundsClosed := .yes
  treasuryAsRecipient := .no
  eventsClosed := .yes }

private def inheritedRight : InheritedRight.Facts := {
  link := act "E1952-inherited" "H stirbt bei t=9 mit offenem Ausschlagungsrecht. U ist Miterbe zur Hälfte. Die zweite Erbschaft hat ein späteres Fristende." statutory []
  intermediaryDeath := .at 9
  secondary := secondary 9 10 25
  secondaryBasisId := "Z"
  heirOfIntermediary := .yes
  severalSecondaryHeirs := .yes
  secondaryShare := some (mkRat 1 2) }

private def laterOriginal : InheritedRight.Facts := { inheritedRight with
  link := relabel inheritedRight.link "E1952-original-end-later" "Die zweite Ausschlagungsfrist endet früher als die erste. Die erste Frist bleibt maßgeblich."
  secondary := secondary 9 10 13 }

private def consumedRight : InheritedRight.Facts := { inheritedRight with
  link := act "E1952-already-accepted" "H nahm den Nachlass bereits bei t=8 an und starb erst danach bei t=9." statutory [accepted] }

private def expiredRight : InheritedRight.Facts := { inheritedRight with
  link := relabel inheritedRight.link "E1952-already-expired" "H verstirbt erst nach dem verbindlich ermittelten ursprünglichen Ausschlagungsfristablauf."
  intermediaryDeath := .at 17
  secondary := secondary 17 19 29 }

private def secondaryBoundaryOpen : InheritedRight.Facts := { inheritedRight with
  link := relabel inheritedRight.link "E1952-secondary-end-open" "Das Recht ist vererblich. Der Kalenderbeleg zur zweiten Ausschlagungsfrist ist noch offen."
  secondary := { (secondary 9 10 25) with grounds := [{ (ground "Z" .statutory 10 25) with deadline := {} }] } }

private def formerSuccessor : Successor := ⟨"K", .yes⟩
private def readBy (who : String) : Inspection := ⟨who, .yes⟩

private def actualTransfer : Transfer.Facts := {
  link := act "E1953-transfer" "Ausschlagung bei t=8. K wäre ohne H beim Erbfall berufen. Die gerichtliche Mitteilung ist noch offen." statutory [renounced]
  disclaimerId := "R"
  successor := formerSuccessor
  inspection := readBy "Dritter" }

private def informedTransfer : Transfer.Facts := { actualTransfer with
  link := relabel actualTransfer.link "E1953-notice" "Nachlassgericht teilt dem berufenen K die Ausschlagung erst bei t=12 mit."
  notice := ⟨"K", .yes, .yes, .at 12⟩ }

private def openSuccessor : Transfer.Facts := { actualTransfer with
  link := relabel actualTransfer.link "E1953-successor-open" "Die tatsächliche Ausschlagung steht fest. Ob K im kontrafaktischen Erbfall berufen wäre, bleibt offen."
  successor := ⟨"K", .unknown⟩ }

private def wrongTransferEvent : Transfer.Facts := { actualTransfer with
  link := act "E1953-wrong-action" "Die bezeichnete Erklärung war eine Annahme. Der §-1953-Prüfung fehlt eine Ausschlagung." statutory [accepted]
  disclaimerId := "A" }

private def relative (start endTime : Tick) (cause : Avoidance.Cause := .other) : Avoidance.RelativeClock := {
  legalCause := cause
  coercionEnded := if cause == .coercion then .at start else .absent
  knowledgeOfCause := if cause == .coercion then .at 9 else .at start
  decedentLastDomicileOnlyAbroad := .no
  personAbroadAtStart := .no
  stayAssessedAt := some start
  calendarStart := some start
  calendarPeriod := some .sixWeeks
  regularFirstAfterEnd := some endTime
  regularKnown := .yes
  forceMajeureProtection := .no
  capacityProtection := .no
  estateProtection := .no }

private def originalAnnulment : Avoidance.Facts := {
  link := act "E1954-coercion" "Die Zwangslage bei Annahme endet erst bei t=12. Der Betroffene kennt den Vorgang schon bei t=9. Die formgerechte Anfechtung geht bei t=16 ein." statutory [accepted]
  target := .acceptance "A"
  declaration := declaration "Anf" .accept 16 "S"
  targetsOriginalAct := .yes
  voidableGround := .yes
  authorizedToAvoid := .yes
  relative := relative 12 18 .coercion
  absolute := ⟨some 8, some 80, .yes⟩
  successorAfterFiction := formerSuccessor }

private def knowledgeTrigger : Avoidance.Facts := { originalAnnulment with
  link := relabel originalAnnulment.link "E1954-knowledge" "Anderer Anfechtungsgrund. Entscheidend ist die festgestellte Kenntnis bei t=12."
  relative := relative 12 18 }

private def foreignHeir : Avoidance.Facts := { knowledgeTrigger with
  link := relabel knowledgeTrigger.link "E1954-abroad" "Der Erbe hält sich beim festgestellten Fristbeginn im Ausland auf. Die sechsmonatige Frist ist belegt."
  relative := { (relative 12 29) with personAbroadAtStart := .yes, calendarPeriod := some .sixMonths }
  declaration := declaration "Anf" .accept 22 "S" }

private def lastDomicileOnlyAbroad : Avoidance.Facts := { foreignHeir with
  link := relabel foreignHeir.link "E1954-foreign-domicile" "Der letzte Wohnsitz des Erblassers lag nur im Ausland. Der Aufenthalt des Erben beim Fristbeginn bleibt offen."
  relative := { foreignHeir.relative with
    decedentLastDomicileOnlyAbroad := .yes
    personAbroadAtStart := .unknown
    stayAssessedAt := none } }

private def lateStay : Avoidance.Facts := { foreignHeir with
  link := relabel foreignHeir.link "E1954-later-stay" "Der Aufenthalt des Erben im Ausland ist für t=14 und nicht für den Fristbeginn t=12 belegt."
  relative := { foreignHeir.relative with stayAssessedAt := some 14 } }

private def protectedEstate : Avoidance.Facts := { knowledgeTrigger with
  link := relabel knowledgeTrigger.link "E1954-estate-protection" "Ablaufsschutz nach § 211 ist entsprechend rechtsgeprüft. Anfechtung bei t=20 liegt nach der regulären und vor der verlängerten Grenze."
  relative := { knowledgeTrigger.relative with
    estateProtection := .yes
    protectedFirstAfterEnd := some 23
    protectedKnown := .yes }
  declaration := declaration "Anf" .accept 20 "S" }

private def expiredRelative : Avoidance.Facts := { knowledgeTrigger with
  link := relabel knowledgeTrigger.link "E1954-expired-relative" "Die Anfechtung geht auf der bereits abgelaufenen relativen Fristmarke ein."
  declaration := declaration "Anf" .accept 18 "S" }

private def expiredAbsolute : Avoidance.Facts := { knowledgeTrigger with
  link := relabel knowledgeTrigger.link "E1954-expired-absolute" "Relative Frist ab Kenntnis bei t=21 gewahrt. Die rechtlich bestimmte Dreißigjahresgrenze war bei t=20 erreicht."
  relative := relative 21 28
  absolute := ⟨some 8, some 20, .yes⟩
  declaration := declaration "Anf" .accept 22 "S" }

private def wrongAbsoluteAnchor : Avoidance.Facts := { knowledgeTrigger with
  link := relabel knowledgeTrigger.link "E1954-anchor-open" "Der vorhandene Kalenderbeleg zur Außenfrist knüpft an den Erbfall statt an die erst später erklärte Entscheidung an."
  absolute := ⟨some 2, some 80, .yes⟩ }

private def uncertifiedAbsoluteLimit : Avoidance.Facts := { knowledgeTrigger with
  link := relabel knowledgeTrigger.link "E1954-outer-limit-uncertified" "Die eingetragene Dreißigjahresgrenze ist ausdrücklich noch nicht rechtlich bestätigt."
  absolute := ⟨some 8, some 80, .no⟩ }

private def wrongCourt : Avoidance.Facts := { knowledgeTrigger with
  link := relabel knowledgeTrigger.link "E1955-court-negative" "Beurkundete Anfechtung wurde ausdrücklich nicht dem Nachlassgericht gegenüber erklärt."
  declaration := { knowledgeTrigger.declaration with toProbateCourt := .no } }

private def wrongForm : Avoidance.Facts := { knowledgeTrigger with
  link := relabel knowledgeTrigger.link "E1955-form-negative" "Anfechtung durch einfachen Brief an das Nachlassgericht."
  declaration := { knowledgeTrigger.declaration with form := .other } }

private def proxyLater : Avoidance.Facts := { knowledgeTrigger with
  link := relabel knowledgeTrigger.link "E1955-proxy-later" "Bevollmächtigter erklärt die Anfechtung formgerecht bei t=16. Notarielle Bescheinigung der öffentlich beglaubigten Vollmacht geht bei t=17 ein."
  declaration := { knowledgeTrigger.declaration with
    actor := .authorizedAgent
    proxy := {
      authorityPubliclyCertified := .yes
      kind := .notarialCertificate
      acceptableProof := .yes
      attached := .no
      produced := .at 17 } } }

private def proxyTooLate : Avoidance.Facts := { proxyLater with
  link := relabel proxyLater.link "E1955-proxy-expired" "Der Vollmachtsnachweis wird erst nach Ablauf der Anfechtungsfrist nachgebracht."
  declaration := { proxyLater.declaration with proxy := { proxyLater.declaration.proxy with produced := .at 19 } } }

private def avoidedLapse : Avoidance.Facts := { knowledgeTrigger with
  link := act "E1956-avoided-lapse" "Ausschlagungsfrist fruchtlos abgelaufen. Anfechtung der gesetzlichen Fristversäumung ist nach selbständig festgestelltem Grund und den übrigen Voraussetzungen erklärt." statutory []
  target := .deemedByLapse
  relative := relative 17 25
  absolute := ⟨some 16, some 80, .yes⟩
  declaration := declaration "Anf" .accept 20 "S" }

private def assertedLapseAlreadyAccepted : Avoidance.Facts := { avoidedLapse with
  link := act "E1956-no-lapse-after-acceptance" "Bei t=8 wurde bereits ausdrücklich angenommen. Behauptete Annahmefiktion durch Fristversäumnis ist nicht belegt." statutory [accepted] }

private def mistakenOriginal : Avoidance.Facts := { knowledgeTrigger with
  link := act "E1957-original-never-accepted" "Die bezeichnete Annahme gilt bereits wegen Irrtums über ihren Berufungsgrund als nicht erfolgt." statutory
    [{ accepted with mistakeAsToGround := .yes }] }

private def avoidedDisclaimer : Avoidance.Facts := { knowledgeTrigger with
  link := act "E1957-disclaimer-avoided" "Frühere Ausschlagung bei t=8 wird wirksam bei t=16 angefochten. Der vorherige Nachrücker K ist bezeichnet. Mitteilung ist noch offen." statutory [renounced]
  target := .disclaimer "R"
  previousSuccessor := formerSuccessor
  inspection := readBy "Interessierte Person" }

private def avoidanceNotice : Avoidance.Facts := { avoidedDisclaimer with
  link := relabel avoidedDisclaimer.link "E1957-notice" "Anfechtung der früheren Ausschlagung wird dem früher nachgerückten K bei t=19 gerichtlich mitgeteilt."
  notice := ⟨"K", .yes, .yes, .at 19⟩ }

private def avoidanceWrongTarget : Avoidance.Facts := { avoidedDisclaimer with
  link := relabel avoidedDisclaimer.link "E1957-target-mismatch" "Die formgerechte Anfechtungserklärung betrifft einen anderen Vorgang als die ausgewählte frühere Ausschlagung."
  targetsOriginalAct := .no }

def cases : List PackageCase :=
  [partialDecision, protectedFraction, fractionAcceptance, differentGrounds, twoWills, sameContractingParties,
    possibleDifferentParties, permission].map Shares.Facts.toPackageCase ++
  [inheritedRight, laterOriginal, consumedRight, expiredRight, secondaryBoundaryOpen].map InheritedRight.Facts.toPackageCase ++
  [actualTransfer, informedTransfer, openSuccessor, wrongTransferEvent].map Transfer.Facts.toPackageCase ++
  [originalAnnulment, knowledgeTrigger, foreignHeir, lastDomicileOnlyAbroad, lateStay, protectedEstate,
    expiredRelative, expiredAbsolute, wrongAbsoluteAnchor, uncertifiedAbsoluteLimit, wrongCourt, wrongForm, proxyLater, proxyTooLate,
    avoidedLapse, assertedLapseAlreadyAccepted, mistakenOriginal, avoidedDisclaimer, avoidanceNotice,
    avoidanceWrongTarget].map Avoidance.Facts.toPackageCase

end Examples

private def supported (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun b => b.id == id && b.guard.established)

private def refuted (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun b => b.id == id && b.guard.established false)

private def unresolved (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun b => b.id == id && !b.guard.established && !b.guard.established false)

private def eventTime (findings : List (Branch String)) (id : String) : Option Tick :=
  (findings.find? (fun b => b.id == id && b.supported)).bind (·.eventAt)

open Examples in
theorem sharesChecked :
    supported partialDecision.findings "partial-decision-invalid" = true ∧
    supported differentGrounds.findings "different-grounds-can-separate" = true ∧
    supported twoWills.findings "same-ground-by-instruments" = true ∧
    eventTime twoWills.findings "same-ground-extension" = some 22 ∧
    supported sameContractingParties.findings "same-ground-extension" = true ∧
    unresolved possibleDifferentParties.findings "same-ground-extension" = true ∧
    supported permission.findings "testator-allows-separate-decisions" = true ∧
    refuted permission.findings "same-ground-extension" = true := by decide

open Examples in
theorem successorShareExceptionChecked :
    supported protectedFraction.findings "partial-renunciation-within-successor-share" = true ∧
    refuted protectedFraction.findings "partial-decision-invalid" = true ∧
    refuted fractionAcceptance.findings "partial-renunciation-within-successor-share" = true ∧
    supported fractionAcceptance.findings "partial-decision-invalid" = true := by decide

open Examples in
theorem inheritedRightChecked :
    supported inheritedRight.findings "renunciation-right-inherited" = true ∧
    supported inheritedRight.findings "coheir-may-renounce-own-fraction" = true ∧
    inheritedRight.finalEnd = some 25 ∧ laterOriginal.finalEnd = some 16 ∧
    refuted consumedRight.findings "renunciation-right-inherited" = true ∧
    refuted expiredRight.findings "renunciation-right-inherited" = true ∧
    supported secondaryBoundaryOpen.findings "renunciation-right-inherited" = true ∧
    unresolved secondaryBoundaryOpen.findings "second-estate-expiry-floor" = true := by decide

open Examples in
theorem renunciationEffectsChecked :
    eventTime actualTransfer.findings "actual-renunciation-observed" = some 8 ∧
    eventTime actualTransfer.findings "actual-renunciation-devolution-deemed-absent" = some 2 ∧
    eventTime actualTransfer.findings "actual-renunciation-successor-effect-at-fall" = some 2 ∧
    unresolved actualTransfer.findings "renunciation-notice-observed" = true ∧
    eventTime informedTransfer.findings "renunciation-notice-observed" = some 12 ∧
    supported actualTransfer.findings "inspect-renunciation" = true ∧
    supported openSuccessor.findings "actual-renunciation-devolution-deemed-absent" = true ∧
    unresolved openSuccessor.findings "actual-renunciation-successor-appointed" = true ∧
    refuted wrongTransferEvent.findings "actual-renunciation-observed" = true := by decide

open Examples in
theorem avoidanceClockChecked :
    eventTime originalAnnulment.findings "avoidance-relative-start" = some 12 ∧
    eventTime knowledgeTrigger.findings "avoidance-relative-start" = some 12 ∧
    supported foreignHeir.findings "avoidance-six-months" = true ∧
    supported lastDomicileOnlyAbroad.findings "avoidance-six-months" = true ∧
    unresolved lateStay.findings "avoidance-six-months" = true ∧
    supported protectedEstate.findings "avoidance-effective" = true ∧
    refuted expiredRelative.findings "avoidance-effective" = true ∧
    supported expiredAbsolute.findings "avoidance-after-absolute-limit" = true ∧
    refuted expiredAbsolute.findings "avoidance-effective" = true ∧
    unresolved wrongAbsoluteAnchor.findings "avoidance-effective" = true ∧
    unresolved uncertifiedAbsoluteLimit.findings "avoidance-effective" = true := by decide

open Examples in
theorem avoidanceFormChecked :
    supported knowledgeTrigger.findings "avoidance-declared-to-court" = true ∧
    refuted wrongCourt.findings "avoidance-effective" = true ∧
    refuted wrongForm.findings "avoidance-effective" = true ∧
    supported proxyLater.findings "avoidance-effective" = true ∧
    refuted proxyTooLate.findings "avoidance-effective" = true ∧
    refuted avoidanceWrongTarget.findings "avoidance-effective" = true := by decide

open Examples in
theorem avoidanceEffectsChecked :
    eventTime originalAnnulment.findings "avoidance-fictions" = some 16 ∧
    eventTime originalAnnulment.findings "avoidance-fiction-successor-effect-at-fall" = some 2 ∧
    refuted originalAnnulment.findings "notify-avoidance-former-successor" = true ∧
    eventTime avoidedLapse.findings "identified-avoidance-object" = some 16 ∧
    supported avoidedLapse.findings "avoidance-fictions" = true ∧
    refuted assertedLapseAlreadyAccepted.findings "avoidance-effective" = true ∧
    refuted mistakenOriginal.findings "avoidance-effective" = true ∧
    supported avoidedDisclaimer.findings "avoidance-fictions" = true ∧
    supported avoidedDisclaimer.findings "notify-avoidance-former-successor" = true ∧
    supported avoidedDisclaimer.findings "inspect-avoidance" = true ∧
    unresolved avoidedDisclaimer.findings "avoidance-notice-observed" = true ∧
    eventTime avoidanceNotice.findings "avoidance-notice-observed" = some 19 := by decide

def package : Package := ⟨"inheritance-avoidance", "Teilentscheidungen, nachrückende Erben und Anfechtung der Erbschaftsentscheidung",
  Examples.cases⟩

end GermanLegalLean.BGB.InheritanceAvoidance
