import GermanLegalLean.Statutes.BGB.EmergencyWitnessTestament
import GermanLegalLean.Statutes.BGB.LimitationSuspension
import GermanLegalLean.Statutes.BGB.PurchaseDefectRemediesAndLimitation

namespace GermanLegalLean.BGB.EmergencyTestamentDuration

open AvoidanceGrounds (Moment)
open EmergencyWitnessTestament (EmergencyOrigin)
open LimitationSuspension (DayInterval relativeDay scanDays)
open PurchaseDefectRemediesAndLimitation (DatedOccurrence)
open TestamentaryDesignations (Will)

abbrev lapseSource := "bgb.2252.1.1.emergency-will-deemed-unmade-after-three-months-if-testator-still-lives"
abbrev suspensionSource := "bgb.2252.2.1.notarial-inability-suspends-start-and-running-of-period"
abbrev restartSource := "bgb.2252.3.1.timely-new-sea-voyage-interrupts-period-and-renews-full-term"
abbrev retentionSource := "bgb.2252.4.1.emergency-testament-retained-for-certain-missing-person-decisions"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def asCoverage : Evidence → Evidence
  | .no => .unknown
  | other => other
private def emit (id subject outcome source : String) (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id,[source],subject,outcome,guard,if guard.established then t else none⟩

private def distinctEvents (prior later : DatedOccurrence) (source : String) : Guard :=
  if prior.occurrence.name == later.occurrence.name && prior.occurrence.established == .yes &&
      later.occurrence.established == .yes then
    fact source "Zwei als eigenständig festgestellte Vorgänge verwenden dieselbe Ereigniskennung" .disputed
  else .check "Die bezeichneten Vorgänge sind getrennt zugeordnet" (prior.occurrence.name != later.occurrence.name)

structure Scope where
  origin : EmergencyOrigin
  execution : DatedOccurrence
  reviewAt : Moment
  deriving Repr

def Scope.will (s : Scope) : Will := s.origin.will

def Scope.bound (s : Scope) (source : String) : Guard := .all [
  s.origin.validAtExecution,
  s.execution.scope s.will.review.asOf "Rechtlich maßgeblicher Zeitpunkt der Errichtung" source,
  .check "Der Bewertungszeitpunkt stimmt mit dem Aktenstand überein" (s.reviewAt.tick? == some s.will.review.asOf),
  if s.will.executed.occurred == .yes && s.execution.occurrence.established == .yes &&
      s.will.executed.time != some s.execution.occurrence.atTime then
    fact source "Für die Errichtung sind zwei nicht übereinstimmende Zeitpunkte positiv festgestellt" .disputed
  else .check "Der ausgewiesene Kalendertag ist genau dieser Errichtung zugeordnet"
    (s.will.executed.time == some s.execution.occurrence.atTime)]

inductive CycleBeginning where
  | startsWithAnchor (notarialExecutionNotPrevented : Evidence)
  | restored (restoration : DatedOccurrence) (unableUntilThen : Evidence)
      (legallyCountingFromRestorationDayStart : Evidence)
  | stillUnable (unableContinuouslyUntilEndOfAvailableHistory : Evidence)
  | unknown | disputed
  deriving Repr

structure PausedDays where
  episode : String
  first : Deadlines.Date
  afterLast : Deadlines.Date
  couldNotExecuteBeforeNotaryForEntireInterval : Evidence := .unknown
  boundariesLegallyNormalized : Evidence := .unknown
  deriving Repr

structure CycleHistory where
  testament : String
  person : String
  anchoredAt : String
  availableThrough : Moment
  beginning : CycleBeginning
  pauses : List PausedDays := []
  noOtherPauseInObservedHistory : Evidence := .unknown
  deriving Repr

def CycleHistory.bound (h : CycleHistory) (s : Scope) (anchor : DatedOccurrence) (through : Moment) : Guard := .all [
  s.bound suspensionSource,
  .check "Notariatsgeschichte gehört zu diesem Testament, zur Person und zur bezeichneten Fristphase"
    (h.testament == s.will.id && h.person == s.will.testator && h.anchoredAt == anchor.occurrence.name),
  anchor.scope s.will.review.asOf "Auslöser dieser Fristphase" suspensionSource,
  .check "Die Abfrage liegt nach dem Auslöser der Fristphase" (anchor.calendar.noLaterThan through),
  if through.noLaterThan h.availableThrough && h.availableThrough.noLaterThan s.reviewAt then .top
  else gap suspensionSource "Die nachgewiesene Notariatsgeschichte reicht bis zum abgefragten Zeitpunkt im Beobachtungsstand"]

def CycleHistory.pausesChecked (h : CycleHistory) (first : Deadlines.Date) : Guard := .all [
  fact suspensionSource "Alle für diese Phase im beobachteten Zeitraum rechtlich erheblichen Hemmungen sind erfasst"
    (asCoverage h.noOtherPauseInObservedHistory),
  .check "Hemmungsnachweise haben verschiedene Kennungen"
    ((h.pauses.map (·.episode)).eraseDups.length == h.pauses.length),
  .all (h.pauses.map fun p => .all [
    .check "Das Hemmungsintervall ist bezeichnet, positiv und innerhalb der laufenden Fristphase dokumentiert"
      (!p.episode.isEmpty && (compare first p.first).isLE && (compare p.first p.afterLast).isLT &&
        (compare p.afterLast h.availableThrough.day).isLE),
    fact suspensionSource "Notarielle Errichtung war im gesamten bezeichneten Zeitraum unmöglich"
      p.couldNotExecuteBeforeNotaryForEntireInterval,
    fact suspensionSource "Die angegebenen Tagesgrenzen bilden die rechtlich zu zählende Hemmung ab"
      p.boundariesLegallyNormalized])]

private def CycleHistory.restoredAt (h : CycleHistory) (s : Scope) (anchor restoration : DatedOccurrence)
    (unable : Evidence) : Guard := .all [
  restoration.scope s.will.review.asOf "Wiedererlangte Möglichkeit notarieller Errichtung" suspensionSource,
  distinctEvents anchor restoration suspensionSource,
  .check "Die Wiedererlangung folgt dem Auslöser und gehört noch zur dokumentierten Phase"
    (anchor.occurrence.atTime < restoration.occurrence.atTime && restoration.calendar.noLaterThan h.availableThrough),
  fact suspensionSource "Seit dem Auslöser war die Errichtung vor einem Notar bis zur Wiedererlangung durchgehend unmöglich"
    unable]

def CycleHistory.hadSuspension (h : CycleHistory) (s : Scope) (anchor : DatedOccurrence) : Guard := .all [
  h.bound s anchor h.availableThrough,
  .any [
    match h.beginning with
    | .startsWithAnchor available => .deny (fact suspensionSource "Notarielle Errichtung war zu Beginn möglich" available)
    | .restored restoration unable _ => h.restoredAt s anchor restoration unable
    | .stillUnable unable => fact suspensionSource "Notarielle Errichtung ist bis zum Beobachtungsstichtag durchgehend unmöglich" unable
    | .unknown => gap suspensionSource "Notarielle Errichtung war erst ab einem späteren Zeitpunkt möglich"
    | .disputed => fact suspensionSource "Möglichkeit notarieller Errichtung zum Beginn der Frist ist streitig" .disputed,
    .any (h.pauses.map fun p => .all [
      .check "Das rechtlich zugeordnete Hemmungsintervall liegt nach dem Auslöser der Fristphase"
        (!p.episode.isEmpty && (compare anchor.calendar.day p.first).isLE && (compare p.first p.afterLast).isLT &&
          (compare p.afterLast h.availableThrough.day).isLE),
      fact suspensionSource "Es war im bezeichneten Hemmungsintervall durchgehend keine Errichtung vor einem Notar möglich"
        p.couldNotExecuteBeforeNotaryForEntireInterval,
      fact suspensionSource "Tagesgrenzen des Hemmungsintervalls sind rechtlich geprüft" p.boundariesLegallyNormalized]),
    if h.noOtherPauseInObservedHistory == .yes then .bottom else
      fact suspensionSource "Ein zusätzliches durchgehendes Hemmungsintervall ist geprüft"
        (asCoverage h.noOtherPauseInObservedHistory)]]

inductive Progress where
  | elapsed (boundary : Moment)
  | running | open
  deriving Repr

structure ClockReading where
  basis : Guard
  progress : Progress
  deriving Repr

def ClockReading.ended (r : ClockReading) : Guard := .all [r.basis, match r.progress with
  | .elapsed _ => .top
  | .running => .bottom
  | .open => gap lapseSource "Ablauf der Gültigkeitsfrist ist für diesen Beobachtungszeitpunkt bestimmt"]

def ClockReading.unelapsed (r : ClockReading) : Guard := .all [r.basis, match r.progress with
  | .elapsed _ => .bottom
  | .running => .top
  | .open => gap restartSource "Die Frist ist beim bezeichneten Vorgang noch nicht abgelaufen"]

def ClockReading.boundary? (r : ClockReading) : Option Moment :=
  if !r.basis.established then none else
    match r.progress with | .elapsed t => some t | _ => none

private def openReading (g : Guard) : ClockReading := ⟨g,.open⟩

private def runningIf (g : Guard) : ClockReading := ⟨g,if g.established then .running else .open⟩

private def countThrough (h : CycleHistory) (base through : Moment) (dayStart : Bool) (g : Guard)
    (calendarNotarialAvailability : Guard) : ClockReading :=
  let raw := Deadlines.periodEnd base.day (if dayStart then .dayStart else .event) (.months 3)
  let first := if dayStart then base.day else base.day.addDays 1
  match raw with
  | .error _ => openReading (.all [g,gap lapseSource "Dreimonatsfrist kalendarisch bestimmt"])
  | .ok limit =>
    let earliest := limit.lastDay.addDays 1
    if (compare through.day earliest).isLT then runningIf g else
    let complete := Guard.all [g,calendarNotarialAvailability,h.pausesChecked first]
    let days := relativeDay first earliest
    let bands := h.pauses.map fun p =>
      (⟨relativeDay first p.first,relativeDay first p.afterLast⟩ : DayInterval)
    let observed := relativeDay first through.day
    if !complete.established then openReading complete else
      match scanDays bands [] 0 days (min observed 5000) with
      | .complete offset => ⟨complete,.elapsed ⟨first.addDays (Std.Time.Day.Offset.ofNat offset),0⟩⟩
      | .openScan .horizon _ =>
        if observed ≤ 5000 then ⟨complete,.running⟩ else
          openReading (.all [complete,gap suspensionSource "Suchgrenze für die Hemmungsakte liegt vor dem Bewertungszeitpunkt"])
      | .openScan _ _ => openReading (.all [complete,gap suspensionSource "Hemmungsakte lässt die Tagezählung offen"])

def CycleHistory.read (h : CycleHistory) (s : Scope) (anchor : DatedOccurrence) (through : Moment) : ClockReading :=
  let g := h.bound s anchor through
  match h.beginning with
  | .startsWithAnchor available =>
    countThrough h anchor.calendar through false g
      (fact suspensionSource "Notarielle Errichtung war beim Auslöser möglich oder ihre Wiedererlangung ist gesondert belegt"
        (asCoverage available))
  | .restored restored unable normalization =>
    let witness := h.restoredAt s anchor restored unable
    let known := Guard.all [g,witness]
    if through.noLaterThan restored.calendar then runningIf known
    else
      if normalization == .unknown || normalization == .disputed then
        openReading (.all [known,fact suspensionSource "Rechtlich maßgeblicher Beginn ist einem Tagesbeginn zugeordnet oder als Ereignis eingeordnet"
          (if normalization == .disputed then .disputed else .unknown)])
      else
        let basis := Guard.all [known,.check "Ein als maßgeblich angesetzter Tagesbeginn stimmt mit der protokollierten Uhrzeit überein"
          (normalization != .yes || restored.calendar.second.val == 0)]
        countThrough h restored.calendar through (normalization == .yes) basis .top
  | .stillUnable unable =>
    runningIf (.all [g,fact suspensionSource "Bis zu diesem Zeitpunkt kann der Erblasser durchgehend kein notarielles Testament errichten"
      (asCoverage unable)])
  | .unknown => openReading (.all [g,gap suspensionSource "Beginn und Laufhemmung der Frist sind für diese Person festgestellt"])
  | .disputed => openReading (.all [g,fact suspensionSource "Zeitpunkt der Wiedererlangung oder die Ausgangsakte ist streitig" .disputed])

inductive VoyageEnd where
  | arrived (arrival : DatedOccurrence) (theSameVoyageEnded : Evidence) (history : CycleHistory)
  | continuing (provedThroughReview : Evidence)
  | unknown | disputed
  deriving Repr

structure RenewedVoyage where
  voyage : String
  person : String
  departed : DatedOccurrence
  thisIsADistinctNewSeaVoyage : Evidence := .unknown
  ending : VoyageEnd
  noAdditionalRelevantSeaVoyage : Evidence := .unknown
  deriving Repr

inductive VoyageRecord where
  | noneThroughReview (examined : Evidence)
  | one (voyage : RenewedVoyage)
  | multiple | unknown | disputed
  deriving Repr

structure Review where
  scope : Scope
  originalHistory : CycleHistory
  voyages : VoyageRecord := .unknown
  deriving Repr

def Review.initialAt (r : Review) (query : Moment) : ClockReading :=
  r.originalHistory.read r.scope r.scope.execution query

def RenewedVoyage.departureBound (v : RenewedVoyage) (r : Review) : Guard :=
  let s := r.scope
  .all [s.bound restartSource,
    .check "Die neue Reise betrifft die Person und das ursprünglich auf See errichtete Testament"
      (s.origin.maritimeOrigin && v.person == s.will.testator && !v.voyage.isEmpty),
    .check "Die neue Seereise ist nach der Errichtung des bezeichneten Testaments angetreten worden"
      (s.execution.occurrence.atTime < v.departed.occurrence.atTime),
    distinctEvents s.execution v.departed restartSource,
    v.departed.scope s.will.review.asOf "Beginn der neuen Seereise" restartSource,
    fact restartSource "Die bezeichnete Fahrt ist eine neue Seereise im Sinne des § 2252 Abs. 3"
      v.thisIsADistinctNewSeaVoyage]

def RenewedVoyage.qualifies (v : RenewedVoyage) (r : Review) : Guard :=
  let departure := v.departureBound r
  if departure.established then .all [departure,(r.initialAt v.departed.calendar).unelapsed]
  else departure

def RenewedVoyage.afterReturn (v : RenewedVoyage) (r : Review) : Guard × Option DatedOccurrence :=
  let condition := v.qualifies r
  match v.ending with
  | .arrived arrived ended _ =>
    let passage := Guard.all [condition,
      arrived.scope r.scope.will.review.asOf "Beendigung dieser neuen Seereise" restartSource,
      distinctEvents v.departed arrived restartSource,
      distinctEvents r.scope.execution arrived restartSource,
      .check "Beendigung liegt nach dem Beginn dieser Reise" (v.departed.occurrence.atTime < arrived.occurrence.atTime),
      fact restartSource "Gerade die berücksichtigte neue Seereise ist beendet" ended]
    (passage,if passage.established then some arrived else none)
  | .continuing ongoing => (.all [condition,
      .deny (fact restartSource "Die neue Seereise dauert im Beobachtungszeitpunkt nachweislich an" ongoing)],none)
  | .unknown => (.all [condition,gap restartSource "Beendigung der neuen Seereise ist festgestellt"],none)
  | .disputed => (.all [condition,fact restartSource "Beendigung der neuen Seereise ist streitig" .disputed],none)

def Review.clock (r : Review) : ClockReading :=
  let s := r.scope
  let original := r.initialAt s.reviewAt
  if !s.origin.maritimeOrigin then original else
  match r.voyages with
  | .noneThroughReview e =>
    let full := Guard.all [original.basis,
      fact restartSource "Keine weitere Seereise der Person bis zu diesem Beobachtungszeitpunkt festgestellt"
        (asCoverage e)]
    ⟨full,if full.established then original.progress else .open⟩
  | .one v =>
    let departure := v.departureBound r
    let before := r.initialAt v.departed.calendar
    let full := fact restartSource "Eine weitere rechtlich erhebliche Seereise zwischen Errichtung und Bewertung ist ausgeschlossen"
      (asCoverage v.noAdditionalRelevantSeaVoyage)
    let qualified := v.qualifies r
    if departure.established && before.boundary?.isSome then
      ⟨.all [departure,before.basis,full],if full.established then before.progress else .open⟩
    else if qualified.established false then
      let stillOriginal := Guard.all [original.basis,full,.deny qualified]
      ⟨stillOriginal,if stillOriginal.established then original.progress else .open⟩
    else match v.ending with
    | .continuing ongoing => runningIf (.all [qualified,full,
        fact restartSource "Die als Unterbrechung erfasste neue Reise dauert noch an" ongoing])
    | .arrived _ _ history =>
      let (returnGuard, endTime) := v.afterReturn r
      match endTime with
      | some arrived =>
        let renewed := history.read s arrived s.reviewAt
        ⟨.all [returnGuard,full,renewed.basis],if full.established then renewed.progress else .open⟩
      | none => openReading (.all [returnGuard,full])
    | _ => openReading (.all [qualified,full,(v.afterReturn r).1])
  | .multiple => openReading (.all [s.bound lapseSource,gap restartSource
      "Mehr als eine weitere Seereise bedarf einer gesonderten chronologischen Prüfung"])
  | .unknown => openReading (.all [s.bound lapseSource,gap restartSource "Ob eine weitere Seereise die Frist unterbrochen hat"])
  | .disputed => openReading (.all [s.bound lapseSource,fact restartSource "Eine weitere Seereise ist streitig" .disputed])

inductive SurvivalRecord where
  | observedAlive (person : String) (when : DatedOccurrence) (wasAliveThen : Evidence)
  | verifiedDeath (person : String) (when : DatedOccurrence) (deathKnownAsFact : Evidence)
  | unknown | disputed
  deriving Repr

def SurvivalRecord.livedAt (l : SurvivalRecord) (s : Scope) (boundary : Moment) : Guard :=
  match l with
  | .observedAlive person whenAlive alive => .all [
    .check "Lebenszeichen bezieht sich auf den Erblasser" (person == s.will.testator),
    whenAlive.scope s.will.review.asOf "Tatsächliches Lebenszeichen" lapseSource,
    fact lapseSource "Der Erblasser lebte beim angegebenen Lebenszeichen" alive,
    if boundary.noLaterThan whenAlive.calendar then .top else gap lapseSource "Früheres Lebenszeichen belegt kein Überleben der Gültigkeitsfrist"]
  | .verifiedDeath person whenDead dead => .all [
    .check "Festgestellter tatsächlicher Tod betrifft den Erblasser" (person == s.will.testator),
    whenDead.scope s.will.review.asOf "Tatsächlich festgestellter Todeszeitpunkt" lapseSource,
    fact lapseSource "Der Tod zu diesem Zeitpunkt ist als tatsächlicher Vorgang und nicht nur durch eine gesetzliche Vermutung belegt" dead,
    match boundary.tick?, whenDead.calendar.tick? with
    | some expiry,some death =>
      if expiry == death then gap lapseSource "Reihenfolge von Tod und Fristablauf am selben Zeitmarker"
      else .check "Der tatsächlich festgestellte Tod trat nach Fristablauf ein" (expiry < death)
    | _,_ => gap lapseSource "Der tatsächliche Tod ist zum Ablauf der Gültigkeitsfrist zeitlich bestimmt"]
  | .unknown => gap lapseSource "Ob der Erblasser beim Fristablauf noch lebte"
  | .disputed => fact lapseSource "Überleben des Erblassers am Fristablauf ist streitig" .disputed

def Review.deemedUnmade (r : Review) (life : SurvivalRecord) : Guard :=
  let clock := r.clock
  match clock.boundary? with
  | none => clock.ended
  | some moment => .all [clock.ended,life.livedAt r.scope moment]

inductive MissingDecisionKind where
  | pronouncedDead | courtDeterminedTime
  deriving Repr

structure MissingPersonFile where
  person : String
  proceeding : String
  category : MissingDecisionKind
  decision : DatedOccurrence
  lastKnownAlive : DatedOccurrence
  decisionOperativeUnderMissingPersonsAct : Evidence := .unknown
  lastMomentAliveAccordingToAvailableReports : Evidence := .unknown
  deriving Repr

def MissingPersonFile.preserves (f : MissingPersonFile) (r : Review) : Guard :=
  let s := r.scope
  let clock := r.clock
  .all [clock.ended,
    .check "Entscheidung und Nachricht zum letzten Lebenszeichen betreffen denselben Erblasser und ein bezeichnetes Verfahren"
      (f.person == s.will.testator && !f.proceeding.isEmpty &&
        f.lastKnownAlive.occurrence.atTime <= f.decision.occurrence.atTime),
    distinctEvents f.lastKnownAlive f.decision retentionSource,
    f.decision.scope s.will.review.asOf "Todeserklärung oder gerichtliche Todeszeitfeststellung nach VerschG" retentionSource,
    fact retentionSource (match f.category with
      | .pronouncedDead => "Die Todeserklärung nach dem Verschollenheitsgesetz ist rechtlich maßgeblich geworden"
      | .courtDeterminedTime => "Die Todeszeitfeststellung nach dem Verschollenheitsgesetz ist rechtlich maßgeblich geworden")
      f.decisionOperativeUnderMissingPersonsAct,
    f.lastKnownAlive.scope s.will.review.asOf "Zeit, zu der der Erblasser den verfügbaren Nachrichten zufolge zuletzt noch lebte" retentionSource,
    fact retentionSource "Die genannte Zeit bezeichnet das letzte nach den vorhandenen Nachrichten festgestellte Lebenszeichen"
      f.lastMomentAliveAccordingToAvailableReports,
    match clock.boundary? with
    | none => gap retentionSource "Lebenszeichen und Entscheidung sind zur tatsächlich ermittelten Fristgrenze zugeordnet"
    | some moment => .all [
      .check "Todeserklärung oder Todeszeitfeststellung ist nach Ablauf der Gültigkeitsfrist erfolgt"
        (!f.decision.calendar.noLaterThan moment),
      .check "Beim letzten bekannten tatsächlichen Lebenszeichen war die Gültigkeitsfrist noch nicht abgelaufen"
        (!moment.noLaterThan f.lastKnownAlive.calendar)]]

def Review.findings (r : Review) (life : SurvivalRecord) (record : Option MissingPersonFile := none) : List (Branch String) :=
  let w := r.scope.will
  let subject := r.scope.origin.subject
  let elapsed := r.clock
  let previous := r.originalHistory.hadSuspension r.scope r.scope.execution
  let interruption := match r.voyages with
    | .one v => v.qualifies r
    | .noneThroughReview e => .deny (fact restartSource "Eine weitere Seereise ist bis zur Bewertung ausgeschlossen" e)
    | .disputed => fact restartSource "Eine weitere Seereise ist streitig" .disputed
    | _ => gap restartSource "Eine einzelne rechtlich erhebliche neue Seereise im geprüften Umfang ist festgestellt"
  let renewal := match r.voyages with
    | .one v => v.afterReturn r
    | _ => (interruption,none)
  let missing := match record with
    | some f => f.preserves r
    | none => gap retentionSource "Todeserklärung oder gerichtliche Todeszeitfeststellung und letzte Lebensnachricht"
  let ordinary := r.deemedUnmade life
  let consistency := if ordinary.established && missing.established then
    fact retentionSource
      "Die tatsächlichen Lebensnachweise für § 2252 Absatz 1 und die Nachrichtenlage für Absatz 4 sind im selben Bewertungsstand nicht vereinbart"
      .disputed else .top
  let t := elapsed.boundary?.bind Moment.tick?
  let renewedSuspension : List Guard := match r.voyages with
    | .one v => match v.ending,renewal.2 with
      | .arrived _ _ history,some anchor =>
        [.all [renewal.1,history.hadSuspension r.scope anchor]]
      | _,_ => []
    | _ => []
  [
    emit "2252-running-period-elapsed" subject
      ("Die drei Monate der Frist sind unter den bezeichneten Hemmungs- und Unterbrechungsumständen verstrichen. Grenze: " ++
        (elapsed.boundary?.map Moment.display).getD "offen oder noch nicht erreicht") lapseSource elapsed.ended t,
    emit "2252-emergency-testament-deemed-not-made-on-survival-of-the-period" subject
      "Das geprüfte Nottestament gilt als nicht errichtet, da der Erblasser den Fristablauf überlebt hat."
      lapseSource (.all [ordinary,consistency]) t,
    emit "2252-recorded-inability-before-notary-suspends-the-first-cycle" subject
      "Die belegte anfängliche oder spätere Unmöglichkeit notarieller Errichtung hemmt den Fristlauf im erfassten Zeitraum."
      suspensionSource previous w.executed.time,
    emit "2252-new-sea-voyage-interrupts-current-period" subject
      "Die rechtzeitig angetretene weitere Seereise unterbricht die bis dahin laufende Gültigkeitsfrist."
      restartSource (.all [r.scope.bound restartSource,.check "Nottestament ist in der Form auf See errichtet" r.scope.origin.maritimeOrigin,
        interruption]) (match r.voyages with | .one v => some v.departed.occurrence.atTime | _ => none),
    emit "2252-full-term-renews-after-conclusion-of-new-sea-voyage" subject
      "Nach Beendigung derselben neuen Seereise steht wieder die volle Frist zur Verfügung, vorbehaltlich einer Hemmung."
      restartSource (.all [r.scope.bound restartSource,.check "Nottestament ist in der Form auf See errichtet" r.scope.origin.maritimeOrigin,
        renewal.1]) (renewal.2.map (·.occurrence.atTime)),
    emit "2252-retains-effect-for-the-assessed-missing-person-decision" subject
      "Das geprüfte Nottestament behält seine Kraft nach § 2252 Abs. 4, weil die letzte Lebensnachricht vor Ablauf und die Entscheidung nach Ablauf liegt."
      retentionSource (.all [missing,consistency]) (record.map (·.decision.occurrence.atTime))] ++
  renewedSuspension.map (fun proof =>
    emit "2252-recorded-inability-suspends-the-renewed-cycle" subject
      "Die nach Beendigung der neuen Seereise belegte Unmöglichkeit notarieller Errichtung hemmt auch diese Fristphase."
      suspensionSource proof (renewal.2.map (·.occurrence.atTime)))

namespace Examples

open EmergencyMayoralTestament (MayoralAttempt MayorAuthority Witness WitnessGroup)
open EmergencyWitnessTestament (WitnessAttempt SeaVoyage)
open InheritanceAcceptance (Observed)
open TestamentaryCapacity (Assessment)

private def day (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Deadlines.Date :=
  Std.Time.PlainDate.ofYearMonthDayClip 2026 m d
private def instant (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Moment := ⟨day m d,0⟩
private def entry (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) (label : String) : DatedOccurrence :=
  ⟨⟨label,(instant m d).tick?.getD 0,.yes⟩,instant m d,.yes⟩

private def execution := entry 1 10 "Notverhandlung A"
private def reviewDate := instant 9 30
private def w : Will := ⟨⟨"Nottestamentsakte Frist 61","Gültigkeitsdauer bezeichnete Notform",
  reviewDate.tick?.getD 0,.yes⟩,"Nottestament F14","Vera Müller",Observed.at execution.occurrence.atTime⟩
private def age : Assessment := ⟨w.id,w.testator,execution.occurrence.atTime,some 52,
  ⟨.noCoveredCauseAfterReview,.no,.no,.no,.no⟩⟩
private def witness (who : String) : Witness :=
  ⟨w.id,who,execution.occurrence.atTime,.yes,.no,.no,.yes,.yes,.yes,[],.yes⟩
private def witnesses : WitnessGroup := ⟨[witness "Kern",witness "Bart",witness "Bach"],.yes⟩
private def minutes : EmergencyMayoralTestament.Record :=
  ⟨w.id,"Protokoll Z",execution.occurrence.atTime,.yes,.yes,.signed .yes,.noCureAfterReview,.german⟩
private def statement : TestamentaryDesignations.Execution.Facts := ⟨w,.yes,.personal w.testator .yes⟩
private def mayor : MayorAuthority := ⟨"Bürgermeister Jan Schreiner","Wiesendorf",.yes,.incumbent .yes⟩
private def attempt : MayoralAttempt := ⟨statement,age,mayor,⟨witnesses.members.take 2,.yes⟩,minutes,
  .declarationToMayor .yes,.no,.no,.yes,.yes,.yes,.yes,.yes,.yes⟩
private def seaAttempt : WitnessAttempt := ⟨statement,age,witnesses,minutes,.yes,.yes,.unknown,.unknown,
  "Erbeinsetzung",.yes,.yes⟩
private def voyage : SeaVoyage := ⟨w.id,w.testator,"MS Klar","Reise erste",execution.occurrence.atTime,.yes,.yes,.yes⟩
private def onLand : Scope := ⟨.mayor attempt,execution,reviewDate⟩
private def atSea : Scope := ⟨.maritime voyage seaAttempt,execution,reviewDate⟩

private def original : CycleHistory :=
  ⟨w.id,w.testator,execution.occurrence.name,reviewDate,.startsWithAnchor .yes,[],.yes⟩
private def regular : Review := ⟨onLand,original,.noneThroughReview .yes⟩
private def restored : Review :=
  {regular with originalHistory.beginning := .restored (entry 2 5 "Wiedererlangung R") .yes .no}
private def pause : PausedDays := ⟨"Erneute Unmöglichkeit",day 2 10,day 2 20,.yes,.yes⟩
private def laterSuspended : Review := {regular with originalHistory.pauses := [pause]}
private def permanentlyUnable : Review := {regular with originalHistory.beginning := .stillUnable .yes}
private def incomplete : Review := {laterSuspended with originalHistory.noOtherPauseInObservedHistory := .unknown}

private def marine : Review := ⟨atSea,{original with beginning := .restored (entry 1 24 "Reise erste beendet") .yes .no},
  .noneThroughReview .yes⟩
private def arrived := entry 5 15 "Reise zweite beendet"
private def pilot : RenewedVoyage := ⟨"Reise zweite",w.testator,entry 3 1 "Reise zweite begonnen",.yes,
  .arrived arrived .yes {original with anchoredAt := arrived.occurrence.name},.yes⟩
private def renewed : Review := {marine with voyages := .one pilot}
private def tooLate : Review := {marine with voyages := .one {pilot with departed := entry 5 1 "Verspätete Fahrt"}}

private def alive : SurvivalRecord := .observedAlive w.testator (entry 9 28 "Belegtes Lebenszeichen") .yes
private def deathBefore : SurvivalRecord := .verifiedDeath w.testator (entry 3 30 "Tatsächlich eingetretener Tod") .yes
private def oldNews : SurvivalRecord := .observedAlive w.testator (entry 1 28 "Frühere Nachricht") .yes
private def missing : MissingPersonFile := ⟨w.testator,"Verschollenheitssache V1",.pronouncedDead,
  entry 9 15 "Wirksame gerichtliche Erklärung",entry 2 14 "Letzte Nachricht vom Leben",.yes,.yes⟩

private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 24000
set_option maxHeartbeats 48000000

theorem three_calendar_months_do_not_supply_proof_of_survival :
    (regular.clock.boundary?.bind Moment.tick?) == (instant 4 11).tick? &&
    (regular.deemedUnmade alive).established &&
    (regular.deemedUnmade deathBefore).established false &&
    openGuard (regular.deemedUnmade oldNews) &&
    openGuard (regular.deemedUnmade .unknown) := by decide

theorem an_initial_inability_and_an_intervening_inability_affect_the_clock_independently :
    (restored.clock.boundary?.bind Moment.tick?) == (instant 5 6).tick? &&
    (laterSuspended.clock.boundary?.bind Moment.tick?) == (instant 4 21).tick? &&
    permanentlyUnable.clock.ended.established false &&
    (restored.originalHistory.hadSuspension restored.scope execution).established &&
    (laterSuspended.originalHistory.hadSuspension laterSuspended.scope execution).established &&
    (regular.originalHistory.hadSuspension regular.scope execution).established false &&
    openGuard incomplete.clock.ended := by decide

theorem a_new_voyage_only_restarts_the_maritime_period_before_its_expiry :
    (pilot.qualifies renewed).established &&
    (renewed.clock.boundary?.bind Moment.tick?) == (instant 8 16).tick? &&
    (tooLate.clock.boundary?.bind Moment.tick?) == (instant 4 25).tick? &&
    (({pilot with departed := entry 5 1 "Verspätete Fahrt"}).qualifies tooLate).established false &&
    (pilot.qualifies regular).established false &&
    ({renewed with voyages := .one {pilot with ending := .continuing .yes}}.clock.ended).established false &&
    openGuard ({renewed with voyages := .unknown}.clock.ended) := by decide

theorem a_missing_person_decision_uses_the_last_actual_news_date_and_the_order_of_the_events :
    (missing.preserves regular).established &&
    ({missing with category := .courtDeterminedTime}.preserves regular).established &&
    ({missing with lastKnownAlive := entry 4 11 "Letzte Nachricht nach dem Fristablauf"}.preserves regular).established false &&
    ({missing with decision := entry 4 7 "Vorzeitige Entscheidung"}.preserves regular).established false &&
    openGuard ({missing with lastMomentAliveAccordingToAvailableReports := .unknown}.preserves regular) := by decide

theorem incomplete_or_disputed_dates_do_not_establish_expiry_and_aliased_event_roles_are_reported :
    let allegedDeparture := entry 5 1 "Streitige Reise"
    let contestedTrip := {tooLate with voyages := .one {pilot with
      departed := {allegedDeparture with occurrence.established := .disputed}}}
    let shortened := {regular with originalHistory.availableThrough := instant 3 13}
    let aliasedArrival := {arrived with occurrence.name := pilot.departed.occurrence.name}
    let ending := VoyageEnd.arrived aliasedArrival .yes {original with anchoredAt := aliasedArrival.occurrence.name}
    let aliasTrip := {renewed with voyages := .one {pilot with ending}}
    let restoration := CycleBeginning.restored (entry 2 5 execution.occurrence.name) .yes .no
    let aliasRestore := {regular with originalHistory.beginning := restoration}
    let aliasDecision := {missing with lastKnownAlive.occurrence.name := missing.decision.occurrence.name}
    openGuard contestedTrip.clock.ended && disputed contestedTrip.clock.ended &&
    openGuard shortened.clock.ended && openGuard (shortened.deemedUnmade alive) &&
    disputed aliasTrip.clock.ended && disputed aliasRestore.clock.ended &&
    disputed (aliasDecision.preserves regular) := by decide

private def row (id description : String) (r : Review) (life : SurvivalRecord := .unknown)
    (file : Option MissingPersonFile := none) : PackageCase :=
  ⟨"ETD-" ++ id,description,r.findings life file,some w.review.asOf,[],
    ["Kalender und Hemmung betreffen nur die Gültigkeitsdauer der erfassten Notform. Weitere Wirkungsgründe bleiben eigenständig."]⟩

def cases : List PackageCase := [
  row "THREE-MONTHS-SURVIVED" "Errichtung am 10. Januar. Ohne Hemmung ist die Frist mit Ablauf des 10. April verstrichen. Späteres Lebenszeichen ist belegt."
    regular alive,
  row "THREE-MONTHS-DEATH-BEFORE" "Nach der Errichtung am 10. Januar stirbt die Erblasserin tatsächlich vor Ablauf der Gültigkeitsfrist."
    regular deathBefore,
  row "THREE-MONTHS-OLD-NEWS" "Nur ein früheres Lebenszeichen liegt vor. Der Fristablauf ist berechnet, das Überleben bleibt offen."
    regular oldNews,
  row "START-PAUSED" "Erst am 5. Februar kann die Erblasserin wieder vor einem Notar errichten. Das Ende der anfänglichen Hemmung ist rechtlich als Ereignis eingeordnet."
    restored alive,
  row "START-STILL-PAUSED" "Die Erblasserin war durchgehend außerstande, vor einem Notar zu errichten."
    permanentlyUnable alive,
  row "RUNNING-PAUSED" "Die Frist läuft zunächst. Später werden zehn ganze Tage nachweislich nicht mitgezählt."
    laterSuspended alive,
  row "RUNNING-HISTORY-OPEN" "Eine konkrete Hemmungszeit ist belegt. Ob weitere Zeiten fehlen, ist offen."
    incomplete alive,
  row "NOTARY-FILE-ENDING-EARLY" "Die Notariatsakte reicht nur bis zum 13. März. Am Bewertungsstichtag fehlt der weitere Verlauf."
    {regular with originalHistory.availableThrough := instant 3 13} alive,
  row "NEW-VOYAGE" "Das Testament ist auf See errichtet. Vor Fristablauf beginnt eine neue Reise, die am 15. Mai endet. Die volle Frist läuft danach erneut."
    renewed alive,
  row "LATE-VOYAGE" "Bei demselben Seetestament beginnt die weitere Fahrt erst nach dem Ablauf der ursprünglichen Gültigkeitsfrist."
    tooLate alive,
  row "VOYAGE-DATE-DISPUTED" "Die Zeit der behaupteten Abfahrt nach dem ursprünglichen Fristablauf ist streitig."
    {tooLate with voyages := .one {pilot with departed := ⟨⟨"Streitige Reise", (instant 5 1).tick?.getD 0,.disputed⟩,
      instant 5 1,.yes⟩}} alive,
  row "NON-MARITIME" "Das Testament wurde vor dem Bürgermeister errichtet. Die weitere Fahrt löst den besonderen gesetzlichen Neustart nicht aus."
    {regular with voyages := .one pilot} alive,
  row "VOYAGE-ONGOING" "Die rechtzeitig begonnene weitere Reise dauert im beobachteten Zeitraum noch an."
    {renewed with voyages := .one {pilot with ending := .continuing .yes}} alive,
  row "PRONOUNCED-DEAD" "Die rechtswirksame Todeserklärung ergeht nach Fristablauf. Die letzte Nachricht vom Leben stammt aus der laufenden Frist."
    regular .unknown (some missing),
  row "TIME-DETERMINED" "Nach Ablauf wird anstelle einer Todeserklärung die Todeszeit nach dem Verschollenheitsgesetz gerichtlich festgestellt."
    regular .unknown (some {missing with category := .courtDeterminedTime}),
  row "REPORT-AFTER-EXPIRY" "Das letzte tatsächliche Lebenszeichen liegt nach Fristablauf. Die besondere Erhaltungsvorschrift greift damit nicht."
    regular .unknown (some {missing with lastKnownAlive := entry 4 11 "Letztes bekanntes Lebenszeichen nach Fristablauf"}),
  row "REPORT-TIMING-OPEN" "Der Zeitpunkt der letzten verfügbaren Lebensnachricht ist noch nicht vollständig bewertet."
    regular .unknown (some {missing with lastMomentAliveAccordingToAvailableReports := .unknown})]

end Examples

def package : Package :=
  ⟨"emergency-testament-duration","Gültigkeitsdauer eines Nottestaments nach § 2252 BGB",Examples.cases⟩

end GermanLegalLean.BGB.EmergencyTestamentDuration
