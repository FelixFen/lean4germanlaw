import GermanLegalLean.Statutes.BGB.Possession
import GermanLegalLean.Statutes.BGB.LimitationEffects
import GermanLegalLean.Statutes.BGB.LimitationSuspension

namespace GermanLegalLean.BGB.AcquisitivePrescription

open AvoidanceGrounds (Moment Observation)
open Limitation (Date Finding)
open LimitationSuspension (DayFact ClockInput ClockResult Episode)

def acquireSource := "bgb.937.1.1.ten-year-own-possession"
def faithSource := "bgb.937.2.1.initial-faith-and-later-knowledge"
def presumptionSource := "bgb.938.1.presumption-of-intervening-possession"
def pursuitSource := "bgb.939.1.1.pursuing-recovery"
def beneficiarySource := "bgb.939.1.2.relative-suspension"
def suspensionSource := "bgb.939.2.1.other-suspension"
def lossSource := "bgb.940.1.1.loss-of-own-possession"
def recoverySource := "bgb.940.2.1.involuntary-loss-and-recovery"
def enforcementSource := "bgb.941.1.enforcement-act-or-application"
def enforcementReferenceSource := "bgb.941.2.cancellation-reference"
def earlierTimeSource := "bgb.942.1.discard-earlier-time"
def newTimeSource := "bgb.942.1.begin-only-after-end"
def successorSource := "bgb.943.1.successor-time"
def heirSource := "bgb.944.1.estate-possessor-time"
def extinctionSource := "bgb.945.1.extinction-on-acquisition"
def rightFaithSource := "bgb.945.1.right-specific-faith"
def rightTimeSource := "bgb.945.2.separate-right-period"
def rightReferenceSource := "bgb.945.2.corresponding-suspension-and-interruption"

inductive Target where
  | ownership | thirdPartyRight (id : String)
  deriving BEq, DecidableEq, Repr

structure TargetScope where
  thing : String
  possessor : String
  target : Target := .ownership
  deriving BEq, DecidableEq, Repr

structure Context where
  id : String
  thing : Possession.Thing
  possessor : String
  against : String
  atTime : Moment
  applicable : Evidence := .unknown
  target : Target := .ownership
  deriving Repr

def Context.scope (context : Context) : TargetScope := ⟨context.thing.id, context.possessor, context.target⟩

private def scopeGuard (c : Context) (scope : TargetScope) : Guard :=
  .check "Sache, Eigenbesitzer und geprüfte Rechtsposition stimmen überein" (scope == c.scope)

def Context.guard (c : Context) : Guard := .all [c.thing.identified, c.thing.isKind .movable acquireSource,
  .check "Eigenbesitzer und die Person, in Bezug auf die geprüft wird, sind bezeichnet"
    (!c.possessor.isEmpty && !c.against.isEmpty && c.possessor != c.against),
  .fact "Zeitliche und sachliche Anwendbarkeit der Norm" c.applicable]

private def branch {α : Type} (context : Context) (id : String) (sources : List String)
    (outcome : α) (guard : Guard) (event : Observation := .unknown) : Branch α :=
  let subject := match context.target with
    | .ownership => context.thing.id
    | .thirdPartyRight id => id
  ⟨id, sources, subject, outcome, guard, event.when?.bind Moment.tick?⟩

private def ordered (first second : Observation) (sources : List String) : Guard :=
  match first, second with
  | .occurred left, .occurred right => .check "Die bezeichnete zeitliche Reihenfolge liegt vor" (left.noLaterThan right)
  | .disputed, _ | _, .disputed => .fact "Die Reihenfolge der bezeichneten Vorgänge" .disputed sources
  | _, _ => .fact "Die Reihenfolge der bezeichneten Vorgänge" .unknown sources

private def sameMoment (left right : Moment) : Bool := left.noLaterThan right && right.noLaterThan left

structure Sample where
  thing : String
  possessor : String
  time : Observation
  eigenpossession : Evidence
  deriving Repr

structure Presumption where
  first : Sample
  last : Sample
  contraryEvidence : Evidence := .unknown
  deriving Repr

def presumption (c : Context) (input : Presumption) : Branch String :=
  let sample (point : Sample) (label : String) := .all [
    .check "Eigenbesitzer und Sache entsprechen dem geprüften Fall"
      (point.thing == c.thing.id && point.possessor == c.possessor),
    point.time.seen c.atTime label [presumptionSource],
    .fact "Eigenbesitz zum bezeichneten Zeitpunkt" point.eigenpossession [presumptionSource]]
  branch c "938-own-possession-presumed" [presumptionSource]
    "Eigenbesitz in der Zwischenzeit wird widerlegbar vermutet."
    (.all [c.guard, sample input.first "Eigenbesitz am Anfang", sample input.last "Eigenbesitz am Ende",
      ordered input.first.time input.last.time [presumptionSource]]) input.last.time

/-- Own-possession and good faith are legal findings about the particular phase.
    Later actual knowledge is an event, independent of initial legal qualification. -/
structure Period where
  start : Observation
  basis : Deadlines.StartBasis := .unknown
  possessed : Evidence := .unknown
  heldAsOwn : Evidence := .unknown
  initialGoodFaith : Evidence := .unknown
  laterKnowledge : Observation := .unknown
  legallyContinuous : Evidence := .unknown
  presumptionFacts : Option Presumption := none
  deriving Repr

def Period.ownStart (period : Period) (c : Context) : Guard := .all [
  period.start.seen c.atTime "Erwerb des Eigenbesitzes" [acquireSource],
  .fact "Besitz der Sache rechtlich festgestellt" period.possessed [acquireSource],
  .fact "Der Besitzer hält sie als ihm gehörend" period.heldAsOwn [acquireSource]]

def Period.continuity (period : Period) (c : Context) (through : Moment) : Guard :=
  let continuous := .fact "Anrechenbarer Eigenbesitz im gesamten maßgeblichen Abschnitt"
    period.legallyContinuous [acquireSource]
  let presumed := match period.presumptionFacts with
    | none => .bottom
    | some sample => .all [(presumption c sample).guard,
      .deny (.fact "Widerlegende Belege für die Besitzzeit" sample.contraryEvidence [presumptionSource]),
      ordered sample.first.time period.start [presumptionSource],
      ordered (.occurred through) sample.last.time [presumptionSource]]
  match period.legallyContinuous with
  | .no | .disputed => continuous
  | _ => .any [continuous, presumed]

inductive SuspensionCause where
  | negotiations203 | pursuit204 | refusal205 | force206 | family207 | capacity210 | estate211
  deriving BEq, DecidableEq, Repr

def SuspensionCause.isPursuit : SuspensionCause → Bool
  | .negotiations203 | .pursuit204 => true
  | _ => false

inductive Respondent where
  | eigenpossessor
  | derivedPossessor (person : String) (fromEigenpossessor indirectEigenpossession : Evidence)
  deriving Repr

structure Suspension where
  scope : TargetScope
  beneficiary : String
  cause : SuspensionCause
  initiator : Option String := none
  respondent : Respondent := .eigenpossessor
  qualifiedRecoveryClaim : Evidence := .unknown
  operativeCause : Evidence := .unknown
  first : DayFact
  afterLast : DayFact
  deriving Repr

def suspensionRule (c : Context) (facts : Suspension) : Branch DayFact :=
  let subject := match facts.respondent with
    | .eigenpossessor => Guard.top
    | .derivedPossessor person derivative indirect => .all [
      .check "Der mittelnde Besitzer ist eine bezeichnete andere Person" (!person.isEmpty && person != c.possessor),
      .fact "Der Besitzer leitet sein Besitzrecht vom mittelbaren Eigenbesitzer ab" derivative [pursuitSource],
      .fact "Mittelbarer Eigenbesitz" indirect [pursuitSource]]
  let sources := if facts.cause.isPursuit then [pursuitSource, beneficiarySource] else [suspensionSource]
  let related := if facts.cause.isPursuit then
    let initiatedByBeneficiary := match facts.initiator with
      | some actor => .check "Der als begünstigt Bezeichnete hat die Hemmung herbeigeführt"
          (actor == facts.beneficiary)
      | none => .fact "Person, die die Hemmung herbeigeführt hat" .unknown [beneficiarySource]
    .all [subject, initiatedByBeneficiary]
    else .top
  branch c "939-suspension" sources facts.first (.all [c.guard, scopeGuard c facts.scope, related,
    .check "Hemmung betrifft diese Person als Berechtigten des bezeichneten Herausgabeanspruchs"
      (facts.beneficiary == c.against),
    .fact "Herausgabeanspruch in dieser Reichweite qualifiziert" facts.qualifiedRecoveryClaim sources,
    .fact "Bezeichneter Hemmungstatbestand und Dauer rechtlich festgestellt" facts.operativeCause sources,
    .fact "Beginn der Hemmung festgestellt" facts.first.evidence sources])

private def toEpisode (c : Context) (facts : Suspension) : Episode :=
  let start := suspensionRule c facts
  ⟨{ start with subject := c.thing.id }, ⟨facts.afterLast, none, start.sources⟩, none⟩

structure Loss where
  scope : TargetScope
  event : Observation
  lostEigenpossession : Evidence := .unknown
  whileRunning : Evidence := .unknown
  involuntary : Evidence := .unknown
  regained : Observation := .unknown
  regainedEigenpossession : Evidence := .unknown
  actionFiled : Observation := .unknown
  actionCausedRecovery : Evidence := .unknown
  windowsResolved : Evidence := .unknown
  adjustedAfterYear : DayFact := .absent
  deriving Repr

private def dayFact : Observation → DayFact
  | .occurred time => .known time.day
  | .absent => .absent
  | .unknown => .unknown
  | .disputed => .disputed

private def Loss.window (facts : Loss) (followUp : Observation) : LimitationSuspension.ProcedureWindow :=
  ⟨dayFact facts.event, dayFact followUp, facts.windowsResolved, facts.adjustedAfterYear⟩

def curedLoss (c : Context) (facts : Loss) : Guard := .all [
  .fact "Eigenbesitz gegen den Willen des bisherigen Eigenbesitzers verloren" facts.involuntary [recoverySource],
  facts.regained.seen c.atTime "Tatsächliche Wiedererlangung" [recoverySource],
  .fact "Dieselbe Person hat Eigenbesitz an derselben Sache wiedererlangt" facts.regainedEigenpossession
    [recoverySource],
  ordered facts.event facts.regained [recoverySource],
  .any [.fact "Eigenbesitz binnen Jahresfrist wiedererlangt"
      (LimitationSuspension.withinMonths (facts.window facts.regained) 12) [recoverySource],
    .all [facts.actionFiled.seen c.atTime "Klageerhebung" [recoverySource],
      .fact "Klage innerhalb der Jahresfrist erhoben"
        (LimitationSuspension.withinMonths (facts.window facts.actionFiled) 12) [recoverySource],
      ordered facts.actionFiled facts.regained [recoverySource],
      .fact "Eigenbesitz mittels dieser Klage wiedererlangt" facts.actionCausedRecovery [recoverySource]]]]

structure Enforcement where
  scope : TargetScope
  event : Observation
  qualification : LimitationEffects.RestartFacts
  ended : Observation
  deriving Repr

inductive Change where
  | loss (facts : Loss) (resumed : Option Period := none)
  | enforcement (facts : Enforcement) (resumed : Option Period := none)
  deriving Repr

structure ChangeAssessment where
  base : Guard
  disregarded : Guard
  event : Observation
  ended : Observation
  resumed : Option Period
  sources : List String
  deriving Repr

def ChangeAssessment.interruption (assessment : ChangeAssessment) : Guard :=
  .all [assessment.base, .deny assessment.disregarded]

def assessChange (c : Context) : Change → ChangeAssessment
  | .loss loss resumed =>
    let base := .all [c.guard, scopeGuard c loss.scope, loss.event.seen c.atTime "Besitzverlust" [lossSource],
      .fact "Verlust gerade des Eigenbesitzes" loss.lostEigenpossession [lossSource],
      .fact "Ersitzungszeit lief beim Verlust" loss.whileRunning [lossSource]]
    ⟨base, curedLoss c loss, loss.event, loss.regained, resumed, [lossSource, recoverySource]⟩
  | .enforcement facts resumed =>
    let details := { facts.qualification with asOf := c.atTime.tick?.getD facts.qualification.asOf }
    let source := [enforcementSource, enforcementReferenceSource]
    let base := .all [c.guard, scopeGuard c facts.scope,
      facts.event.seen c.atTime "Vollstreckungshandlung vorgenommen oder beantragt" source,
      .check "Zeitbezug des Vollstreckungs- und Aufhebungsbelegs stimmt überein"
        (facts.event.when?.bind Moment.tick? == some details.time && c.atTime.tick? == some details.asOf),
      .check "Gerichtliche oder behördliche Vollstreckungshandlung oder Antrag"
        (match details.kind with | .enforcementAct | .application => true | _ => false),
      .fact "Die bezeichnete Handlung erfüllt den Vollstreckungstatbestand" details.qualifiedEvent source,
      .fact "Ersitzungszeit lief bei der Handlung" details.restartStillPossible source]
    ⟨base, details.excluded, facts.event, facts.ended, resumed, source⟩

inductive CreditKind where
  | succession | estatePossessor
  deriving BEq, DecidableEq, Repr

structure Credit where
  scope : TargetScope
  predecessor : String
  kind : CreditKind
  ancestorStart : Observation
  ancestorBasis : Deadlines.StartBasis := .unknown
  transfer : Observation
  qualifies : Evidence := .unknown
  eligibleTime : Evidence := .unknown
  alignedClock : Evidence := .unknown
  deriving Repr

def creditRule (c : Context) (facts : Credit) : Branch String :=
  let source := if facts.kind == .succession then successorSource else heirSource
  let capacity := if facts.kind == .succession then
    "Sache gelangt durch Rechtsnachfolge in den Eigenbesitz dieser Person"
    else "Zeit verstrich für einen Erbschaftsbesitzer und der bezeichnete Begünstigte ist Erbe"
  branch c "943-944-personal-credit" [source]
    s!"Die anrechenbare Vorzeit von {facts.predecessor} kommt {c.possessor} zugute."
    (.all [c.guard, scopeGuard c facts.scope,
      .check "Vorgänger oder Erbschaftsbesitzer ist bezeichnet und verschieden" (!facts.predecessor.isEmpty && facts.predecessor != c.possessor),
      facts.ancestorStart.seen c.atTime "Beginn der belegten Vorzeit" [source],
      facts.transfer.seen c.atTime "Bezeichneter Anrechnungsübergang" [source],
      ordered facts.ancestorStart facts.transfer [source],
      .fact capacity facts.qualifies [source], .fact "Die vorangegangene Zeit ist tatsächlich anrechenbare Ersitzungszeit"
        facts.eligibleTime [source]]) facts.transfer

structure Ledger where
  first : Period
  suspensions : List Suspension := []
  changes : List Change := []
  carry : Option Credit := none
  historyComplete : Evidence := .unknown
  maxDays : Nat := 15000
  deriving Repr

inductive TimingIssue where
  | unresolvedInterruption | resumptionMissing | inconsistentOrder | creditUnresolved
  | startMissing | basisMissing | combinedPeriodBeforeOwnPossession | clockOpen (reason : LimitationSuspension.ClockIssue)
  deriving Repr, DecidableEq

private structure SelectedPhase where
  period : Period
  useCarry : Bool

private def selectPhase (c : Context) (ledger : Ledger) : Except TimingIssue SelectedPhase := do
  let mut phase := { period := ledger.first, useCarry := true : SelectedPhase }
  for change in ledger.changes do
    let assessed := assessChange c change
    let interruption := assessed.interruption
    if interruption.established false then continue
    unless interruption.established do throw .unresolvedInterruption
    unless (ordered phase.period.start assessed.event assessed.sources).established do throw .inconsistentOrder
    let some resumed := assessed.resumed | throw .resumptionMissing
    unless (assessed.ended.seen c.atTime "Ende der Unterbrechung" [newTimeSource]).established &&
        (resumed.start.seen c.atTime "Beginn eines neuen Eigenbesitzabschnitts" [newTimeSource]).established do
      throw .resumptionMissing
    unless (ordered assessed.event assessed.ended assessed.sources).established &&
        (ordered assessed.ended resumed.start [newTimeSource]).established do throw .inconsistentOrder
    phase := ⟨resumed, false⟩
  return phase

private def calendarAnchor (c : Context) (ledger : Ledger) (phase : SelectedPhase) :
    Except TimingIssue (Observation × Deadlines.StartBasis) := do
  if phase.useCarry then
    if let some credit := ledger.carry then
      if !(creditRule c credit).guard.established false then
        unless (creditRule c credit).supported && credit.alignedClock == .yes do throw .creditUnresolved
        let some handingOver := credit.transfer.when? | throw .creditUnresolved
        let some currentStart := phase.period.start.when? | throw .startMissing
        unless sameMoment handingOver currentStart do throw .creditUnresolved
        return (credit.ancestorStart, credit.ancestorBasis)
  return (phase.period.start, phase.period.basis)

def tenYearClock (anchor : Observation) (basis : Deadlines.StartBasis) : Except TimingIssue (Date × Date) := do
  let some time := anchor.when? | throw .startMissing
  let first ← match basis with
    | .event | .duringDay => pure (time.day.addDays 1)
    | .dayStart => if time.second.val = 0 then pure time.day else throw .basisMissing
    | .unknown | .disputed => throw .basisMissing
  match Deadlines.periodEnd time.day basis (.years 10) with
  | .error _ => throw .basisMissing
  | .ok deadline => return (first, deadline.lastDay.addDays 1)

structure Completion where
  date : Date
  phase : Period
  deriving Repr

def completion (c : Context) (ledger : Ledger) : Except TimingIssue Completion := do
  let selected ← selectPhase c ledger
  let (anchor, basis) ← calendarAnchor c ledger selected
  let (first, baseline) ← tenYearClock anchor basis
  let some current := selected.period.start.when? | throw .startMissing
  let episodes := (ledger.suspensions.map (toEpisode c)).filter fun episode =>
    !episode.start.guard.established false
  let input : ClockInput := ⟨c.thing.id, first, baseline, ledger.historyComplete, ledger.maxDays⟩
  let clock := if episodes.isEmpty && ledger.historyComplete == .yes &&
      LimitationSuspension.relativeDay first baseline ≤ ledger.maxDays then .closed baseline baseline
    else LimitationSuspension.computeClock input episodes
  match clock with
  | .openClock issue _ => throw (.clockOpen issue)
  | .closed _ date =>
    if (⟨date, 0⟩ : Moment).noLaterThan current && !sameMoment ⟨date, 0⟩ current then
      throw .combinedPeriodBeforeOwnPossession
    return ⟨date, selected.period⟩

private def knowledgeBeforeCompletion (period : Period) (cutoff : Moment) (sources : List String) : Guard :=
  let actual := match period.laterKnowledge with
    | .occurred date =>
      if sameMoment date cutoff then .fact "Reihenfolge von Kenntnis und Fristvollendung am selben Zeitpunkt" .unknown sources
      else .check "Spätere tatsächliche Kenntnis liegt vor der Fristvollendung" (date.noLaterThan cutoff)
    | .absent => .fact "Spätere tatsächliche Kenntnis" .no sources
    | .unknown => .fact "Spätere tatsächliche Kenntnis" .unknown sources
    | .disputed => .fact "Spätere tatsächliche Kenntnis" .disputed sources
  match period.start, period.laterKnowledge with
  | .occurred start, .occurred learning =>
    if start.noLaterThan learning && !sameMoment start learning then actual
    else .fact "Als später angegebene Kenntnis liegt nicht nach dem Eigenbesitzerwerb" .disputed sources
  | _, _ => actual

private def sufficientAt (c : Context) (period : Period) (cutoff : Moment) : Guard := .all [
  period.ownStart c, period.continuity c cutoff,
  .check "Die maßgebliche Ablaufgrenze ist bis zum Bewertungszeitpunkt erreicht" (cutoff.noLaterThan c.atTime)]

structure OwnershipEffect where
  completionDate : Option Date
  issue : Option TimingIssue
  deriving Repr

def acquisition (c : Context) (ledger : Ledger) : Branch OwnershipEffect :=
  match completion c ledger with
  | .ok result =>
    let cutoff : Moment := ⟨result.date, 0⟩
    branch c "937-title" [acquireSource, faithSource] ⟨some result.date, none⟩ (.all [c.guard,
      sufficientAt c result.phase cutoff,
      .fact "Gutgläubigkeit beim Erwerb des Eigenbesitzes" result.phase.initialGoodFaith [faithSource],
      .deny (knowledgeBeforeCompletion result.phase cutoff [faithSource])]) (.occurred cutoff)
  | .error issue =>
    branch c "937-title" [acquireSource, faithSource] ⟨none, some issue⟩
      (.all [c.guard, .fact "Maßgeblicher Ersitzungsablauf steht fest" .unknown [acquireSource]])

def faithBar (c : Context) (ledger : Ledger) : Branch String :=
  let initialBad (period : Period) := .deny (.fact "Gutgläubigkeit beim Erwerb des Eigenbesitzes"
    period.initialGoodFaith [faithSource])
  let guard := match completion c ledger with
    | .ok result => .all [result.phase.ownStart c,
      .any [initialBad result.phase, knowledgeBeforeCompletion result.phase ⟨result.date, 0⟩ [faithSource]]]
    | .error _ => match selectPhase c ledger with
      | .ok selected => .all [selected.period.ownStart c, initialBad selected.period]
      | .error _ => .fact "Zeitliche Zuordnung der Kenntnis" .unknown [faithSource]
  branch c "937-faith-bar" [faithSource]
    "Anfängliche fehlende Gutgläubigkeit oder rechtzeitige spätere Kenntnis schließt diese Ersitzung aus."
    (.all [c.guard, guard])

structure Right where
  id : String
  holder : String
  thing : String
  predatesOwnPossession : Evidence := .unknown
  period : Ledger
  deriving Repr

private def sameStartingPossession (c : Context) (title right : Period) : Guard :=
  match title.start, right.start with
  | .occurred original, .occurred relative =>
    .check "Titel- und Rechtsprüfung beziehen sich auf denselben Erwerb des Eigenbesitzes"
      (sameMoment original relative && original.noLaterThan c.atTime)
  | .disputed, _ | _, .disputed => .fact "Zeitbezug des maßgeblichen Eigenbesitzes" .disputed [rightTimeSource]
  | _, _ => .fact "Zeitbezug des maßgeblichen Eigenbesitzes" .unknown [rightTimeSource]

def rightRules (c : Context) (ledger : Ledger) (right : Right) : List (Branch String) :=
  let title := acquisition { c with target := .ownership } ledger
  let event := title.outcome.completionDate.elim Observation.unknown (fun date => .occurred ⟨date, 0⟩)
  let scope := { c with
    against := right.holder
    target := .thirdPartyRight right.id
    atTime := event.when?.getD c.atTime }
  let result := completion scope right.period
  let base := .all [title.guard,
    .check "Bezeichnetes Recht betrifft genau diese Sache und einen vom Eigenbesitzer verschiedenen Berechtigten"
      (right.thing == c.thing.id && !right.id.isEmpty && !right.holder.isEmpty && right.holder != c.possessor),
    sameStartingPossession c ledger.first right.period.first,
    .fact "Recht wurde vor dem maßgeblichen Erwerb des Eigenbesitzes begründet"
      right.predatesOwnPossession [extinctionSource]]
  let initialBad (period : Period) := .deny (.fact "Gutgläubigkeit hinsichtlich gerade dieses Rechts bei Eigenbesitzerwerb"
    period.initialGoodFaith [rightFaithSource])
  let (timeGuard, badFaith) := match event, result with
    | .occurred cutoff, .ok period =>
      (.all [period.phase.ownStart scope, period.phase.continuity scope cutoff,
        .check "Die getrennte Ersitzungsfrist für das Recht war beim Eigentumserwerb abgelaufen"
          ((⟨period.date, 0⟩ : Moment).noLaterThan cutoff)],
       .any [initialBad period.phase, knowledgeBeforeCompletion period.phase cutoff [rightFaithSource]])
    | .occurred cutoff, .error _ =>
      let knowledge := match selectPhase scope right.period with
        | .ok phase => .any [initialBad phase.period,
            knowledgeBeforeCompletion phase.period cutoff [rightFaithSource]]
        | .error _ => .fact "Kenntnis des Rechts im rechtlich maßgeblichen Abschnitt" .unknown [rightFaithSource]
      (.fact "Eigene Ersitzungsfrist für das Recht bestimmt" .unknown [rightTimeSource], knowledge)
    | _, _ => (.fact "Maßgebliche Zeitgrenze für das Recht" .unknown [rightTimeSource],
        .fact "Gutgläubigkeit hinsichtlich des Rechts" .unknown [rightFaithSource])
  [branch scope "945-right-extinguished" [extinctionSource, rightFaithSource, rightTimeSource, rightReferenceSource]
    "Mit dem Eigentumserwerb durch Ersitzung erlischt das bezeichnete Recht."
    (.all [base, timeGuard, .deny badFaith]) event,
   branch scope "945-right-protected-by-knowledge" [rightFaithSource]
    "Fehlende Gutgläubigkeit oder tatsächliche Kenntnis schützt das bezeichnete Recht in diesem Erwerbsfall."
    (.all [base, badFaith]) event,
   branch scope "945-right-time-unfulfilled" [rightTimeSource, rightReferenceSource]
    "Die getrennte Ersitzungsfrist hinsichtlich des Rechts ist beim Eigentumserwerb noch nicht erfüllt."
    (.all [base, .deny timeGuard]) event]

private def issueText : TimingIssue → String
  | .unresolvedInterruption => "Eine mögliche Unterbrechung oder ihr Wegfall ist ungeklärt."
  | .resumptionMissing => "Ende der Unterbrechung oder Beginn eines neuen Eigenbesitzabschnitts offen."
  | .inconsistentOrder => "Die angegebenen Ereignisgrenzen ergeben keine zulässige Folge."
  | .creditUnresolved => "Die anrechenbare Vorzeit und ihr Anschluss an diesen Eigenbesitz sind nicht vollständig bestimmt."
  | .startMissing => "Eigenbesitzbeginn offen."
  | .basisMissing => "Rechtlich maßgebliche Tagesgrenze nicht bestimmt."
  | .combinedPeriodBeforeOwnPossession => "Die Gesamtfrist wäre schon vor dem Eigenbesitz der geprüften Partei abgelaufen."
  | .clockOpen reason => s!"Die begrenzte Kalenderberechnung bleibt offen ({reprStr reason})."

private def changeFindings (c : Context) (change : Change) : List (Branch String) :=
  let observed := assessChange c change
  let effective := observed.interruption
  let restored := .all [observed.base, observed.disregarded]
  let newPeriod := match observed.resumed with
    | none => [branch c "942-waiting-for-end" (observed.sources ++ [newTimeSource])
      "Die Unterbrechung dauert bis zum Bezugspunkt an. Ein neuer Ersitzungsabschnitt kann noch nicht beginnen."
      (.all [effective, .deny (observed.ended.seen c.atTime "Ende der Unterbrechung" [newTimeSource])])]
    | some phase => [branch c "942-new-period" (observed.sources ++ [newTimeSource])
      "Der neue Abschnitt beginnt nach dem belegten Ende der Unterbrechung."
      (.all [effective, observed.ended.seen c.atTime "Ende der Unterbrechung" [newTimeSource],
        phase.ownStart c, ordered observed.event observed.ended [newTimeSource],
        ordered observed.ended phase.start [newTimeSource]]) phase.start]
  [branch c "940-941-interruption" observed.sources "Die bezeichnete Unterbrechung wirkt in diesem Erwerbszeitraum."
      effective observed.event,
   branch c "940-941-disregarded" observed.sources "Die bezeichnete Unterbrechung gilt unter diesen Voraussetzungen als nicht erfolgt."
      restored observed.event,
   branch c "942-earlier-time-discarded" (observed.sources ++ [earlierTimeSource])
      "Vor der wirksamen Unterbrechung verstrichene Zeit wird verworfen." effective observed.event] ++ newPeriod

def demoCase (description : String) (c : Context) (ledger : Ledger) (rights : List Right := []) : PackageCase :=
  let ownership := acquisition c ledger
  let result := ownership.map fun result => match result.completionDate, result.issue with
    | some date, _ => s!"In Bezug auf {c.against} sind die Erwerbsvoraussetzungen durch Ersitzung zum {Deadlines.dateText date} erfüllt."
    | _, some issue => issueText issue
    | _, _ => "Erwerbsvoraussetzungen offen."
  let presumptions := ledger.first.presumptionFacts.toList.map (presumption c)
  let suspensions := ledger.suspensions.map fun suspension => (suspensionRule c suspension).map fun _ =>
    s!"Der bezeichnete Zeitraum hemmt für {suspension.beneficiary} die Ersitzung des geprüften Gegenstands."
  let succession := ledger.carry.toList.map (creditRule c)
  let issues := ["Eigenbesitz, Wirkungsbezug und Ereignisgeschichte werden anhand der bezeichneten Fallfeststellungen geprüft."]
  let issues := issues ++ ownership.outcome.issue.toList.map issueText
  ⟨c.id, description, [result, faithBar c ledger] ++ presumptions ++ suspensions ++
    ledger.changes.flatMap (changeFindings c) ++ succession ++ rights.flatMap (rightRules c ledger),
    c.atTime.tick?, [⟨"Für die Berechnung maßgebliche Hemmungs- und Unterbrechungsgeschichte vollständig",
      ledger.historyComplete, .casePremise, []⟩], issues⟩

private def day (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal)
    (valid : year.Valid month date := by decide) : Date := ⟨year, month, date, valid⟩

private def stamp (date : Date) : Moment := ⟨date, 0⟩

private def event (date : Date) : Observation := .occurred (stamp date)

private def before := day 2010 1 1
private def review := day 2020 3 1
private def bareEnd := day 2020 1 1
private def lossDay := day 2014 6 5
private def earlyRecovery := day 2014 7 1
private def lateRecovery := day 2015 8 3
private def timelyAction := day 2015 5 1
private def lateAction := day 2015 7 1
private def executionDay := day 2015 1 1
private def executionEnded := day 2016 1 1
private def successionDay := day 2018 6 1

private def scene (id : String) : Context := ⟨id, ⟨"Sache A", .movable⟩, "P", "G", stamp review, .yes, .ownership⟩

private def periodAt (date : Date) : Period :=
  ⟨event date, .dayStart, .yes, .yes, .yes, .absent, .yes, none⟩

private def original := periodAt before

private def ledger : Ledger := { first := original, historyComplete := .yes }

private def witness938 : Presumption :=
  ⟨⟨"Sache A", "P", event before, .yes⟩, ⟨"Sache A", "P", event review, .yes⟩, .no⟩

private def pause (cause : SuspensionCause) (beneficiary : String) (target : Target := .ownership) : Suspension := {
  scope := ⟨"Sache A", "P", target⟩, beneficiary, cause, initiator := some beneficiary, respondent := .eigenpossessor,
  qualifiedRecoveryClaim := .yes, operativeCause := .yes,
  first := .known (day 2015 2 1), afterLast := .known (day 2015 2 11) }

private def directLoss : Loss := {
  scope := ⟨"Sache A", "P", .ownership⟩, event := event lossDay, lostEigenpossession := .yes,
  whileRunning := .yes, involuntary := .yes, regained := event earlyRecovery, regainedEigenpossession := .yes,
  actionFiled := .absent, actionCausedRecovery := .no, windowsResolved := .yes }

private def actionLoss := { directLoss with
  regained := event lateRecovery, actionFiled := event timelyAction, actionCausedRecovery := .yes }

private def ownLoss := { directLoss with involuntary := .no }

private def noRecovery := { actionLoss with regained := .absent, regainedEigenpossession := .no }

private def qualifiedExecution (kind : LimitationEffects.RestartKind)
    (cancellation : Option LimitationEffects.CancellationReason := none) : Enforcement :=
  let cancel := cancellation.map fun reason =>
    ⟨(stamp executionEnded).tick?.getD 0, .yes, reason, .yes⟩
  let facts : LimitationEffects.RestartFacts := {
    claim := "Herausgabe Sache A", time := (stamp executionDay).tick?.getD 0,
    asOf := (stamp review).tick?.getD 0, kind, qualifiedEvent := .yes, restartStillPossible := .yes,
    cancellation := cancel, cancellationClosed := .yes }
  ⟨⟨"Sache A", "P", .ownership⟩, event executionDay, facts, event executionEnded⟩

private def credit (kind : CreditKind) : Credit :=
  ⟨⟨"Sache A", "P", .ownership⟩, "V", kind, event before, .dayStart, event successionDay, .yes, .yes, .yes⟩

private def withCarry (kind : CreditKind) : Ledger := { ledger with
  first := periodAt successionDay, carry := some (credit kind) }

private def openCarry : Ledger := { (withCarry .estatePossessor) with
  carry := some { credit .estatePossessor with alignedClock := .unknown } }

private def wrongCarry : Ledger := { (withCarry .succession) with
  carry := some { credit .succession with scope := ⟨"Sache A", "Q", .ownership⟩ } }

private def thirdRight (period : Ledger) : Right := ⟨"R", "X", "Sache A", .yes, period⟩

private def rightPause := pause .pursuit204 "X" (.thirdPartyRight "R")

private def titleStillSuspended : Ledger := { ledger with
  suspensions := [{ pause .pursuit204 "G" with first := .known before, afterLast := .unknown }] }

private def suspensionCases : List (String × String × SuspensionCause) := [
  ("ES-939-205", "Vorübergehendes vereinbartes Leistungsverweigerungsrecht hinsichtlich des Herausgabeanspruchs.", .refusal205),
  ("ES-939-206", "Hemmung des Herausgabeanspruchs durch höhere Gewalt im rechtlich bestimmten Fenster.", .force206),
  ("ES-939-207", "Hemmung des Herausgabeanspruchs aus dem maßgeblichen familienrechtlichen Grund.", .family207),
  ("ES-939-210", "Ablaufhemmung des Herausgabeanspruchs wegen der bezeichneten gesetzlichen Voraussetzung.", .capacity210),
  ("ES-939-211", "Ablaufhemmung des Herausgabeanspruchs in einem Nachlassfall.", .estate211)]

def package : Package := ⟨"acquisitive-prescription", "Ersitzung beweglicher Sachen (§§ 937–945 BGB)", [
  demoCase "Zehn Kalenderjahre belegten Eigenbesitzes bei anfänglicher Gutgläubigkeit." (scene "ES-937-TEN-YEARS") ledger,
  demoCase "Tatsächlicher Besitz besteht, Haltung als eigene Sache ist ausdrücklich verneint."
    (scene "ES-937-FOREIGN-POSSESSION") { ledger with first := { original with heldAsOwn := .no } },
  demoCase "Eigenbesitzer ist bereits bei Beginn des Eigenbesitzes nicht gutgläubig."
    (scene "ES-937-INITIAL-BAD") { ledger with first := { original with initialGoodFaith := .no } },
  demoCase "Eigenbesitzer erfährt vor Ablauf, dass ihm das Eigentum nicht zusteht."
    (scene "ES-937-LEARNING-BEFORE") { ledger with first := { original with laterKnowledge := event (day 2019 1 1) } },
  demoCase "Kenntnis vom fehlenden Eigentum erst nach dem rechnerischen Ersitzungserwerb."
    (scene "ES-937-LEARNING-AFTER") { ledger with first := { original with laterKnowledge := event (day 2020 2 1) } },
  demoCase "Kenntnis und rechnerischer Fristablauf tragen dieselbe Zeitmarke. Die Reihenfolge bleibt offen."
    (scene "ES-937-LEARNING-SAME") { ledger with first := { original with laterKnowledge := event bareEnd } },
  demoCase "Als später bezeichnete Kenntnis liegt tatsächlich vor dem angegebenen Eigenbesitzerwerb."
    (scene "ES-937-LEARNING-ORDER") { ledger with first := { original with laterKnowledge := event (day 2009 1 1) } },
  demoCase "Eigenbesitz derselben Person an beiden Enden. Zwischenzeit beruht auf der widerlegbaren Vermutung."
    (scene "ES-938-SAME") { ledger with first := { original with legallyContinuous := .unknown, presumptionFacts := some witness938 } },
  demoCase "Am Ende war eine andere Person Eigenbesitzer. Die verlangte Zwischenzeitvermutung greift nicht."
    (scene "ES-938-DIFFERENT") { ledger with first := { original with
      legallyContinuous := .unknown
      presumptionFacts := some { witness938 with last := { witness938.last with possessor := "Q" } } } },
  demoCase "Identische Endpunkte, aber belegter Gegenbefund zur Zwischenzeit."
    (scene "ES-938-REBUTTED") { ledger with first := { original with
      legallyContinuous := .unknown
      presumptionFacts := some { witness938 with contraryEvidence := .yes } } },
  demoCase "Herausgabeanspruch des bezeichneten Gläubigers wird in einem geeigneten Verfahren geltend gemacht."
    (scene "ES-939-PURSUIT") { ledger with suspensions := [pause .pursuit204 "G"] },
  demoCase "Die Geltendmachung durch einen anderen Anspruchsteller wirkt hier nicht zugunsten des geprüften Gläubigers."
    (scene "ES-939-OTHER-BENEFICIARY") { ledger with suspensions := [pause .pursuit204 "X"] },
  demoCase "Die als begünstigt bezeichnete Person hat die Rechtsverfolgung nicht herbeigeführt."
    (scene "ES-939-OTHER-INITIATOR") { ledger with suspensions := [{ pause .pursuit204 "G" with initiator := some "X" }] },
  demoCase "Herausgabeanspruch eines Gläubigers gegen den Besitzer, der seinen Besitz vom mittelbaren Eigenbesitzer ableitet."
    (scene "ES-939-DERIVED") { ledger with suspensions := [
      { pause .negotiations203 "G" with respondent := .derivedPossessor "D" .yes .yes }] },
  demoCase "Rechtsverfolgung gegen eine andere, nicht abgeleitete Besitzperson."
    (scene "ES-939-DERIVATION-MISSING") { ledger with suspensions := [
      { pause .pursuit204 "G" with respondent := .derivedPossessor "D" .no .yes }] },
  demoCase "Enddatum der qualifizierten Hemmung bleibt offen."
    (scene "ES-939-OPEN-END") { ledger with suspensions := [{ pause .pursuit204 "G" with afterLast := .unknown }] },
  demoCase "Unfreiwilliger Verlust und tatsächliche Wiedererlangung binnen eines Jahres."
    (scene "ES-940-IN-YEAR") { ledger with changes := [.loss directLoss] },
  demoCase "Tatsächliche Wiedererlangung nach der Jahresfrist aufgrund einer rechtzeitig erhobenen Klage."
    (scene "ES-940-VIA-ACTION") { ledger with changes := [.loss actionLoss] },
  demoCase "Klage rechtzeitig erhoben, Eigenbesitz bis zur Bewertung nicht wiedererlangt."
    (scene "ES-940-ACTION-ONLY") { ledger with changes := [.loss noRecovery] },
  demoCase "Besitzverlust freiwillig. Der neubegonnene Eigenbesitzabschnitt setzt am 1.7.2014 ein."
    (scene "ES-940-VOLUNTARY") { ledger with changes := [.loss ownLoss (some (periodAt earlyRecovery))] },
  demoCase "Wiedererlangung nach der Jahresfrist. Die Klage wurde ebenfalls danach erhoben."
    (scene "ES-940-LATE-ACTION") { ledger with changes := [.loss { actionLoss with actionFiled := event lateAction }
      (some (periodAt lateRecovery))] },
  demoCase "Unterbrechungsende erst nach dem behaupteten neuen Beginn."
    (scene "ES-942-ORDER") { ledger with changes := [.loss ownLoss (some (periodAt lossDay))] },
  demoCase "Gerichtliche Vollstreckungshandlung wirksam vorgenommen. Neuer Eigenbesitzabschnitt nach Ende der Unterbrechung."
    (scene "ES-941-ACT") { ledger with changes := [.enforcement (qualifiedExecution .enforcementAct) (some (periodAt executionEnded))] },
  demoCase "Vollstreckungshandlung wirksam beantragt."
    (scene "ES-941-APPLICATION") { ledger with changes := [.enforcement (qualifiedExecution .application) (some (periodAt executionEnded))] },
  demoCase "Vollstreckungshandlung wird auf Gläubigerantrag aufgehoben."
    (scene "ES-941-QUASHED-CREDITOR") { ledger with changes := [.enforcement (qualifiedExecution .enforcementAct (some .quashedAtCreditorRequest))] },
  demoCase "Vollstreckungshandlung wird wegen fehlender gesetzlicher Voraussetzungen aufgehoben."
    (scene "ES-941-QUASHED-LEGAL") { ledger with changes := [.enforcement (qualifiedExecution .enforcementAct (some .quashedForMissingLegalRequirements))] },
  demoCase "Antrag auf Vollstreckungshandlung ohne Stattgabe."
    (scene "ES-941-APPLICATION-REJECTED") { ledger with changes := [.enforcement (qualifiedExecution .application (some .notGranted))] },
  demoCase "Antrag vor Vollstreckungshandlung zurückgenommen."
    (scene "ES-941-APPLICATION-WITHDRAWN") { ledger with changes := [.enforcement (qualifiedExecution .application (some .withdrawnBeforeAct))] },
  demoCase "Auf Antrag erwirkte Handlung unter den Voraussetzungen des § 212 Abs. 2 aufgehoben."
    (scene "ES-941-APPLICATION-QUASHED") { ledger with changes := [.enforcement (qualifiedExecution .application (some .obtainedActQuashedUnderSectionTwo))] },
  demoCase "Anrechenbarer Eigenbesitz eines Vorgängers und zeitlich anschließender Eigenbesitz durch Rechtsnachfolge."
    (scene "ES-943-SUCCESSION") (withCarry .succession),
  demoCase "Die Nachfolgezeit ist einem anderen Begünstigten zugeordnet."
    (scene "ES-943-WRONG-BENEFICIARY") wrongCarry,
  demoCase "Die belegte Ersitzungszeit eines Erbschaftsbesitzers kommt der Erbin oder dem Erben zugute."
    (scene "ES-944-ESTATE") (withCarry .estatePossessor),
  demoCase "Vorzeit rechtlich anrechenbar, aber ihr zeitlicher Anschluss ist offen."
    (scene "ES-944-CLOCK-OPEN") openCarry,
  demoCase "Recht vor dem Eigenbesitz begründet. Gutgläubigkeit und Ablauf der getrennten Frist sind belegt."
    (scene "ES-945-EXTINGUISHED") ledger [thirdRight ledger],
  demoCase "Eigentum kann ersessen werden, aber das Drittrecht war dem Eigenbesitzer schon während seiner Ersitzungszeit bekannt."
    (scene "ES-945-RIGHT-KNOWLEDGE") ledger [thirdRight { ledger with first := { original with laterKnowledge := event (day 2019 1 1) } }],
  demoCase "Die Ersitzungsfrist hinsichtlich des Rechts ist wegen eigenständig einschlägiger Hemmung noch nicht abgelaufen."
    (scene "ES-945-RIGHT-PAUSED") ledger [thirdRight { ledger with suspensions := [rightPause] }],
  demoCase "Die offene Hemmung zugunsten des ursprünglichen Gegners hält den Eigentumserwerb offen. Die isolierte Frist für das Drittrecht wäre abgelaufen."
    (scene "ES-945-TITLE-STILL-SUSPENDED") titleStillSuspended [thirdRight ledger],
  demoCase "Recht erst nach Beginn des Eigenbesitzes entstanden."
    (scene "ES-945-RIGHT-LATER") ledger [{ thirdRight ledger with predatesOwnPossession := .no }]] ++
  suspensionCases.map (fun (id, description, cause) =>
    demoCase description (scene id) { ledger with suspensions := [pause cause "G"] })⟩

private def elapsed? (result : Except TimingIssue Completion) : Option Date :=
  match result with | .ok completion => some completion.date | .error _ => none

private def clockDates? (result : Except TimingIssue (Date × Date)) : Option (Date × Date) :=
  match result with | .ok dates => some dates | .error _ => none

private def issue? (result : Except TimingIssue Completion) : Option TimingIssue :=
  match result with | .ok _ => none | .error issue => some issue

theorem tenYearCalendarsChecked :
    clockDates? (tenYearClock (event before) .dayStart) = some (before, bareEnd) ∧
    clockDates? (tenYearClock (event (day 2014 2 28)) .event) = some (day 2014 3 1, day 2024 2 29) ∧
    clockDates? (tenYearClock (event before) .unknown) = none := by decide

theorem acquisitionAndGoodFaithChecked :
    let c := scene "K"
    (acquisition c ledger).supported = true ∧
    (acquisition c { ledger with first := { original with heldAsOwn := .no } }).supported = false ∧
    (acquisition c { ledger with first := { original with initialGoodFaith := .no } }).supported = false ∧
    (acquisition c { ledger with first := { original with laterKnowledge := event (day 2019 1 1) } }).supported = false ∧
    (acquisition c { ledger with first := { original with laterKnowledge := event (day 2020 2 1) } }).supported = true ∧
    (acquisition c { ledger with first := { original with laterKnowledge := event bareEnd } }).guard.established false = false ∧
    (acquisition c { ledger with first := { original with laterKnowledge := event (day 2009 1 1) } }).supported = false :=
  by decide

theorem presumptionCasesChecked :
    let c := scene "P"
    let supported (facts : Presumption) := (acquisition c
      { ledger with first := { original with legallyContinuous := .unknown, presumptionFacts := some facts } }).supported
    (presumption c witness938).supported = true ∧ supported witness938 = true ∧
    supported { witness938 with contraryEvidence := .yes } = false ∧
    (presumption c { witness938 with last := { witness938.last with possessor := "Q" } }).supported = false := by decide

theorem relativeSuspensionCasesChecked :
    let c := scene "H"
    (suspensionRule c (pause .pursuit204 "G")).supported = true ∧
    (suspensionRule c (pause .pursuit204 "X")).supported = false ∧
    (suspensionRule c { pause .pursuit204 "G" with initiator := some "X" }).supported = false ∧
    (suspensionRule c { pause .negotiations203 "G" with respondent := .derivedPossessor "D" .yes .yes }).supported = true ∧
    (suspensionRule c { pause .pursuit204 "G" with respondent := .derivedPossessor "D" .no .yes }).supported = false ∧
    suspensionCases.all (fun (_, _, cause) => (suspensionRule c (pause cause "G")).supported) = true := by decide

theorem lossCuresChecked :
    let c := scene "L"
    (curedLoss c directLoss).established = true ∧
    (curedLoss c actionLoss).established = true ∧
    (curedLoss c { actionLoss with actionFiled := event lateAction }).established = false ∧
    (curedLoss c noRecovery).established = false ∧
    (curedLoss c ownLoss).established = false := by decide

theorem resetTimeCasesChecked :
    let c := scene "Z"
    elapsed? (completion c { ledger with changes := [.loss actionLoss] }) = some bareEnd ∧
    elapsed? (completion c { ledger with changes := [.loss ownLoss (some (periodAt earlyRecovery))] }) =
      some (day 2024 7 1) ∧
    issue? (completion c { ledger with changes := [.loss ownLoss (some (periodAt lossDay))] }) =
      some .inconsistentOrder ∧
    issue? (completion c { ledger with changes := [.loss noRecovery] }) = some .resumptionMissing := by decide

theorem enforcementExceptionsChecked :
    let c := scene "V"
    let interrupts (kind : LimitationEffects.RestartKind) (reason : Option LimitationEffects.CancellationReason) :=
      (assessChange c (.enforcement (qualifiedExecution kind reason))).interruption.established
    interrupts .enforcementAct none = true ∧ interrupts .application none = true ∧
    interrupts .enforcementAct (some .quashedAtCreditorRequest) = false ∧
    interrupts .enforcementAct (some .quashedForMissingLegalRequirements) = false ∧
    interrupts .application (some .notGranted) = false ∧ interrupts .application (some .withdrawnBeforeAct) = false ∧
    interrupts .application (some .obtainedActQuashedUnderSectionTwo) = false := by decide

theorem successionAndEstateChecked :
    let c := scene "E"
    (creditRule c (credit .succession)).supported = true ∧ (creditRule c (credit .estatePossessor)).supported = true ∧
    elapsed? (completion c (withCarry .succession)) = some bareEnd ∧
    elapsed? (completion c (withCarry .estatePossessor)) = some bareEnd ∧
    (creditRule c { credit .succession with scope := ⟨"Sache A", "Q", .ownership⟩ }).supported = false ∧
    issue? (completion c openCarry) = some .creditUnresolved := by decide

private def ruleStatuses (branches : List (Branch α)) : List Bool := branches.map (·.supported)

theorem independentRightsChecked :
    let c := scene "R"
    ruleStatuses (rightRules c ledger (thirdRight ledger)) = [true, false, false] ∧
    ruleStatuses (rightRules c ledger (thirdRight { ledger with
      first := { original with laterKnowledge := event (day 2019 1 1) } })) = [false, true, false] ∧
    ruleStatuses (rightRules c ledger { thirdRight ledger with predatesOwnPossession := .no }) = [false, false, false] ∧
    (suspensionRule c rightPause).supported = false ∧
    (suspensionRule { c with against := "X", target := .thirdPartyRight "R" } rightPause).supported = true := by decide

theorem rightRequiresOwnershipInContext :
    let c := scene "R"
    (acquisition c titleStillSuspended).supported = false ∧
    (acquisition { c with against := "X" } titleStillSuspended).supported = true ∧
    ruleStatuses (rightRules c titleStillSuspended (thirdRight ledger)) = [false, false, false] := by decide

end GermanLegalLean.BGB.AcquisitivePrescription
