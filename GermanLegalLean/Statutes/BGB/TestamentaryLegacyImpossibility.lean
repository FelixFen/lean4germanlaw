import GermanLegalLean.Statutes.BGB.TestamentaryLegacyProcurement
import GermanLegalLean.Statutes.BGB.AccessionAndProcessing

namespace GermanLegalLean.BGB.TestamentaryLegacyImpossibility

open InheritanceAcceptance (Observed)
open TestamentaryLegacyAllocation (Legacy ScopeKey)
open TestamentaryLegacyObjectExtent (Item)
open TestamentaryLegacyProcurement (SubstituteReading ObjectReview observedThrough)
open AccessionAndProcessing (Allocation Operation Route)
open AvoidanceGrounds (Moment Observation)

abbrev impossibleSource := "bgb.2171.1.1.universally-impossible-performance-at-opening"
abbrev prohibitionSource := "bgb.2171.1.1.statutory-prohibition-existing-at-opening"
abbrev recoverableSource := "bgb.2171.2.1.remediable-impossibility-with-intent-if-performance-becomes-possible"
abbrev conditionSource := "bgb.2171.3.1.remedy-before-other-suspensive-condition-or-initial-term"
abbrev joinedSource := "bgb.2172.1.1.impossibility-deemed-after-qualifying-connection-or-mixture"
abbrev processedSource := "bgb.2172.1.1.impossibility-deemed-after-manufacturer-acquires-new-item"
abbrev shareSource := "bgb.2172.2.1.co-ownership-obtained-from-anothers-operation-included-in-doubt"
abbrev removalSource := "bgb.2172.2.1.right-to-remove-connected-item-included-in-doubt"
abbrev claimsSource := "bgb.2172.2.2.claim-rules-of-section-2169-3-after-processing-by-another"

private def premise (label : String) (evidence : Evidence) (refs : List String) : Guard :=
  .fact label evidence refs

private def missing (label : String) (refs : List String) : Guard := premise label .unknown refs
private def controversial (label : String) (refs : List String) : Guard := premise label .disputed refs

private def identified (condition : Bool) (label : String) (refs : List String) : Guard :=
  if condition then .top else missing label refs

private def noAfterReview (label : String) (evidence : Evidence) (refs : List String) : Guard :=
  match evidence with
  | .yes => premise label .no refs
  | .disputed => controversial label refs
  | _ => missing label refs

private def report (id subject outcome : String) (refs : List String) (guard : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id, refs.eraseDups, subject, outcome, guard, if guard.established then time else none⟩

structure PerformanceKey where
  scope : ScopeKey
  action : String
  deriving BEq, Repr

structure OpeningReview where
  key : PerformanceKey
  reviewedAt : Tick
  obstacle : String
  impossibleForEveryone : Evidence := .unknown
  deriving Repr

def OpeningReview.qualified (o : OpeningReview) (k : PerformanceKey) : Guard :=
  let refs := [impossibleSource]
  if o.key != k || o.reviewedAt != k.scope.fall then
    missing "Möglichkeitsbefund betrifft dieselbe Leistung zum Erbfall" refs
  else if o.impossibleForEveryone == .yes && o.obstacle.isEmpty then
    missing "Objektives Hindernis für die konkret zugewendete Leistung ist identifiziert" refs
  else premise "Die Leistung war zum Erbfall für jedermann unmöglich" o.impossibleForEveryone refs

inductive ProhibitionStatus where
  | prohibited (norm : String) (appliesToExactPerformance : Evidence)
  | noneAfterReview (legallyConclusive : Evidence)
  | unknown | disputed
  deriving Repr

structure ProhibitionReview where
  key : PerformanceKey
  assessedAt : Tick
  status : ProhibitionStatus
  deriving Repr

def ProhibitionReview.qualified (r : ProhibitionReview) (k : PerformanceKey) : Guard :=
  let refs := [prohibitionSource]
  if r.key != k || r.assessedAt != k.scope.fall then
    missing "Verbot ist für dieselbe Leistung und den Zeitpunkt des Erbfalls geprüft" refs
  else match r.status with
    | .prohibited norm applies =>
      if applies == .disputed then controversial "Anwendbarkeit der bezeichneten Verbotsnorm beim Erbfall" refs
      else if !norm.isEmpty && applies == .yes then
        premise s!"Das bezeichnete gesetzliche Verbot {norm} erfasst die Leistung beim Erbfall" .yes refs
      else missing "Mindestens ein beim Erbfall geltendes Verbot oder abschließende Prüfung aller Verbote" refs
    | .noneAfterReview proof => noAfterReview "Ein gesetzliches Verbot für diese Leistung beim Erbfall" proof refs
    | .unknown => missing "Ein gesetzliches Verbot für diese Leistung beim Erbfall" refs
    | .disputed => controversial "Gesetzliches Verbot für die Leistung zum Erbfall ist streitig" refs

structure CureDirection where
  key : PerformanceKey
  obstacle : String
  checkedAt : Tick
  remediable : Evidence := .unknown
  devisedIfItBecomesPossible : Evidence := .unknown
  deriving Repr

def CureDirection.preserves (r : CureDirection) (k : PerformanceKey) (obstacle : String)
    (asOf : Tick) : Guard :=
  let refs := [recoverableSource]
  if r.key != k || r.obstacle != obstacle || r.checkedAt != asOf || obstacle.isEmpty then
    missing "Behebbarkeit und Zuwendungswille sind für genau dieses Leistungshindernis geprüft" refs
  else .all [premise "Die vollständige Behebung aller festgestellten Hindernisse der zugewendeten Leistung ist möglich"
      r.remediable refs,
      premise "Die konkrete Zuwendung wurde für den Fall bestimmt, dass diese Leistung möglich wird"
        r.devisedIfItBecomesPossible refs]

inductive StartEvent where
  | suspensiveCondition (occurred : Observed) (differentFromRestoredPossibility : Evidence)
  | initialTerm (time : Option Tick) (legallyFixed : Evidence)
  | noQualifyingStart (afterReview : Evidence)
  | unknown | disputed
  deriving Repr

structure StartReview where
  key : PerformanceKey
  provision : String
  kind : StartEvent
  borneByThisDisposition : Evidence := .unknown
  deriving Repr

structure Remedy where
  key : PerformanceKey
  obstacle : String
  event : String
  restored : Observed := {}
  earliestCompleteRestoration : Evidence := .unknown
  deriving Repr

inductive RemedyReview where
  | actual (event : Remedy)
  | noRemedyThrough (key : PerformanceKey) (obstacle : String) (through : Tick) (verified : Evidence)
  | unknown | disputed
  deriving Repr

private def RemedyReview.beforeStart (r : RemedyReview) (k : PerformanceKey) (obstacle : String)
    (start asOf : Tick) : Guard :=
  let refs := [conditionSource]
  match r with
  | .actual restoration =>
    if restoration.key != k || restoration.obstacle != obstacle || obstacle.isEmpty || restoration.event.isEmpty then
      missing "Behebung betrifft diese Leistung und genau die maßgeblichen Hindernisse" refs
    else if restoration.restored.occurred == .disputed || restoration.earliestCompleteRestoration == .disputed then
      controversial "Eintritt oder Vollständigkeit der erstmaligen Behebung ist streitig" refs
    else match restoration.restored.occurred, restoration.earliestCompleteRestoration, restoration.restored.time with
      | .yes, .yes, some t =>
        if t ≤ k.scope.fall || asOf < t then
          missing "Zeitpunkt der ersten vollständigen Behebung gehört zur bewerteten Entwicklung seit dem Erbfall" refs
        else if t == start then missing "Strenge Reihenfolge von Behebung und Eintritt bei gleicher Zeitmarke" refs
        else .all [observedThrough restoration.restored "Belegtes Ereignis hat die Hindernisse erstmals vollständig behoben" asOf refs,
          .check "Die Unmöglichkeit wurde vor Bedingungseintritt oder Anfangstermin behoben" (t < start)]
      | _, _, _ => missing "Erstmalige vollständige Behebung ist vor dem maßgeblichen Beginn zu prüfen" refs
  | .noRemedyThrough key ground through verified =>
    if key == k && ground == obstacle && !obstacle.isEmpty && start ≤ through && through ≤ asOf then
      noAfterReview "Bis zum Eintritt des Anfangsgrundes ist eine vorherige Behebung festgestellt" verified refs
    else missing "Sicherer fehlender Behebungsverlauf bis zum konkret maßgeblichen Eintritt" refs
  | .unknown => missing "Ob und wann die Unmöglichkeit behoben wurde" refs
  | .disputed => controversial "Behebung des Leistungshindernisses ist streitig" refs

def StartReview.preserves (s : StartReview) (r : RemedyReview) (k : PerformanceKey) (obstacle : String)
    (asOf : Tick) : Guard :=
  let refs := [conditionSource]
  if s.key != k || s.provision.isEmpty then
    missing "Dieselbe Verfügung und ihr konkreter aufschiebender Anfangsgrund sind zugeordnet" refs
  else .all [premise "Anfangsgrund gilt rechtlich für diese konkrete Vermächtnisklausel" s.borneByThisDisposition refs,
    match s.kind with
    | .suspensiveCondition occurred different => .all [
        premise "Aufschiebende Bedingung ist von der bloßen Wiederherstellbarkeit der Leistung verschieden" different refs,
        (if occurred.occurred == .yes then
           match occurred.time with
           | some start => if start ≤ asOf then
               .all [observedThrough occurred "Andere aufschiebende Bedingung ist eingetreten" asOf refs,
                 r.beforeStart k obstacle start asOf]
             else missing "Maßgeblicher Bedingungseintritt gehört zum bewerteten Zeitraum" refs
           | none => missing "Maßgeblicher Bedingungseintritt ist datiert" refs
         else if occurred.occurred == .disputed then controversial "Eintritt der aufschiebenden Bedingung ist streitig" refs
         else missing "Anderer aufschiebender Bedingungseintritt und seine Reihenfolge zur Behebung" refs)]
    | .initialTerm time legallyFixed => .all [premise "Anfangstermin ist in dieser Verfügung rechtlich bestimmt" legallyFixed refs,
        match time with
        | some start => r.beforeStart k obstacle start asOf
        | none => missing "Kalenderzeitpunkt des Anfangstermins" refs]
    | .noQualifyingStart e => noAfterReview "Andere aufschiebende Bedingung oder Anfangstermin in der Klausel" e refs
    | .unknown => missing "Rechtlich erheblicher aufschiebender Anfangsgrund" refs
    | .disputed => controversial "Rechtsart oder Zuordnung des Anfangsgrundes ist streitig" refs]

structure Transformation where
  key : PerformanceKey
  item : Item
  context : AccessionAndProcessing.Context
  operation : Operation
  eventBeforeOrAtOpening : Evidence := .unknown
  legalEffectAtOpening : Evidence := .unknown
  actor : String := ""
  legallyAttributedActor : Evidence := .unknown
  otherChangesRuledOut : Evidence := .unknown
  deriving Repr

private def Transformation.bound (t : Transformation) (k : PerformanceKey) (asOf : Tick) : Bool :=
  t.key == k && t.item.s.key == k.scope && t.item.s.asOf == asOf && t.context.asOf.tick? == some asOf

private def Transformation.scope (t : Transformation) (k : PerformanceKey) : Guard :=
  let refs := [joinedSource, processedSource]
  .all [t.item.thing refs,
    .check "Ein tatsächlicher konkreter Veränderungsvorgang ist bezeichnet" !t.context.id.isEmpty,
    premise "Rechtlich erhebliche Veränderung ist bei oder vor dem Erbfall erfolgt" t.eventBeforeOrAtOpening refs,
    premise "Die aus diesem Vorgang folgende maßgebliche Rechtslage besteht beim Erbfall" t.legalEffectAtOpening refs,
    match t.context.event with
    | .occurred moment =>
      match moment.tick? with
      | some atTime => .check "Datiertes Ereignis liegt nicht nach dem Erbfall" (atTime ≤ k.scope.fall)
      | none => missing "Zeitpunkt des zugeordneten Sachveränderungsvorgangs" refs
    | .absent => .bottom
    | .unknown => missing "Tatsächliche Operation ist beim Erbfall belegt" refs
    | .disputed => controversial "Tatsächlicher Operationseintritt ist streitig" refs]

private def qualifiesAllocation (a : Allocation) (thing : String) : Bool :=
  a.inputs.any (·.thing.id == thing) && (match a.route, a.ownership with
    | .processing, .sole _ => true
    | .processing, .shares _ => false
    | _, .shares _ => true
    | _, .sole _ => a.continuing.any (· != thing))

private def Transformation.allocations (t : Transformation) : List (Branch Allocation) :=
  AccessionAndProcessing.ownerRules t.context t.operation

private def Transformation.withItem (t : Transformation) (k : PerformanceKey) (asOf : Tick) (refs : List String)
    (review : List (Branch Allocation) → Guard) : Guard :=
  let candidates := t.allocations.filter (fun b => b.outcome.inputs.any (·.thing.id == t.item.id))
  if !t.bound k asOf || candidates.isEmpty then
    missing "Erwerbsakte, Bewertungszeit und vermachte Sache sind diesem Vorgang eindeutig zugeordnet" refs
  else .all [t.scope k, review candidates]

def Transformation.fiction (t : Transformation) (k : PerformanceKey) (asOf : Tick) : Guard :=
  t.withItem k asOf [joinedSource, processedSource] fun branches =>
    .any ((branches.filter (fun b => qualifiesAllocation b.outcome t.item.id)).map (·.guard))

private def Transformation.otherActor (t : Transformation) (refs : List String) : Guard :=
  if t.legallyAttributedActor != .yes then premise "Person des rechtlich maßgeblichen Handelnden" t.legallyAttributedActor refs
  else .check "Die festgestellte Veränderung wurde einer anderen Person als dem Erblasser zugerechnet"
    (!t.actor.isEmpty && t.actor != t.item.s.key.testator)

def Transformation.acquiredShare (t : Transformation) (k : PerformanceKey) (asOf : Tick)
    (reading : SubstituteReading) : Guard :=
  let refs := [shareSource, joinedSource]
  t.withItem k asOf refs fun branches => .all [t.otherActor refs,
      .any ((branches.filter (fun b => qualifiesAllocation b.outcome t.item.id &&
        match b.outcome.ownership with
        | .shares persons => persons.contains t.item.s.key.testator && b.outcome.route != .processing
        | .sole _ => false)).map (·.guard)),
      reading.includes t.item.s t.context.result.id .coOwnership refs]

structure RemovalReview where
  key : PerformanceKey
  event : String
  right : String
  entitled : String
  assessedAt : Tick
  rightToRemoveThisConnectedThing : Evidence := .unknown
  qualifiedForThisStatutoryAlternative : Evidence := .unknown
  reading : SubstituteReading
  deriving Repr

def Transformation.removalIncluded (t : Transformation) (k : PerformanceKey) (asOf : Tick)
    (r : RemovalReview) : Guard :=
  let refs := [removalSource, joinedSource]
  if !t.bound k asOf || r.key != k || r.event != t.context.id || r.entitled != k.scope.testator ||
      r.assessedAt != k.scope.fall || r.right.isEmpty then
    missing "Konkrete Wegnahmebefugnis betrifft denselben Erblasser, Erbfall und Verbindungsvorgang" refs
  else .all [t.fiction k asOf,
    .check "Die Wegnahmeprüfung betrifft die tatsächlich verbundene Sache"
      (match t.operation with | .land _ | .connection _ => true | _ => false),
    premise "Dem Erblasser steht zum Erbfall das Recht zur Wegnahme der genau verbundenen Sache zu"
      r.rightToRemoveThisConnectedThing refs,
    premise "Die belegte Wegnahmebefugnis fällt nach rechtlicher Prüfung unter die hier einschlägige Alternative"
      r.qualifiedForThisStatutoryAlternative refs,
    r.reading.includes t.item.s r.right .removalRight refs]

def Transformation.claimsAfterProcessing (t : Transformation) (k : PerformanceKey) (asOf : Tick)
    (objects : ObjectReview) : Guard :=
  let refs := [claimsSource, processedSource]
  let isProcessing := match t.operation with | .processing _ => true | _ => false
  let replacement := match objects.loss with
    | some loss =>
      if loss.key == k.scope && loss.event == t.context.id && loss.occurred.occurred == .yes &&
          loss.occurred.time == t.context.event.when?.bind Moment.tick? then objects.valueClaimGuard
      else missing "Wertersatzanspruch nach § 2169 Abs. 3 betrifft genau denselben Verarbeitungsvorgang" refs
    | none => missing "Der in der Anspruchsakte bezeichnete Untergang oder Entzug ist dem Verarbeitungsvorgang zugeordnet" refs
  if !t.bound k asOf || objects.item.s.key != k.scope || objects.item.s.asOf != asOf then
    missing "Anspruchsprüfung betrifft dieselbe Vermächtnisklausel und den gleichen Fallstand" refs
  else .all [.check "Durchgeführte Operation wird als Verarbeitung oder Umbildung eines anderen untersucht" isProcessing,
    t.fiction k asOf, t.otherActor refs, .any [objects.performanceClaimGuard, replacement]]

inductive TransformationReview where
  | observed (change : Transformation)
  | noneAfterReview (key : PerformanceKey) (checkedAt : Tick) (noneQualifies : Evidence)
  | unknown | disputed
  deriving Repr

structure Facts where
  legacy : Legacy
  key : PerformanceKey
  opening : OpeningReview
  prohibition : Option ProhibitionReview := none
  cure : Option CureDirection := none
  start : Option StartReview := none
  remedy : RemedyReview := .unknown
  change : TransformationReview := .unknown
  shareReading : Option SubstituteReading := none
  removal : Option RemovalReview := none
  claims : Option ObjectReview := none
  deriving Repr

def Facts.scope (f : Facts) (refs : List String) : Guard :=
  .all [f.legacy.guard refs,
    identified (f.key.scope == f.legacy.scope.key) "Leistungsakte gehört genau zu dieser Vermächtnisklausel" refs,
    .check "Die konkret versprochene Leistung ist bezeichnet" !f.key.action.isEmpty]

private inductive ChangeRoute where
  | joining | manufacturing
  deriving BEq

private def Operation.route : Operation → ChangeRoute
  | .processing _ => .manufacturing
  | _ => .joining

private def ChangeRoute.refs : ChangeRoute → List String
  | .joining => [joinedSource]
  | .manufacturing => [processedSource]

private def Facts.deemedImpossibleFor (f : Facts) (route : ChangeRoute) : Guard :=
  let refs := route.refs
  let asOf := f.legacy.scope.asOf
  .all [f.scope refs,
    match f.change with
    | .observed t =>
      if !t.bound f.key asOf then missing "Vorgang und Überprüfung weiterer Vorgänge sind diesem Fallstand zugeordnet" refs
      else
        let candidate := if Operation.route t.operation == route then t.fiction f.key asOf else .bottom
        if candidate.established false then
          match t.otherChangesRuledOut with
          | .yes => .any [candidate, premise "Weitere einschlägige Vorgänge kommen für diese Leistung in Betracht" .no refs]
          | .disputed => controversial "Weitere einschlägige Vorgänge für diese Leistung sind streitig" refs
          | _ => missing "Weitere einschlägige Vorgänge für diese Leistung beim Erbfall sind geprüft" refs
        else candidate
    | .noneAfterReview k atTime legal =>
      if k == f.key && atTime == f.key.scope.fall then noAfterReview "Ein am Erbfall maßgeblicher Vorgang nach § 2172" legal refs
      else missing "Überprüfung einer Sachveränderung betrifft denselben Leistungsgegenstand beim Erbfall" refs
    | .unknown => missing "Qualifizierte Sachveränderung nach § 2172 ist für den Erbfall geprüft" refs
    | .disputed => controversial "Qualifizierte Sachveränderung am Erbfall ist streitig" refs]

def Facts.deemedImpossible (f : Facts) : Guard :=
  .any [f.deemedImpossibleFor .joining, f.deemedImpossibleFor .manufacturing]

def Facts.impossibleAtOpening (f : Facts) : Guard :=
  .all [f.scope [impossibleSource], .any [f.opening.qualified f.key, f.deemedImpossible]]

def Facts.prohibitedAtOpening (f : Facts) : Guard := .all [f.scope [prohibitionSource],
  match f.prohibition with
  | some review => review.qualified f.key
  | none => missing "Vorliegen eines gesetzlichen Verbots ist für genau diese Leistung beim Erbfall geprüft" [prohibitionSource]]

private def Facts.obstacleId (f : Facts) : String :=
  let actual := if (f.opening.qualified f.key).established then f.opening.obstacle else ""
  let deemed := match f.change with
    | .observed t => if f.deemedImpossible.established then t.context.id else ""
    | _ => ""
  if actual.isEmpty then deemed
  else if deemed.isEmpty || actual == deemed then actual
  else ""

def Facts.intentPreserves (f : Facts) : Guard := .all [f.impossibleAtOpening,
  match f.cure with
  | some r => r.preserves f.key f.obstacleId f.legacy.scope.asOf
  | none => missing "Behebbarkeit und Wille für den Fall späterer Möglichkeit sind geprüft" [recoverableSource]]

def Facts.conditionPreserves (f : Facts) : Guard := .all [f.impossibleAtOpening,
  match f.start with
  | some s => s.preserves f.remedy f.key f.obstacleId f.legacy.scope.asOf
  | none => missing "Andere aufschiebende Bedingung oder Anfangstermin ist konkret geprüft" [conditionSource]]

def Facts.invalidForImpossibility (f : Facts) : Guard := .all [f.impossibleAtOpening,
  .deny (.any [f.intentPreserves, f.conditionPreserves])]

def Facts.validityUnderSection2171 (f : Facts) : Guard := .all [f.scope [impossibleSource, prohibitionSource],
  .deny f.prohibitedAtOpening, .any [.deny f.impossibleAtOpening, f.intentPreserves, f.conditionPreserves]]

private theorem guard_has_no_opposite_support (g : Guard) : ¬ (g.Holds true ∧ g.Holds false) := by
  induction g with
  | atom p =>
    intro h
    change p.evidence = .yes ∧ p.evidence = .no at h
    have impossible := h.1.symm.trans h.2
    cases impossible
  | constant value => cases value <;> simp [Guard.Holds]
  | neg _ ih =>
    intro h
    exact ih ⟨h.2, h.1⟩
  | conj left right ihL ihR =>
    intro h
    change (left.Holds true ∧ right.Holds true) ∧ (left.Holds false ∨ right.Holds false) at h
    exact h.2.elim (fun no => ihL ⟨h.1.1, no⟩) (fun no => ihR ⟨h.1.2, no⟩)
  | disj left right ihL ihR =>
    intro h
    change (left.Holds true ∨ right.Holds true) ∧ (left.Holds false ∧ right.Holds false) at h
    exact h.1.elim (fun yes => ihL ⟨yes, h.2.1⟩) (fun yes => ihR ⟨yes, h.2.2⟩)

theorem Facts.prohibition_excludes_reported_validity (f : Facts)
    (prohibited : f.prohibitedAtOpening.Holds true) : ¬ f.validityUnderSection2171.Holds true := by
  intro valid
  change _ ∧ f.prohibitedAtOpening.Holds false ∧ _ at valid
  exact guard_has_no_opposite_support _ ⟨prohibited, valid.2.1⟩

theorem Facts.proved_exception_excludes_ineffectiveness_for_impossibility (f : Facts)
    (exception : f.intentPreserves.Holds true ∨ f.conditionPreserves.Holds true) :
    ¬ f.invalidForImpossibility.Holds true := by
  intro invalid
  change _ ∧ f.intentPreserves.Holds false ∧ f.conditionPreserves.Holds false at invalid
  exact exception.elim (fun intent => guard_has_no_opposite_support _ ⟨intent, invalid.2.1⟩)
    (fun condition => guard_has_no_opposite_support _ ⟨condition, invalid.2.2⟩)

def Facts.rules (f : Facts) : List (Branch String) :=
  let subject := f.legacy.scope.subject
  let opening := some f.key.scope.fall
  let asOf := f.legacy.scope.asOf
  let joined := f.deemedImpossibleFor .joining
  let manufactured := f.deemedImpossibleFor .manufacturing
  let share := match f.change, f.shareReading with
    | .observed t, some r => .all [joined, t.acquiredShare f.key asOf r]
    | _, _ => .all [joined, missing "Auslegung der nach der konkreten Veränderung erworbenen Miteigentumsposition" [shareSource]]
  let removal := match f.change, f.removal with
    | .observed t, some r => .all [joined, t.removalIncluded f.key asOf r]
    | _, _ => .all [joined, missing "Konkretes Wegnahmerecht beim Erbfall und Auslegung sind zu prüfen" [removalSource]]
  let claims := match f.change, f.claims with
    | .observed t, some r => .all [manufactured, t.claimsAfterProcessing f.key asOf r]
    | _, _ => .all [manufactured, missing "Leistungs- oder Wertersatzanspruch des Erblassers nach § 2169 Abs. 3" [claimsSource]]
  [report "2171-ineffective-for-universal-impossibility-without-exception" subject
     "Unmöglichkeit der zugewendeten Leistung zum Erbfall trägt im bezeichneten Umfang die Unwirksamkeit nach der Prüfung der vorgesehenen Ausnahmen."
     [impossibleSource, recoverableSource, conditionSource] f.invalidForImpossibility opening,
   report "2171-ineffective-under-statutory-prohibition-at-opening" subject
     "Das gesetzliche Verbot zum Erbfall trägt die Unwirksamkeit für genau diese Leistung."
     [prohibitionSource] f.prohibitedAtOpening opening,
   report "2171-remediability-and-express-restored-performance-intent" subject
     "Die anfängliche Unmöglichkeit steht der Gültigkeit nach § 2171 Abs. 2 bei belegter Behebbarkeit und diesem Zuwendungswillen nicht entgegen."
     [recoverableSource] f.intentPreserves (some asOf),
   report "2171-completed-remedy-precedes-qualifying-initial-event" subject
     "Tatsächliche Behebung vor der anderen aufschiebenden Bedingung oder dem Anfangstermin trägt § 2171 Abs. 3."
     [conditionSource] f.conditionPreserves (some asOf),
   report "2171-neither-legal-bar-maintained-within-this-rule" subject
     "Im geprüften Ausschnitt steht § 2171 der Gültigkeit nicht entgegen. Andere Wirksamkeitsfragen und Anfall sind gesondert."
     [impossibleSource, prohibitionSource, recoverableSource, conditionSource] f.validityUnderSection2171 (some asOf),
   report "2172-deemed-impossibility-after-connection-mixture-or-blending" subject
     "Eine für die vermachte Sache festgestellte Eigentumserstreckung oder Miteigentumslage nach §§ 946–948 trägt die Unmöglichkeitsfiktion."
     [joinedSource] joined opening,
   report "2172-deemed-impossibility-after-acquisition-by-manufacturer" subject
     "Der für dieselbe vermachte Sache nach § 950 festgestellte Erwerb durch den Hersteller trägt die Unmöglichkeitsfiktion."
     [processedSource] manufactured opening,
   report "2172-testators-share-acquired-through-another-included" subject
      "Das aufgrund der konkreten Handlung eines anderen erworbene Miteigentum des Erblassers gilt im geprüften Ausschnitt als vermacht."
      [shareSource, joinedSource] share opening,
   report "2172-right-to-remove-included" subject
      "Das dem Erblasser zur Wegnahme der verbundenen Sache zustehende Recht gilt als vermacht."
      [removalSource, joinedSource] removal opening,
   report "2172-qualified-claim-retained-after-processing-by-another" subject
      "Bei Verarbeitung durch einen anderen ist ein konkret belegter Leistungs- oder Wertersatzanspruch nach § 2169 Abs. 3 einbezogen."
      [claimsSource, TestamentaryLegacyProcurement.performanceSource, TestamentaryLegacyProcurement.compensationSource]
       claims opening]

namespace Examples

open TestamentaryDesignations (Evaluation Gift Will)
open TestamentaryLegacyProcurement (Loss ValueClaim)

private def moment (d : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2028 5 d, 0⟩
private def tick (d : Std.Time.Day.Ordinal) : Tick := (moment d).tick?.getD 0
private def testator := "Lidia"
private def foreignActor := "Yun"
private def thing := "Alte Maschine M8"
private def combined := "Einheit E1"

private def base (id : String) (impossible : Evidence := .yes) : Facts :=
  let review : Evaluation := ⟨id, "", tick 27, .yes⟩
  let will : Will := ⟨review, "Testament L3", testator, Observed.at (tick 3)⟩
  let gift : Gift := ⟨will, "Klausel V18", "Nachlass Lidia", tick 12, .yes, .yes, .unknown, .unknown⟩
  let legacy : Legacy := ⟨⟨gift, thing, "Genau das ausgewählte Gerät", .yes⟩, .yes⟩
  let k : PerformanceKey := ⟨legacy.scope.key, "Übereignung des bezeichneten Einzelgeräts"⟩
  {legacy, key := k, opening := ⟨k, k.scope.fall, "Zollverschluss O4", impossible⟩,
    prohibition := some ⟨k, k.scope.fall, .noneAfterReview .yes⟩,
    cure := some ⟨k, "Zollverschluss O4", tick 27, .no, .no⟩,
    start := some ⟨k, "Auslegung der Klausel ohne anderweitigen Beginn", .noQualifyingStart .yes, .yes⟩,
    change := .noneAfterReview k k.scope.fall .yes }

private def intent (f : Facts) : Facts :=
  { f with cure := some ⟨f.key, "Zollverschluss O4", tick 27, .yes, .yes⟩ }

private def withTerm (f : Facts) (restorationDay : Std.Time.Day.Ordinal) : Facts :=
  { f with
    start := some ⟨f.key, "Anfangstermin in Klausel V18", .initialTerm (some (tick 21)) .yes, .yes⟩,
    remedy := .actual ⟨f.key, "Zollverschluss O4", "Endgültige Freigabe O4", Observed.at (tick restorationDay), .yes⟩ }

private def conditional (f : Facts) (event : Observed) (different : Evidence := .yes) : Facts :=
  { f with
    start := some ⟨f.key, "Erreichen der eigenständigen Nachweise", .suspensiveCondition event different, .yes⟩,
    remedy := .actual ⟨f.key, "Zollverschluss O4", "Endgültige Freigabe O4", Observed.at (tick 18), .yes⟩ }

private def item (f : Facts) : Item := ⟨f.legacy, .movableThing, .yes, .no⟩
private def product (event : String) : AccessionAndProcessing.Context :=
  ⟨event, ⟨combined, .movable⟩, .occurred (moment 8), moment 27, .yes, "EUR"⟩

private def material (id owner : String) (value : Nat) : AccessionAndProcessing.Input :=
  ⟨⟨id, .movable⟩, owner, .yes, .known ⟨value, "EUR", moment 8⟩, .yes⟩

private def mixture (f : Facts) (actor : String := foreignActor) : Transformation :=
  let m : AccessionAndProcessing.Mixture := {
    inputs := [material thing testator 300, material "Gerät F9" foreignActor 100], complete := .yes,
    principal := .none, mixedOrBlended := .yes, inseparable := .yes }
  ⟨f.key, item f, product "Untrennbare Vermengung S3", .mixture m, .yes, .yes, actor, .yes, .yes⟩

private def processing (f : Facts) (worse : Evidence := .no) : Transformation :=
  let work : AccessionAndProcessing.Processing := {
    materials := [material thing testator 300], complete := .yes, manufacturer := foreignActor,
    producerIdentified := .yes, method := .transformation, workPerformed := .yes, newMovableThing := .yes,
    substantiallyLower := worse }
  ⟨f.key, item f, product "Umbildung U6", .processing work, .yes, .yes, foreignActor, .yes, .yes⟩

private def connected (f : Facts) : Transformation :=
  let ctx : AccessionAndProcessing.Context := ⟨"Verbindung V7", ⟨"Grundstück R3", .land⟩, .occurred (moment 8), moment 27, .yes, "EUR"⟩
  let land : AccessionAndProcessing.Input := ⟨⟨ctx.result.id, .land⟩, foreignActor, .yes, .unknown, .unknown⟩
  let piece := material thing testator 300
  let rel : Objects.ComponentFacts := {
    part := thing, main := ctx.result.id, mainKind := .land, partIsItem := .yes, fixedToLand := .yes,
    temporaryLandPurpose := .no, structureByEntitledHolderOfRightOnOthersLand := .no }
  ⟨f.key, item f, ctx, .land ⟨land, piece, rel⟩, .yes, .yes, foreignActor, .yes, .yes⟩

private def mix (f : Facts) (actor : String := foreignActor) : Facts :=
  { f with
    change := .observed (mixture f actor),
    shareReading := some ⟨f.key.scope, tick 27, combined, .coOwnership, .statutoryDoubt, .yes⟩,
    cure := some ⟨f.key, "Untrennbare Vermengung S3", tick 27, .no, .no⟩ }

private def withRemoval (f : Facts) (rightEvidence : Evidence := .yes) : Facts :=
  let change := connected f
  let position := "Wegnahmerecht H2"
  { f with
    change := .observed change,
    removal := some ⟨f.key, change.context.id, position, testator, tick 12, rightEvidence, .yes,
      ⟨f.key.scope, tick 27, position, .removalRight, .statutoryDoubt, .yes⟩⟩ }

private def valueClaim (f : Facts) (event : String) : ObjectReview :=
  let claim := "Ersatzanspruch A1"
  { item := item f, beneficiary := "Yvette", specificallyIdentifiedObject := .yes,
    loss := some ⟨f.key.scope, event, .perished, Observed.at (tick 8), .yes⟩,
    valueClaim := some ⟨f.key.scope, claim, testator, foreignActor, event, tick 12, .yes,
        ⟨f.key.scope, tick 27, claim, .valueClaim, .statutoryDoubt, .yes⟩⟩ }

private def processed (f : Facts) (event : String := "Umbildung U6") (worse : Evidence := .no) : Facts :=
  {f with change := .observed (processing f worse), claims := some (valueClaim f event)}

private def wrongMaterial (f : Facts) : Facts :=
  let t := processing f
  match t.operation with
  | .processing p =>
    let updated := { p with materials := [material "Eisenstück X7" foreignActor 30] }
    { f with change := .observed { t with operation := .processing updated } }
  | _ => f

private def incompleteChange (f : Facts) : Facts :=
  { f with change := .observed { (processing f .yes) with otherChangesRuledOut := .unknown } }

private def stillOpen (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (stillOpen g) :=
  inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

private def finding (f : Facts) (id : String) : Guard :=
  (f.rules.find? (·.id == id)).map (·.guard) |>.getD .bottom

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem initial_impossibility_does_not_infer_a_prohibition_or_ignore_one :
    let x := base "1"
    let preserved := intent (base "2")
    let prohibited := { preserved with prohibition := some ⟨preserved.key, tick 12, .prohibited "Fallbezogene Verbotsnorm Z7" .yes⟩ }
    let mismatched := { preserved with prohibition := some ⟨preserved.key, tick 13, .prohibited "Fallbezogene Verbotsnorm Z7" .yes⟩ }
    let oneInapplicable := { preserved with prohibition := some ⟨preserved.key, tick 12, .prohibited "Untersuchte Verbotsnorm Z8" .no⟩ }
    x.invalidForImpossibility.established = true ∧ x.prohibitedAtOpening.established false = true ∧
    preserved.intentPreserves.established = true ∧ preserved.validityUnderSection2171.established = true ∧
    prohibited.intentPreserves.established = true ∧ prohibited.prohibitedAtOpening.established = true ∧
    prohibited.validityUnderSection2171.established false = true ∧
    stillOpen mismatched.validityUnderSection2171 ∧ stillOpen oneInapplicable.validityUnderSection2171 := by decide

theorem remedy_before_a_different_condition_or_term_needs_strict_order :
    let early := withTerm (base "3") 19
    let late := withTerm (base "4") 22
    let sameTime := withTerm (base "5") 21
    let ifOccurred := conditional (base "6") (Observed.at (tick 20))
    let wrongCondition := conditional (base "7") (Observed.at (tick 20)) .no
    let uncertain := conditional (base "8") ⟨some (tick 5), .unknown⟩
    let notFirst := { late with
      remedy := .actual ⟨late.key, "Zollverschluss O4", "Freigabe O4", Observed.at (tick 22), .no⟩ }
    let unrelated := { late with
      remedy := .actual ⟨late.key, "fremdes Leistungshindernis", "Freigabe F5", Observed.at (tick 22), .yes⟩ }
    early.conditionPreserves.established = true ∧ late.conditionPreserves.established false = true ∧
    stillOpen sameTime.conditionPreserves ∧ ifOccurred.conditionPreserves.established = true ∧
    wrongCondition.conditionPreserves.established false = true ∧ stillOpen uncertain.conditionPreserves ∧
    stillOpen notFirst.conditionPreserves ∧ stillOpen unrelated.conditionPreserves := by decide

theorem a_proved_mixture_has_deemed_impossibility_and_only_anothers_act_brings_the_share :
    let other := mix (base "9" .no)
    let own := mix (base "10" .no) testator
    let share := "2172-testators-share-acquired-through-another-included"
    other.deemedImpossible.established = true ∧ other.impossibleAtOpening.established = true ∧
    (finding other share).established = true ∧ own.deemedImpossible.established = true ∧
    (finding own share).established false = true := by decide

theorem removal_requires_a_matched_connection_and_right :
    let withRight := withRemoval (base "11" .no)
    let noRight := withRemoval (base "12" .no) .no
    let wrong := { withRight with removal := withRight.removal.map fun (r : RemovalReview) => {r with event := "Andere Verbindung"} }
    let id := "2172-right-to-remove-included"
    withRight.deemedImpossible.established = true ∧ (finding withRight id).established = true ∧
    (finding noRight id).established false = true ∧ stillOpen (finding wrong id) := by decide

theorem manufacture_needs_title_and_value_claim_from_same_operation :
    let matched := processed (base "13" .no)
    let different := processed (base "14" .no) "Früherer Schaden F4"
    let low := processed (base "15" .no) "Umbildung U6" .yes
    let id := "2172-qualified-claim-retained-after-processing-by-another"
    matched.deemedImpossible.established = true ∧ (finding matched id).established = true ∧
    different.deemedImpossible.established = true ∧ stillOpen (finding different id) ∧
    low.deemedImpossible.established false = true := by decide

theorem a_missing_link_or_an_unchecked_alternative_does_not_establish_no_change :
    let unrelated := wrongMaterial (base "16" .no)
    let unchecked := incompleteChange (base "17" .no)
    let twoObstacles := withTerm (mix (base "18")) 19
    stillOpen unrelated.deemedImpossible ∧ stillOpen unrelated.impossibleAtOpening ∧
    stillOpen unchecked.deemedImpossible ∧
    twoObstacles.impossibleAtOpening.established = true ∧ stillOpen twoObstacles.conditionPreserves := by decide

private def demo (f : Facts) (description : String) : PackageCase :=
  ⟨f.key.scope.caseId, description, f.rules, some f.legacy.scope.asOf, [], []⟩

def cases : List PackageCase := [
  demo (base "V2171-allgemeine-unmoeglichkeit")
    "Die vermachte Leistung ist für jedermann unmöglich. Die Ausnahmetatbestände sind ausdrücklich ausgeschlossen.",
  demo (intent (base "V2171-behebbare-unmoeglichkeit-und-bedingter-wille"))
    "Das Hindernis kann behoben werden. Die Verfügung erfasst genau den Fall der späteren Möglichkeit.",
  demo (let f := intent (base "V2171-verbot-trotz-behebbarkeit")
    { f with prohibition := some ⟨f.key, tick 12, .prohibited "Fallbezogen geprüfte Verbotsnorm Z7" .yes⟩ })
    "Die Behebbarkeit schützt vor der Unmöglichkeitsfolge. Beim Erbfall gilt zusätzlich ein eigenständig geprüftes gesetzliches Verbot für diese Leistung.",
  demo (let f := intent (base "V2171-verbot-erst-nach-erbfall-beurteilt")
    { f with prohibition := some ⟨f.key, tick 13, .prohibited "Fallbezogen geprüfte Verbotsnorm Z7" .yes⟩ })
    "Das Verbot ist erst für einen späteren Zeitpunkt beurteilt. Der Befund zum Erbfall bleibt offen.",
  demo (let f := intent (base "V2171-eine-verbotsnorm-greift-nicht")
    { f with prohibition := some ⟨f.key, tick 12, .prohibited "Untersuchte Verbotsnorm Z8" .no⟩ })
    "Eine einzelne denkbare Verbotsnorm ist ausgeschlossen. Die Prüfung weiterer Verbote zum Erbfall steht noch aus.",
  demo (withTerm (base "V2171-freigabe-vor-anfangstermin") 19)
    "Das Hindernis fällt vor dem konkret bestimmten Anfangstermin weg.",
  demo (withTerm (base "V2171-freigabe-nach-anfangstermin") 22)
    "Das Hindernis wird erst nach dem konkret bestimmten Anfangstermin vollständig beseitigt.",
  demo (withTerm (base "V2171-gleiche-zeitmarke-keine-ordnung") 21)
    "Freigabe und Anfangstermin haben im Aktenmaß dieselbe Zeitmarke. Die strenge Reihenfolge ist offen.",
  demo (conditional (base "V2171-freigabe-vor-anderer-bedingung") (Observed.at (tick 20)))
    "Eine andere aufschiebende Bedingung wird erst nach der festgestellten Behebung erfüllt.",
  demo (conditional (base "V2171-bedingungseintritt-offen") ⟨some (tick 10), .unknown⟩)
    "Die Zeitmarke des möglichen Bedingungseintritts ist vorläufig. Der Eintritt ist noch nicht belegt.",
  demo (mix (base "V2172-vermengung-durch-anderen-miteigentum" .no))
    "Bei einer untrennbaren Vermengung durch eine andere Person erwirbt die Erblasserin nach §§ 947 und 948 Miteigentum. Die Klausel erfasst nach der Zweifelsregel diese Position.",
  demo (mix (base "V2172-eigene-vermengung" .no) testator)
    "Die Erblasserin handelt selbst. Die festgestellte Unmöglichkeitsfiktion bleibt von der Zuordnung der Miteigentumsvariante getrennt.",
  demo (withRemoval (base "V2172-wegnahmerecht-bei-verbindung" .no))
    "Die Maschine wird wesentlicher Bestandteil des anderen Grundstücks. Der Erblasserin steht ein genau zugeordnetes Recht zur Wegnahme zu.",
  demo (withRemoval (base "V2172-wegnahmerecht-fehlt" .no) .no)
    "Eine qualifizierte Verbindung ist belegt. Ein Recht zur Wegnahme gerade dieser Sache ist ausgeschlossen.",
  demo (processed (base "V2172-umbildung-durch-anderen-wertersatz" .no))
    "Die Umbildung durch einen anderen führt zum Erwerb nach § 950. Der Wertersatzanspruch ist derselben Umbildung zugeordnet.",
  demo (processed (base "V2172-umbildung-anspruch-aus-anderem-ereignis" .no) "Früherer Schaden F4")
    "Der Eigentumserwerb des Herstellers ist belegt. Der angegebene Wertersatzanspruch stammt aus einem anderen Ereignis.",
  demo (processed (base "V2172-umbildung-ohne-herstellererwerb" .no) "Umbildung U6" .yes)
    "Der festgestellte erheblich geringere Verarbeitungswert schließt den Eigentumserwerb des Herstellers aus.",
  demo (wrongMaterial (base "V2172-umbildung-fremden-eisens" .no))
    "Die Umbildung betrifft eine andere Ausgangssache. Die Prüfung derselben vermachten Maschine ist offen.",
  demo (incompleteChange (base "V2172-weitere-vorgaenge-nicht-geprueft" .no))
    "Der Hersteller erwirbt aus dem bekannten Vorgang kein Eigentum. Weitere Vorgänge am selben Vermächtnisgegenstand bleiben offen.",
  demo (withTerm (mix (base "V2171-zwei-eigenstaendige-hindernisse")) 19)
    "Eine tatsächliche Unmöglichkeit und eine getrennte Sachveränderung sind belegt. Die vorliegende Freigabe betrifft nur das erste Hindernis."
]

end Examples

def package : Package := ⟨"testamentary-legacy-impossibility", "Unmöglichkeit und Sachveränderung beim Vermächtnis (§§ 2171–2172 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryLegacyImpossibility
