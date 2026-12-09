import GermanLegalLean.Statutes.BGB.TestamentaryLegacyClaimAccrual
import GermanLegalLean.Statutes.BGB.ConditionalActs

namespace GermanLegalLean.BGB.TestamentaryLegacyDeferredRecipient

open InheritanceAcceptance (Observed)
open TestamentaryLegacyAllocation (Legacy ScopeKey)
open TestamentaryLegacyObjectExtent (Interpretation)

abbrev birthSource := "bgb.2178.1.accrual-at-birth-for-recipient-unconceived-at-opening"
abbrev determinationSource := "bgb.2178.1.accrual-at-the-event-that-defines-the-recipient"
abbrev interimSource := "bgb.2179.1.suspensive-condition-rules-between-death-and-deferred-accrual"
abbrev dueSource := "bgb.2181.1.due-at-bearers-death-in-doubt-under-free-discretion"

private def premise (label : String) (evidence : Evidence) (refs : List String) : Guard :=
  .fact label evidence refs

private def missing (label : String) (refs : List String) : Guard := premise label .unknown refs
private def controversial (label : String) (refs : List String) : Guard := premise label .disputed refs

private def report (id subject outcome : String) (refs : List String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id, refs.eraseDups, subject, outcome, g, if g.established then time else none⟩

inductive RecipientRoute where
  | birth | determination
  deriving BEq, Repr

private def RecipientRoute.source : RecipientRoute → String
  | .birth => birthSource
  | .determination => determinationSource

structure DesignatingKey where
  scope : ScopeKey
  selection : String
  route : RecipientRoute
  deriving BEq, Repr

structure Designation where
  key : DesignatingKey
  checkedAt : Tick
  requiresThisRouteAfterOpening : Evidence := .unknown
  fulfillsThePersonalVestingGround : Evidence := .unknown
  deriving Repr

structure Identification where
  key : DesignatingKey
  event : String
  person : String
  occurred : Observed := {}
  qualifiesThisPersonForTheDesignation : Evidence := .unknown
  deriving Repr

structure Facts where
  legacy : Legacy
  subjectMatter : TestamentaryLegacyClaimAccrual.Basis
  designation : Designation
  identified : Option Identification := none
  otherwiseValid : Evidence := .unknown

def Facts.scope (f : Facts) (route : RecipientRoute) : Guard :=
  let refs := [route.source]
  let d := f.designation
  if d.key.scope != f.legacy.scope.key || d.checkedAt != f.legacy.scope.asOf || d.key.selection.isEmpty then
    missing "Personenbestimmung gehört zur konkret geprüften Zuwendung, Verfügung und Bewertungszeit" refs
  else .all [f.legacy.guard refs, f.subjectMatter.qualified f.legacy,
    premise "Sonstige Voraussetzungen der Gültigkeit dieser Zuwendung sind festgestellt" f.otherwiseValid refs,
    .check "Die bezeichnete Art der späteren Personenbestimmung ist geprüft" (d.key.route == route),
    premise (match route with
      | .birth => "Der nach der Zuwendung bedachte Mensch war beim Erbfall noch nicht gezeugt"
      | .determination => "Ein konkret bestimmtes späteres Ereignis soll die Person des Bedachten bestimmen")
      d.requiresThisRouteAfterOpening refs,
    premise "Genau dieser besondere personenbezogene Anfallsgrund ist für den geprüften Ausschnitt maßgeblich"
      d.fulfillsThePersonalVestingGround refs]

def Identification.record (i : Identification) (f : Facts) (route : RecipientRoute) : Guard :=
  let refs := [route.source]
  if i.key != f.designation.key || i.event.isEmpty then
    missing "Geburts- oder Bestimmungsakte gehört zu genau demselben personenbezogenen Anfallsgrund" refs
  else match i.occurred.occurred, i.occurred.time with
    | .yes, some atTime =>
      if i.person.isEmpty then missing "Die durch den belegten Vorgang bedachte Person ist identifiziert" refs
      else if atTime == f.legacy.scope.key.fall then missing "Zeitliche Reihenfolge von Eintritt und Erbfall bei derselben Zeitmarke" refs
      else .all [i.occurred.byTime "Geburt oder Personenbestimmungsereignis ist tatsächlich eingetreten" f.legacy.scope.asOf refs,
        .check "Der maßgebliche Eintritt liegt nach dem Erbfall" (f.legacy.scope.key.fall < atTime),
        premise "Das Ereignis bestimmt genau diese Person als nach der Anordnung berechtigte Person"
          i.qualifiesThisPersonForTheDesignation refs]
    | .no, _ => premise "Geburt oder Bestimmungsereignis ist erfolgt" .no refs
    | .disputed, _ => controversial "Geburt oder bestimmendes Ereignis ist streitig" refs
    | _, _ => missing "Tatsächlicher Eintritt und Zeitpunkt der Geburt oder späteren Personenbestimmung sind festgestellt" refs

def Facts.accrues (f : Facts) (route : RecipientRoute) : Guard := .all [f.scope route,
  match f.identified with
  | some i => i.record f route
  | none => missing "Geburt oder Bestimmungsereignis für diese Zuwendung ist festgestellt" [route.source]]

def Facts.accruedAt (f : Facts) (route : RecipientRoute) : Option Tick :=
  if (f.accrues route).established then f.identified.bind (·.occurred.time) else none

def Facts.pending (f : Facts) (route : RecipientRoute) : Guard :=
  let refs := [route.source]
  .all [f.scope route,
    match f.identified with
    | some i =>
      if i.key != f.designation.key || i.event.isEmpty then missing "Ausstehen desselben personenbezogenen Anfallsgrundes" refs
      else match i.occurred.occurred, i.occurred.time with
      | .no, _ => premise "Die maßgebliche Geburt oder das Bestimmungsereignis steht bis zur Bewertung aus" .yes refs
      | .yes, some _ =>
        let qualifying := f.accrues route
        if qualifying.established then .deny qualifying
        else if qualifying.gaps.any (·.evidence == .disputed) then
          controversial "Ob der aufgezeichnete Vorgang überhaupt zum maßgeblichen Anfall geführt hat, ist streitig" refs
        else missing "Ein aufgezeichneter Vorgang klärt das Ausstehen erst, wenn er tatsächlich den maßgeblichen Anfall auslöst" refs
      | .disputed, _ => controversial "Der Eintritt des personenbezogenen Anfallsgrunds ist streitig" refs
      | _, _ => missing "Geprüftes Ausstehen der Geburt oder des bestimmten Ereignisses ist belegt" refs
    | none => missing "Geprüftes Ausstehen der Geburt oder des bestimmten Ereignisses ist belegt" refs]

def Facts.rules (f : Facts) : List (Branch String) :=
  let subject := f.legacy.scope.subject
  let person := f.identified.map (·.person) |>.getD "offen"
  [report "2178-accrual-at-birth-of-the-later-recipient" subject
     s!"Das Vermächtnis fällt der durch die Geburt bestimmten Person {person} mit der Geburt an."
     [birthSource] (f.accrues .birth) (f.accruedAt .birth),
   report "2178-accrual-at-later-identification-event" subject
     s!"Das Vermächtnis fällt {person} mit dem späteren Ereignis an, das die bedachte Person bestimmt."
     [determinationSource] (f.accrues .determination) (f.accruedAt .determination)]

/-- The selected legal route retains its original source, scope, evaluation and recipient. -/
inductive AccrualBasis where
  | initial (f : TestamentaryLegacyClaimAccrual.Facts) (moment : TestamentaryLegacyClaimAccrual.MomentOfAccrual)
  | personal (f : Facts) (route : RecipientRoute)

def AccrualBasis.inScope (b : AccrualBasis) (l : Legacy) : Bool :=
  let source := match b with | .initial f _ => f.legacy | .personal f _ => f.legacy
  source.scope.key == l.scope.key && source.scope.asOf == l.scope.asOf

def AccrualBasis.person (b : AccrualBasis) : Option String :=
  match b with
  | .initial f _ => some f.recipient.person
  | .personal f _ => f.identified.map (·.person)

def AccrualBasis.time (b : AccrualBasis) : Option Tick :=
  match b with
  | .initial f mode => f.accrualAt mode
  | .personal f route => f.accruedAt route

def AccrualBasis.accrues (b : AccrualBasis) : Guard :=
  match b with
  | .initial f mode => f.accrues mode
  | .personal f route => f.accrues route

private def AccrualBasis.pending (b : AccrualBasis) : Guard :=
  match b with
  | .initial f m => if m == .opening then .bottom else f.notYetAccruedOnDeferral
  | .personal f route => f.pending route

namespace Interim

structure Facts where
  legacy : Legacy
  accrual : AccrualBasis
  testedAt : Tick

def Facts.applies (f : Facts) : Guard :=
  let refs := [interimSource]
  let fall := f.legacy.scope.key.fall
  if !f.accrual.inScope f.legacy then
    missing "Anfallsgrund und Zwischenprüfung gehören zur identischen Zuwendung und Bewertung" refs
  else .all [f.legacy.guard refs,
    if f.testedAt == fall then missing "Reihenfolge der Zwischenhandlung nach dem Erbfall ist bei gleicher Zeitmarke offen" refs
    else .check "Die geprüfte Handlung liegt nach dem Erbfall bis zur Bewertung"
      (fall < f.testedAt && f.testedAt ≤ f.legacy.scope.asOf),
    match f.accrual.time with
    | some endAt =>
      if endAt == fall then .bottom
      else if f.testedAt == endAt then missing "Reihenfolge zwischen Zwischenhandlung und Anfall bei gleicher Zeitmarke" refs
      else .all [f.accrual.accrues, .check "Die Zwischenhandlung liegt vor dem späteren Anfall" (f.testedAt < endAt)]
    | none => f.accrual.pending]

structure HarmReview where
  scope : ScopeKey
  event : String
  actor : String
  harm : ConditionalActs.Harm
  otherPartyAtEvent : Evidence := .unknown
  deriving Repr

def Facts.harmClaim (f : Facts) (d : HarmReview) : Guard :=
  let refs := [interimSource, ConditionalActs.harmSuspensiveSource]
  if d.scope != f.legacy.scope.key || d.event.isEmpty || d.actor.isEmpty || d.harm.time != f.testedAt then
    missing "Beeinträchtigung betrifft dieselbe Zuwendung und genau die geprüfte Zwischenhandlung" refs
  else match f.accrual.time, f.accrual.person with
    | some accrualAt, some claimant =>
      if claimant.isEmpty || claimant != d.harm.claimant then
        missing "Die Anspruchsperson ist gerade die bei Anfall identifizierte bedachte Person" refs
      else
        let context : ConditionalActs.Facts := {
          act := f.legacy.scope.key.clause, effect := f.legacy.scope.benefit,
          madeAt := f.legacy.scope.key.fall, asOf := f.legacy.scope.asOf, direction := .suspensive }
        let ground : ConditionalActs.Ground := ⟨"legacy-accrual", refs, some accrualAt, f.accrual.accrues⟩
        .all [f.applies, premise "Die handelnde Person ist in dieser Zwischenzeit im Vermächtnisverhältnis der andere Teil"
          d.otherPartyAtEvent refs,
          (ConditionalActs.harmRule context ground d.harm).guard]
    | _, _ => .all [f.applies, missing "Ein späterer Anfall für gerade die betroffene Person ist für den Anspruch nach § 160 belegt" refs]

structure InterferenceReview where
  scope : ScopeKey
  trigger : String
  intervention : ConditionalActs.Interference
  correspondingApplicationToThisCondition : Evidence := .unknown
  deriving Repr

def Facts.interference (f : Facts) (r : InterferenceReview) : Guard :=
  let cite := if r.intervention.kind == .prevention then ConditionalActs.preventedSource else ConditionalActs.procuredSource
  let refs := [interimSource, cite]
  if r.scope != f.legacy.scope.key || r.intervention.time != f.testedAt then
    missing "Einwirkung gehört zur späteren Bedingung dieser Zuwendung und derselben Zwischenhandlung" refs
  else match f.accrual with
    | .initial initial .condition =>
      match initial.starting.timing with
      | .trigger trigger =>
        if trigger.id != r.trigger then missing "Einwirkung ist auf genau den rechtlich maßgeblichen Bedingungseintritt bezogen" refs
        else match trigger.kind with
          | .initialTerm => missing "Entsprechende Prüfung nach § 162 ist auf eine Bedingung zu beziehen" refs
          | .suspensiveCondition =>
            let actual := trigger.event
            let condition : ConditionalActs.Facts := {
              act := trigger.id, effect := f.legacy.scope.benefit, madeAt := f.legacy.scope.key.fall,
              asOf := f.legacy.scope.asOf, otherwiseMade := .yes, agreedAtMaking := trigger.legallyAppliesToThisGift,
              actualOccurrenceByAssessment := actual.occurred,
              actualAt := if actual.occurred == .yes then actual.time else none,
              interference := some r.intervention }
            .all [f.applies,
              premise "Die entsprechende Anwendung auf diese aufschiebende Bedingung ist rechtlich beurteilt"
                r.correspondingApplicationToThisCondition refs,
              if r.intervention.kind == .prevention then condition.deemedEntry else condition.deemedNonEntry]
      | _ => missing "Einwirkung auf die konkrete aufschiebende Bedingung der Zuwendung" refs
    | _ => missing "Für eine andere Art des späteren Anfalls ist die entsprechende Anwendung von § 162 gesondert zu prüfen" refs

def Facts.rules (f : Facts) (harm : Option HarmReview := none) (effect : Option InterferenceReview := none)
    : List (Branch String) :=
  let subject := f.legacy.scope.subject
  [report "2179-rules-of-suspensively-conditioned-performance-apply-in-interim" subject
     "Für die geprüfte Zwischenzeit gelten die Vorschriften für eine unter aufschiebender Bedingung geschuldete Leistung."
     [interimSource] f.applies (some f.testedAt)] ++
  (harm.toList.map fun h => report "2179-160-fault-based-impairment-after-accrual" subject
     "Der spätere Anfall und die belegte schuldhafte Beeinträchtigung während der Zwischenzeit tragen die entsprechende Schadensersatzgrundlage."
     [interimSource, ConditionalActs.harmSuspensiveSource] (f.harmClaim h) f.accrual.time) ++
  (effect.toList.map fun e =>
    let preventing := e.intervention.kind == .prevention
    let cite := if preventing then ConditionalActs.preventedSource else ConditionalActs.procuredSource
    let outcome := if preventing then
        "Die verhinderte Bedingung gilt nach der entsprechenden Prüfung als eingetreten."
      else "Der herbeigeführte Bedingungseintritt gilt nach der entsprechenden Prüfung als nicht erfolgt."
    report "2179-162-corresponding-conditioned-event-fiction" subject outcome [interimSource, cite]
      (f.interference e) (if preventing then e.intervention.attributedAt else f.accrual.time))

end Interim

namespace Due

structure TimeDirection where
  key : ScopeKey
  bearer : String
  checkedAt : Tick
  freeDiscretionOverPerformanceDate : Evidence := .unknown
  interpretation : Interpretation := .unknown
  noEarlierBindingPerformanceDate : Evidence := .unknown
  deriving Repr

structure BearerDeath where
  key : ScopeKey
  bearer : String
  occurred : Observed := {}
  remainedTheRelevantBurdenedPersonWhenDying : Evidence := .unknown
  deriving Repr

structure Facts where
  legacy : Legacy
  accrual : AccrualBasis
  direction : TimeDirection
  death : Option BearerDeath := none

def TimeDirection.deathDefault (d : TimeDirection) (l : Legacy) : Guard :=
  let refs := [dueSource]
  if d.key != l.scope.key || d.checkedAt != l.scope.asOf || d.bearer.isEmpty then
    missing "Auslegung betrifft dieselbe Anordnung, die Person des Beschwerten und den Fallstand" refs
  else .all [premise "Die Zeit der Erfüllung wurde gerade diesem Beschwerten zu freiem Belieben überlassen"
      d.freeDiscretionOverPerformanceDate refs,
    premise "Kein wirksam bestimmter früherer Fälligkeitszeitpunkt liegt vor" d.noEarlierBindingPerformanceDate refs,
    match d.interpretation with
    | .statutoryDoubt => premise "Nach Einzelfallauslegung verbleibt von der Zweifelsregel erfasster Zweifel" .yes refs
    | .sameOutcome => premise "Die ausgelegte Anordnung setzt ebenfalls den Tod des Beschwerten als Zeitpunkt fest" .yes refs
    | .differentOutcome => premise "Die ausgelegte Anordnung sieht für diese Leistung Fälligkeit durch den Tod vor" .no refs
    | .unknown => missing "Auslegung der Fälligkeitsanordnung ist abgeschlossen" refs
    | .disputed => controversial "Auslegung der Fälligkeitsanordnung ist streitig" refs]

def BearerDeath.dated (d : BearerDeath) (l : Legacy) (direction : TimeDirection) : Guard :=
  let refs := [dueSource]
  if d.key != l.scope.key || d.bearer != direction.bearer then
    missing "Todesbeleg gehört zur genau bezeichneten Person des Beschwerten und zu dieser Leistung" refs
  else .all [premise "Die verstorbene Person war für diese Leistung beim beobachteten Tod rechtlich maßgeblicher Beschwerter"
      d.remainedTheRelevantBurdenedPersonWhenDying refs,
    d.occurred.byTime "Der konkret Beschwerte ist nachweislich gestorben" l.scope.asOf refs]

def Facts.dueAtDeath (f : Facts) : Guard :=
  let refs := [dueSource]
  if !f.accrual.inScope f.legacy then missing "Anfallsakte betrifft dieselbe zu erfüllende Zuwendung" refs
  else .all [f.legacy.guard refs, f.direction.deathDefault f.legacy, f.accrual.accrues,
    match f.death with
    | some d => .all [d.dated f.legacy f.direction,
        match f.accrual.time, d.occurred.time with
        | some vested, some death => if vested < death then .top
          else missing "Der Anfall ist vor dem Tod des Beschwerten belegt. Andere Reihenfolgen sind gesondert zu prüfen." refs
        | _, _ => missing "Anfall und Tod des Beschwerten sind für diese Fälligkeitsprüfung geordnet" refs]
    | none => missing "Tatsächlicher Tod des konkret Beschwerten ist belegt" refs]

def Facts.dueAt (f : Facts) : Option Tick :=
  if f.dueAtDeath.established then f.death.bind (·.occurred.time) else none

def Facts.rule (f : Facts) : Branch String :=
  report "2181-performance-due-at-the-bearers-death" f.legacy.scope.subject
    "Die vermachte Leistung wird nach dem geprüften Fälligkeitsbefund mit dem Tod des konkret Beschwerten fällig."
    [dueSource] f.dueAtDeath f.dueAt

end Due

namespace Examples

open TestamentaryLegacyClaimsAndSubstitution.Examples (legacy)
open TestamentaryLegacyClaimAccrual (RecipientStatus TimingReview)
open TestamentaryDesignations.Timing (Trigger)

private def byPerson (id : String) (route : RecipientRoute) (observed : Observed) : Facts :=
  let l := legacy id "Inventar der Werkstatt"
  let key : DesignatingKey := ⟨l.scope.key, "Personenbestimmung S9", route⟩
  ⟨l, .direct .yes, ⟨key, l.scope.asOf, .yes, .yes⟩,
    some ⟨key, "Ereignis I8", "Pia", observed, .yes⟩, .yes⟩

private def byCondition (id : String) (observed : Observed) : TestamentaryLegacyClaimAccrual.Facts :=
  let l := legacy id "Übereignung der Werkstattmaschine"
  let s := l.scope
  let e : Trigger := ⟨"Ergebnis des Verfahrens K6", s.key.will, s.key.clause, .suspensiveCondition, observed, .yes, .unknown⟩
  ⟨l, .direct .yes, ⟨s.key, "Pia", s.asOf, .determinedAtOpening .yes⟩,
    ⟨s.key, s.asOf, .trigger e, .yes⟩, .yes, none⟩

private def interim (f : Facts) (atTime : Tick) : Interim.Facts :=
  ⟨f.legacy, .personal f f.designation.key.route, atTime⟩

private def harm (f : Interim.Facts) (fault : Evidence := .yes) : Interim.HarmReview :=
  ⟨f.legacy.scope.key, "Beeinträchtigung H8", "Jan", ⟨"Pia", f.testedAt, .yes, .yes, .yes, fault⟩, .yes⟩

private def conditionIntervention (f : Interim.Facts)
    (kind : ConditionalActs.InterferenceKind) (goodFaith : Evidence := .yes) : Interim.InterferenceReview :=
  ⟨f.legacy.scope.key, "Ergebnis des Verfahrens K6",
    ⟨kind, f.testedAt, .yes, goodFaith, .yes, if kind == .prevention then some 44 else none⟩, .yes⟩

private def due (f : Facts) (atTime : Tick := 48) : Due.Facts :=
  let key := f.legacy.scope.key
  ⟨f.legacy, .personal f f.designation.key.route, ⟨key, "Jan", f.legacy.scope.asOf, .yes, .statutoryDoubt, .yes⟩,
    some ⟨key, "Jan", Observed.at atTime, .yes⟩⟩

private def openGuard (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (openGuard g) :=
  inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem birth_and_identification_cause_distinct_post_opening_dates :
    let birth := byPerson "1" .birth (Observed.at 45)
    let event := byPerson "2" .determination (Observed.at 47)
    let unresolved := byPerson "3" .birth {}
    let early := byPerson "4" .determination (Observed.at 28)
    birth.accruedAt .birth = some 45 ∧ (birth.accrues .determination).established false = true ∧
    event.accruedAt .determination = some 47 ∧ openGuard (unresolved.accrues .birth) ∧
    (early.accrues .determination).established false = true := by decide

theorem interim_effects_require_the_actual_interval_and_the_harm_requires_vesting :
    let vested := byPerson "5" .birth (Observed.at 45)
    let during := interim vested 38
    let later := interim vested 48
    let pending := interim (byPerson "6" .birth .absent) 38
    let c := byCondition "7" (Observed.at 41)
    let conditioned : Interim.Facts := ⟨c.legacy, .initial c .condition, 38⟩
    during.applies.established = true ∧ later.applies.established false = true ∧
    (during.harmClaim (harm during)).established = true ∧
    (during.harmClaim (harm during .no)).established false = true ∧
    pending.applies.established = true ∧ (pending.harmClaim (harm pending)).established false = false ∧
    (pending.harmClaim (harm pending)).established = false ∧ conditioned.applies.established = true := by decide

theorem a_condition_interference_does_not_change_the_recorded_actual_event :
    let pending := byCondition "11" .absent
    let actual := byCondition "12" (Observed.at 44)
    let preventing : Interim.Facts := ⟨pending.legacy, .initial pending .condition, 38⟩
    let procuring : Interim.Facts := ⟨actual.legacy, .initial actual .condition, 38⟩
    (preventing.interference (conditionIntervention preventing .prevention)).established = true ∧
    (pending.accrues .condition).established false = true ∧
    (procuring.interference (conditionIntervention procuring .procurement)).established = true ∧
    (procuring.interference (conditionIntervention procuring .procurement .no)).established false = true := by decide

theorem a_recorded_nonqualifying_event_does_not_close_the_interim_window :
    let f := byPerson "13" .determination (Observed.at 43)
    let nonqualifying := { f with identified := f.identified.map fun (i : Identification) =>
      { i with qualifiesThisPersonForTheDesignation := .no } }
    let window := interim nonqualifying 38
    (f.pending .determination).established false = true ∧
    (nonqualifying.accrues .determination).established false = true ∧
    openGuard (nonqualifying.pending .determination) ∧ openGuard window.applies := by decide

theorem due_date_uses_the_bearer_death_and_requires_discretion_for_this_performance :
    let matured := byPerson "8" .determination (Observed.at 41)
    let regular := due matured
    let notDiscretionary := { regular with direction := { regular.direction with freeDiscretionOverPerformanceDate := .no } }
    let different := { regular with death := regular.death.map fun (d : Due.BearerDeath) => {d with bearer := "Mika"} }
    let unexplained := { regular with direction := {regular.direction with interpretation := .unknown} }
    regular.dueAt = some 48 ∧ notDiscretionary.dueAtDeath.established false = true ∧
    openGuard different.dueAtDeath ∧ openGuard unexplained.dueAtDeath ∧
    openGuard (due matured 37).dueAtDeath := by decide

private def demo (l : Legacy) (findings : List (Branch String)) (description : String) : PackageCase :=
  ⟨l.scope.key.caseId, description, findings, some l.scope.asOf, [], []⟩

def cases : List PackageCase := [
  (let f := byPerson "V2178-beim-erbfall-ungezeugt-spaetere-geburt" .birth (Observed.at 45)
   demo f.legacy f.rules "Der Bedachte war beim Erbfall noch nicht gezeugt. Die spätere Geburt und die Zuordnung zur Anordnung sind belegt."),
  (let f := byPerson "V2178-bestimmung-durch-spaeteres-ereignis" .determination (Observed.at 47)
   demo f.legacy f.rules "Das festgestellte spätere Ereignis bestimmt Pia als die durch die Verfügung bedachte Person."),
  (let f := byPerson "V2178-bestimmungsereignis-vor-erbfall" .determination (Observed.at 28)
   demo f.legacy f.rules "Das genannte Ereignis lag vor dem Erbfall. Es trägt den besonderen späteren Anfall nicht."),
  (let f := byPerson "V2178-geburt-noch-ungeklaert" .birth {}
   demo f.legacy f.rules "Der besondere personenbezogene Anfallsgrund ist eingeordnet. Ein Geburtsnachweis fehlt."),
  (let f := byPerson "V2179-beobachtetes-ereignis-ohne-bestimmung" .determination (Observed.at 43)
   let wrong := { f with identified := f.identified.map fun (i : Identification) =>
     { i with qualifiesThisPersonForTheDesignation := .no } }
   let window := interim wrong 38
   demo wrong.legacy (wrong.rules ++ window.rules)
     "Ein Vorgang ist eingetreten. Er bestimmt die bedachte Person nach der Verfügung nachweislich nicht. Der maßgebliche Anfall und die Zwischenzeit bleiben offen."),
  (let l := byPerson "V2179-beeintraechtigung-waehrend-schwebezeit" .birth (Observed.at 45)
   let f := interim l 38
   demo f.legacy (f.rules (some (harm f))) "Eine schuldhafte Beeinträchtigung liegt nach dem Erbfall und vor der Geburt. Der späteren bedachten Person wird dadurch ein Recht beeinträchtigt."),
  (let l := byPerson "V2179-handlung-erst-nach-anfall" .birth (Observed.at 45)
   let f := interim l 48
   demo f.legacy (f.rules (some (harm f))) "Die Handlung liegt erst nach dem tatsächlichen Anfall. Die Zwischenzeitvorschrift trägt diesen Fall nicht."),
  (let l := byPerson "V2179-geburt-steht-aus" .birth .absent
   let f := interim l 38
   demo f.legacy (f.rules (some (harm f))) "Die Anfangsphase ist belegt. Ein Anspruch nach § 160 bleibt bis zu einem späteren Anfall offen."),
  (let l := byCondition "V2179-zwischenzeit-bei-spaeterer-bedingung" (Observed.at 41)
   let f : Interim.Facts := ⟨l.legacy, .initial l .condition, 38⟩
   demo f.legacy f.rules "Zwischen Erbfall und dem erst späteren Eintritt der Bedingung gilt der Schutz der Schwebezeit."),
  (let l := byCondition "V2179-treuwidrig-verhinderter-bedingungseintritt" .absent
   let f : Interim.Facts := ⟨l.legacy, .initial l .condition, 38⟩
   demo f.legacy (f.rules none (some (conditionIntervention f .prevention)))
     "Die Bedingung tritt tatsächlich nicht ein. Der konkret zugeordnete Eingriff war treuwidrig und für die Verhinderung ursächlich."),
  (let l := byCondition "V2179-treuwidrig-herbeigefuehrter-bedingungseintritt" (Observed.at 44)
   let f : Interim.Facts := ⟨l.legacy, .initial l .condition, 38⟩
   demo f.legacy (f.rules none (some (conditionIntervention f .procurement)))
     "Die Bedingung tritt tatsächlich ein. Der zuvor zu ihrem Eintritt führende Eingriff ist treuwidrig."),
  (let l := byPerson "V2181-faelligkeit-beim-tod-des-beschwerten" .determination (Observed.at 41)
   let f := due l
   demo f.legacy [f.rule] "Anfall bei t=41, freies Belieben des Beschwerten und dessen Tod bei t=48 sind für denselben Anspruch festgestellt."),
  (let l := byPerson "V2181-anderer-wille-zur-faelligkeit" .determination (Observed.at 41)
   let f := due l
   let amended := { f with direction := { f.direction with interpretation := .differentOutcome } }
   demo f.legacy [amended.rule] "Der festgestellte Erblasserwille bestimmt die Fälligkeit für einen anderen Zeitpunkt."),
  (let l := byPerson "V2181-tod-vor-anfall" .determination (Observed.at 41)
   let f := due l 37
   demo f.legacy [f.rule] "Der Beschwerte stirbt vor dem späteren Anfall. Die Fälligkeit in dieser Reihenfolge bleibt gesondert zu prüfen.")
]

end Examples

def package : Package := ⟨"testamentary-legacy-deferred-recipient",
  "Spätere Personenbestimmung, Zwischenzeit und Fälligkeit des Vermächtnisses (§§ 2178, 2179 und 2181 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryLegacyDeferredRecipient
