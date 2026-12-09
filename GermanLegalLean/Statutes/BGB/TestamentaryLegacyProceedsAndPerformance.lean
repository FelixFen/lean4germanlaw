import GermanLegalLean.Statutes.BGB.TestamentaryLegacyDeferredRecipient
import GermanLegalLean.Statutes.BGB.OwnershipExpenseClaims
import GermanLegalLean.Statutes.BGB.TestamentaryLegacyObjectExtent

namespace GermanLegalLean.BGB.TestamentaryLegacyProceedsAndPerformance

open InheritanceAcceptance (Observed)
open TestamentaryLegacyAllocation (Legacy ScopeKey)
open TestamentaryLegacyDeferredRecipient
open TestamentaryLegacyObjectExtent (Item ObjectKind)
open TestamentaryLegacyProcurement (observedThrough)
open AvoidanceGrounds (Moment Observation)

abbrev fruitSource := "bgb.2184.1.collected-fruits-since-legacy-accrual"
abbrev proceedsSource := "bgb.2184.1.other-proceeds-obtained-under-the-bequeathed-right"
abbrev useSource := "bgb.2184.2.no-compensation-for-other-benefits-of-use"
abbrev expenseSource := "bgb.2185.1.expenses-on-the-specific-estate-thing-after-opening"
abbrev burdenSource := "bgb.2185.1.payments-to-meet-the-things-burdens-after-opening"
abbrev sublegacySource := "bgb.2186.1.sublegacy-due-only-when-the-primary-legatee-can-demand-performance"
abbrev chargeSource := "bgb.2186.1.charge-due-only-when-the-primary-legatee-can-demand-performance"

private def premise (label : String) (evidence : Evidence) (refs : List String) : Guard :=
  .fact label evidence refs

private def missing (label : String) (refs : List String) : Guard := premise label .unknown refs
private def controversial (label : String) (refs : List String) : Guard := premise label .disputed refs

private def report (id subject outcome : String) (refs : List String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id, refs.eraseDups, subject, outcome, g, if g.established then time else none⟩

structure LegacyKey where
  scope : ScopeKey
  beneficiary : String
  bearer : String
  deriving BEq, Repr

structure Specific where
  item : Item
  beneficiary : String
  bearer : String
  specificSubjectAssigned : Evidence := .unknown
  burden : Option TestamentaryLegacyAllocation.Burden.Facts := none
  deriving Repr

def Specific.key (f : Specific) : LegacyKey := ⟨f.item.s.key, f.beneficiary, f.bearer⟩

def Specific.scope (f : Specific) (refs : List String) : Guard := .all [f.item.estateItem refs,
  .check "Der konkret Beschwerte und der konkret Bedachte sind bezeichnet und unterschieden"
    (!f.beneficiary.isEmpty && !f.bearer.isEmpty && f.beneficiary != f.bearer),
  premise "Ein bestimmter Gegenstand ist im geprüften Ausschnitt zugewendet" f.specificSubjectAssigned refs,
  match f.burden with
  | some b => if b.legacy.scope.key == f.key.scope && b.legacy.scope.asOf == f.item.s.asOf && b.holder == f.bearer then
      b.burdened
    else missing "Beschwerter gehört zur selben Zuwendung und zur maßgeblichen Bewertung" refs
  | none => missing "Person des konkret Beschwerten ist rechtlich bestimmt" refs]

namespace Proceeds

structure Collection where
  key : LegacyKey
  origin : String
  event : String
  acquired : String
  recordedAsHeldBy : String
  occurred : Observed := {}
  legalCollectionOnBehalfOfBearer : Evidence := .unknown
  atOrAfterAccrualWhenSameMark : Evidence := .unknown
  deriving Repr

structure YieldReview where
  key : LegacyKey
  reviewedAt : Tick
  facts : Objects.YieldFacts
  deriving Repr

private def YieldReview.ownerKind (y : YieldReview) (f : Specific) (refs : List String) : Guard :=
  let direction := match f.item.kind, y.facts.originKind with
    | .land, .thing | .movableThing, .thing | .rightsPosition, .right => .yes
    | .animal e, .thing => e
    | .unknown, _ | _, .unknown => .unknown
    | .disputed, _ | _, .disputed => .disputed
    | _, _ => .disputed
  premise "Rechtsart der Ertragsgrundlage stimmt mit dem konkret vermachten Gegenstand überein" direction refs

private def YieldReview.scoped (y : YieldReview) (f : Specific) (refs : List String) (test : Guard) : Guard :=
  if y.key != f.key || y.reviewedAt != f.item.s.asOf || y.facts.origin != f.item.id || y.facts.yieldItem.isEmpty then
    missing "Einordnung der Frucht oder Nutzung betrifft genau den vermachten Gegenstand" refs
  else if f.item.classified != .yes then premise "Rechtsart des Ausgangsgegenstands ist festgestellt" f.item.classified refs
  else
    let kind := y.ownerKind f refs
    if kind.established then .all [kind, test] else kind

def YieldReview.fruit (y : YieldReview) (f : Specific) : Guard :=
  y.scoped f [fruitSource] (.any ((Objects.yieldRules y.facts).filterMap fun branch =>
    match branch.outcome with | .fruit => some branch.guard | _ => none))

def YieldReview.otherUse (y : YieldReview) (f : Specific) : Guard :=
  y.scoped f [useSource] (.all [.deny (y.fruit f),
    .any ((Objects.yieldRules y.facts).filterMap fun branch =>
      if branch.id == "use-provides-benefit" then some branch.guard else none)])

structure Facts where
  subject : Specific
  accrual : AccrualBasis

private def Facts.qualifiedAccrual (f : Facts) (refs : List String) : Guard :=
  if f.accrual.inScope f.subject.item.legacy && f.accrual.person == some f.subject.beneficiary then
    f.accrual.accrues
  else missing "Festgestellter Anfall betrifft denselben Gegenstand und denselben Bedachten" refs

private def Collection.qualifies (p : Collection) (f : Specific) (refs : List String) : Guard :=
  if p.key != f.key || p.origin != f.item.id || p.event.isEmpty || p.acquired.isEmpty || p.recordedAsHeldBy != f.bearer then
    missing "Vorgang und rechtlich zugeordneter Empfänger betreffen genau die vermachte Position" refs
  else .all [observedThrough p.occurred "Der konkrete Erlangensvorgang ist belegt" f.item.s.asOf refs,
    premise "Gerade der Beschwerte hat den Gegenstand wirtschaftlich oder rechtlich erlangt"
      p.legalCollectionOnBehalfOfBearer refs]

def Facts.fruitToReturn (f : Facts) (y : YieldReview) (p : Collection) : Guard :=
  let refs := [fruitSource]
  if p.origin != y.facts.origin || p.key != y.key || p.acquired != y.facts.yieldItem then
    missing "Gezogene Frucht und der konkret belegte Erwerbsvorgang sind einander zugeordnet" refs
  else .all [f.subject.scope refs, f.qualifiedAccrual refs, y.fruit f.subject, p.qualifies f.subject refs,
    match p.occurred.occurred, p.occurred.time, f.accrual.time with
    | .yes, some collected, some vested =>
      if collected == vested then premise "Bei gleicher Zeitmarke ist die Frucht dem Zeitraum seit dem Anfall zugeordnet"
        p.atOrAfterAccrualWhenSameMark refs
      else .check "Frucht ist nach dem maßgeblichen Anfall gezogen" (vested < collected)
    | _, _, _ => missing "Zeitpunkt des Ziehens der Frucht ist zum konkreten Anfall in Beziehung gesetzt" refs]

structure RightGain where
  record : Collection
  fromThisBequeathedRight : Evidence := .unknown
  belongsToStatutoryTimeAndScope : Evidence := .unknown
  deriving Repr

def Facts.otherGainToReturn (f : Facts) (p : RightGain) : Guard :=
  let refs := [proceedsSource]
  .all [f.subject.scope refs, f.qualifiedAccrual refs, p.record.qualifies f.subject refs,
    (match f.subject.item.kind with
     | .rightsPosition => .top
     | .unknown => missing "Vermachte Grundlage des Erlangten ist als Recht festgestellt" refs
     | .disputed => controversial "Rechtsart der vermachten Grundlage des Erlangten ist streitig" refs
     | _ => .bottom),
    premise "Das konkret Erlangte beruht gerade auf dem vermachten Recht" p.fromThisBequeathedRight refs,
    premise "Das Erlangte ist der für dieses vermachte Recht maßgeblichen zeitlichen und sachlichen Reichweite zugeordnet"
      p.belongsToStatutoryTimeAndScope refs]

def Facts.noCompensationForUse (f : Facts) (y : YieldReview) : Guard :=
  .all [f.subject.scope [useSource], f.qualifiedAccrual [useSource], y.otherUse f.subject]

def Facts.fruitRule (f : Facts) (y : YieldReview) (p : Collection) : Branch String :=
  report "2184-return-the-fruit-collected-after-accrual" f.subject.item.s.subject
    s!"Der Beschwerte muss die seit dem Anfall gezogene Frucht {y.facts.yieldItem} herausgeben."
    [fruitSource] (f.fruitToReturn y p) p.occurred.time

def Facts.otherGainRule (f : Facts) (p : RightGain) : Branch String :=
  report "2184-return-other-proceeds-of-the-bequeathed-right" f.subject.item.s.subject
    s!"Der Beschwerte muss das aufgrund des vermachten Rechts Erlangte ({p.record.acquired}) herausgeben."
    [proceedsSource] (f.otherGainToReturn p) p.record.occurred.time

def Facts.otherUseRule (f : Facts) (y : YieldReview) : Branch String :=
  report "2184-no-compensation-for-other-benefits-of-use" f.subject.item.s.subject
    "Der Beschwerte schuldet nach dieser Norm keinen Ersatz für die konkret belegte sonstige Nutzung."
    [useSource, Objects.benefitsSource] (f.noCompensationForUse y) (some f.subject.item.s.asOf)

end Proceeds

namespace Expenses

structure Review where
  key : LegacyKey
  correspondingRoles : OwnershipExpenseClaims.Context
  dossier : OwnershipExpenseClaims.Dossier
  sameExpenseAndRolesLegallyEstablished : Evidence := .unknown
  procedure : Option OwnershipExpenseClaims.Procedure := none
  deriving Repr

private def Review.source (r : Review) : String :=
  match r.dossier.expense.kind with | .burden .. => burdenSource | _ => expenseSource

private def Review.positionMatched (r : Review) (f : Specific) : Bool :=
  let c := r.correspondingRoles
  let e := r.dossier.expense
  r.key == f.key && c.thing.id == f.item.id && c.claimant == f.bearer && c.owner == f.beneficiary &&
    e.historical.thing.id == f.item.id && e.historical.possessor == f.bearer &&
    c.asOf.tick? == some f.item.s.asOf && !e.incurred.id.isEmpty

private def Review.propertyKind (r : Review) (f : Specific) (refs : List String) : Guard :=
  let contextKind := r.correspondingRoles.thing.kind
  let historyKind := r.dossier.expense.historical.thing.kind
  let agrees := match f.item.kind, contextKind with
    | .land, .land | .movableThing, .movable => .yes
    | .animal e, .movable => e
    | .unknown, _ | _, .unknown => .unknown
    | .disputed, _ | _, .disputed => .disputed
    | _, _ => .disputed
  if historyKind == .unknown then missing "Rechtsart der Sache zum Zeitpunkt der Ausgabe ist festgestellt" refs
  else if historyKind != contextKind then controversial "Rechtsart der Nachlasssache und der Sache in der Ausgabenakte weichen voneinander ab" refs
  else premise "Rechtsart derselben Sache ist im entsprechend geprüften Zeitraum beider Akten gleich" agrees refs

def Review.duringScope (r : Review) (f : Specific) : Guard :=
  let refs := [r.source]
  if !r.positionMatched f then missing "Ausgabe und entsprechende Besitzer- und Eigentümerrollen gehören zur vermachten Nachlasssache" refs
  else .all [f.scope refs, f.item.thing refs, r.propertyKind f refs,
    premise "Ausgabe betrifft diese Sache. Die Beteiligten sind für den Verweis in ihre rechtlich festgestellten entsprechenden Rollen eingeordnet"
      r.sameExpenseAndRolesLegallyEstablished refs,
    (match r.dossier.expense.kind with
     | .burden name recognized =>
       .all [.check "Bestimmte zu bestreitende Last der Sache ist bezeichnet" !name.isEmpty,
          premise "Genau diese Ausgabe diente der Bestreitung der bezeichneten Last"
            recognized refs]
     | _ => .top),
    match r.dossier.expense.incurred.event with
    | .occurred moment =>
      match moment.tick? with
      | some atTime => if atTime == f.key.scope.fall then missing "Erbfall und Ausgabe haben dieselbe Zeitmarke, ihre Reihenfolge ist offen" refs
        else .check "Die Ausgabe ist nach dem Erbfall gemacht" (f.key.scope.fall < atTime)
      | none => missing "Die konkrete Ausgabe ist datiert" refs
    | .absent => .bottom
    | .unknown => missing "Tatsächliche Ausgabe für die Sache ist belegt" refs
    | .disputed => controversial "Tatsächliche Ausgabe für die Sache ist streitig" refs]

def Review.claims (r : Review) (f : Specific) : List (Branch OwnershipExpenseClaims.ExpenseClaim) :=
  let applies := r.duringScope f
  (OwnershipExpenseClaims.expenseClaims r.correspondingRoles r.dossier).map fun branch =>
    { branch with
      sources := r.source :: branch.sources
      guard := if applies.established then .all [applies, branch.guard] else applies }

def Review.rules (r : Review) (f : Specific) : List (Branch String) :=
  let subject := f.item.s.subject
  let applicable := r.duringScope f
  (r.claims f).map (fun b => report ("2185-" ++ b.id) subject b.outcome.text b.sources b.guard b.eventAt) ++
  (r.procedure.toList.flatMap fun p =>
    (OwnershipExpenseClaims.procedureRules r.correspondingRoles r.dossier p).map fun b =>
      report ("2185-" ++ b.id) subject b.outcome (r.source :: b.sources)
        (if applicable.established then .all [applicable, b.guard] else applicable) b.eventAt)

end Expenses

namespace Performance

inductive BurdenKind where
  | sublegacy | charge
  deriving BEq, Repr

private def BurdenKind.source : BurdenKind → String
  | .sublegacy => sublegacySource
  | .charge => chargeSource

structure SecondaryDuty where
  primary : ScopeKey
  chargeOrLegacy : String
  burdenedLegatee : String
  kind : BurdenKind
  inspectedAt : Tick
  actuallyBurdenedInThisExtent : Evidence := .unknown
  deriving Repr

structure DemandReview where
  key : ScopeKey
  legatee : String
  inspectedAt : Tick
  basis : String
  canDemandThisPrimaryPerformance : Evidence := .unknown
  deriving Repr

inductive DemandBasis where
  | legallyReviewed (r : DemandReview)
  | dueAtBearerDeath (due : Due.Facts) (independentRequirementsToDemand : Evidence)
  | unknown | disputed

structure DemandHistory where
  key : ScopeKey
  legatee : String
  examinedThrough : Tick
  earlierReviews : List DemandReview := []
  earlierEntitlementOtherwiseExcluded : Evidence := .unknown
  deriving Repr

structure Facts where
  primary : Legacy
  legatee : String
  secondary : SecondaryDuty
  demand : DemandBasis
  history : Option DemandHistory := none

def Facts.secondaryScope (f : Facts) (kind : BurdenKind) : Guard :=
  let refs := [kind.source]
  let s := f.secondary
  if s.primary != f.primary.scope.key || s.burdenedLegatee != f.legatee || s.inspectedAt != f.primary.scope.asOf ||
      s.chargeOrLegacy.isEmpty || f.legatee.isEmpty then
    missing "Untervermächtnis oder Auflage und Beschwer sind derselben bedachten Person und Zuwendung zugeordnet" refs
  else .all [f.primary.guard refs,
    .check "Die Art der konkreten Beschwer ist eingeordnet" (s.kind == kind),
    premise "Die bedachte Person ist mit genau diesem Untervermächtnis oder genau dieser Auflage beschwert"
      s.actuallyBurdenedInThisExtent refs]

def Facts.canDemand (f : Facts) : Guard :=
  let refs := [f.secondary.kind.source]
  match f.demand with
  | .legallyReviewed r =>
    if r.key != f.primary.scope.key || r.legatee != f.legatee || r.inspectedAt != f.primary.scope.asOf || r.basis.isEmpty then
      missing "Anspruch auf Erfüllung betrifft genau das eigene Vermächtnis und denselben Fallstand" refs
    else premise s!"{f.legatee} kann die Erfüllung des eigenen Vermächtnisses nach dem bezeichneten Befund ({r.basis}) verlangen"
       r.canDemandThisPrimaryPerformance refs
  | .dueAtBearerDeath d other =>
    if d.legacy.scope.key != f.primary.scope.key || d.legacy.scope.asOf != f.primary.scope.asOf ||
        d.accrual.person != some f.legatee then
      missing "Fälligkeitsakte betrifft genau das eigene Vermächtnis derselben bedachten Person" refs
    else if d.dueAtDeath.established then .all [d.dueAtDeath,
      premise "Die übrigen Voraussetzungen, die eigene Leistung verlangen zu können, sind erfüllt" other refs]
    else missing "Eigenes Erfüllungsverlangen ist nach der maßgeblichen Fälligkeitsregel oder einem anderen Rechtsgrund gegenwärtig möglich" refs
  | .unknown => missing "Gegenwärtige Berechtigung, die Erfüllung des eigenen Vermächtnisses zu verlangen" refs
  | .disputed => controversial "Gegenwärtige Berechtigung zum eigenen Erfüllungsverlangen ist streitig" refs

def DemandHistory.earlierEntitlement (h : DemandHistory) (f : Facts) : Guard :=
  let refs := [f.secondary.kind.source]
  let s := f.primary.scope
  if h.key != s.key || h.legatee != f.legatee || h.examinedThrough != s.asOf then
    missing "Prüfung der früheren Verlangbarkeit betrifft dieselbe Person, Zuwendung und den gesamten Bewertungszeitraum" refs
  else
    let relevant := h.earlierReviews.filter fun r => r.key == s.key && r.legatee == f.legatee &&
      s.key.fall ≤ r.inspectedAt && r.inspectedAt < s.asOf
    let dates := (relevant.map (·.inspectedAt)).eraseDups
    let reviews := dates.map fun time =>
      match relevant.filter (·.inspectedAt == time) with
      | [r] => if r.basis.isEmpty then missing "Rechtlicher Grund der früheren Verlangbarkeit" refs
        else premise s!"Der Bedachte konnte die eigene Leistung bereits bei t={time} aus dem bezeichneten Grund verlangen ({r.basis})"
          r.canDemandThisPrimaryPerformance refs
      | _ => controversial "Mehrere Akten betreffen denselben früheren Stichtag der Verlangbarkeit" refs
    .any (reviews ++ [premise "Ein weiterer früherer Zeitpunkt der eigenen Verlangbarkeit ist zu prüfen"
      (match h.earlierEntitlementOtherwiseExcluded with | .yes => .no | .disputed => .disputed | _ => .unknown) refs])

def Facts.hasEverBeenEntitledToDemand (f : Facts) : Guard := .any [f.canDemand,
  match f.history with
  | some h => h.earlierEntitlement f
  | none => missing "Bisheriger Verlauf der rechtlichen Verlangbarkeit des Hauptvermächtnisses ist geprüft"
      [f.secondary.kind.source]]

def Facts.performanceDeferred (f : Facts) (kind : BurdenKind) : Guard :=
  .all [f.secondaryScope kind, .deny f.hasEverBeenEntitledToDemand]

def Facts.performanceGateCleared (f : Facts) (kind : BurdenKind) : Guard :=
  .all [f.secondaryScope kind, f.hasEverBeenEntitledToDemand]

def Facts.rules (f : Facts) : List (Branch String) :=
  let kind := f.secondary.kind
  let label := if kind == .sublegacy then "Untervermächtnis" else "Auflage"
  let subject := f.primary.scope.subject ++ " · " ++ f.secondary.chargeOrLegacy
  let asOf := some f.primary.scope.asOf
  [report "2186-secondary-performance-still-deferred" subject
     s!"Die Leistungspflicht für {label} ist nach § 2186 noch aufgeschoben."
     [kind.source] (f.performanceDeferred kind) asOf,
   report "2186-no-further-deferment-under-section-2186" subject
     s!"Der Aufschub für {label} nach § 2186 ist beendet. Der Beschwerte war bereits zur eigenen Vermächtnisforderung berechtigt."
     [kind.source] (f.performanceGateCleared kind) asOf]

end Performance

namespace Examples

open TestamentaryDesignations (Evaluation Gift Will)
open TestamentaryDesignations.Timing (Trigger)
open TestamentaryLegacyAllocation.Burden (DirectionCheck)

private def monthDay (d : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2028 7 d, 0⟩
private def t (d : Std.Time.Day.Ordinal) : Tick := (monthDay d).tick?.getD 0
private def event (d : Std.Time.Day.Ordinal) : Observation := .occurred (monthDay d)

private def specific (id asset : String) (kind : ObjectKind := .movableThing) : Specific :=
  let review : Evaluation := ⟨id, "", t 27, .yes⟩
  let will : Will := ⟨review, "Testament S1", "Mona", Observed.at (t 2)⟩
  let gift : Gift := ⟨will, "Klausel G8", "Nachlass Mona", t 5, .yes, .yes, .unknown, .unknown⟩
  let l : Legacy := ⟨⟨gift, asset, "voll bezeichnete Zuwendung", .yes⟩, .yes⟩
  let direction : DirectionCheck := ⟨l.scope.key, "Kein abweichend bestimmter Beschwerter", .yes⟩
  ⟨⟨l, kind, .yes, .yes⟩, "Pia", "Jan", .yes,
    some ⟨l, "Jan", ⟨l.scope.key, "Jan", .heir, t 27, .yes⟩, .noOtherInstruction direction⟩⟩

private def actualAccrual (f : Specific) : AccrualBasis :=
  let l := f.item.legacy
  let s := l.scope
  let trigger : Trigger := ⟨"Verfahren F6 abgeschlossen", s.key.will, s.key.clause, .suspensiveCondition,
    Observed.at (t 12), .yes, .unknown⟩
  let a : TestamentaryLegacyClaimAccrual.Facts := ⟨l, .direct .yes,
    ⟨s.key, f.beneficiary, s.asOf, .determinedAtOpening .yes⟩,
    ⟨s.key, s.asOf, .trigger trigger, .yes⟩, .yes, none⟩
  .initial a .condition

private def proceeds (f : Specific) : Proceeds.Facts := ⟨f, actualAccrual f⟩
private def collected (f : Specific) (gain : String) (d : Std.Time.Day.Ordinal) : Proceeds.Collection :=
  ⟨f.key, f.item.id, "Erlangensvorgang P8", gain, f.bearer, Observed.at (t d), .yes, .unknown⟩

private def crop (f : Specific) : Proceeds.YieldReview := ⟨f.key, f.item.s.asOf,
  {yieldItem := "Apfelertrag E8", origin := f.item.id, originKind := .thing, naturalProductOfThing := .yes}⟩

private def use (f : Specific) : Proceeds.YieldReview := ⟨f.key, f.item.s.asOf,
  {yieldItem := "Eigennutzung N2", origin := f.item.id, originKind := .thing, naturalProductOfThing := .no,
    proceedsAsIntended := .no, legalRelationshipProceeds := .no, benefitFromUse := .yes}⟩

private def expense (f : Specific) (kind : OwnershipExpenseClaims.SpendingKind) (d : Std.Time.Day.Ordinal := 8)
    (retained : Evidence := .no) : Expenses.Review :=
  let land := match f.item.kind with | .land => true | _ => false
  let thing : Possession.Thing := ⟨f.item.id, if land then .land else .movable⟩
  let c : OwnershipExpenseClaims.Context := ⟨thing, f.bearer, f.beneficiary, monthDay 27, .yes, event 16, .yes⟩
  let history : OwnershipClaims.Context := ⟨thing, c.owner, c.claimant, c.asOf, .yes⟩
  let pos := history.position
  let atExpense := event d
  let snapshot : OwnershipClaims.Snapshot := ⟨pos, atExpense, .yes, .yes, .yes⟩
  let possession : OwnershipClaims.PossessionHistory := ⟨pos, event 2, .yes, event 2, .yes, .absent, .no, ⟨.absent, .no⟩⟩
  let e : OwnershipExpenseClaims.Expenditure := {
    historical := history, incurred := ⟨"Rechnung R2", atExpense, snapshot⟩, possession, amountCent := 3900,
    recognizedUseOfFunds := .yes, kind, necessary := .yes, ordinaryMaintenance := .no, usesRemainedWithPossessor := retained,
    extraordinaryBurden := .no, chargedToPrincipalValue := .no }
  ⟨f.key, c, {expense := e}, .yes, none⟩

private def covered (f : Specific) (r : Expenses.Review) : Bool :=
  (r.claims f).any (fun b => b.supported && b.outcome.amountCent == some 3900)

private def underDuty (f : Specific) (kind : Performance.BurdenKind) (available : Evidence) : Performance.Facts :=
  let l := f.item.legacy
  ⟨l, f.beneficiary, ⟨l.scope.key, "Geschuldete Leistung aus Klausel G9", f.beneficiary, kind, l.scope.asOf, .yes⟩,
    .legallyReviewed ⟨l.scope.key, f.beneficiary, l.scope.asOf, "Eigenes Erfüllungsrecht zur geprüften Zeit", available⟩,
    some ⟨l.scope.key, f.beneficiary, l.scope.asOf, [], .yes⟩⟩

private def previouslyDemandable (f : Performance.Facts) : Performance.Facts :=
  let scope := f.primary.scope
  let earlier : Performance.DemandReview := ⟨scope.key, f.legatee, t 21, "Reife des eigenen Leistungsanspruchs", .yes⟩
  { f with history := some ⟨scope.key, f.legatee, scope.asOf, [earlier], .yes⟩ }

private def dueReview (f : Specific) : Due.Facts :=
  ⟨f.item.legacy, actualAccrual f,
    ⟨f.key.scope, f.bearer, f.item.s.asOf, .yes, .statutoryDoubt, .yes⟩,
    some ⟨f.key.scope, f.bearer, Observed.at (t 21), .yes⟩⟩

private def openGuard (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (openGuard g) :=
  inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem fruits_need_vesting_unlike_the_opening_boundary_for_expense_claims :
    let source := specific "1" "Obstgrundstück G8" .land
    let f := proceeds source
    let y := crop source
    let first := collected source y.facts.yieldItem 9
    let later := collected source y.facts.yieldItem 15
    (f.fruitToReturn y first).established false = true ∧ (f.fruitToReturn y later).established = true ∧
    covered source (expense source .ordinaryWork 9) = true ∧ covered source (expense source .ordinaryWork 4) = false := by decide

theorem a_nonfruit_use_and_a_gain_received_under_the_named_right_have_distinct_effects :
    let thing := specific "2" "Gerät T2"
    let right := specific "3" "Forderung F3" .rightsPosition
    let orchard := specific "4" "Obstgrundstück G8" .land
    let gain : Proceeds.RightGain := ⟨collected right "38500 Cent" 15, .yes, .yes⟩
    let f := proceeds thing
    let r := proceeds right
    let mismatched := { gain with record := { gain.record with origin := "Andere Forderung" } }
    (f.noCompensationForUse (use thing)).established = true ∧
    ((proceeds orchard).noCompensationForUse (crop orchard)).established false = true ∧
    (r.otherGainToReturn gain).established = true ∧ openGuard (r.otherGainToReturn mismatched) := by decide

theorem expenses_for_burdens_are_screened_under_the_corresponding_law :
    let f := specific "4" "Maschine K3"
    let cost := expense f (.burden "Last L7" .yes)
    let retained := expense f (.burden "Last L7" .yes) 8 .yes
    let wrong := { cost with key := (specific "5" "Maschine K3").key }
    (cost.duringScope f).established = true ∧ covered f cost = true ∧ covered f retained = false ∧
    openGuard (wrong.duringScope f) := by decide

theorem entitlement_to_demand_the_primary_legacy_controls_both_secondary_routes :
    let f := specific "6" "Maschine K8"
    let absent := underDuty f .sublegacy .no
    let unclear := underDuty f .charge .unknown
    let later := {underDuty f .charge .yes with demand := .dueAtBearerDeath (dueReview f) .yes}
    (absent.performanceDeferred .sublegacy).established = true ∧
    (absent.performanceGateCleared .sublegacy).established false = true ∧
    openGuard (unclear.performanceDeferred .charge) ∧ openGuard (unclear.performanceGateCleared .charge) ∧
    (later.performanceGateCleared .charge).established = true ∧
    (later.performanceDeferred .charge).established false = true := by decide

theorem once_released_a_secondary_duty_does_not_become_deferred_when_the_primary_is_paid :
    let f := specific "7" "Maschine K8"
    let noneYet := underDuty f .sublegacy .no
    let paid := previouslyDemandable noneYet
    let unchecked := { noneYet with history := none }
    (noneYet.performanceDeferred .sublegacy).established = true ∧
    paid.canDemand.established false = true ∧
    (paid.performanceGateCleared .sublegacy).established = true ∧
    (paid.performanceDeferred .sublegacy).established false = true ∧
    openGuard (unchecked.performanceDeferred .sublegacy) := by decide

private def demo (f : Specific) (findings : List (Branch String)) (description : String)
    (extra : List Premise := []) : PackageCase :=
  ⟨f.key.scope.caseId, description, findings, some f.item.s.asOf, extra, []⟩

def cases : List PackageCase := [
  (let a := specific "V2184-frucht-nach-anfall-gezogen" "Obstgrundstück G8" .land
   let y := crop a
   demo a [(proceeds a).fruitRule y (collected a y.facts.yieldItem 15)]
      "Die Frucht wird erst nach dem verzögerten Anfall vom Beschwerten gezogen."),
  (let a := specific "V2184-frucht-vor-anfall-trotz-erbfall" "Obstgrundstück G8" .land
   let y := crop a
   demo a [(proceeds a).fruitRule y (collected a y.facts.yieldItem 9)]
      "Die Frucht wird nach dem Erbfall, aber noch vor dem konkret verzögerten Anfall gezogen."),
  (let a := specific "V2184-erlangtes-aus-vermachter-forderung" "Forderung F3" .rightsPosition
   let paid : Proceeds.RightGain := ⟨collected a "38500 Cent" 15, .yes, .yes⟩
   demo a [(proceeds a).otherGainRule paid] "Der Beschwerte hat die bezeichnete Leistung aufgrund der vermachten Forderung erlangt."),
  (let a := specific "V2184-eigennutzung-keine-frucht" "Gerät T2"
   demo a [(proceeds a).otherUseRule (use a)] "Die Nutzungsvorteile beruhen auf dem Gebrauch. Eine rechtlich eingeordnete Frucht liegt nicht vor."),
  (let a := specific "V2185-verwendung-nach-erbfall-vor-anfall" "Maschine K3"
   demo a ((expense a .ordinaryWork 9).rules a) "Eine notwendige Verwendung wird nach dem Erbfall, aber noch vor dem Anfall gemacht. Der Besitzer-Eigentümer-Maßstab wird in den entsprechenden Rollen ausgeführt."),
  (let a := specific "V2185-ausgabe-vor-erbfall" "Maschine K3"
   demo a ((expense a .ordinaryWork 4).rules a) "Die Ausgabe liegt vor dem Erbfall. § 2185 trägt dieses Verlangen nicht."),
  (let a := specific "V2185-bestand-der-last-nach-erbfall" "Maschine K3"
   demo a ((expense a (.burden "Last L7" .yes)).rules a)
      "Die ausdrücklich bezeichnete Last der Sache wird nach dem Erbfall bezahlt. Der entsprechende § 995 ist für den Ersatz geprüft."),
  (let a := specific "V2185-bestand-der-last-bei-verbleibenden-nutzungen" "Maschine K3"
   demo a ((expense a (.burden "Last L7" .yes) 8 .yes).rules a)
      "Beim Beschwerten verbleiben die Nutzungen. Die gewöhnliche Last erfüllt die Voraussetzungen der Ersatzausnahme nicht."),
  (let a := specific "V2186-untervermaechtnis-noch-aufgeschoben" "Maschine K8"
   demo a (underDuty a .sublegacy .no).rules "Die konkrete eigene Leistung kann noch nicht verlangt werden. Das Untervermächtnis bleibt aufgeschoben."),
  (let a := specific "V2186-untervermaechtnis-vor-empfang-der-eigenen-leistung" "Maschine K8"
   demo a (underDuty a .sublegacy .yes).rules "Das eigene Vermächtnis kann rechtlich verlangt werden. Die Leistung ist tatsächlich noch nicht erbracht."
     [⟨"Das eigene Vermächtnis wurde tatsächlich erfüllt", .no, .casePremise, [sublegacySource]⟩]),
  (let a := specific "V2186-auflage-eigenes-verlangen-ungeklaert" "Maschine K8"
   demo a (underDuty a .charge .unknown).rules "Ob die mit der Auflage Beschwerte die eigene Erfüllung verlangen kann, ist offen."),
  (let a := specific "V2186-auflage-eigenes-verlangen-nach-faelligkeit" "Maschine K8"
   let f := {underDuty a .charge .yes with demand := .dueAtBearerDeath (dueReview a) .yes}
   demo a f.rules "Der aus § 2181 abgeleitete Fälligkeitszeitpunkt und alle anderen Voraussetzungen des eigenen Erfüllungsverlangens sind belegt."),
  (let a := specific "V2186-untervermaechtnis-nach-erfuellung-des-hauptvermaechtnisses" "Maschine K8"
   let f := previouslyDemandable (underDuty a .sublegacy .no)
   demo a f.rules "Das eigene Hauptvermächtnis wurde nach seiner Verlangbarkeit erfüllt. Der Aufschub des Untervermächtnisses kehrt nicht zurück."
     [⟨"Das zuvor verlangbare Hauptvermächtnis wurde inzwischen erfüllt", .yes, .casePremise, [sublegacySource]⟩]),
  (let a := specific "V2186-heute-keine-verlangbarkeit-frueherer-verlauf-offen" "Maschine K8"
   let f := {underDuty a .sublegacy .no with history := none}
   demo a f.rules "Bei der Bewertung kann die eigene Leistung nicht verlangt werden. Die frühere Verlangbarkeit ist ungeprüft.")
]

end Examples

def package : Package := ⟨"testamentary-legacy-proceeds-and-performance",
  "Früchte, Verwendungen und nachgelagerte Leistung beim Vermächtnis (§§ 2184–2186 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryLegacyProceedsAndPerformance
