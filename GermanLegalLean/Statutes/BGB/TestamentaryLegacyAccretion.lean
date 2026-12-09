import GermanLegalLean.Statutes.BGB.TestamentaryLegacyAllocation
import GermanLegalLean.Statutes.BGB.TestamentarySubstitution

namespace GermanLegalLean.BGB.TestamentaryLegacyAccretion

open InheritanceAcceptance (Observed)
open TestamentaryLegacyAllocation (Legacy ScopeKey Scope)
open Std.Internal (Rat mkRat)

private def analogousId := "bgb.2157.1.corresponding-rules-for-shares-in-same-legacy-item"
private def accrualId := "bgb.2158.1.1.proportional-legacy-accrual-on-legatees-loss"
private def fixedId := "bgb.2158.1.2.accrual-also-with-testamentary-fixed-shares"
private def groupFirstId := "bgb.2158.1.3.common-legacy-share-has-internal-accrual-priority"
private def exclusionId := "bgb.2158.2.1.testator-may-exclude-legacy-accrual"
private def separationId := "bgb.2159.1.accreted-share-treated-as-special-legacy-for-exact-burdens"
private def deathId := "bgb.2160.1.legacy-ineffective-where-legatee-predeceased-at-opening"
private def increaseRef := "bgb.2089.1.proportional-increase-for-exclusive-testamentary-heirs"
private def decreaseRef := "bgb.2090.1.proportional-reduction-of-overallotted-fixed-fractions"
private def equalRef := "bgb.2091.1.equal-unspecified-shares-subject-to-interpretive-exceptions"
private def unassignedRef := "bgb.2092.1.1.unfractioned-heirs-receive-free-part"
private def occupiedRef := "bgb.2092.2.1.reduction-with-unfractioned-heirs-weighted-as-smallest-fixed-share"
private def jointlyGivenRef := "bgb.2093.1.proportional-rules-within-joint-share"
private def legacyRef := "bgb.1939.1.legacy"
private def chargeRef := "bgb.1940.1.charge"
private def bearerRef := "bgb.2147.1.eligible-legacy-burden"
private def priorityRef := "bgb.2099.1.priority-of-substitute-over-accrual"

private def fact (label : String) (evidence : Evidence) (refs : List String) : Guard := .fact label evidence refs
private def gap (label : String) (refs : List String) (evidence : Evidence := .unknown) : Guard :=
  fact label (if evidence == .disputed then .disputed else .unknown) refs

private def complete (label : String) (refs : List String) (evidence : Evidence) : Guard :=
  if evidence == .yes then fact label .yes refs else gap label refs evidence

private def emit (id subject outcome : String) (refs : List String) (guard : Guard) (time : Option Tick := none) :
    Branch String := ⟨id, refs, subject, outcome, guard, if guard.established then time else none⟩

private def unique (names : List String) (minimum : Nat) : Bool :=
  minimum ≤ names.length && names.all (!·.isEmpty) && names.eraseDups.length == names.length

private def scopeKnown (s : Scope) (key : ScopeKey) (asOf : Tick) (refs : List String) : Guard :=
  if key == s.key && asOf == s.asOf then .top
  else gap "Beleg gehört zu diesem Vermächtnisgegenstand, der Klausel, dem tatsächlichen Erbfall und derselben Bewertung" refs

namespace Shares

open TestamentaryHeirShares.Allocation (Holder Terms Seat Ledger Portion)

inductive Reference where
  | item
  | group (id : String)
  deriving BEq, Repr

structure Position where
  person : String
  clause : String
  group : Option String
  amount : Rat
  deriving Repr, DecidableEq

structure Distribution where
  positions : List Position
  uncovered : Rat
  deriving Repr, DecidableEq

def Distribution.total (r : Distribution) : Rat := r.positions.foldl (fun sum p => sum + p.amount) r.uncovered

def Distribution.valid (r : Distribution) : Bool :=
  unique (r.positions.map (·.person)) 1 &&
    r.positions.all (fun p => !p.clause.isEmpty && 0 < p.amount && p.amount ≤ 1) &&
    0 ≤ r.uncovered && r.total == 1

structure Slot where
  holder : Holder
  clause : String
  attributedToThisItemAndPosition : Evidence := .unknown
  terms : Terms := .unclear
  deriving Repr

def Slot.toArithmetic (s : Slot) : Seat :=
  ⟨s.holder, s.clause, s.attributedToThisItemAndPosition, s.terms⟩

structure Book where
  legacy : Legacy
  frame : Reference
  slots : List Slot
  recordIsComplete : Evidence := .unknown
  sameItemInThisFrame : Evidence := .unknown
  exclusivelyAssignedInThisFrame : Evidence := .unknown
  interpretationOfUnspecified : TestamentaryHeirShares.Allocation.Default := .unclear
  deriving Repr

def Book.s (b : Book) : Scope := b.legacy.scope

/-- Dieselben Rechenfunktionen wie bei Erbteilen, mit eigener rechtlicher
    Prüfung für Positionen am Vermächtnisgegenstand. -/
def Book.arithmetic (b : Book) : Ledger :=
  ⟨b.s.gift, (match b.frame with | .item => .estate | .group id => .jointShare id),
    b.slots.map (·.toArithmetic), b.recordIsComplete, b.exclusivelyAssignedInThisFrame, .unknown,
    b.interpretationOfUnspecified⟩

def Book.guard (b : Book) (refs : List String) : Guard := .all [
  b.legacy.guard (analogousId :: refs),
  complete "Alle Bedachten und gemeinschaftlichen Positionen in genau diesem Gegenstandsausschnitt sind erfasst"
    (analogousId :: refs) b.recordIsComplete,
  fact "Die bezeichneten testamentarischen Zuwendungen betreffen denselben Gegenstand in diesem Bezugsumfang"
    b.sameItemInThisFrame (analogousId :: refs),
  if b.recordIsComplete == .yes then .check "Die erfassten Positionen des Vermächtnisses sind eindeutig bezeichnet"
    (unique (b.slots.map (·.holder.name)) 1) else .top,
  .all (b.slots.map fun s => .all [
    .check "Position und zugehörige Verfügung sind bezeichnet" (!s.holder.name.isEmpty && !s.clause.isEmpty),
    fact "Quelle und rechtliche Auslegung ordnen gerade dieser Position einen Teil am ausgewiesenen Gegenstand zu"
      s.attributedToThisItemAndPosition refs,
    match s.terms with
    | .fraction q => .check "Fest bezeichneter Bruchteil ist positiv und höchstens die ganze Position" (0 < q && q ≤ 1)
    | .unspecified => .top
    | .unclear => gap "Der Anteil dieser Position oder die bezeugte Unbestimmtheit der Quote ist festgestellt" refs
    | .disputed => fact "Die quotenbezogene Anordnung ist streitig" .disputed refs])]

def Book.numericShape (b : Book) (label : String) (truth : Bool) : Guard :=
  if b.recordIsComplete == .yes && b.arithmetic.seats.all Seat.termsChecked then .check label truth else .top

def Book.exclusive (b : Book) : Guard :=
  fact "Der Erblasser wollte den gesamten geprüften Gegenstandsausschnitt ausschließlich diesen Positionen zuwenden"
    b.exclusivelyAssignedInThisFrame [analogousId, increaseRef]

inductive Route where
  | exactFractions | openRemainder | increase | decrease | unspecified | remainingToUnspecified | reduceWhenExhausted
  deriving BEq, Repr

def Route.ref : Route → List String
  | .exactFractions => [legacyRef]
  | .openRemainder => [legacyRef, increaseRef]
  | .increase => [increaseRef]
  | .decrease => [decreaseRef]
  | .unspecified => [equalRef]
  | .remainingToUnspecified => [unassignedRef, equalRef]
  | .reduceWhenExhausted => [occupiedRef]

def Route.label : Route → String
  | .exactFractions => "2157-determined-shares-cover-item"
  | .openRemainder => "2157-fixed-shares-with-unassigned-item-remainder"
  | .increase => "2157-proportional-increase-for-exclusive-legatees"
  | .decrease => "2157-proportional-decrease-for-overallotted-item"
  | .unspecified => "2157-distribution-with-unspecified-shares"
  | .remainingToUnspecified => "2157-assign-unallocated-share-to-open-positions"
  | .reduceWhenExhausted => "2157-weight-open-positions-as-smallest-designated-share"

def Route.all : List Route :=
  [.exactFractions, .openRemainder, .increase, .decrease, .unspecified, .remainingToUnspecified, .reduceWhenExhausted]

def Book.remainderRule (b : Book) : Guard :=
  let refs := [analogousId, unassignedRef]
  let x := b.arithmetic
  .all [b.guard refs, b.numericShape "Neben bestimmten Bruchteilen bestehen Bestimmungen ohne Quote und ein freier Rest"
    (x.mixed && x.initialSum < 1)]

def Book.applies (b : Book) (route : Route) : Guard :=
  let x := b.arithmetic
  let refs := analogousId :: route.ref
  .all [b.guard refs, match route with
    | .exactFractions =>
      b.numericShape "Alle bestimmten Bruchteile erschöpfen den bezogenen Gegenstandsausschnitt" (x.allFixed && x.initialSum == 1)
    | .openRemainder => .all [b.numericShape "Alle bestimmten Anteile lassen einen positiven Rest frei" (x.allFixed && x.initialSum < 1),
        .deny b.exclusive]
    | .increase => .all [b.numericShape "Alle bestimmten Anteile lassen einen positiven Rest frei" (x.allFixed && x.initialSum < 1),
        b.exclusive]
    | .decrease => b.numericShape "Alle bestimmten Bruchteile übersteigen den vorhandenen Gegenstandsausschnitt"
        (x.allFixed && 1 < x.initialSum)
    | .unspecified => .all [b.numericShape "Für alle bezeichneten Positionen ist ursprünglich kein Bruchteil bestimmt"
        (x.allUnfixed && 2 ≤ b.slots.length), x.weightReview refs]
    | .remainingToUnspecified => .all [b.remainderRule, x.weightReview refs]
    | .reduceWhenExhausted => b.numericShape "Trotz weiterer Bedachter ohne Bruchteil schöpfen die bestimmten Bruchteile den gesamten Gegenstand aus"
        (x.mixed && 1 ≤ x.initialSum)]

def Book.arithmeticResult (b : Book) (route : Route) : Option TestamentaryHeirShares.Allocation.Result :=
  let x := b.arithmetic
  match route with
  | .exactFractions => some ⟨x.fixed, 0⟩
  | .openRemainder => some ⟨x.fixed, x.fixedRemainder⟩
  | .increase | .decrease => some x.scaleGiven
  | .unspecified => x.unfixedWeights.map (⟨·, 0⟩)
  | .remainingToUnspecified =>
    x.unfixedWeights.map (fun rest => ⟨x.fixed ++ rest.map (·.scale x.fixedRemainder), 0⟩)
  | .reduceWhenExhausted => x.scaleWithSmallest

structure Outcome where
  portions : List Portion
  unassignedPartOfItem : Rat
  sources : List String
  deriving Repr

def Book.refs (b : Book) (route : Route) : List String :=
  analogousId :: route.ref ++
    (if route == .unspecified || route == .remainingToUnspecified then b.arithmetic.weightSources else [])

def Book.solutions (b : Book) : List Outcome :=
  Route.all.filterMap fun route =>
    if !(b.applies route).established then none
    else (b.arithmeticResult route).map fun arithmetic =>
      ⟨arithmetic.portions, arithmetic.statutoryResidue, b.refs route⟩

def Book.solution (b : Book) : Option Outcome :=
  match b.solutions with | [one] => some one | _ => none

private def showAllocation (r : TestamentaryHeirShares.Allocation.Result) : String :=
  let detail := String.intercalate ", " (r.portions.map fun p => s!"{p.holder.name} {p.amount}")
  if r.statutoryResidue > 0 then s!"{detail}. Im geprüften Ausschnitt unbelegter Rest am Gegenstand: {r.statutoryResidue}."
  else detail ++ "."

def Book.findings (b : Book) : List (Branch String) :=
  (Route.all.map fun route =>
    let g := b.applies route
    emit route.label b.s.subject
      (if g.established then (b.arithmeticResult route).map showAllocation |>.getD "Einzelne Quoten bleiben offen."
        else "Die Voraussetzungen dieser gegenstandsbezogenen Verteilungsregel werden geprüft.") (b.refs route) g) ++
  [emit "2157-free-part-assigned-collectively-to-unfractioned-positions" b.s.subject
    (if b.remainderRule.established then s!"Der Kreis ohne Bruchteil erhält zusammen den freigebliebenen Anteil {b.arithmetic.fixedRemainder}."
      else "Die gemeinsame Berechtigung des Kreises ohne Bruchteil wird geprüft.") [analogousId, unassignedRef] b.remainderRule]

structure Common where
  group : String
  inner : Book
  trueCommonPosition : Evidence := .unknown
  deriving Repr

def Common.bound (c : Common) (outer : Book) : Guard :=
  let refs := [analogousId, jointlyGivenRef]
  .all [scopeKnown outer.s c.inner.s.key c.inner.s.asOf refs, c.inner.guard refs,
    .check "Genau diese gemeinschaftliche Position gehört zum äußeren Bruchteil desselben Gegenstands"
      (c.inner.frame == .group c.group && !c.group.isEmpty &&
        c.inner.slots.all (fun slot => slot.holder.person?.isSome) && 2 ≤ c.inner.slots.length),
    fact "Der Erblasser wendet mehreren Bedachten denselben gemeinschaftlichen Bruchteil zu"
      c.trueCommonPosition refs,
    match outer.slots.find? (·.holder == .joint c.group) with
    | some slot => match slot.terms with
      | .fraction _ => .top
      | .unspecified => .bottom
      | .unclear => gap "Äußerer gemeinschaftlicher Bruchteil ist bestimmt" refs
      | .disputed => fact "Äußerer gemeinschaftlicher Bruchteil ist streitig" .disputed refs
    | none => if outer.recordIsComplete == .yes then .bottom else gap "Äußerer Anteil derselben gemeinschaftlichen Position ist festgestellt" refs]

structure Plan where
  outer : Book
  common : List Common := []
  groupRecordComplete : Evidence := .unknown
  deriving Repr

def Plan.personNames (p : Plan) : List String :=
  p.outer.slots.filterMap (·.holder.person?) ++ p.common.flatMap (·.inner.slots.filterMap (·.holder.person?))

def Plan.context (p : Plan) : Guard :=
  let refs := [analogousId, jointlyGivenRef]
  let named := p.common.map (·.group)
  let expected := p.outer.slots.filterMap (fun s => match s.holder with | .joint id => some id | _ => none)
  .all [p.outer.guard refs, .check "Quoten der äußeren Zuwendung beziehen sich auf den bezeichneten Gegenstand" (p.outer.frame == .item),
    complete "Die Zusammensetzung aller rechtlich gemeinschaftlichen Zuwendungspositionen ist geprüft" refs p.groupRecordComplete,
    if p.groupRecordComplete == .yes && p.outer.recordIsComplete == .yes then
      .all [.check "Zu jeder gemeinschaftlichen Position ist die individuelle Zuwendung angegeben"
          (unique named 0 && named.length == expected.length && named.all expected.contains),
        .check "Mehrere tatsächlich bezeichnete Bedachte werden für denselben Gegenstand unterschieden" (unique p.personNames 2)]
    else .top,
    .all (p.common.map (·.bound p.outer))]

private def position (b : Book) (quota : Portion) (group : Option String) (weight : Rat) : Option Position := do
  let who ← quota.holder.person?
  let direct ← b.slots.find? (·.holder == quota.holder)
  some ⟨who, direct.clause, group, weight * quota.amount⟩

private def expandedPart (p : Plan) (quota : Portion) : Option Distribution :=
  match quota.holder with
  | .person _ => (position p.outer quota none 1).map (fun q => ⟨[q], 0⟩)
  | .joint id => do
    let group ← p.common.find? (·.group == id)
    let interior ← group.inner.solution
    let parts ← interior.portions.mapM (position group.inner · (some id) quota.amount)
    some ⟨parts, quota.amount * interior.unassignedPartOfItem⟩

def Plan.solution (p : Plan) : Option Distribution := do
  if !p.context.established then none else
    let root ← p.outer.solution
    let groups ← root.portions.mapM (expandedPart p)
    let result : Distribution := ⟨groups.flatMap (·.positions),
      groups.foldl (fun sum g => sum + g.uncovered) root.unassignedPartOfItem⟩
    if result.valid then some result else none

def Plan.findings (p : Plan) : List (Branch String) :=
  let gate := p.context
  let top := p.outer.findings.map fun b => {b with guard := .all [gate, b.guard]}
  let inner := p.common.flatMap fun c => c.inner.findings.map fun b =>
    {b with
      subject := b.subject ++ " · " ++ c.group
      sources := jointlyGivenRef :: b.sources
      guard := .all [gate, c.bound p.outer, b.guard]}
  let overall := match p.solution with
    | some solved =>
      let text := String.intercalate ", " (solved.positions.map fun q => s!"{q.person} {q.amount}")
      [emit "2157-initial-shares-in-identified-legacy-item" p.outer.s.subject
        (s!"Rechtlich zugeordnete anfängliche Bruchteile am Gegenstand: {text}. Unzugeordneter Rest: {solved.uncovered}.")
        [analogousId] gate]
    | none => [emit "2157-initial-shares-in-identified-legacy-item" p.outer.s.subject
        "Abschließende Zuordnung der ursprünglichen Anteile hängt von der vollständigen Auslegung und den festgestellten Quoten ab."
        [analogousId] (.all [gate, gap "Anteile sind insgesamt auswertbar" [analogousId]])]
  top ++ inner ++ overall

end Shares

private def substituteLink := "bgb.2190.1.legacy-substitute-priority-reference"
private def vestingLink := "bgb.2176.1.legacy-claim-arises-at-death-subject-to-renunciation-reference"
private def delayedPersonLink := "bgb.2178.1.later-person-accrual-reference"
private def electionLink := "bgb.2180.2.1.legatee-declaration-to-burdened-reference"
private def recountedRenunciationRef := "bgb.1953.1.1.devolution-deemed-not-to-occur"

namespace Life

inductive Tie where
  | deceasedAtOpening (legallyNotLivingAtOpening : Evidence)
  | survivedOpening (legallyStillLivingAtOpening : Evidence)
  | unclear | disputed
  deriving Repr

structure Death where
  key : ScopeKey
  person : String
  record : String
  event : Observed := {}
  timeRelationshipAtSameMark : Tie := .unclear
  deriving Repr

def Death.bound (d : Death) (s : Scope) (who : String) : Guard :=
  let refs := [deathId]
  if d.key != s.key || d.person != who then gap "Nachweis betrifft den tatsächlich bezeichneten Bedachten und Erbfall" refs
  else .all [.check "Das konkrete Todesereignis ist bezeichnet" !d.record.isEmpty,
    d.event.byTime s!"Tod der bezeichneten Person {who} ist festgestellt" s.asOf refs]

def Death.predeceased (d : Death) (s : Scope) : Guard :=
  let refs := [deathId]
  match d.event.time with
  | some time =>
    if time != s.key.fall then .check s!"Tod bei t={time} liegt vor dem Erbfall t={s.key.fall}" (time < s.key.fall)
    else match d.timeRelationshipAtSameMark with
      | .deceasedAtOpening verified =>
        fact "Die Person lebte beim rechtlich maßgeblichen Erbfall trotz gemeinsamer Zeitmarke bereits nicht mehr" verified refs
      | .survivedOpening verified =>
        .deny (fact "Der Bedachte lebte beim rechtlich maßgeblichen Erbfall trotz gemeinsamer Zeitmarke" verified refs)
      | .unclear => gap "Lebensstatus im Zeitpunkt des Erbfalls bei gleicher Zeitmarke ist rechtlich geklärt" refs
      | .disputed => fact "Reihenfolge der Todesereignisse ist streitig" .disputed refs
  | none => gap "Todeszeit des Bedachten relativ zum Erbfall ist festgestellt" refs

inductive Status where
  | aliveAtOpening (affirmed : Evidence)
  | deadInRecord (value : Death)
  | conceivedUnborn (classification : Evidence)
  | unconceived (classification : Evidence)
  | determinedByLaterEvent (classification : Evidence)
  | juristicPerson (classification : Evidence)
  | unknown | disputed
  deriving Repr

structure Facts where
  legacy : Legacy
  person : String
  nomination : String
  nominationConfirmed : Evidence := .unknown
  state : Status := .unknown
  deriving Repr

def Facts.basis (f : Facts) : Guard := .all [
  f.legacy.guard [deathId],
  .check "Bezeichnete Zuwendung und Bedachter sind im geprüften Ausschnitt identifiziert"
    (!f.person.isEmpty && !f.nomination.isEmpty),
  fact "Die Person ist durch die konkret bezeichnete Verfügung vorgesehen" f.nominationConfirmed [deathId]]

private def statusNegatesPredecease (label : String) (confirmed : Evidence) (refs : List String) : Guard :=
  if confirmed == .yes then .deny (fact label .yes refs)
  else gap label refs confirmed

def Facts.predeceased (f : Facts) : Guard :=
  let s := f.legacy.scope
  let refs := [deathId]
  .all [f.basis, match f.state with
    | .deadInRecord entry =>
      if entry.key != s.key || entry.person != f.person then
        gap "Der Todesnachweis gehört zu diesem Bedachten beim konkreten ursprünglichen Erbfall" refs
      else
        let recorded := entry.bound s f.person
        if recorded.established then .all [recorded, entry.predeceased s]
        else gap "Der angegebene Todeszeitpunkt ist für diese Person und dieses Ereignis tatsächlich festgestellt" refs
          (if recorded.gaps.any (·.evidence == .disputed) then .disputed else .unknown)
    | .aliveAtOpening e => statusNegatesPredecease "Der Bedachte lebte im maßgeblichen Erbfallzeitpunkt" e refs
    | .conceivedUnborn e => statusNegatesPredecease "Der Bedachte war beim Erbfall gezeugt und noch nicht geboren" e refs
    | .unconceived e => statusNegatesPredecease "Der Bedachte war beim Erbfall noch nicht gezeugt" e [deathId, delayedPersonLink]
    | .determinedByLaterEvent e => statusNegatesPredecease "Die Bestimmung der Person erfolgt erst durch ein späteres Ereignis" e [deathId, delayedPersonLink]
    | .juristicPerson e => statusNegatesPredecease "Die Zuwendung bezeichnet eine juristische Person. Ihr möglicher Wegfall ist gesondert zu beurteilen" e refs
    | .unknown => gap "Ob die konkret bedachte natürliche Person beim Erbfall bereits verstorben war, ist festgestellt" refs
    | .disputed => fact "Maßgeblicher Lebensstatus des Bedachten beim Erbfall ist streitig" .disputed refs]

def Facts.statusSources (f : Facts) : List String :=
  match f.state with
  | .unconceived _ | .determinedByLaterEvent _ => [deathId, delayedPersonLink]
  | _ => [deathId]

def Facts.otherPersonStatus (f : Facts) : Guard :=
  let refs := f.statusSources
  .all [f.basis, match f.state with
    | .conceivedUnborn e => fact "Gezeugte Person war im Erbfallzeitpunkt noch nicht geboren" e refs
    | .unconceived e => fact "Person war beim Erbfall noch ungezeugt und es ist ein späterer Anfall zu prüfen" e refs
    | .determinedByLaterEvent e => fact "Der Bedachte wird erst durch ein späteres Ereignis bestimmt" e refs
    | .unknown => gap "Eigenständiger anfallsbezogener Personenstatus ist festgestellt" refs
    | .disputed => fact "Eigenständiger anfallsbezogener Personenstatus ist streitig" .disputed refs
    | _ => .bottom]

def Facts.findings (f : Facts) : List (Branch String) :=
  let s := f.legacy.scope
  let name := s.subject ++ " · " ++ f.person
  [emit "2160-legacy-ineffective-due-to-predecease" name
    "Die Zuwendung an die bezeichnete Person ist wegen Vorversterbens beim tatsächlichen Erbfall unwirksam."
    [deathId] f.predeceased (some s.key.fall),
  emit "2160-no-invalidity-on-this-ground" name
    "Der Tatbestand des Vorversterbens ist für diese Zuwendung widerlegt."
    [deathId] (.deny f.predeceased) (some s.key.fall),
  emit "2160-later-recipient-status-is-a-separate-accrual-question" name
    "Zur noch nicht geborenen oder erst später bestimmbaren Person ist der rechtliche Anfall gesondert zu prüfen."
    f.statusSources f.otherPersonStatus]

end Life

namespace Accretion

open Shares (Distribution Position Plan)

structure LossKey where
  scope : ScopeKey
  departed : String
  appointment : String
  event : String
  observedAt : Tick
  deriving BEq, Repr

inductive LegalStart where
  | opening (qualifiedRetroactivity : Evidence)
  | atLoss (qualifiedFromThisDate : Evidence)
  | another (start : Tick) (qualifiedDate : Evidence)
  | unknown | disputed
  deriving Repr

def LegalStart.verified (t : LegalStart) (k : LossKey) (asOf : Tick) : Option Tick :=
  match t with
  | .opening .yes => some k.scope.fall
  | .atLoss .yes => some (max k.observedAt k.scope.fall)
  | .another start .yes => if k.scope.fall ≤ start && start ≤ asOf then some start else none
  | _ => none

structure Election where
  key : LossKey
  burdened : String
  addressee : String
  received : Observed := {}
  madeAfterOpeningForThisLegacy : Evidence := .unknown
  legallyOperativeRenunciationInThisExtent : Evidence := .unknown
  legalStart : LegalStart := .unknown
  deriving Repr

def Election.qualified (e : Election) (s : Scope) (k : LossKey) : Guard :=
  let refs := [accrualId, electionLink, recountedRenunciationRef]
  if e.key != k then gap "Ausschlagung betrifft diese ursprüngliche Zuwendung und genau diesen Wegfall" refs
  else .all [
    .check "Rechtlich festgestellter Beschwerter empfängt genau diese Ausschlagung"
      (!e.burdened.isEmpty && e.addressee == e.burdened),
    e.received.byTime "Rechtlich wirksamer Zugang der Ausschlagung beim Beschwerten" s.asOf refs,
    .check "Zugang der Ausschlagung ist der festgestellte Wegfallzeitpunkt"
      (e.received.time == some k.observedAt && k.scope.fall ≤ k.observedAt),
    fact "Die Ausschlagungserklärung wurde nach dem Erbfall für dieses Vermächtnis abgegeben"
      e.madeAfterOpeningForThisLegacy refs,
    fact "Die Ausschlagung ist unter den eigenen gesetzlichen Voraussetzungen wirksam und trifft genau diesen Anteil"
      e.legallyOperativeRenunciationInThisExtent refs]

structure OtherLoss where
  key : LossKey
  event : Observed := {}
  recognizedGround : String
  actuallyEliminatesThisLegalPosition : Evidence := .unknown
  legalStart : LegalStart := .unknown
  deriving Repr

def OtherLoss.qualified (e : OtherLoss) (s : Scope) (k : LossKey) : Guard :=
  let refs := [accrualId, vestingLink]
  if e.key != k then gap "Wegfallprüfung betrifft exakt diese vermächtnisrechtliche Stellung" refs
  else .all [.check "Ein anderer rechtlich qualifizierter Wegfallgrund ist konkret bezeichnet" !e.recognizedGround.isEmpty,
    e.event.byTime "Das gesetzlich beachtliche Wegfallereignis ist tatsächlich eingetreten" s.asOf refs,
    .check "Erfasster Wegfall und seine tatsächliche Zeitmarke stimmen überein" (e.event.time == some k.observedAt),
    fact "Dieses Ereignis beseitigt gerade die betreffende Vermächtnisposition. Ein bloßer Tod nach bestandenem Erwerb genügt nicht"
      e.actuallyEliminatesThisLegalPosition refs]

inductive Event where
  | predecease (life : Life.Facts)
  | renunciation (declaration : Election)
  | other (record : OtherLoss)
  | reviewedNoLoss (key : LossKey) (reviewed : Evidence)
  | unknown | disputed
  deriving Repr

def Event.sources : Event → List String
  | .predecease _ => [accrualId, deathId]
  | .renunciation _ => [accrualId, vestingLink, electionLink, recountedRenunciationRef]
  | .other _ | .reviewedNoLoss .. => [accrualId, vestingLink]
  | _ => [accrualId]

def Event.qualified (e : Event) (s : Scope) (k : LossKey) : Guard :=
  let refs := e.sources
  .all [.check "Wegfall ist für genau diesen Gegenstand und eine benannte Position im geprüften Zeitpunkt erfasst"
      (k.scope == s.key && !k.departed.isEmpty && !k.appointment.isEmpty && !k.event.isEmpty && k.observedAt ≤ s.asOf),
    match e with
    | .predecease f =>
      if f.legacy.scope.key != s.key || f.legacy.scope.asOf != s.asOf || f.person != k.departed || f.nomination != k.appointment
      then gap "Vorversterben gehört derselben bedachten Person und ihrem ausgefallenen Anteil an" refs
      else .all [f.predeceased, match f.state with
        | .deadInRecord record =>
          .check "Dieses Todesereignis verursacht den erfassten Wegfall" (record.record == k.event && record.event.time == some k.observedAt)
        | _ => .bottom]
    | .renunciation r => r.qualified s k
    | .other r => r.qualified s k
    | .reviewedNoLoss key verified =>
      if key != k then gap "Negativbefund betrifft dieselbe ursprüngliche Zuwendung und genau das maßgebliche Ereignis" refs
      else if verified == .yes then
        .deny (fact "Der rechtliche Fortbestand der konkreten Vermächtnisposition nach dem Ereignis ist festgestellt" .yes refs)
      else gap "Der Fortbestand ist für dieselbe Person und Zuwendung geprüft" refs verified
    | .unknown => gap "Ein rechtlich relevanter Wegfall dieser konkreten Vermächtnisposition ist festgestellt" refs
    | .disputed => fact "Wegfall dieser konkreten Vermächtnisposition ist streitig" .disputed refs]

def Event.legalStart (e : Event) (s : Scope) (k : LossKey) : Option Tick :=
  if !(e.qualified s k).established then none
  else match e with
    | .predecease _ => some s.key.fall
    | .renunciation r => r.legalStart.verified k s.asOf
    | .other r => r.legalStart.verified k s.asOf
    | _ => none

structure CertifiedDistribution where
  scope : ScopeKey
  atReview : Tick
  distribution : Distribution
  initialLegalSharesVerified : Evidence := .unknown
  commonMembershipsVerified : Evidence := .unknown
  deriving Repr

inductive Source where
  | fromPlan (value : Plan)
  | independentlyCertified (record : CertifiedDistribution)
  | unknown | disputed
  deriving Repr

def Source.layout (source : Source) (s : Scope) : Option Distribution := match source with
  | .fromPlan p =>
    if p.outer.s.key == s.key && p.outer.s.asOf == s.asOf then p.solution else none
  | .independentlyCertified record =>
    if record.scope == s.key && record.atReview == s.asOf && record.initialLegalSharesVerified == .yes &&
        record.commonMembershipsVerified == .yes && record.distribution.valid && 2 ≤ record.distribution.positions.length then
      some record.distribution
    else none
  | _ => none

structure Examination where
  loss : LossKey
  effectiveRange : String
  completeReview : Evidence := .unknown
  deriving Repr

def Examination.bound (r : Examination) (k : LossKey) (refs : List String) : Guard :=
  if r.loss != k || r.effectiveRange != k.scope.extent then
    gap "Der Beleg erfasst dieselbe Wegfallperson, Zuwendung, dasselbe Ereignis und den gleichen Umfang" refs
  else complete "Einfluss der festgestellten Verfügung für genau diesen Wegfall und den geprüften Ausschnitt ist geprüft" refs r.completeReview

inductive Exclusion where
  | excludes (record : Examination)
  | noneInThisScope (record : Examination)
  | unknown | disputed
  deriving Repr

def Exclusion.excludesHere (e : Exclusion) (k : LossKey) : Guard :=
  let refs := [exclusionId]
  match e with
  | .excludes check => check.bound k refs
  | .noneInThisScope check =>
    let g := check.bound k refs
    if g.established then .deny g else gap "Ausschluss der Anwachsung ist für den betroffenen Anteil vollständig ausgelegt" refs check.completeReview
  | .unknown => gap "Der Erblasserwille ist auf Ausschluss der Anwachsung in diesem Umfang geprüft" refs
  | .disputed => fact "Ausschluss der Anwachsung für die konkrete Zuwendung ist streitig" .disputed refs

inductive Replacement where
  | missingAfterReview (record : Examination)
  | operative (record : Examination) (substitute : String) (coveredItemShare : Rat)
      (personAndCoverageLegallyOperative : Evidence)
  | unknown | disputed
  deriving Repr

def Replacement.resolves (r : Replacement) (k : LossKey) (original : Rat) : Guard :=
  let refs := [substituteLink, priorityRef]
  match r with
  | .missingAfterReview e => e.bound k refs
  | .operative e person share established =>
    .all [e.bound k refs, .check "Ersatzvermächtnisnehmer und der von seinem Vorrang genau erfasste Bruchteil sind bestimmt"
        (!person.isEmpty && person != k.departed && 0 < share && share ≤ original),
      fact "Das Ersatzvermächtnis und sein Vorrang sind für diese ursprüngliche Position und den tatsächlichen Wegfall rechtlich belegt"
        established refs]
  | .unknown => gap "Maßgebliche Ersatzvermächtnisse sind für denselben Wegfall und den betreffenden Teil geprüft" refs
  | .disputed => fact "Vorrang oder Umfang eines Ersatzvermächtnisses sind streitig" .disputed refs

def Replacement.covered (r : Replacement) : Rat :=
  match r with | .operative _ _ share _ => share | _ => 0

structure Continuance where
  loss : LossKey
  person : String
  appointment : String
  atTransition : Tick
  retainedInExactPosition : Evidence := .unknown
  deriving Repr

def Continuance.bound (c : Continuance) (k : LossKey) (position : Position) : Guard :=
  let refs := [accrualId, groupFirstId]
  if c.loss != k || c.person != position.person || c.appointment != position.clause ||
      c.atTransition != max k.scope.fall k.observedAt then
    gap "Fortbestand betrifft genau diese ursprüngliche Position beim rechtlich maßgeblichen Wegfall" refs
  else if c.retainedInExactPosition == .yes then
    fact "Die konkrete Vermächtnisposition bestand beim untersuchten Übergang für diese Person fort" .yes refs
  else gap "Weitere Wegfälle und die gegebenenfalls aktualisierten Vergleichsquoten sind für diesen Ausschnitt bestimmt"
    refs c.retainedInExactPosition

structure Facts where
  legacy : Legacy
  initial : Source
  vacancy : LossKey
  reason : Event := .unknown
  exclusion : Exclusion := .unknown
  substitute : Replacement := .unknown
  currentOthers : List Continuance := []
  allChangesBeforeThisLossAccountedFor : Evidence := .unknown
  testamentarySharesExpresslyFixed : Evidence := .unknown
  deriving Repr

def Facts.scope (f : Facts) : Scope := f.legacy.scope

def Facts.layout (f : Facts) : Option Distribution := f.initial.layout f.scope

def Facts.departed (f : Facts) : Option Position := do
  let parts ← f.layout
  parts.positions.find? fun p => p.person == f.vacancy.departed && p.clause == f.vacancy.appointment

def Facts.remaining (f : Facts) : List Position :=
  (f.layout.map (·.positions)).getD [] |>.filter (·.person != f.vacancy.departed)

def Facts.sameGroup (f : Facts) : List Position :=
  match f.departed.bind (·.group) with
  | some group => f.remaining.filter (·.group == some group)
  | none => []

def Facts.lossApplicable (f : Facts) : Guard :=
  let refs := f.reason.sources
  .all [f.legacy.guard refs, f.reason.qualified f.scope f.vacancy,
    match f.layout with
    | some _ => .check "Der weggefallene Anteil gehört der konkret bezeichneten Person aus der bezeichneten Verfügung" f.departed.isSome
    | none => gap "Ursprüngliche Anteile an diesem Vermächtnisgegenstand sind für die Wegfallprüfung geklärt" refs
        (match f.initial with | .disputed => .disputed | _ => .unknown)]

def Facts.survivors (f : Facts) : Guard :=
  let refs := [accrualId, groupFirstId]
  .all [complete "Frühere Verschiebungen sind für die ausgewiesenen Ausgangsanteile vollständig erfasst"
      refs f.allChangesBeforeThisLossAccountedFor,
    .all (f.remaining.map fun p =>
      match f.currentOthers.filter (fun row => row.person == p.person && row.appointment == p.clause) with
      | [proof] => proof.bound f.vacancy p
      | [] => gap s!"Fortbestand von {p.person} in genau dieser Zuwendung ist für die Anwachsung geprüft" refs
      | _ => fact "Mehrere Statusbefunde widersprechen der eindeutigen Zuordnung der Bedachten" .disputed refs)]

def Facts.replacementReview (f : Facts) : Guard :=
  match f.departed with
  | some p => f.substitute.resolves f.vacancy p.amount
  | none => gap "Ursprünglicher Anteil und möglicher Vorrang einer anderen Zuwendung sind aufeinander bezogen" [substituteLink, priorityRef]

def Facts.priority (f : Facts) : Guard :=
  .all [f.lossApplicable, f.replacementReview, .check "Ersatzvermächtnis erfasst einen positiven Teil der Wegfallposition"
    (0 < f.substitute.covered)]

def Facts.excludedHere (f : Facts) : Guard :=
  if f.vacancy.scope != f.scope.key then gap "Testamentarischer Ausschluss betrifft den konkret untersuchten Gegenstandsausschnitt" [exclusionId]
  else .all [f.legacy.guard [exclusionId], f.exclusion.excludesHere f.vacancy]

inductive Route where
  | withinCommonShare | allRemaining
  deriving BEq, Repr

def Route.sources : Route → List String
  | .withinCommonShare => [accrualId, groupFirstId]
  | .allRemaining => [accrualId]

def Facts.recipients (f : Facts) : Route → List Position
  | .withinCommonShare => f.sameGroup
  | .allRemaining => f.remaining

def Facts.admitted (f : Facts) (route : Route) : Guard :=
  let refs := route.sources
  .all [f.lossApplicable, .deny f.excludedHere, f.replacementReview, f.survivors,
    match f.departed with
    | some p =>
      if f.replacementReview.established then
        .check "Vorrangiges Ersatzvermächtnis schöpft den frei gewordenen Teil nicht aus" (f.substitute.covered < p.amount)
      else gap "Der Umfang des Vorrangs muss für denselben Wegfall geklärt sein" (substituteLink :: refs)
    | none => gap "Bezifferbarer Teil steht nach Prüfung eines Ersatzvermächtnisses zur Anwachsung frei" refs,
    match f.layout with
    | none => gap "Verbleibende Bedachte und Zugehörigkeit zum gemeinschaftlichen Bruchteil sind festgestellt" refs
    | some _ =>
      match route with
      | .withinCommonShare =>
        .check "Mindestens ein verbleibender Bedachter gehört derselben rechtlich gemeinschaftlichen Position an"
          (!f.sameGroup.isEmpty)
      | .allRemaining => .all [.check "Kein verbleibender Bedachter gehört zum selben gemeinschaftlichen Anteil" f.sameGroup.isEmpty,
        .check "Weitere Bedachte am Gegenstand sind tatsächlich vorhanden" !f.remaining.isEmpty]]


theorem Facts.routesExcludeEachOther (f : Facts)
    (inside : (f.admitted .withinCommonShare).established = true)
    (outside : (f.admitted .allRemaining).established = true) : False := by
  have hInside := (Guard.established_iff _ _).mp inside
  have hOutside := (Guard.established_iff _ _).mp outside
  unfold Facts.admitted at hInside hOutside
  have hJoint := hInside.2.2.2.2.2
  have hGeneral := hOutside.2.2.2.2.2
  cases hl : f.layout with
  | none =>
    simp [hl, Guard.Holds, Guard.fact] at hJoint
    contradiction
  | some _ =>
    cases eg : f.sameGroup.isEmpty <;>
      simp [hl, eg, Guard.Holds, Guard.check, Guard.all] at hJoint hGeneral

structure Increase where
  recipient : String
  previous : Rat
  gainedShare : Rat
  total : Rat
  deriving Repr, DecidableEq

def Increase.sum (items : List Increase) : Rat := items.foldl (fun q each => q + each.gainedShare) 0

def verifiedIncreases (items : List Increase) (residual : Rat) : Option (List Increase) :=
  if items.all (fun item => 0 < item.gainedShare && item.previous + item.gainedShare == item.total) &&
      Increase.sum items == residual then some items
  else none

theorem verified_increases_cover_exactly_the_unreplaced_part (items result : List Increase) (residue : Rat)
    (h : verifiedIncreases items residue = some result) : Increase.sum result == residue := by
  unfold verifiedIncreases at h
  split at h
  · rename_i verified
    cases h
    exact (Bool.and_eq_true_iff.mp verified).2
  · contradiction

def Facts.amountUnreplaced (f : Facts) : Option Rat :=
  if f.replacementReview.established then f.departed.map (·.amount - f.substitute.covered) else none

def Facts.additions (f : Facts) (route : Route) : Option (List Increase) := do
  if !((f.admitted route).established) then none else
    let residual ← f.amountUnreplaced
    let names := f.recipients route
    let totalWeight := names.foldl (fun q p => q + p.amount) 0
    let increments := names.map fun p =>
      let gain := residual * p.amount / totalWeight
      ⟨p.person, p.amount, gain, p.amount + gain⟩
    verifiedIncreases increments residual

theorem Facts.additions_respect_unreplaced_legacy_share (f : Facts) (route : Route) (adds : List Increase)
    (h : f.additions route = some adds) :
    ∃ unassigned, f.amountUnreplaced = some unassigned ∧ Increase.sum adds == unassigned := by
  unfold additions at h
  split at h
  · contradiction
  · cases val : f.amountUnreplaced with
    | none => simp [val] at h
    | some amount =>
      have checked : verifiedIncreases (List.map (fun p : Position =>
        let gain := amount * p.amount / (f.recipients route).foldl (fun q term => q + term.amount) 0
        ⟨p.person, p.amount, gain, p.amount + gain⟩) (f.recipients route)) amount = some adds := by
        simpa [val] using h
      exact ⟨amount, rfl, verified_increases_cover_exactly_the_unreplaced_part _ _ _ checked⟩

def Facts.statedQuotasAlsoAccrete (f : Facts) : Guard :=
  .all [fact "Der Erblasser hat die Anteile für diesen Ausschnitt ausdrücklich bestimmt"
      f.testamentarySharesExpresslyFixed [fixedId],
    .any [f.admitted .withinCommonShare, f.admitted .allRemaining]]

def Facts.finding (f : Facts) (r : Route) : Branch String :=
  let title := match r with
    | .withinCommonShare => "2158-legacy-accrual-first-within-same-common-share"
    | .allRemaining => "2158-proportional-legacy-accrual-among-remaining-legatees"
  let message := match f.additions r with
    | some increments =>
      let list := String.intercalate ", " (increments.map fun q => s!"{q.recipient}: Zuwachs {q.gainedShare}, insgesamt {q.total}")
      "Der beim Wegfall frei werdende Vermächtnisanteil wächst im Verhältnis der bisherigen Anteile an. " ++ list ++ "."
    | none => "Anwachsung und Höhe des Zuwachses hängen vom begründeten Wegfall und den zugeordneten Anteilen ab."
  emit title (f.scope.subject ++ " · " ++ f.vacancy.departed) message r.sources (f.admitted r)
    (f.reason.legalStart f.scope f.vacancy)

def Facts.findings (f : Facts) : List (Branch String) :=
  [emit "2158-actually-qualifying-loss-of-specified-legatee-share" f.scope.subject
      "Die bezeichnete Vermächtnisposition fällt durch das festgestellte Ereignis weg."
      f.reason.sources f.lossApplicable (some f.vacancy.observedAt),
   emit "2158-accretion-excluded-by-testator-in-this-scope" f.scope.subject
      "Die Anwachsung ist durch die ausgelegte Anordnung des Erblassers im ausgewiesenen Umfang ausgeschlossen."
      [exclusionId] f.excludedHere,
   emit "2158-substitute-legacy-has-priority-for-verified-portion" f.scope.subject
      "Der nach Inhalt, Umfang und Berufungsgrund bewiesene Ersatz geht der Anwachsung in seinem Umfang vor."
      [accrualId, substituteLink, priorityRef] f.priority,
   f.finding .withinCommonShare, f.finding .allRemaining,
   emit "2158-fixed-testamentary-quotas-may-accrete" f.scope.subject
      "Die Anwachsung greift trotz der vom Erblasser bestimmten Ausgangsquoten im bezeichneten Umfang."
      [fixedId, accrualId] f.statedQuotasAlsoAccrete (f.reason.legalStart f.scope f.vacancy)]

end Accretion

namespace Separation

open Accretion (LossKey Increase)

inductive Role where
  | towardsRecipient | towardsDeparted | unrelated | unknown | disputed
  deriving Repr

inductive Kind where
  | sublegacy (proof : TestamentaryLegacyAllocation.Burden.Facts)
  | sublegacyOnOriginalTestamentaryPosition (legallyClassified : Evidence)
  | testamentaryCharge (legallyClassified : Evidence)
  | equalization | another | unknown | disputed
  deriving Repr

def Kind.refs : Kind → List String
  | .sublegacy _ | .sublegacyOnOriginalTestamentaryPosition _ => [separationId, bearerRef, legacyRef]
  | .testamentaryCharge _ => [separationId, chargeRef]
  | _ => [separationId]

structure Burden where
  loss : LossKey
  accruedTo : String
  burdenedOn : String
  burdenId : String
  subject : String
  role : Role
  classification : Kind
  burdenAppliesToExactlyThisPositionAndExtent : Evidence := .unknown
  deriving Repr

def Burden.matchesRole (b : Burden) (v : Accretion.Facts) (recipient : String) : Guard :=
  let refs := b.classification.refs
  .all [.check "Belastung gehört demselben Ablauf und genau dem Zuwachs der bezeichneten Person an"
      (b.loss == v.vacancy && b.accruedTo == recipient && !b.burdenedOn.isEmpty &&
        !b.burdenId.isEmpty && !b.subject.isEmpty),
    match b.role with
    | .towardsRecipient => .check "Die zugeordnete Last beschwert die konkrete Person, der der Anteil anwächst"
        (b.burdenedOn == recipient)
    | .towardsDeparted => .check "Die zugeordnete Last beschwert die weggefallene Position der bezeichneten Person"
        (b.burdenedOn == v.vacancy.departed)
    | .unrelated => .bottom
    | .unknown => gap "Last ist dem Anwachsungsempfänger oder weggefallenen Bedachten rechtlich zugeordnet" refs
    | .disputed => fact "Zuordnung zum Empfänger oder zur weggefallenen Position ist streitig" .disputed refs,
    fact "Belastung und rechtlich untersuchter Umfang sind für genau diese Vermächtnisposition bestimmt"
      b.burdenAppliesToExactlyThisPositionAndExtent refs]

def Burden.statutoryKind (b : Burden) (v : Accretion.Facts) : Guard :=
  let refs := b.classification.refs
  match b.classification with
  | .sublegacy proof =>
    let original := v.scope
    let burdenScope := proof.legacy.scope
    if original.key.caseId == burdenScope.key.caseId && original.key.estate == burdenScope.key.estate &&
        original.key.testator == burdenScope.key.testator && original.key.fall == burdenScope.key.fall &&
        original.asOf == burdenScope.asOf && burdenScope.key.clause == b.burdenId &&
        burdenScope.key.benefit == b.subject && proof.holder == b.burdenedOn && original.key != burdenScope.key then
      proof.burdened
    else gap "§-2147-Zuordnung betrifft genau die weitere Zuwendung, ihren konkreten Beschwerten und denselben Fall" refs
  | .sublegacyOnOriginalTestamentaryPosition verified =>
    fact "Ein rechtlich geprüftes Untervermächtnis belastet die bezeichnete testamentarische Position"
      verified refs
  | .testamentaryCharge verified =>
    fact "Der konkret zugeordnete Regelungsgegenstand ist eine wirksam angeordnete Auflage"
      verified refs
  | .equalization | .another => .bottom
  | .unknown => gap "Die zugeordnete Last ist als Vermächtnis oder Auflage eingeordnet" refs
  | .disputed => fact "Die Rechtsart der zugeordneten Last ist streitig" .disputed refs

structure Facts where
  origin : Accretion.Facts
  route : Accretion.Route
  recipient : String
  burden : Burden
  deriving Repr

def Facts.share (f : Facts) : Option Increase := do
  let added ← f.origin.additions f.route
  added.find? (·.recipient == f.recipient)

def Facts.asSeparateLegacy (f : Facts) : Guard :=
  let refs := f.burden.classification.refs
  .all [f.origin.admitted f.route, f.burden.matchesRole f.origin f.recipient,
    match f.origin.additions f.route with
    | some _ => .check "Gerade diese Person hat einen positiven Anteil durch Anwachsung gewonnen"
        (f.share.any (fun increment => 0 < increment.gainedShare))
    | none => gap "Positiver bezifferbarer Anwachsungsanteil und sein Empfänger sind festgestellt" refs,
    f.burden.statutoryKind f.origin]

def Facts.finding (f : Facts) : Branch String :=
  let amount := (f.share.map (fun q => toString q.gainedShare)).getD "noch zu bestimmen"
  emit "2159-accreted-part-treated-as-independent-legacy-for-this-burden"
    (f.origin.scope.subject ++ " · " ++ f.recipient ++ " · " ++ f.burden.burdenId)
    (s!"Nur der Zuwachs {amount} gilt gegenüber der konkret zugeordneten weiteren Last als besonderes Vermächtnis.")
    f.burden.classification.refs f.asSeparateLegacy (f.origin.reason.legalStart f.origin.scope f.origin.vacancy)

end Separation

namespace Examples

open Shares (Book Position Plan)
open Accretion (LossKey)
open TestamentaryHeirShares.Allocation (Terms Holder Default)

def aLegacy (id : String) : Legacy :=
  (TestamentaryLegacyAllocation.Examples.defaultHeir id).legacy

def slot (who : String) (quote : Terms) : Shares.Slot := ⟨.person who, "Zuwendung an " ++ who, .yes, quote⟩

def book (id : String) (entries : List Shares.Slot) (exclusive : Evidence := .yes) (unspecified : Default := .equalNoOtherReading .yes) :
    Book :=
  ⟨aLegacy id, .item, entries, .yes, .yes, exclusive, unspecified⟩

def flat (id : String) (entries : List Shares.Slot) (exclusive : Evidence := .yes) (unspecified : Default := .equalNoOtherReading .yes) :
    Plan := ⟨book id entries exclusive unspecified, [], .yes⟩

def fixed (who : String) (n d : Nat) : Shares.Slot := slot who (.fraction (mkRat (Int.ofNat n) d))

def increasing (id : String) : Plan := flat id [fixed "Lea" 1 4, fixed "Mika" 1 8]
def reducing (id : String) : Plan := flat id [fixed "Lea" 2 3, fixed "Mika" 2 3]
def equal (id : String) : Plan := flat id [slot "Lea" .unspecified, slot "Mika" .unspecified]
def mixedFree (id : String) : Plan := flat id [fixed "Lea" 1 2, slot "Mika" .unspecified, slot "Nora" .unspecified]
def mixedFilled (id : String) : Plan := flat id [fixed "Lea" 1 2, fixed "Mika" 1 2, slot "Nora" .unspecified]

def byStatutoryDesignation (id : String) : Plan :=
  let l := aLegacy id
  let old := l.scope.gift
  let interpreted : TestamentaryDesignations.Gift :=
    ⟨old.will, old.clause, old.estate, old.deathAt, .yes, .yes, .yes, .yes⟩
  let s : Scope := ⟨interpreted, l.scope.benefit, l.scope.extent, .yes⟩
  let certificate : TestamentaryDesignations.StatutoryDesignation.Snapshot :=
    ⟨s.key.testator, s.key.estate, .atDeath, s.key.fall,
      [⟨⟨"Lea", ["Familienstamm L"], mkRat 2 3⟩, .yes⟩, ⟨⟨"Mika", ["Familienstamm M"], mkRat 1 3⟩, .yes⟩],
      .yes, .yes⟩
  let designation : TestamentaryDesignations.StatutoryDesignation.Facts :=
    ⟨interpreted, .statutoryHeirs, .yes, .withoutRelevantDeferral .yes, [certificate]⟩
  let b : Book := ⟨⟨s, .yes⟩, .item, [slot "Lea" .unspecified, slot "Mika" .unspecified], .yes, .yes, .yes,
    .alternative (.basedOnStatutoryDesignation designation .atDeath)⟩
  ⟨b, [], .yes⟩

def joint (id : String) : Plan :=
  let l := aLegacy id
  let group := "Gemeinsam zugewendete Hälfte"
  let outer := book id [⟨.joint group, "Gemeinsame Zuwendung", .yes, .fraction (mkRat 1 2)⟩,
    fixed "Nora" 1 2]
  let inner : Book :=
    ⟨l, .group group, [slot "Lea" .unspecified, slot "Mika" .unspecified],
      .yes, .yes, .yes, .equalNoOtherReading .yes⟩
  ⟨outer, [⟨group, inner, .yes⟩], .yes⟩

def flatBeforeLoss (id : String) : Plan :=
  flat id [fixed "Lea" 1 2, fixed "Mika" 1 3, fixed "Nora" 1 6]

def life (l : Legacy) (who : String) (state : Life.Status) : Life.Facts :=
  ⟨l, who, "Zuwendung an " ++ who, .yes, state⟩

def death (l : Legacy) (who : String) (when : Tick) (tie : Life.Tie := .unclear) : Life.Death :=
  ⟨l.scope.key, who, "Tod von " ++ who, Observed.at when, tie⟩

def exam (key : LossKey) (value : Evidence := .yes) : Accretion.Examination :=
  ⟨key, key.scope.extent, value⟩

def keep (key : LossKey) (who : String) (value : Evidence := .yes) : Accretion.Continuance :=
  ⟨key, who, "Zuwendung an " ++ who, max key.scope.fall key.observedAt, value⟩

def fromPredecease (p : Plan) : Accretion.Facts :=
  let l := p.outer.legacy
  let d := death l "Lea" 15
  let key : LossKey := ⟨l.scope.key, "Lea", "Zuwendung an Lea", d.record, 15⟩
  let proof := exam key
  ⟨l, .fromPlan p, key, .predecease (life l "Lea" (.deadInRecord d)), .noneInThisScope proof,
    .missingAfterReview proof, [keep key "Mika", keep key "Nora"], .yes, if p.common.isEmpty then .yes else .unknown⟩

def fromPostFallRenunciation (p : Plan) : Accretion.Facts :=
  let l := p.outer.legacy
  let key : LossKey := ⟨l.scope.key, "Lea", "Zuwendung an Lea", "Ausschlagung Lea", 55⟩
  let e : Accretion.Election := ⟨key, "Karla", "Karla", Observed.at 55, .yes, .yes, .opening .yes⟩
  let proof := exam key
  ⟨l, .fromPlan p, key, .renunciation e, .noneInThisScope proof, .missingAfterReview proof,
    [keep key "Mika", keep key "Nora"], .yes, .yes⟩

def afterAcquiredDeath (p : Plan) : Accretion.Facts :=
  let l := p.outer.legacy
  let key : LossKey := ⟨l.scope.key, "Lea", "Zuwendung an Lea", "Tod nach Anfall", 60⟩
  let claims : Accretion.OtherLoss := ⟨key, Observed.at 60, "Tod lässt die bereits angefallene Forderung unberührt",
    .no, .unknown⟩
  let proof := exam key
  ⟨l, .fromPlan p, key, .other claims, .noneInThisScope proof, .missingAfterReview proof,
    [keep key "Mika", keep key "Nora"], .yes, .yes⟩

def burdenFor (a : Accretion.Facts) (cls : Separation.Kind) (role : Separation.Role := .towardsRecipient) :
    Separation.Facts :=
  let person := match role with
    | .towardsRecipient => "Mika"
    | .towardsDeparted => a.vacancy.departed
    | _ => "Nora"
  ⟨a, .allRemaining, "Mika", ⟨a.vacancy, "Mika", person, "Weitere Verfügung B03", "Restaurierung", role, cls, .yes⟩⟩

def verifiedSublegacy (a : Accretion.Facts) (who : String) : TestamentaryLegacyAllocation.Burden.Facts :=
  let g := a.scope.gift
  let subgift : TestamentaryDesignations.Gift := ⟨g.will, "Weitere Verfügung B03", g.estate, g.deathAt,
    .yes, .yes, .unknown, .yes⟩
  let scope : Scope := ⟨subgift, "Restaurierung", "Zweitzuwendung B03", .yes⟩
  let interpretation : TestamentaryLegacyAllocation.Burden.DirectionCheck :=
    ⟨scope.key, "Gesonderte Beschwer der Vermächtnisnehmerin", .yes⟩
  TestamentaryLegacyAllocation.Examples.burden scope who .legatee (.appoints interpretation who)

private def runCase (s : Scope) (description : String) (branches : List (Branch String)) (issues : List String := []) : PackageCase :=
  ({s.gift.will.review with description := description} : TestamentaryDesignations.Evaluation).toCase branches issues

private def sharesCase (p : Plan) (description : String) : PackageCase :=
  runCase p.outer.s description p.findings
    ["Die Anteile beziehen sich auf den konkret bezeichneten Gegenstand. Ein freier Teil verlangt eine eigenständige rechtliche Zuordnung."]

private def lifeCase (f : Life.Facts) (description : String) : PackageCase :=
  runCase f.legacy.scope description f.findings
    ["Nur die Unwirksamkeit wegen Vorversterbens ist geprüft. Der spätere Anfall oder andere Wirksamkeitsvoraussetzungen bleiben eigenständige Fragen."]

private def accrualCase (f : Accretion.Facts) (description : String) : PackageCase :=
  runCase f.scope description f.findings
    ["Erfasst ist eine einzelne rechtlich festgestellte Wegfallposition. Ursprüngliche Anteile, Zustand beim Übergang, Ersatzvermächtnis und tatsächlicher Erwerb erfordern die angegebenen Fallbefunde."]

private def specialCase (f : Separation.Facts) (description : String) : PackageCase :=
  runCase f.origin.scope description (f.origin.findings ++ [f.finding])
    ["Die Fiktion betrifft ausschließlich das konkret zugeordnete Vermächtnis oder die Auflage hinsichtlich des zusätzlichen Anteils."]

def cases : List PackageCase := [
  sharesCase (increasing "V2157-ausschliessliche-quoten-verhaeltnismaessig-erhoeht")
    "Lea und Mika sollen allein am Gemälde G beteiligt sein. Die ausdrücklich genannten Anteile von 1/4 und 1/8 erschöpfen G nicht.",
  sharesCase (flat "V2157-freier-teil-ohne-ausschliesslichkeit" [fixed "Lea" 1 4, fixed "Mika" 1 8] .no)
    "Lea und Mika sind nur mit bestimmten Bruchteilen bedacht. Ada wollte den Rest des Gegenstands in diesem Ausschnitt gerade nicht ihnen zuwenden.",
  sharesCase (reducing "V2157-ueberzeichnete-quoten-verhaeltnismaessig-gemindert")
    "Für das Gemälde G wurden Lea und Mika jeweils 2/3 zugewendet. Die festen Bruchteile übersteigen das Ganze.",
  sharesCase (equal "V2157-unbezifferte-anteile-im-zweifel-gleich")
    "Ada hat Lea und Mika denselben Gegenstand ohne Quoten vermacht. Andere Auslegungsregeln sind nach vollständiger Prüfung nicht einschlägig.",
  sharesCase (byStatutoryDesignation "V2157-abhilfe-auslegung-gesetzliche-vergleichsquoten")
    "Die ohne Bruchteil Bedachten sind in der Klausel als gesetzliche Erben bezeichnet. Der geprüfte Rechtsbefund bestimmt ihre Vergleichsanteile mit 2/3 und 1/3.",
  sharesCase (flat "V2157-unbezifferte-anteile-auslegung-offen" [slot "Lea" .unspecified, slot "Mika" .unspecified] .yes .unclear)
    "Zwei Bedachte sind bezeichnet. Welche Auslegungsregel mangels Quote greift, ist noch offen.",
  sharesCase (mixedFree "V2157-freier-teil-an-unbezifferte")
    "Leas Bruchteil steht mit 1/2 fest. Mika und Nora sind beide ohne Quote bedacht und teilen den freigebliebenen Anteil im bezeugten Zweifelsfall.",
  sharesCase (mixedFilled "V2157-kleinster-bruchteil-fuer-weitere-position")
    "Lea und Mika schöpfen mit je 1/2 den Gegenstand bereits aus. Auch Nora ist ohne Bruchteil bedacht.",
  sharesCase (joint "V2157-innere-quoten-in-gemeinschaftlicher-haelfte")
    "Lea und Mika sind zusammen auf eine einzige gemeinschaftliche Hälfte berufen. Die andere Hälfte fällt der eigenständig bedachten Nora zu.",
  let p := joint "V2157-gemeinschaftlicher-ausschnitt-offen"
  sharesCase {p with groupRecordComplete := .unknown}
    "Die gemeinschaftliche Hälfte ist bezeichnet. Die Fallakte bestätigt die Vollständigkeit der inneren Zuweisungen noch nicht.",
  accrualCase (fromPredecease (flatBeforeLoss "V2158-vorversterben-anteil-waechst-proportional-an"))
    "Lea verstirbt bei t=15 vor dem Erbfall t=20. Die verbleibenden Bedachten Mika und Nora haben festgelegte Ausgangsbruchteile von 1/3 und 1/6.",
  accrualCase (fromPredecease (joint "V2158-gemeinschaftliche-position-hat-vorrang"))
    "Lea fällt aus. Mika gehört zur selben gemeinschaftlichen Hälfte. Nora wurde mit der anderen Hälfte unabhängig davon bedacht.",
  accrualCase (fromPredecease (flat "V2158-zahlengleichheit-ohne-gemeinschaftlichen-anteil"
    [fixed "Lea" 1 3, fixed "Mika" 1 3, fixed "Nora" 1 3]))
    "Alle haben dieselbe Zahl als Quote. Die Verfügung weist jedem seinen eigenen Bruchteil zu und enthält keine gemeinschaftliche Position.",
  let f := fromPredecease (joint "V2158-fortbestand-eines-gruppenmitglieds-offen")
  accrualCase {f with currentOthers := [keep f.vacancy "Nora"]}
    "Mikas ursprüngliche Gruppenstellung ist belegt. Ihr Fortbestand im maßgeblichen Zeitpunkt ist noch ungeklärt.",
  let f := fromPredecease (flatBeforeLoss "V2158-ausschluss-durch-erblasserin")
  accrualCase {f with exclusion := .excludes (exam f.vacancy)}
    "Ada hat die Anwachsung des hier freiwillig oder unfreiwillig frei werdenden Bruchteils ausdrücklich ausgeschlossen.",
  let f := fromPredecease (flatBeforeLoss "V2158-ersatzvermaechtnis-schoepft-anteil-aus")
  accrualCase {f with substitute := .operative (exam f.vacancy) "Ruth" (mkRat 1 2) .yes}
    "Ruth ist für Leas konkreten Ausfall rechtlich als Ersatzvermächtnisnehmerin der ganzen freigewordenen Hälfte berufen.",
  let f := fromPredecease (flatBeforeLoss "V2158-teilersatz-und-restanwachung")
  accrualCase {f with substitute := .operative (exam f.vacancy) "Ruth" (mkRat 1 6) .yes}
    "Ruths geprüftes Ersatzvermächtnis erfasst ein Sechstel des Gegenstands. Der übrige Teil der freigewordenen Hälfte ist zur Anwachsung verfügbar.",
  let f := fromPredecease (flatBeforeLoss "V2158-moeglicher-ersatz-bleibt-offen")
  accrualCase {f with substitute := .unknown}
    "Leas Vorversterben und die Anteile sind belegt. Ob ein vorrangiges Ersatzvermächtnis besteht, bleibt offen.",
  accrualCase (fromPostFallRenunciation (flatBeforeLoss "V2158-wirksame-ausschlagung-nach-erbfall-mit-rueckwirkung"))
    "Leas wirksame Ausschlagung geht bei t=55 zu. Ihre für dieses Vermächtnis geprüfte Rechtswirkung bezieht den Anfall auf t=20 zurück.",
  accrualCase (afterAcquiredDeath (flatBeforeLoss "V2158-tod-nach-vollendetem-anfall-allein"))
    "Lea verstirbt bei t=60. Sie hatte die Forderung bereits erworben. Im Sachverhalt wird der Tod gerade nicht als Verlust dieser Position eingeordnet.",
  specialCase (burdenFor (fromPredecease (flatBeforeLoss "V2159-untervermaechtnis-am-konkreten-zuwachs"))
      (.sublegacyOnOriginalTestamentaryPosition .yes))
    "Mika wird durch ein genau zugeordnetes Untervermächtnis beschwert. Der Anwachsungszuwachs wird dafür als eigenes Vermächtnis behandelt.",
  let a := fromPredecease (flatBeforeLoss "V2159-untervermaechtnis-mit-gepruefter-beschwer")
  specialCase (burdenFor a (.sublegacy (verifiedSublegacy a "Mika")))
    "Die weitere Verfügung B03 beschwert nach der zugeordneten Prüfung von § 2147 die Vermächtnisnehmerin Mika. § 2159 behandelt Mikas festgestellten Zuwachs für genau diese Last eigenständig.",
  specialCase (burdenFor (fromPredecease (flatBeforeLoss "V2159-auflage-der-weggefallenen-stellung"))
      (.testamentaryCharge .yes) .towardsDeparted)
    "Die geprüfte Auflage belastet Leas ursprüngliche Position. Für diese Auflage erhält Mikas Anwachsungszuwachs die besondere Zuordnung.",
  specialCase (burdenFor (fromPredecease (flatBeforeLoss "V2159-ausgleichung-ist-keine-vermaechtnislast")) .equalization)
    "Die angegebene Frage betrifft ausschließlich eine Ausgleichung, die weder Vermächtnis noch Auflage ist.",
  specialCase (burdenFor (fromPredecease (flatBeforeLoss "V2159-fremde-auflage")) (.testamentaryCharge .yes) .unrelated)
    "Die bezeichnete Auflage beschwert weder Mika noch die weggefallene Lea.",
  let l := aLegacy "V2160-beguenstigte-vor-eroeffnung-verstorben"
  lifeCase (life l "Lea" (.deadInRecord (death l "Lea" 15)))
    "Leas Tod bei t=15 ist auf die tatsächlich ausgewählte Zuwendung bezogen. Der Erbfall tritt bei t=20 ein.",
  let l := aLegacy "V2160-dieselbe-zeitmarke-reihenfolge-offen"
  lifeCase (life l "Lea" (.deadInRecord (death l "Lea" 20)))
    "Das Todesereignis und der Erbfall tragen dieselbe Zeitmarke. Leas Lebensstatus beim Erbfall ist rechtlich nicht geklärt.",
  let l := aLegacy "V2160-dieselbe-zeitmarke-vorversterben-belegt"
  lifeCase (life l "Lea" (.deadInRecord (death l "Lea" 20 (.deceasedAtOpening .yes))))
    "Beide Vorgänge tragen dieselbe Zeitmarke. Der rechtlich geprüfte Lebensstatus belegt, dass Lea beim Erbfall bereits verstorben war.",
  let l := aLegacy "V2160-tod-nach-erbfall"
  lifeCase (life l "Lea" (.deadInRecord (death l "Lea" 55)))
    "Leas festgestellter Tod bei t=55 folgt dem ursprünglichen Erbfall t=20.",
  let l := aLegacy "V2160-spaeterer-tod-nur-behauptet"
  let d := death l "Lea" 55
  lifeCase (life l "Lea" (.deadInRecord {d with event := ⟨some 55, .unknown⟩}))
    "Ein späterer Tod ist in der Akte mit einer Zeitmarke angegeben. Der zugrunde liegende Todesnachweis ist offen.",
  let l := aLegacy "V2160-noch-ungezeugte-person-eigene-frage"
  lifeCase (life l "Nora" (.unconceived .yes))
    "Die in der Verfügung bedachte Person ist beim Erbfall noch nicht gezeugt. Der spätere Anfall verlangt die gesonderten gesetzlichen Voraussetzungen.",
  let l := aLegacy "V2160-person-erst-durch-spaeteres-ereignis"
  lifeCase (life l "Nora" (.determinedByLaterEvent .yes))
    "Ein erst nach dem Erbfall eintretendes Ereignis soll die Person des Bedachten bestimmen. Ob dieses Ereignis eintritt und Anfall auslöst, ist offen."]

private def quotas (p : Plan) : Option (List (String × Rat)) :=
  p.solution.map (fun r => r.positions.map (fun q => (q.person, q.amount)))

theorem proportional_allocation_preserves_the_exclusively_intended_item_scope :
    let increase := increasing "Beweis §2157 Erhöhung"
    let keepSet := flat "Beweis §2157 Rest" [fixed "Lea" 1 4, fixed "Mika" 1 8] .no
    let lower := reducing "Beweis §2157 Minderung"
    quotas increase = some [("Lea", mkRat 2 3), ("Mika", mkRat 1 3)] ∧
    quotas keepSet = some [("Lea", mkRat 1 4), ("Mika", mkRat 1 8)] ∧
    keepSet.solution.map (·.uncovered) = some (mkRat 5 8) ∧
    quotas lower = some [("Lea", mkRat 1 2), ("Mika", mkRat 1 2)] := by decide

theorem unspecified_and_mixed_slots_apply_the_bound_interpretation_and_use_the_least_share_if_filled :
    let free := mixedFree "Beweis §2092 Abs. 1"
    let occupied := mixedFilled "Beweis §2092 Abs. 2"
    let unquoted := equal "Beweis §2091"
    let special := byStatutoryDesignation "Beweis Auslegung §2066"
    let uncertain := flat "Beweis offene Auslegung" [slot "Lea" .unspecified, slot "Mika" .unspecified] .yes .unclear
    quotas free = some [("Lea", mkRat 1 2), ("Mika", mkRat 1 4), ("Nora", mkRat 1 4)] ∧
    quotas occupied = some [("Lea", mkRat 1 3), ("Mika", mkRat 1 3), ("Nora", mkRat 1 3)] ∧
    quotas unquoted = some [("Lea", mkRat 1 2), ("Mika", mkRat 1 2)] ∧
    quotas special = some [("Lea", mkRat 2 3), ("Mika", mkRat 1 3)] ∧
    quotas uncertain = none := by decide

theorem common_group_allocation_scales_only_the_internal_fractions :
    let p := joint "Beweis §2157 Gemeinschaftsanteil"
    let unknown := {p with groupRecordComplete := .unknown}
    quotas p = some [("Lea", mkRat 1 4), ("Mika", mkRat 1 4), ("Nora", mkRat 1 2)] ∧
    p.solution.map (·.uncovered) = some 0 ∧ quotas unknown = none := by decide

theorem common_share_priority_depends_on_shared_position_not_equal_numerical_fractions :
    let common := fromPredecease (joint "Beweis gleiche rechtliche Position")
    let separate := fromPredecease (flat "Beweis gleich hohe Einzelquoten"
      [fixed "Lea" 1 3, fixed "Mika" 1 3, fixed "Nora" 1 3])
    let uncertain := {common with currentOthers := [keep common.vacancy "Nora"]}
    common.additions .withinCommonShare = some [⟨"Mika", mkRat 1 4, mkRat 1 4, mkRat 1 2⟩] ∧
    common.additions .allRemaining = none ∧
    separate.additions .withinCommonShare = none ∧
    separate.additions .allRemaining = some
      [⟨"Mika", mkRat 1 3, mkRat 1 6, mkRat 1 2⟩, ⟨"Nora", mkRat 1 3, mkRat 1 6, mkRat 1 2⟩] ∧
    (uncertain.admitted .withinCommonShare).established = false ∧
    (uncertain.admitted .withinCommonShare).established false = false := by decide

theorem properly_scoped_exclusion_and_replacement_leave_only_the_residual_for_accretion :
    let a := fromPredecease (flatBeforeLoss "Beweis Teilersatz")
    let full := {a with substitute := .operative (exam a.vacancy) "Ruth" (mkRat 1 2) .yes}
    let part := {a with substitute := .operative (exam a.vacancy) "Ruth" (mkRat 1 6) .yes}
    let excluded := {a with exclusion := .excludes (exam a.vacancy)}
    let uncertain := {a with substitute := .unknown}
    let foreign := {a with substitute := .operative (exam {a.vacancy with event := "anderer Wegfall"}) "Ruth" (mkRat 1 2) .yes}
    a.statedQuotasAlsoAccrete.established = true ∧
    full.priority.established = true ∧ full.additions .allRemaining = none ∧
    part.additions .allRemaining = some
      [⟨"Mika", mkRat 1 3, mkRat 2 9, mkRat 5 9⟩, ⟨"Nora", mkRat 1 6, mkRat 1 9, mkRat 5 18⟩] ∧
    excluded.excludedHere.established = true ∧ excluded.additions .allRemaining = none ∧
    (uncertain.admitted .allRemaining).established false = false ∧
    foreign.priority.established = false ∧ (foreign.admitted .allRemaining).established false = false := by decide

theorem operative_renunciation_and_post_acquisition_death_are_distinct :
    let waived := fromPostFallRenunciation (flatBeforeLoss "Beweis Ausschlagung")
    let later := afterAcquiredDeath (flatBeforeLoss "Beweis Tod nach Anfall")
    let before := fromPredecease (flatBeforeLoss "Beweis Vorversterben")
    waived.vacancy.observedAt = 55 ∧ waived.reason.legalStart waived.scope waived.vacancy = some 20 ∧
    (waived.admitted .allRemaining).established = true ∧ later.vacancy.observedAt = 60 ∧
    later.lossApplicable.established false = true ∧ later.additions .allRemaining = none ∧
    before.vacancy.observedAt = 15 ∧ before.reason.legalStart before.scope before.vacancy = some 20 := by decide

theorem isolate_only_a_positive_gain_with_a_relevant_legacy_burden_or_charge :
    let r := fromPredecease (flatBeforeLoss "Beweis §2159 Sondervermächtnis")
    let additional := burdenFor r (.sublegacyOnOriginalTestamentaryPosition .yes)
    let charge := burdenFor r (.testamentaryCharge .yes) .towardsDeparted
    let unrelated := burdenFor r (.testamentaryCharge .yes) .unrelated
    let mereEqualization := burdenFor r .equalization
    let unknown := burdenFor r (.testamentaryCharge .unknown)
    let previouslyProved := burdenFor r (.sublegacy (verifiedSublegacy r "Mika"))
    let otherDebt := burdenFor r (.sublegacy (verifiedSublegacy r "Nora"))
    additional.share.map (·.gainedShare) = some (mkRat 1 3) ∧
    additional.asSeparateLegacy.established = true ∧ charge.asSeparateLegacy.established = true ∧
    unrelated.asSeparateLegacy.established false = true ∧ mereEqualization.asSeparateLegacy.established false = true ∧
    unknown.asSeparateLegacy.established = false ∧ unknown.asSeparateLegacy.established false = false ∧
    previouslyProved.asSeparateLegacy.established = true ∧ otherDebt.asSeparateLegacy.established = false := by decide

theorem predecease_requires_claimant_identity_and_survival_order_and_is_not_unborn_status :
    let l := aLegacy "Beweis §2160 Vorversterben"
    let prior := life l "Lea" (.deadInRecord (death l "Lea" 15))
    let later := life l "Lea" (.deadInRecord (death l "Lea" 55))
    let concurrent := life l "Lea" (.deadInRecord (death l "Lea" 20))
    let resolved := life l "Lea" (.deadInRecord (death l "Lea" 20 (.deceasedAtOpening .yes)))
    let unborn := life l "Lea" (.conceivedUnborn .yes)
    let unconceived := life l "Lea" (.unconceived .yes)
    let unrelated := life l "Lea" (.deadInRecord (death l "Mika" 15))
    let candidate := death l "Lea" 55
    let unsupported := life l "Lea" (.deadInRecord {candidate with event := ⟨some 55, .unknown⟩})
    prior.predeceased.established = true ∧ later.predeceased.established false = true ∧
    concurrent.predeceased.established = false ∧ concurrent.predeceased.established false = false ∧
    resolved.predeceased.established = true ∧ unborn.predeceased.established false = true ∧
    unconceived.predeceased.established false = true ∧ unconceived.otherPersonStatus.established = true ∧
    unrelated.predeceased.established = false ∧ unrelated.predeceased.established false = false ∧
    unsupported.predeceased.established = false ∧ unsupported.predeceased.established false = false := by decide

end Examples

def package : Package :=
  ⟨"testamentary-legacy-accretion", "BGB §§ 2157–2160 · Vermächtnisanteile, Anwachsung und Vorversterben", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryLegacyAccretion
