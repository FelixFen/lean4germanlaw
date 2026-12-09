import GermanLegalLean.Statutes.BGB.TestamentaryDesignations

namespace GermanLegalLean.BGB.TestamentaryHeirShares

open InheritanceAcceptance (Observed)
open TestamentaryDesignations (Gift DedicationShare)
open TestamentaryDesignations
open Std.Internal (Rat mkRat)

private def universalGiftId := "bgb.2087.1.1.whole-estate-or-fraction-is-heir-appointment"
private def individualAssetsId := "bgb.2087.2.1.specified-objects-do-not-presumptively-appoint-heir"
private def soleResidueId := "bgb.2088.1.1.statutory-residue-after-limited-sole-appointment"
private def severalResidueId := "bgb.2088.2.1.statutory-residue-after-limited-multiple-appointment"
private def increaseId := "bgb.2089.1.proportional-increase-for-exclusive-testamentary-heirs"
private def decreaseId := "bgb.2090.1.proportional-reduction-of-overallotted-fixed-fractions"
private def equalityId := "bgb.2091.1.equal-unspecified-shares-subject-to-interpretive-exceptions"
private def freePartId := "bgb.2092.1.1.unfractioned-heirs-receive-free-part"
private def minPartId := "bgb.2092.2.1.reduction-with-unfractioned-heirs-weighted-as-smallest-fixed-share"
private def jointShareId := "bgb.2093.1.proportional-rules-within-joint-share"
private def allAccrualId := "bgb.2094.1.1.proportional-accrual-when-intestacy-excluded"
private def jointPriorityId := "bgb.2094.1.2.joint-share-accrual-first"
private def partialAccrualId := "bgb.2094.2.1.partial-testamentary-accrual-only-within-joint-share"
private def excludedAccrualId := "bgb.2094.3.1.testator-may-exclude-accrual"

private def heirRef := "bgb.1937.1.appointment-by-will"
private def legacyRef := "bgb.1939.1.legacy"
private def substituteRef := "bgb.2099.1.substitute-heir-priority-over-accrual-reference"
private def renunciationRef := "bgb.1953.2.1.heir-as-if-renouncer-predeceased"
private def predeceasedRef := "bgb.2068.1.descendants-of-child-predeceased-at-execution"
private def replacementRef := "bgb.2069.1.descendants-replace-beneficiary-lost-after-execution"

private def fact (label : String) (evidence : Evidence) (refs : List String) : Guard := .fact label evidence refs
private def gap (label : String) (e : Evidence) (refs : List String) : Guard :=
  fact label (if e == .disputed then .disputed else .unknown) refs
private def openBy (label : String) (refs : List String) : Guard := fact label .unknown refs

private def emit (id subject outcome : String) (refs : List String) (g : Guard)
    (time : Option Tick := none) : Branch String := ⟨id, refs, subject, outcome, g, time⟩

private def distinct (names : List String) (minimum : Nat := 1) : Bool :=
  minimum ≤ names.length && names.all (!·.isEmpty) && names.eraseDups.length == names.length

private def sameWillContext (a b : Gift) : Bool :=
  a.will.id == b.will.id && a.will.testator == b.will.testator && a.estate == b.estate &&
    a.deathAt == b.deathAt && a.will.review.asOf == b.will.review.asOf

namespace Appointment

inductive Subject where
  | wholeEstate
  | estateFraction (part : Rat)
  | individualObjects (items : List String)
  | unclear | disputed
  deriving Repr

structure Facts where
  gift : Gift
  beneficiary : String
  subject : Subject := .unclear
  legallyCharacterizedAtScope : Evidence := .unknown
  namedAsHeir : Evidence := .unknown
  deriving Repr

def Facts.guard (f : Facts) (refs : List String) : Guard := .all [f.gift.guard refs,
  .check "Die bedachte Person ist eindeutig bestimmt" !f.beneficiary.isEmpty,
  fact "Gegenstand der Zuwendung wurde im bezeichneten Umfang nach dem Willen des Erblassers rechtlich eingeordnet"
    f.legallyCharacterizedAtScope refs]

def Facts.heirAppointment (f : Facts) : Guard :=
  let refs := [universalGiftId, heirRef]
  .all [f.guard refs, match f.subject with
    | .wholeEstate => .top
    | .estateFraction q => .check "Zuwendung ist ein positiver Bruchteil des gesamten Nachlasses" (0 < q && q ≤ 1)
    | .individualObjects _ => .bottom
    | .unclear => openBy "Vermögen oder Bruchteil des Vermögens als Zuwendungsgegenstand ist geklärt" refs
    | .disputed => fact "Rechtsnatur des Zuwendungsgegenstands ist streitig" .disputed refs]

def Facts.presumptiveNonHeir (f : Facts) : Guard :=
  let refs := [individualAssetsId, legacyRef]
  .all [f.guard refs, f.gift.inDoubt refs, match f.subject with
    | .individualObjects items => .check "Einzeln zugewendete Gegenstände sind konkret erfasst" (distinct items)
    | .wholeEstate | .estateFraction _ => .bottom
    | .unclear => openBy "Gegenstand der Zuwendung sind ausschließlich einzelne Gegenstände" refs
    | .disputed => fact "Rechtsnatur des Zuwendungsgegenstands ist streitig" .disputed refs]

def Facts.findings (f : Facts) : List (Branch String) :=
  let names := match f.namedAsHeir with
    | .yes => "Die Klausel verwendet die Bezeichnung Erbe."
    | .no => "Die Klausel verwendet keine Erbenbezeichnung."
    | .unknown => "Die Bezeichnung ist ungeklärt."
    | .disputed => "Die Bezeichnung ist streitig."
  [emit "2087-universal-gift-constitutes-heir-appointment" f.beneficiary
    ("Die Zuwendung des Vermögens oder eines Bruchteils ist als Erbeinsetzung einzuordnen. " ++ names)
    [universalGiftId, heirRef] f.heirAppointment (some f.gift.deathAt),
   emit "2087-designation-of-individual-objects-presumptively-no-heir-appointment" f.beneficiary
    ("Aus der Zuwendung ausschließlich einzelner Gegenstände folgt im Zweifel keine Erbeinsetzung. " ++ names)
    [individualAssetsId, legacyRef] f.presumptiveNonHeir (some f.gift.deathAt)]

end Appointment

namespace Allocation

inductive Holder where
  | person (id : String)
  | joint (id : String)
  deriving BEq, DecidableEq, Repr

def Holder.name : Holder → String
  | .person id | .joint id => id

def Holder.label : Holder → String
  | .person id => id
  | .joint id => "gemeinschaftlicher Erbteil " ++ id

def Holder.person? : Holder → Option String
  | .person id => some id
  | .joint _ => none

inductive Terms where
  | fraction (quota : Rat)
  | unspecified
  | unclear | disputed
  deriving Repr

structure Seat where
  holder : Holder
  clause : String
  appointedToThisPosition : Evidence := .unknown
  terms : Terms := .unclear
  deriving Repr

def Seat.initialFraction (s : Seat) : Option Rat := match s.terms with
  | .fraction q => some q
  | _ => none

def Seat.unspecified (s : Seat) : Bool := match s.terms with
  | .unspecified => true
  | _ => false

def Seat.termsChecked (s : Seat) : Bool := match s.terms with
  | .fraction _ | .unspecified => true
  | _ => false

def Seat.guard (s : Seat) (refs : List String) : Guard := .all [
  .check "Berufene Position und zugehörige Einsetzungsverfügung sind bezeichnet" (!s.holder.name.isEmpty && !s.clause.isEmpty),
  fact "Die benannte Position ist bei der ausgewählten testamentarischen Einsetzung rechtlich festgestellt"
    s.appointedToThisPosition refs,
  match s.terms with
  | .fraction q => .check "Festgelegter Anteil ist positiv und höchstens eins im bezeichneten Bezugsumfang" (0 < q && q ≤ 1)
  | .unspecified => .top
  | .unclear => openBy "Festgelegter Bruchteil oder Einsetzung ohne Bruchteil ist für diese Position festgestellt" refs
  | .disputed => fact "Maßgeblicher Bruchteil der Position ist streitig" .disputed refs]

inductive Scope where
  | estate
  | jointShare (group : String)
  deriving BEq, Repr

def Scope.label (s : Scope) (g : Gift) : String := match s with
  | .estate => g.estate
  | .jointShare id => "gemeinschaftlicher Erbteil " ++ id

inductive UnequalDistribution where
  | basedOnStatutoryDesignation (facts : StatutoryDesignation.Facts) (frame : Timing.Kind)
  | basedOnStems (facts : Stems.Facts) (beforeExecution : Bool)
  deriving Repr

inductive Default where
  | equalNoOtherReading (exceptionsReviewedAndAbsent : Evidence)
  | alternative (value : UnequalDistribution)
  | unclear | disputed
  deriving Repr

structure Ledger where
  gift : Gift
  scope : Scope
  seats : List Seat := []
  fullAppointmentRosterChecked : Evidence := .unknown
  exclusiveIntent : Evidence := .unknown
  singletonIncreaseApplies : Evidence := .unknown
  distributionForUnspecified : Default := .unclear
  deriving Repr

structure Portion where
  holder : Holder
  amount : Rat
  deriving Repr, DecidableEq

def Portion.scale (p : Portion) (ratio : Rat) : Portion := ⟨p.holder, p.amount * ratio⟩

def Portion.sum (ps : List Portion) : Rat := ps.foldl (fun x p => x + p.amount) 0

private def describe (parts : List Portion) : String :=
  String.intercalate ", " (parts.map (fun p => s!"{p.holder.label} mit {p.amount}"))

structure Result where
  portions : List Portion
  statutoryResidue : Rat
  deriving Repr, DecidableEq

def Result.total (r : Result) : Rat := Portion.sum r.portions + r.statutoryResidue

def Result.brief (r : Result) : String :=
  if r.statutoryResidue > 0 then s!"{describe r.portions}. Der gesetzliche Restanteil beträgt {r.statutoryResidue}."
  else s!"{describe r.portions}."

def Ledger.guard (f : Ledger) (refs : List String) : Guard := .all [f.gift.guard refs,
  if f.fullAppointmentRosterChecked == .yes then .top else
    gap "Vollständiger Kreis testamentarisch eingesetzter Positionen für diesen Bezugsumfang ist geprüft"
      f.fullAppointmentRosterChecked refs,
  .check "Alle erfassten Personen und gemeinschaftlichen Positionen sind eindeutig bezeichnet"
    (distinct (f.seats.map (·.holder.name)) (if f.fullAppointmentRosterChecked == .yes then 1 else 0)),
  .all (f.seats.map (·.guard refs))]

def Ledger.shape (f : Ledger) (label : String) (calculated : Bool) : Guard :=
  if f.fullAppointmentRosterChecked == .yes && f.seats.all Seat.termsChecked then .check label calculated else .top

def Ledger.fixed (f : Ledger) : List Portion := f.seats.filterMap (fun x =>
  x.initialFraction.map (fun q => ⟨x.holder, q⟩))

def Ledger.unfixed (f : Ledger) : List Holder := (f.seats.filter (·.unspecified)).map (·.holder)

def Ledger.initialSum (f : Ledger) : Rat := Portion.sum f.fixed

def Ledger.lowestFixed (f : Ledger) : Option Rat := match f.fixed with
  | [] => none
  | first :: rest => some (rest.foldl (fun best item => if item.amount < best then item.amount else best) first.amount)

def Ledger.allFixed (f : Ledger) : Bool := !f.fixed.isEmpty && f.fixed.length == f.seats.length

def Ledger.allUnfixed (f : Ledger) : Bool := !f.unfixed.isEmpty && f.unfixed.length == f.seats.length

def Ledger.mixed (f : Ledger) : Bool := !f.fixed.isEmpty && !f.unfixed.isEmpty

def Ledger.onlyOnePerson (f : Ledger) : Bool := match f.seats with
  | [s] => s.holder.person?.isSome
  | _ => false

def Ledger.intendedExclusive (f : Ledger) (refs : List String) : Guard :=
  fact "Nach dem rechtlich geprüften Willen sollen die eingesetzten Positionen allein an diesem Bezugsumfang beteiligt sein"
    f.exclusiveIntent refs

def Ledger.residue (f : Ledger) (single : Bool) : Guard :=
  let refs := [if single then soleResidueId else severalResidueId]
  .all [f.guard refs, .check "Die Quotenprüfung betrifft die gesamte Erbschaft" (f.scope == .estate),
    f.shape "Ausschließlich feste Bruchteile und die einschlägige Zahl der Einsetzungen liegen vor"
      (f.allFixed && (f.onlyOnePerson == single)),
    f.shape "Die festgelegten Bruchteile erschöpfen den Nachlass nicht" (f.initialSum < 1),
    .deny (f.intendedExclusive refs)]

def Ledger.increase (f : Ledger) : Guard :=
  let refs := [increaseId]
  .all [f.guard refs, f.shape "Alle Einsetzungen benennen Bruchteile, die den geprüften Bezugsumfang nicht erschöpfen"
    (f.allFixed && f.initialSum < 1), f.intendedExclusive refs,
    if f.onlyOnePerson then fact "Verhältnismäßige Erhöhung für diese einzige ausdrücklich exklusive Einsetzung ist rechtlich vorgeprüft"
      f.singletonIncreaseApplies refs else .top]

theorem Ledger.residue_incompatible_with_increase (f : Ledger) (single : Bool) :
    ¬ ((f.residue single).Holds true ∧ f.increase.Holds true) := by
  intro ⟨residue, increase⟩
  simp only [Ledger.residue, Ledger.increase, Guard.all, Guard.Holds, Guard.deny, if_true] at residue increase
  have nonexclusive : f.exclusiveIntent = .no := by
    simpa [Ledger.intendedExclusive, fact, Guard.fact, Guard.Holds] using residue.2.2.2.2
  have exclusive : f.exclusiveIntent = .yes := by
    simpa [Ledger.intendedExclusive, fact, Guard.fact, Guard.Holds] using increase.2.2.1
  rw [exclusive] at nonexclusive
  cases nonexclusive

def Ledger.decrease (f : Ledger) : Guard :=
  let refs := [decreaseId]
  .all [f.guard refs, f.shape "Alle Quoten sind festgelegt und ergeben zusammen mehr als den gesamten Bezugsumfang"
    (f.allFixed && 1 < f.initialSum)]

def Ledger.exact (f : Ledger) : Guard := .all [f.guard [heirRef],
  f.shape "Alle festgelegten Positionen schöpfen den geprüften Bezugsumfang genau aus" (f.allFixed && f.initialSum == 1)]

def Ledger.fixedRemainder (f : Ledger) : Rat := 1 - f.initialSum

def Ledger.statWeights (f : Ledger) (other : UnequalDistribution) : Option (List DedicationShare) :=
  match other with
  | .basedOnStatutoryDesignation s frame =>
      if sameWillContext f.gift s.gift && f.gift.clause == s.gift.clause then s.quotaShares frame else none
  | .basedOnStems s before =>
      let verified := if before then s.predeceasedChild else s.lossAfterExecution
      if sameWillContext f.gift s.gift && f.gift.clause == s.gift.clause && verified.established then
        some s.successors.distribution else none

def Ledger.unfixedWeights (f : Ledger) : Option (List Portion) :=
  match f.unfixed with
  | [] => none
  | [one] => some [⟨one, 1⟩]
  | people => match f.distributionForUnspecified with
    | .equalNoOtherReading .yes => some (people.map (fun p => ⟨p, mkRat 1 people.length⟩))
    | .alternative selected => do
      let shares ← f.statWeights selected
      let names := shares.map (·.recipient)
      let portions : List Portion := shares.map (fun x => ⟨.person x.recipient, x.relativePart⟩)
      if distinct names && names.length == people.length && people.all (fun p => p.person?.any names.contains) &&
          portions.all (fun p => 0 < p.amount) && Portion.sum portions == 1 then some portions else none
    | _ => none

def Ledger.weightSources (f : Ledger) : List String := match f.distributionForUnspecified with
  | .alternative (.basedOnStatutoryDesignation s kind) => s.ref kind
  | .alternative (.basedOnStems _ before) => [if before then predeceasedRef else replacementRef]
  | _ => []

def Ledger.weightReview (f : Ledger) (refs : List String) : Guard :=
  if f.unfixed.length == 1 then .top else match f.distributionForUnspecified with
    | .equalNoOtherReading e =>
        if e == .yes then fact "Vorrangige Auslegungsregeln für diesen Kreis wurden geprüft und sind nicht einschlägig" e refs
        else gap "Eine vorrangige Auslegung für diesen Kreis ist vollständig geprüft" e refs
    | .alternative selected =>
        let derived := match selected with
          | .basedOnStatutoryDesignation s kind => (s.finding kind).guard
          | .basedOnStems s before => if before then s.predeceasedChild else s.lossAfterExecution
        .all [derived,
          if (f.unfixedWeights).isSome then .top else
            openBy "Geltungsumfang und Personen der ausgewählten Auslegungsregel müssen genau diese Einsetzungen erfassen"
              (refs ++ f.weightSources)]
    | .disputed => fact "Aufteilung der Einsetzungen ohne Bruchteil ist streitig" .disputed refs
    | .unclear => openBy "Aufteilung im genau zugeordneten Kreis der Einsetzungen ohne Bruchteil bleibt zu bestimmen" refs

def Ledger.allUnspecified (f : Ledger) : Guard := .all [f.guard [equalityId],
  f.shape "Mehrere Einsetzungen haben weder bestimmte Einzel- noch Gruppenbruchteile im geprüften Bezugsumfang"
    (f.allUnfixed && 2 ≤ f.seats.length), f.weightReview [equalityId]]

def Ledger.singleUnspecified (f : Ledger) : Guard := .all [f.guard [heirRef],
  f.shape "Einzige eingesetzte Person ist ohne Bruchteil eingesetzt" (f.allUnfixed && f.onlyOnePerson),
  f.intendedExclusive [heirRef]]

def Ledger.freeForUnfixed (f : Ledger) : Guard := .all [f.guard [freePartId],
  f.shape "Es gibt Einsetzungen mit und ohne Bruchteile, und ein positiver Teil bleibt frei"
    (f.mixed && f.initialSum < 1)]

def Ledger.exhaustedWithUnfixed (f : Ledger) : Guard := .all [f.guard [minPartId],
  f.shape "Bestimmte Bruchteile erschöpfen den gesamten Bezugsumfang und Einsetzungen ohne Bruchteil bestehen"
    (f.mixed && 1 ≤ f.initialSum)]

def Ledger.scaleGiven (f : Ledger) : Result := ⟨f.fixed.map (·.scale (1 / f.initialSum)), 0⟩

def Ledger.scaleWithSmallest (f : Ledger) : Option Result := do
  let least ← f.lowestFixed
  let weighted := f.fixed ++ f.unfixed.map (fun p => ⟨p, least⟩)
  return ⟨weighted.map (·.scale (1 / Portion.sum weighted)), 0⟩

def Ledger.ratioFindings (f : Ledger) : List (Branch (Option Result)) :=
  let subject := f.scope.label f.gift
  let residual : Option Result := some ⟨f.fixed, f.fixedRemainder⟩
  let forOpen := f.unfixedWeights.map (fun ps => (⟨ps, 0⟩ : Result))
  let forMixed := f.unfixedWeights.map (fun ps => (⟨f.fixed ++ ps.map (·.scale f.fixedRemainder), 0⟩ : Result))
  [⟨"2088-statutory-residue-with-sole-limited-appointment", [soleResidueId], subject, residual, f.residue true, none⟩,
   ⟨"2088-statutory-residue-with-several-limited-appointments", [severalResidueId], subject, residual, f.residue false, none⟩,
   ⟨"2089-increase-fixed-shares-in-relative-proportion", [increaseId], subject, some f.scaleGiven, f.increase, none⟩,
   ⟨"2090-reduce-overallotted-fixed-shares-proportionally", [decreaseId], subject, some f.scaleGiven, f.decrease, none⟩,
   ⟨"fixed-fractions-cover-the-whole-scope", [heirRef], subject, some ⟨f.fixed, 0⟩, f.exact, none⟩,
   ⟨"2091-distribute-fully-unfractioned-positions", equalityId :: f.weightSources, subject, forOpen, f.allUnspecified, none⟩,
   ⟨"sole-exclusive-unfractioned-appointment", [heirRef], subject, forOpen, f.singleUnspecified, none⟩,
   ⟨"2092-apportion-free-residue-to-unfractioned-positions", freePartId :: f.weightSources, subject, forMixed,
      .all [f.freeForUnfixed, f.weightReview [freePartId, equalityId]], none⟩,
   ⟨"2092-scale-and-give-unfractioned-positions-smallest-allocated-weight", [minPartId], subject,
      f.scaleWithSmallest, f.exhaustedWithUnfixed, none⟩]

def Ledger.solution (f : Ledger) : Option Result :=
  match (supportedBranches f.ratioFindings).map (·.outcome) with
  | [single] => single
  | _ => none

def Ledger.findings (f : Ledger) : List (Branch String) :=
  f.ratioFindings.map (fun b => b.map (fun r =>
    if b.supported then (r.map Result.brief).getD "Die Berechnung bleibt offen."
    else "Die Quotenverteilung dieses Zweigs ist im ausgewiesenen Bezugsumfang nicht gestützt.")) ++
  [emit "2092-unfractioned-positions-collectively-take-free-part" (f.scope.label f.gift)
    (if f.freeForUnfixed.established then s!"Der Anteil für die Einsetzungen ohne Bruchteil beträgt zusammen {f.fixedRemainder}."
     else "Geprüft ist der mögliche freie Rest für die Einsetzungen ohne Bruchteil.")
    [freePartId] f.freeForUnfixed]

end Allocation

namespace JointShare

open Allocation (Ledger Holder Portion Result Scope)

structure Facts where
  outer : Ledger
  inner : Ledger
  group : String
  jointlyAppointedToTheSameFraction : Evidence := .unknown
  deriving Repr

def Facts.linked (f : Facts) : Guard :=
  let refs := [jointShareId]
  let innerPeople := f.inner.seats.filterMap (·.holder.person?)
  let outerPeople := f.outer.seats.filterMap (·.holder.person?)
  let selected := f.outer.seats.filter (·.holder == .joint f.group)
  .all [f.outer.guard refs, f.inner.guard refs,
    .check "Erbschaft und gemeinschaftlicher Erbteil sind demselben Testament und Stichtag zugeordnet"
      (sameWillContext f.outer.gift f.inner.gift && f.outer.scope == .estate && f.inner.scope == .jointShare f.group && !f.group.isEmpty),
    fact "Der Erblasser setzte mehrere Personen gemeinsam auf diesen einen Bruchteil ein"
      f.jointlyAppointedToTheSameFraction refs,
    match selected with
    | [position] => match position.terms with
      | .fraction _ => .top
      | .unspecified => .bottom
      | .unclear => openBy "Der bezeichnete gemeinschaftliche Bruchteil der Erbschaft ist festgestellt" refs
      | .disputed => fact "Der gemeinschaftliche Bruchteil ist streitig" .disputed refs
    | [] => if f.outer.fullAppointmentRosterChecked == .yes then .bottom else
        gap "Gemeinschaftliche Einsetzung ist im äußeren Bestand zugeordnet" f.outer.fullAppointmentRosterChecked refs
    | _ => fact "Mehrere Ausgangspositionen wurden derselben gemeinschaftlichen Quote zugeordnet" .disputed refs,
    if f.inner.fullAppointmentRosterChecked == .yes then
      .check "Der bezifferte gemeinsame Anteil ist unter mehreren verschiedenen, direkt benannten Personen zu verteilen"
        (2 ≤ innerPeople.length && innerPeople.length == f.inner.seats.length &&
          !(innerPeople.any outerPeople.contains))
    else .top]

def Facts.calculated (f : Facts) : Guard := .all [f.linked,
  if f.outer.solution.isSome then .top else openBy "Der Anteil der gemeinschaftlichen Position am Nachlass ist bestimmbar" [jointShareId],
  if f.inner.solution.isSome then .top else openBy "Vorliegende Ergebnisse aus §§ 2089–2092 für den gemeinschaftlichen Anteil sind geklärt" [jointShareId]]

def Facts.expanded (f : Facts) : Option Result := do
  if !f.calculated.established then none else
    let outer ← f.outer.solution
    let inner ← f.inner.solution
    let position ← outer.portions.find? (·.holder == .joint f.group)
    let scaled := inner.portions.map (·.scale position.amount)
    some ⟨outer.portions.flatMap (fun p => if p.holder == .joint f.group then scaled else [p]), outer.statutoryResidue⟩

def Facts.findings (f : Facts) : List (Branch String) :=
  [emit "2093-apply-selected-fractional-rules-within-one-joint-share" f.group
    (match f.expanded with
     | some result => "Im geprüften gemeinschaftlichen Erbteil gelten §§ 2089–2092 entsprechend. Anteile am Nachlass ergeben " ++ result.brief
     | none => "Aufteilung des gemeinschaftlichen Bruchteils hängt vom rechtlich geklärten Gruppenbestand und den Rechenergebnissen ab.")
    [jointShareId] f.calculated] ++
  (f.inner.findings.map (fun b => ⟨b.id, jointShareId :: b.sources, b.subject, b.outcome, .all [f.linked, b.guard], none⟩))

end JointShare

namespace Accrual

open Allocation (Ledger Holder Portion Result)

structure Position where
  person : String
  appointmentClause : String
  group : Option String := none
  quota : Rat
  deriving Repr, DecidableEq

structure Layout where
  positions : List Position
  statutoryResidue : Rat
  deriving Repr

def Layout.total (f : Layout) : Rat := f.positions.foldl (fun sum position => sum + position.quota) f.statutoryResidue

inductive Source where
  | computedWholeEstate (allocation : Ledger)
  | computedJointShare (allocation : JointShare.Facts)
  | prechecked (gift : Gift) (layout : Layout) (legallyVerified : Evidence)
  deriving Repr

private def positionFor (outer : Ledger) (inner : Option (String × Ledger)) (amount : Portion) : Option Position := do
  let person ← amount.holder.person?
  let foundInner := inner.bind (fun (id, roll) =>
    (roll.seats.find? (·.holder == amount.holder)).map (fun seat => (id, seat.clause)))
  match foundInner with
  | some (group, clause) => some ⟨person, clause, some group, amount.amount⟩
  | none => (outer.seats.find? (·.holder == amount.holder)).map (fun seat => ⟨person, seat.clause, none, amount.amount⟩)

private def fromResult (outer : Ledger) (inner : Option (String × Ledger)) (result : Result) : Option Layout :=
  let active := result.portions.filterMap (positionFor outer inner)
  if active.length == result.portions.length then some ⟨active, result.statutoryResidue⟩ else none

def Source.layout (s : Source) (g : Gift) : Option Layout := match s with
  | .computedWholeEstate f => do
      if !sameWillContext f.gift g || f.scope != .estate then none else
        let result ← f.solution
        fromResult f none result
  | .computedJointShare f => do
      if !sameWillContext f.outer.gift g then none else
        let result ← f.expanded
        fromResult f.outer (some (f.group, f.inner)) result
  | .prechecked linked checked .yes => if sameWillContext linked g then some checked else none
  | .prechecked _ _ _ => none

inductive Coverage where
  | exclusivelyTestamentary (legallyExcludedIntestacy : Evidence)
  | statutoryResidue (legalIntestacyOnResidue : Evidence)
  | unclear | disputed
  deriving Repr

inductive LossKind where
  | renunciation | other | unclear | disputed
  deriving Repr

structure Vacancy where
  person : String
  appointmentClause : String
  group : Option String := none
  kind : LossKind := .unclear
  event : Observed := {}
  lostExactlyThisAppointment : Evidence := .unknown
  checkedPlanJustBeforeLoss : Evidence := .unknown
  onlyOneVacancyInReviewedScope : Evidence := .unknown
  deriving Repr

structure ScopedOrder where
  will : String
  person : String
  appointmentClause : String
  group : Option String := none
  applies : Evidence := .unknown
  deriving Repr

structure Facts where
  gift : Gift
  source : Source
  coverage : Coverage := .unclear
  vacancy : Vacancy
  testamentaryExclusion : Option ScopedOrder := none
  substituteHasPriority : Option ScopedOrder := none
  deriving Repr

def Facts.layout (f : Facts) : Option Layout := f.source.layout f.gift

def Facts.planKnown (f : Facts) (refs : List String) : Guard :=
  match f.layout with
  | none => match f.source with
    | .prechecked _ _ e => missingPlan e
    | _ => missingPlan .unknown
  | some l => .check "Quotenbestand erfasst mehrere getrennte Personen mit positiven Quoten und einer vollständigen Nachlasssumme"
      (distinct (l.positions.map (·.person)) 2 && l.positions.all (fun p => !p.appointmentClause.isEmpty &&
        0 < p.quota && p.group.all (!·.isEmpty)) && l.statutoryResidue ≥ 0 && l.total == 1)
where
  missingPlan e := gap "Vollständiger personell aufgelöster Quotenbestand vor dem Wegfall ist geklärt" e refs

def Facts.departed (f : Facts) : Option Position := do
  let l ← f.layout
  l.positions.find? fun p => p.person == f.vacancy.person && p.appointmentClause == f.vacancy.appointmentClause &&
    p.group == f.vacancy.group

def Facts.vacancyGuard (f : Facts) (refs : List String) : Guard :=
  let v := f.vacancy
  let g := f.gift
  .all [g.guard refs, f.planKnown refs,
    .check "Wegfall betrifft eine konkret bezeichnete eingesetzte Person und Verfügung"
      (!v.person.isEmpty && !v.appointmentClause.isEmpty),
    f.layout.elim (openBy "Wegfallende Position ist dem maßgeblichen Bestand zugeordnet" refs)
      (fun _ => .check "Wegfall betrifft genau diese Person, ihre Einsetzung und gegebenenfalls ihren gemeinschaftlichen Erbteil"
        f.departed.isSome),
    v.event.byTime "Rechtlich erheblicher Wegfall ist tatsächlich eingetreten" g.will.review.asOf refs,
    match v.event.time with
    | some t => if g.deathAt == t then openBy "Verhältnis des Wegfalls zum Erbfall bei gleicher Zeitmarke ist geklärt" refs
      else .top
    | none => openBy "Wegfall ist zeitlich bestimmt" refs,
    match v.kind with
    | .renunciation => fact "Die wirksame Ausschlagung beseitigt die konkret ausgewiesene testamentarische Position"
        v.lostExactlyThisAppointment (renunciationRef :: refs)
    | .other => fact "Das belegte Ereignis führt gerade bei dieser testamentarischen Position rechtlich zum Wegfall"
        v.lostExactlyThisAppointment refs
    | .unclear => openBy "Rechtlicher Grund des Wegfalls ist zugeordnet" refs
    | .disputed => fact "Rechtlicher Grund des Wegfalls ist streitig" .disputed refs,
    fact "Die verwendete Quotenakte gilt im für diesen Wegfall rechtlich maßgeblichen Ausgangszustand"
      v.checkedPlanJustBeforeLoss refs,
    fact "Der geprüfte Ausschnitt enthält genau den bezeichneten Wegfall und keine weitere offene Auswahl konkurrierender Ausfälle"
      v.onlyOneVacancyInReviewedScope refs]

def Facts.orderFor (f : Facts) (given : Option ScopedOrder) (label : String) (refs : List String) : Guard :=
  match given with
  | some o => if o.will == f.gift.will.id && o.person == f.vacancy.person &&
        o.appointmentClause == f.vacancy.appointmentClause && o.group == f.vacancy.group then fact label o.applies refs
      else gap (label ++ ". Zugehörigkeit zur ausgewählten weggefallenen Stellung wird geprüft.") o.applies refs
  | none => openBy label refs

def Facts.accrescenceExcluded (f : Facts) : Guard :=
  f.orderFor f.testamentaryExclusion "Der Erblasser hat die Anwachsung für genau diese Position ausgeschlossen" [excludedAccrualId]

def Facts.substitutePriority (f : Facts) : Guard := f.orderFor f.substituteHasPriority
  "Ein Ersatzerbe hat nach rechtlicher Prüfung Vorrang für genau diese weggefallene Stellung" [substituteRef]

def Facts.coverageIs (f : Facts) (exclusive : Bool) (refs : List String) : Guard :=
  let measured := f.layout.elim (openBy "Rechnerischer verbleibender gesetzlicher Erbteil ist bekannt" refs)
    (fun l => .check "Geprüfter rechnerischer Restanteil ist mit der ausgewählten gesetzlichen Erbfolge vereinbar"
      (if exclusive then l.statutoryResidue == 0 else l.statutoryResidue > 0))
  .all [measured, match f.coverage with
    | .exclusivelyTestamentary e => if exclusive then
        fact "Die testamentarische Einsetzung schließt die gesetzliche Erbfolge im geprüften Bestand aus" e refs else .bottom
    | .statutoryResidue e => if exclusive then .bottom else
        fact "Im nicht testamentarisch verfügten Teil findet die gesetzliche Erbfolge statt" e refs
    | .unclear => openBy "Gesetzlicher Rest oder Ausschluss gesetzlicher Erbfolge ist rechtlich bestimmt" refs
    | .disputed => fact "Gesetzlicher Rest oder Ausschluss gesetzlicher Erbfolge ist streitig" .disputed refs]

def Facts.remaining (f : Facts) : List Position :=
  (f.layout.map (·.positions)).getD [] |>.filter (·.person != f.vacancy.person)

def Facts.sameJointGroup (f : Facts) : List Position := match f.vacancy.group with
  | some group => f.remaining.filter (·.group == some group)
  | none => []

def Facts.groupDetermined (f : Facts) (present : Bool) (refs : List String) : Guard :=
  if f.layout.isSome then .check "Vorrangfähig sind nur verbleibende Personen derselben gemeinschaftlichen Quote"
    (!f.sameJointGroup.isEmpty == present) else openBy "Verbleibender Kreis desselben gemeinschaftlichen Erbteils ist bestimmt" refs

inductive Route where
  | fullJointPriority | partialJointOnly | allRemaining
  deriving Repr

def Route.refs : Route → List String
  | .fullJointPriority => [allAccrualId, jointPriorityId]
  | .partialJointOnly => [partialAccrualId]
  | .allRemaining => [allAccrualId]

def Facts.beneficiaries (f : Facts) (route : Route) : List Position := match route with
  | .fullJointPriority | .partialJointOnly => f.sameJointGroup
  | .allRemaining => f.remaining

def Facts.admitted (f : Facts) (route : Route) : Guard :=
  let refs := route.refs
  .all [f.vacancyGuard refs, .deny f.accrescenceExcluded, .deny f.substitutePriority,
    match route with
    | .fullJointPriority => .all [f.coverageIs true refs, f.groupDetermined true refs]
    | .partialJointOnly => .all [f.coverageIs false refs, f.groupDetermined true refs]
    | .allRemaining => .all [f.coverageIs true refs, f.groupDetermined false refs,
        if f.layout.isSome then .check "Weitere testamentarisch eingesetzte Positionen verbleiben" !f.remaining.isEmpty
        else openBy "Verbleibender testamentarischer Erbenkreis ist geklärt" refs]]

structure Increase where
  person : String
  previous : Rat
  increment : Rat
  increased : Rat
  deriving Repr, DecidableEq

def Increase.sum (xs : List Increase) : Rat := xs.foldl (fun total x => total + x.increment) 0

def Facts.additions (f : Facts) (route : Route) : Option (List Increase) := do
  if !(f.admitted route).established then none else
    let vacancy ← f.departed
    let beneficiaries := f.beneficiaries route
    let total := beneficiaries.foldl (fun q p => q + p.quota) 0
    return beneficiaries.map (fun p =>
      let addition := p.quota / total * vacancy.quota
      ⟨p.person, p.quota, addition, p.quota + addition⟩)

def Facts.finding (f : Facts) (route : Route) : Branch String :=
  let id := match route with
    | .fullJointPriority => "2094-exclusive-plan-priority-within-joint-share"
    | .partialJointOnly => "2094-partial-plan-accrual-allowed-only-within-joint-share"
    | .allRemaining => "2094-exclusive-plan-proportional-accrual-to-remaining-positions"
  let detail := match f.additions route with
    | some r => "Anwachsung im Verhältnis der bisherigen Erbteile. " ++
        String.intercalate ", " (r.map (fun x => s!"{x.person} erhält zusätzlich {x.increment} und insgesamt {x.increased}")) ++ "."
    | none => "Anwachsung und anteilige Erhöhung hängen vom rechtlich geklärten Wegfall und den Voraussetzungen dieses Zweigs ab."
  emit id f.vacancy.person detail route.refs (f.admitted route) f.vacancy.event.time

def Facts.findings (f : Facts) : List (Branch String) := [
  f.finding .fullJointPriority, f.finding .partialJointOnly, f.finding .allRemaining,
  emit "2094-partial-plan-without-joint-successor-does-not-allow-accrual" f.vacancy.person
    "Bei gesetzlicher Erbfolge im Rest und ohne verbleibende Personen desselben gemeinschaftlichen Erbteils kommt die ausgewählte Anwachsung nicht in Betracht."
    [partialAccrualId] (.all [f.vacancyGuard [partialAccrualId], f.coverageIs false [partialAccrualId],
      f.groupDetermined false [partialAccrualId]]) f.vacancy.event.time,
  emit "2094-testator-excluded-accrual-for-this-position" f.vacancy.person
    "Der testamentarisch festgestellte Ausschluss der Anwachsung wirkt für genau diese weggefallene Position."
    [excludedAccrualId] (.all [f.vacancyGuard [excludedAccrualId], f.accrescenceExcluded]) f.vacancy.event.time,
  emit "2099-substitute-priority-bars-accrual-in-checked-scope" f.vacancy.person
    "Für die weggefallene Position geht das rechtlich festgestellte Recht eines Ersatzerben der Anwachsung vor."
    [substituteRef] (.all [f.vacancyGuard [substituteRef], f.substitutePriority]) f.vacancy.event.time]

end Accrual

namespace Examples

open Allocation (Seat Terms Holder Ledger Portion Scope Result Default)

private def gift (id description : String) : Gift :=
  ⟨⟨⟨id, description, 125, .yes⟩, "Testament R", "Karl", .at 20⟩, "Einsetzung F", "Nachlass Karl",
    60, .yes, .yes, .yes, .yes⟩

private def allAssets : Appointment.Facts := ⟨(gift "T2087-whole-estate-gift-appoints-heir-despite-label"
  "Karl wendet Alex sein Vermögen als Ganzes zu, ohne Alex ausdrücklich Erbe zu nennen."), "Alex", .wholeEstate, .yes, .no⟩
private def fractional : Appointment.Facts := { allAssets with
  gift := gift "T2087-a-fraction-of-the-whole-estate-constitutes-appointment"
    "Karl wendet Alex ausdrücklich ein Drittel des gesamten Vermögens als Bruchteil zu."
  subject := .estateFraction (mkRat 1 3) }
private def items : Appointment.Facts := { allAssets with
  gift := gift "T2087-one-item-presumptively-not-an-appointment-despite-heir-label"
    "Alex wird als Erbe bezeichnet. Die Zuwendung erfasst in der rechtlich geprüften Lesart allein das einzeln bezeichnete Haus."
  subject := .individualObjects ["Haus H"], namedAsHeir := .yes }
private def itemsWithoutDoubt : Appointment.Facts := { items with
  gift := { gift "T2087-individual-object-with-confirmed-interpretive-resolution"
    "Die einzelne Zuwendung ist bestimmt. Der maßgebliche Auslegungszweifel ist durch einen eigenständig ermittelten Willen ausgeräumt." with
      interpretiveDoubt := .no } }
private def purposeOpen : Appointment.Facts := { allAssets with
  gift := gift "T2087-characterization-of-gift-remains-open"
    "Ob mit der maßgeblichen Formulierung das Vermögen als Einheit oder nur einzelne Gegenstände bezeichnet werden, ist ungeklärt."
  subject := .unclear }

private def part (p : Holder) (n d : Nat) : Allocation.Portion := ⟨p, mkRat n d⟩
private def seat (p : Holder) (terms : Terms) : Seat := ⟨p, "Einsetzung F", .yes, terms⟩
private def named (person : String) (n d : Nat) : Seat := seat (.person person) (.fraction (mkRat n d))
private def unspecified (person : String) : Seat := seat (.person person) .unspecified
private def ledger (id description : String) (ss : List Seat) (exclusive : Evidence := .no)
    (weights : Default := .equalNoOtherReading .yes) : Ledger := {
  gift := gift id description, scope := .estate, seats := ss, fullAppointmentRosterChecked := .yes,
  exclusiveIntent := exclusive, distributionForUnspecified := weights }

private def singleRest := ledger "T2088-sole-appointment-leaves-statutory-remainder"
  "Alex ist allein als testamentarischer Erbe auf ein Viertel beschränkt. Drei Viertel verbleiben für die gesetzliche Erbfolge."
  [named "Alex" 1 4]
private def multiRest := ledger "T2088-several-limited-appointments-leave-statutory-remainder"
  "Alex erhält einen fest bestimmten Viertelanteil und Bea die Hälfte. Eine ausschließliche Einsetzung ist ausdrücklich nicht gewollt."
  [named "Alex" 1 4, named "Bea" 1 2]
private def soleGroupRest := ledger "T2088-one-group-quota-still-appoints-several-heirs"
  "Alex und Bea sind gemeinsam auf eine Hälfte eingesetzt. Ihr gemeinsamer Bruchteil bezeichnet zwei Erben in einer Position. Die andere Hälfte bleibt der gesetzlichen Erbfolge."
  [seat (.joint "Gruppe G") (.fraction (mkRat 1 2))]
private def increase := ledger "T2089-exclusive-intent-scales-all-fixed-shares"
  "Die bezeichneten festen Bruchteile sind ein Viertel und eine Hälfte. Beide Bedachten sollen allein erben."
  [named "Alex" 1 4, named "Bea" 1 2] .yes
private def missingExclusive := ledger "T2088-2089-unknown-exclusivity-renders-spare-fraction-open"
  "Die festen Bruchteile erschöpfen den Nachlass nicht. Ob nur Alex und Bea Erben sein sollen, ist ungeklärt."
  [named "Alex" 1 4, named "Bea" 1 2] .unknown
private def singleIncrease : Ledger := { ledger "T2089-single-exclusive-increase-separately-reviewed"
    "Alex ist als einziger Erbe mit Bruchteil eingesetzt. Der ausschließliche Wille und die Anwendung der Erhöhungsregel auf diese Einsetzung sind ausdrücklich geprüft."
    [named "Alex" 1 4] .yes with singletonIncreaseApplies := .yes }
private def reduce := ledger "T2090-overallotted-fixed-fractions-scale-proportionally"
  "Karl legt für Alex drei Viertel und für Bea die Hälfte fest. Zusammen übersteigen die Bruchteile das Ganze."
  [named "Alex" 3 4, named "Bea" 1 2] .unknown
private def fixedTermOpen := ledger "T2090-missing-fraction-does-not-refute-overallotment"
  "Alex ist zu drei Vierteln eingesetzt. Der Bruchteil oder die Einsetzung ohne Bruchteil für die ebenfalls berufene Bea sind ungeklärt."
  [named "Alex" 3 4, seat (.person "Bea") .unclear] .unknown
private def equal := ledger "T2091-several-unspecified-heirs-equally-with-no-exception"
  "Drei testamentarische Erben sind ohne Bruchteile eingesetzt. Vorrangige Auslegungsregeln wurden im ausgewiesenen Personenkreis geprüft und greifen nicht ein."
  [unspecified "Alex", unspecified "Bea", unspecified "Cem"]
private def statutoryWeights : Ledger := Id.run do
  let given := ledger "T2091-2066-proved-statutory-designation-supersedes-equal-split"
    "Drei Personen sind ohne im Testament bezifferte Bruchteile erfasst. Aus der geprüften Bezeichnung der gesetzlichen Erben folgen zwei Stämme mit einem vollen und einem auf zwei Enkel geteilten Stammanteil."
    [unspecified "Alex", unspecified "Bea", unspecified "Cem"]
  let book : StatutoryDesignation.Snapshot := ⟨"Karl", "Nachlass Karl", .atDeath, 60,
    [⟨⟨"Alex", ["Alex"], mkRat 1 2⟩, .yes⟩,
     ⟨⟨"Bea", ["Vorverstorbener Stamm", "Bea"], mkRat 1 4⟩, .yes⟩,
     ⟨⟨"Cem", ["Vorverstorbener Stamm", "Cem"], mkRat 1 4⟩, .yes⟩], .yes, .yes⟩
  let s : StatutoryDesignation.Facts := ⟨given.gift, .statutoryHeirs, .yes, .withoutRelevantDeferral .yes, [book]⟩
  pure { given with distributionForUnspecified := .alternative (.basedOnStatutoryDesignation s .atDeath) }
private def stemWeights : Ledger := Id.run do
  let given := ledger "T2091-2069-proved-stem-shares-supersede-equal-split"
    "Oscar war als Abkömmling bedacht und starb nach Errichtung. Seine rechtlich nachrückenden Abkömmlinge bilden einen vollen und einen auf zwei Enkel geteilten Stamm."
    [unspecified "Alex", unspecified "Bea", unspecified "Cem"]
  let successors : Stems.Successors := ⟨"Karl", "Nachlass Karl", "Einsetzung F", "Oscar", 60,
    [⟨"Alex", ["Oscar", "Alex"], mkRat 1 2⟩,
     ⟨"Bea", ["Oscar", "Zwischenstamm", "Bea"], mkRat 1 4⟩,
     ⟨"Cem", ["Oscar", "Zwischenstamm", "Cem"], mkRat 1 4⟩], .yes, .yes⟩
  let s : Stems.Facts := {
    gift := given.gift, designation := .identifiedDescendant, designationEstablished := .yes,
    representedIsTestatorsDescendant := .yes, representedWasBeneficiaryOfThisClause := .yes,
    loss := ⟨"Testament R", "Einsetzung F", "Oscar", .death, .at 42, .yes⟩, successors }
  pure { given with distributionForUnspecified := .alternative (.basedOnStems s false) }
private def wrongException : Ledger := { statutoryWeights with
  gift := gift "T2091-alternate-interpretation-for-other-cohort-leaves-distribution-open"
    "Die geprüfte Ausnahme benennt einen anderen Kreis von Bedachten. Für die neu ausgewählten drei Personen ist die interne Quote noch ungeklärt."
  seats := [unspecified "Alex", unspecified "Bea", unspecified "Dina"] }
private def mixed := ledger "T2092-unspecified-positions-take-the-positive-free-balance"
  "Alex erhält ein festes Halb. Bea und Cem sind ohne Bruchteile eingesetzt und erhalten den freien Teil innerhalb ihres geklärten Kreises zu gleichen Anteilen."
  [named "Alex" 1 2, unspecified "Bea", unspecified "Cem"]
private def mixedOpen := ledger "T2092-free-balance-is-known-even-when-internal-weights-open"
  "Die feste Halbquote ist geklärt. Der für Bea und Cem freie Teil kann bestimmt werden. Ihre internen Quoten sind noch offen."
  [named "Alex" 1 2, unspecified "Bea", unspecified "Cem"] .no .unclear
private def exhausted := ledger "T2092-smallest-fixed-weight-applies-to-each-unfractioned-heir"
  "Alex und Bea sind zu drei Vierteln und einem Viertel eingesetzt. Für Cem und Dina sind keine Bruchteile bestimmt."
  [named "Alex" 3 4, named "Bea" 1 4, unspecified "Cem", unspecified "Dina"]
private def alreadyOverfull := ledger "T2092-overallotted-fixed-shares-also-exhaust-available-pool"
  "Alex und Bea sollen je drei Viertel erhalten. Cem ist ohne Bruchteil eingesetzt. Die bestimmten Quoten übersteigen bereits das Ganze."
  [named "Alex" 3 4, named "Bea" 3 4, unspecified "Cem"]

private def jointFull : JointShare.Facts := Id.run do
  let outer := ledger "T2093-joint-stem-calculated-inside-its-assigned-fraction"
    "Lena und Mira sind gemeinsam auf drei Fünftel eingesetzt, Dina auf zwei Fünftel. Im gemeinschaftlichen Anteil unterfüllen die inneren Bruchteile trotz alleiniger Berufung der Gruppenmitglieder."
    [seat (.joint "Gruppe G") (.fraction (mkRat 3 5)), named "Dina" 2 5] .yes
  let inner : Ledger := { outer with scope := .jointShare "Gruppe G", seats := [named "Lena" 1 2, named "Mira" 1 4] }
  pure ⟨outer, inner, "Gruppe G", .yes⟩
private def jointPartial : JointShare.Facts := Id.run do
  let outer := ledger "T2093-joint-fraction-mixed-within-partial-testamentary-appointment"
    "Lena und Mira erhalten gemeinsam drei Fünftel, Dina ein Fünftel. Der Rest fällt nach gesetzlicher Erbfolge an. Lena erhält intern ein Halb des gemeinsamen Anteils, für Mira ist kein Einzelbruchteil genannt."
    [seat (.joint "Gruppe G") (.fraction (mkRat 3 5)), named "Dina" 1 5]
  let inner : Ledger := { outer with
    scope := .jointShare "Gruppe G", seats := [named "Lena" 1 2, unspecified "Mira"], exclusiveIntent := .yes }
  pure ⟨outer, inner, "Gruppe G", .yes⟩
private def sameNumbersNoJoint : JointShare.Facts := { jointFull with
  outer := ledger "T2093-numerically-equal-fractions-do-not-establish-joint-share"
    "Lena und Mira haben zwei einzeln zugewandte, zufällig gleich große Bruchteile. Der Akte zufolge wurden sie nicht auf einen gemeinschaftlichen Erbteil eingesetzt."
    [named "Lena" 1 2, named "Mira" 1 2] .yes
  jointlyAppointedToTheSameFraction := .no }

private def beforeVacancy := ledger "T2094-computed-whole-estate-before-loss"
  "Die festgelegten testamentarischen Positionen erschöpfen die Erbschaft."
  [named "Alex" 1 2, named "Bea" 1 3, named "Cem" 1 6] .yes
private def vacant (person : String) (group : Option String := none) (time : Tick := 79) : Accrual.Vacancy :=
  ⟨person, "Einsetzung F", group, .renunciation, .at time, .yes, .yes, .yes⟩
private def order (v : Accrual.Vacancy) (applies : Evidence := .no) : Accrual.ScopedOrder :=
  ⟨"Testament R", v.person, v.appointmentClause, v.group, applies⟩
private def accrual (id description : String) (source : Accrual.Source) (coverage : Accrual.Coverage)
    (v : Accrual.Vacancy := vacant "Alex") : Accrual.Facts :=
  ⟨gift id description, source, coverage, v, some (order v), some (order v)⟩
private def regular := accrual "T2094-accrual-after-qualified-later-renunciation-proportional"
  "Alex schlägt nach Erbfall wirksam aus. Die vollständige testamentarische Einsetzung umfasst daneben Bea mit einem Drittel und Cem mit einem Sechstel."
  (.computedWholeEstate beforeVacancy) (.exclusivelyTestamentary .yes)
private def priorLoss := accrual "T2094-legally-proved-vacancy-before-inheritance-opening"
  "Alex fällt bei t=45 rechtlich aus, während der tatsächliche Erbfall bei t=60 eintritt. Die verbleibenden festen Quoten teilen den weggefallenen Anteil proportional."
  (.computedWholeEstate beforeVacancy) (.exclusivelyTestamentary .yes) { vacant "Alex" none 45 with kind := .other }
private def jointPriority := accrual "T2094-full-plan-joint-group-members-take-priority"
  "Lena fällt aus der gemeinschaftlichen Einsetzung weg. Mira ist Teil derselben gemeinschaftlichen Quote. Dina behält ihre eigene, davon getrennte Quote."
  (.computedJointShare jointFull) (.exclusivelyTestamentary .yes) (vacant "Lena" (some "Gruppe G"))
private def partialInside := accrual "T2094-partial-plan-permits-accrual-within-joint-fraction"
  "Der Nachlass hat einen gesetzlichen Rest. Lenas Wegfall in der Gemeinschaftsquote erhöht allein Miras Anteil innerhalb dieses gemeinsamen Bruchteils."
  (.computedJointShare jointPartial) (.statutoryResidue .yes) (vacant "Lena" (some "Gruppe G"))
private def equalButNoGroup := ledger "T2094-previous-individual-positions-with-same-amount"
  "Zwei numerisch gleich hohe Einzelbruchteile und gesetzlicher Rest."
  [named "Alex" 1 4, named "Bea" 1 4]
private def partialOutside := accrual "T2094-partial-plan-does-not-accrue-to-equally-sized-distinct-slot"
  "Alex fällt weg. Bea ist mit einem gleich großen, separat zugewandten Viertel eingesetzt. Der verbleibende Rest folgt gesetzlicher Erbfolge."
  (.computedWholeEstate equalButNoGroup) (.statutoryResidue .yes)
private def exhaustedGroup := accrual "T2094-whole-plan-without-remaining-members-of-same-group"
  "Bei diesem geprüft schon vorliegenden Ausgangszustand blieb Alex zuletzt in seinem gemeinsamen Anteil. Nach seinem Wegfall bleibt nur Bea aus einer anderen testamentarischen Position."
  (.prechecked beforeVacancy.gift
    ⟨[⟨"Alex", "Einsetzung F", some "Gruppe G", mkRat 1 2⟩, ⟨"Bea", "Einsetzung F", none, mkRat 1 2⟩], 0⟩ .yes)
  (.exclusivelyTestamentary .yes) (vacant "Alex" (some "Gruppe G"))
private def excludedByWill : Accrual.Facts := { regular with
  gift := gift "T2094-testator-explicitly-excluded-accrual-for-vacant-part"
    "Karl hat die gesetzlich sonst in Betracht kommende Anwachsung für die genau erfasste Position ausgeschlossen."
  testamentaryExclusion := some (order regular.vacancy .yes) }
private def wrongExclusionKnown : Accrual.Facts := { regular with
  gift := gift "T2094-exclusion-for-other-part-leaves-relevant-exclusion-open"
    "Der erfasste Ausschluss betrifft Beas Position. Ob Karl ihn auch für Alex wirksam angeordnet hat, bleibt ungeklärt."
  testamentaryExclusion := some (order (vacant "Bea") .yes) }
private def substitutePriority : Accrual.Facts := { regular with
  gift := gift "T2094-2099-identified-substitute-has-priority-in-same-slot"
    "Eine wirksame, gerade auf Alex' weggefallene Stellung bezogene Ersatzerbenberufung ist rechtlich vorgeprüft."
  substituteHasPriority := some (order regular.vacancy .yes) }
private def noVacancy : Accrual.Facts := { regular with
  gift := gift "T2094-later-death-alone-is-not-proved-loss-of-inherited-slot"
    "Der schon erbende Alex stirbt später. Die ausgewählte Rechtsposition ist dadurch nach dem Rechtsbefund nicht im Sinne der Anwachsung weggefallen."
  vacancy := { regular.vacancy with kind := .other, lostExactlyThisAppointment := .no } }

private def distributionIssues := [
  "Die exakten Bruchteile beziehen sich auf die bezeichnete Erbschaft oder den bezeichneten gemeinschaftlichen Erbteil. Die gesetzliche Erbfolge im Rest wird hier noch keiner Person zugeordnet."]
private def accrualIssues := [
  "Zeitmarke bezeichnet den tatsächlichen Wegfall. Der rechtliche Anfall bestimmt sich nach der einschlägigen Erwerbs- und Rückwirkungsregel.",
  "Geprüft ist genau ein Wegfall in einem vollständig beschriebenen Ausgangszustand. Wirkungen auf Lasten, Ersatzberufung und Ausgleichung werden eigenständig beurteilt."]

def cases : List PackageCase :=
  [allAssets, fractional, items, itemsWithoutDoubt, purposeOpen].map (fun f => f.gift.will.review.toCase f.findings
    ["Erfasst sind Rechtscharakter und Bezugsumfang der testamentarischen Zuwendung. Gesamterwerb und Wirkungen eines möglichen Vermächtnisses sind eigenständig."]) ++
  [singleRest, multiRest, soleGroupRest, increase, missingExclusive, singleIncrease, reduce, fixedTermOpen, equal, statutoryWeights, stemWeights, wrongException,
    mixed, mixedOpen, exhausted, alreadyOverfull].map (fun f => f.gift.will.review.toCase f.findings distributionIssues) ++
  [jointFull, jointPartial, sameNumbersNoJoint].map (fun f => f.outer.gift.will.review.toCase f.findings distributionIssues) ++
  [regular, priorLoss, jointPriority, partialInside, partialOutside, exhaustedGroup, excludedByWill, wrongExclusionKnown,
    substitutePriority, noVacancy].map (fun f => f.gift.will.review.toCase f.findings accrualIssues)

end Examples

private def supports (bs : List (Branch String)) (id : String) : Bool := bs.any fun b => b.id == id && b.guard.established
private def refutes (bs : List (Branch String)) (id : String) : Bool := bs.any fun b => b.id == id && b.guard.established false
private def unsettled (bs : List (Branch String)) (id : String) : Bool :=
  bs.any fun b => b.id == id && !b.guard.established && !b.guard.established false

open Examples in
set_option maxRecDepth 8192 in
theorem testamentaryCharacterDependsOnEstateScopeAndInterpretation :
    allAssets.heirAppointment.established = true ∧ fractional.heirAppointment.established = true ∧
    items.presumptiveNonHeir.established = true ∧ items.heirAppointment.established false = true ∧
    itemsWithoutDoubt.presumptiveNonHeir.established false = true ∧
    unsettled purposeOpen.findings "2087-universal-gift-constitutes-heir-appointment" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2550000 in
theorem fixedSharesSelectResidualIntestacyIncreaseOrReductionByScope :
    singleRest.solution = some ⟨[part (.person "Alex") 1 4], mkRat 3 4⟩ ∧
    multiRest.solution = some ⟨[part (.person "Alex") 1 4, part (.person "Bea") 1 2], mkRat 1 4⟩ ∧
    supports soleGroupRest.findings "2088-statutory-residue-with-several-limited-appointments" = true ∧
    refutes soleGroupRest.findings "2088-statutory-residue-with-sole-limited-appointment" = true ∧
    increase.solution = some ⟨[part (.person "Alex") 1 3, part (.person "Bea") 2 3], 0⟩ ∧
    singleIncrease.solution = some ⟨[part (.person "Alex") 1 1], 0⟩ ∧
    reduce.solution = some ⟨[part (.person "Alex") 3 5, part (.person "Bea") 2 5], 0⟩ ∧
    (reduce.solution.map Allocation.Result.total) = some 1 ∧
    unsettled missingExclusive.findings "2088-statutory-residue-with-several-limited-appointments" = true ∧
    unsettled missingExclusive.findings "2089-increase-fixed-shares-in-relative-proportion" = true ∧
    unsettled fixedTermOpen.findings "2090-reduce-overallotted-fixed-shares-proportionally" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2900000 in
theorem unspecifiedSharesFollowTheApplicableResidualOrSmallestWeightRule :
    equal.solution = some ⟨[part (.person "Alex") 1 3, part (.person "Bea") 1 3, part (.person "Cem") 1 3], 0⟩ ∧
    statutoryWeights.solution = some ⟨[part (.person "Alex") 1 2, part (.person "Bea") 1 4, part (.person "Cem") 1 4], 0⟩ ∧
    stemWeights.solution = statutoryWeights.solution ∧
    unsettled wrongException.findings "2091-distribute-fully-unfractioned-positions" = true ∧
    mixed.solution = some ⟨[part (.person "Alex") 1 2, part (.person "Bea") 1 4, part (.person "Cem") 1 4], 0⟩ ∧
    supports mixedOpen.findings "2092-unfractioned-positions-collectively-take-free-part" = true ∧
    unsettled mixedOpen.findings "2092-apportion-free-residue-to-unfractioned-positions" = true ∧
    exhausted.solution = some ⟨[part (.person "Alex") 1 2, part (.person "Bea") 1 6,
      part (.person "Cem") 1 6, part (.person "Dina") 1 6], 0⟩ ∧
    alreadyOverfull.solution = some ⟨[part (.person "Alex") 1 3, part (.person "Bea") 1 3, part (.person "Cem") 1 3], 0⟩ ∧
    (exhausted.solution.map Allocation.Result.total) = some 1 := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem jointShareAllocationStaysWithinItsFraction :
    jointFull.expanded = some ⟨[part (.person "Lena") 2 5, part (.person "Mira") 1 5, part (.person "Dina") 2 5], 0⟩ ∧
    jointPartial.expanded = some ⟨[part (.person "Lena") 3 10, part (.person "Mira") 3 10, part (.person "Dina") 1 5], mkRat 1 5⟩ ∧
    (jointPartial.expanded.map Allocation.Result.total) = some 1 ∧
    refutes sameNumbersNoJoint.findings "2093-apply-selected-fractional-rules-within-one-joint-share" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4900000 in
theorem accrualPreservesVacantAmountAndRespectsPriority :
    regular.additions .allRemaining = some [⟨"Bea", mkRat 1 3, mkRat 1 3, mkRat 2 3⟩,
      ⟨"Cem", mkRat 1 6, mkRat 1 6, mkRat 1 3⟩] ∧
    (regular.additions .allRemaining).map Accrual.Increase.sum = some (mkRat 1 2) ∧
    priorLoss.additions .allRemaining = regular.additions .allRemaining ∧
    (priorLoss.finding .allRemaining).eventAt = some 45 ∧ priorLoss.gift.deathAt = 60 ∧
    jointPriority.additions .fullJointPriority = some [⟨"Mira", mkRat 1 5, mkRat 2 5, mkRat 3 5⟩] ∧
    (jointPriority.admitted .allRemaining).established false = true ∧
    partialInside.additions .partialJointOnly = some [⟨"Mira", mkRat 3 10, mkRat 3 10, mkRat 3 5⟩] ∧
    (partialInside.admitted .allRemaining).established false = true ∧
    supports partialOutside.findings "2094-partial-plan-without-joint-successor-does-not-allow-accrual" = true ∧
    (partialOutside.admitted .partialJointOnly).established false = true ∧
    exhaustedGroup.additions .allRemaining = some [⟨"Bea", mkRat 1 2, mkRat 1 2, 1⟩] ∧
    supports excludedByWill.findings "2094-testator-excluded-accrual-for-this-position" = true ∧
    (excludedByWill.admitted .allRemaining).established false = true ∧
    unsettled wrongExclusionKnown.findings "2094-exclusive-plan-proportional-accrual-to-remaining-positions" = true ∧
    supports substitutePriority.findings "2099-substitute-priority-bars-accrual-in-checked-scope" = true ∧
    (substitutePriority.admitted .allRemaining).established false = true ∧
    (noVacancy.admitted .allRemaining).established false = true := by decide

def package : Package :=
  ⟨"testamentary-heir-shares", "BGB §§ 2087–2094 – Erbeinsetzung, Erbteile und Anwachsung", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryHeirShares
