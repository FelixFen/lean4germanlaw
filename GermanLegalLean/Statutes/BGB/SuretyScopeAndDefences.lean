import GermanLegalLean.Statutes.BGB.SuretyAgreement
import GermanLegalLean.Statutes.BGB.SetOff

namespace GermanLegalLean.BGB.SuretyScopeAndDefences

open SuretyAgreement
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev principalSource := "bgb.767.1.1.present-extent-of-the-principal-debt-controls"
abbrev defaultSource := "bgb.767.1.2.changes-due-to-debtors-fault-or-default-count"
abbrev independentActSource := "bgb.767.1.3.later-transaction-by-debtor-cannot-increase-surety-obligation"
abbrev costsSource := "bgb.767.2.1.termination-and-recovery-costs-owed-by-the-debtor"
abbrev defencesSource := "bgb.768.1.1.debtors-defences-available-to-the-surety"
abbrev heirSource := "bgb.768.1.2.heirs-limited-liability-is-not-a-surety-defence"
abbrev waiverSource := "bgb.768.2.1.debtors-waiver-does-not-remove-the-suretys-defence"
abbrev cosuretiesSource := "bgb.769.1.same-principal-debt-makes-co-sureties-jointly-liable"
abbrev voidableSource := "bgb.770.1.1.surety-may-withhold-while-debtor-can-avoid-underlying-transaction"
abbrev setoffSource := "bgb.770.2.1.surety-may-withhold-to-the-extent-creditor-can-set-off-against-due-debtors-claim"

structure Review where
  undertaking : Undertaking
  declaration : Declaration
  commercial : CommercialCharacter
  deriving Repr

def Review.key (r : Review) : SuretyKey := r.undertaking.key

def Review.active (r : Review) (asOf : Tick) : Guard :=
  validWithoutCure r.undertaking r.declaration r.commercial asOf

inductive ComponentKind where
  | principalBalance
  | causedByDebtorFault
  | causedByDebtorDefault
  | debtorsLaterAgreement (actor : String) (exactLaterLegalAct : Evidence) (afterUndertakingAtSameTime : Evidence := .unknown)
  | terminationCost
  | legalRecoveryCost
  deriving Repr

def ComponentKind.pin : ComponentKind → String
  | .principalBalance => principalSource
  | .causedByDebtorFault | .causedByDebtorDefault => defaultSource
  | .debtorsLaterAgreement .. => independentActSource
  | .terminationCost | .legalRecoveryCost => costsSource

structure Component where
  debt : PrincipalKey
  position : String
  event : Occurrence
  kind : ComponentKind
  amountCents : Datum Nat := .unknown
  legallyOwedAndOutstandingAtValuation : Evidence := .unknown
  correctlyAssignedToTheComponent : Evidence := .unknown
  deriving Repr

def Component.assigned (c : Component) (r : Review) (asOf : Tick) : Guard :=
  let source := c.kind.pin
  .all [.check "Teilposition gehört zur selben Hauptverbindlichkeit" (c.debt == r.key.forDebt && !c.position.isEmpty),
    c.event.observed asOf "Das die konkrete Position begründende Ereignis liegt vor" [source],
    fact source "Die Position ist im ausgewiesenen Umfang im Bewertungszeitpunkt vom Hauptschuldner geschuldet"
      c.legallyOwedAndOutstandingAtValuation,
    fact source "Rechtlicher Grund und zeitliche Zuordnung entsprechen der Kategorie dieser konkreten Position"
      c.correctlyAssignedToTheComponent,
    c.amountCents.checked "Festgestellter offener Betrag gerade dieser Position in Cent" [source]
      (fun _ => .top)]

def Component.additionExcluded (c : Component) (r : Review) (asOf : Tick) : Guard := match c.kind with
  | .debtorsLaterAgreement actor assessment sameTime => .all [
    c.assigned r asOf,
    .check "Das spätere Geschäft wurde dem Hauptschuldner zugerechnet" (actor == r.key.forDebt.debtor),
    followedBy r.undertaking.accepted c.event sameTime independentActSource,
    fact independentActSource "Die Erhöhung der Hauptforderung entsteht allein durch das konkret bezeichnete spätere Rechtsgeschäft"
      assessment]
  | _ => .bottom

def Component.counted (c : Component) (r : Review) (asOf : Tick) : Option Nat :=
  match c.kind with
  | .debtorsLaterAgreement .. =>
    if (c.additionExcluded r asOf).established then some 0 else none
  | _ =>
    if (c.assigned r asOf).established then c.amountCents.value? else none

inductive Extent where
  | unlimitedInThisCalculation (legallyNoCapApplies : Evidence)
  | agreedCeiling (amount : Datum Nat) (appliesToTheCalculatedPositions : Evidence)
  | unknown | disputed
  deriving Repr

def Extent.apply (e : Extent) (sum : Nat) : Guard × Option Nat := match e with
  | .unlimitedInThisCalculation decided =>
    (fact principalSource "Die vereinbarte Reichweite erfasst die bezeichneten Hauptforderungsteile ohne weiteren Gesamtdeckel" decided,
      if decided == .yes then some sum else none)
  | .agreedCeiling n decided =>
    let g := Guard.all [fact principalSource "Dieser Gesamthöchstbetrag gilt für die bezeichneten Positionen" decided,
      n.checked "Wirksam vereinbarter Höchstbetrag in Cent" [principalSource] (fun _ => .top)]
    (g,if g.established then n.value?.map (min sum) else none)
  | .unknown => (gap principalSource "Möglicher wirksamer Gesamtumfang der konkreten Bürgschaft",none)
  | .disputed => (fact principalSource "Vereinbarte oder gesetzliche Begrenzung der erfassten Bürgschaftsschuld ist streitig" .disputed,none)

structure LiabilityLedger where
  key : SuretyKey
  assessedAt : Tick
  currentlyExists : Evidence := .unknown
  items : List Component := []
  allRelevantItemsIncludedAndDisjoint : Evidence := .unknown
  limits : Extent := .unknown
  deriving Repr

def LiabilityLedger.base (l : LiabilityLedger) (r : Review) (asOf : Tick) : Guard := .all [
  r.active asOf,
  .check "Schuldübersicht gehört zu genau dieser Bürgschaft und demselben Prüfzeitpunkt"
    (l.key == r.key && l.assessedAt == asOf),
  fact principalSource "Die bezeichnete Hauptverbindlichkeit besteht im Prüfzeitpunkt und ist derzeit erfasst"
    l.currentlyExists]

def LiabilityLedger.amount (l : LiabilityLedger) (r : Review) (asOf : Tick) : Guard × Option Nat :=
  let ids := l.items.map (·.position)
  let unique := if ids.eraseDups.length == ids.length then .top
    else fact principalSource "Dieselbe einzelne offene Position ist doppelt in der Summenakte enthalten" .disputed
  let amounts := l.items.mapM (fun c => c.counted r asOf)
  let (limit,amount) := match amounts with
    | some recorded => l.limits.apply recorded.sum
    | none => (gap principalSource "Betrag und rechtliche Zugehörigkeit der einzelnen Positionen",none)
  let checked := Guard.all [l.base r asOf,
    fact principalSource "Die vollständige Übersicht erfasst alle einschlägigen Positionen ohne Überschneidung"
      l.allRelevantItemsIncludedAndDisjoint,
    unique,limit]
  (checked,if checked.established then amount else none)

inductive DefenceKind where
  | ordinary (availableApartFromPersonalWaiver : Evidence)
  | heirsLimitedLiability (principalDied : Occurrence) (onlyHeirIsProtected : Evidence)
  | unknown | disputed
  deriving Repr

structure Defence where
  debt : PrincipalKey
  asOf : Tick
  label : String
  kind : DefenceKind
  debtorWaivedThisDefence : Evidence := .unknown
  deriving Repr

def Defence.linked (d : Defence) (r : Review) (asOf : Tick) : Guard := .all [
  r.active asOf,
  .check "Einrede betrifft dieselbe Hauptforderung und deren Zustand zum Prüfzeitpunkt"
    (d.debt == r.key.forDebt && d.asOf == asOf && !d.label.isEmpty)]

def Defence.excludedInheritanceBenefit (d : Defence) (r : Review) (asOf : Tick) : Guard :=
  match d.kind with
  | .heirsLimitedLiability died sole => .all [d.linked r asOf,
      died.observed asOf "Tod gerade des Hauptschuldners dieser Forderung" [heirSource],
      fact heirSource "Der Einwand stützt sich allein auf die haftungsbeschränkte Erbenstellung" sole]
  | .unknown => gap heirSource "Art der geltend gemachten Einrede"
  | .disputed => fact heirSource "Art der geltend gemachten Einrede ist streitig" .disputed
  | _ => .bottom

def Defence.available (d : Defence) (r : Review) (asOf : Tick) : Guard :=
  .all [d.linked r asOf,
    match d.kind with
    | .ordinary right =>
      fact defencesSource "Für diese Hauptforderung besteht die geltend gemachte Einrede abgesehen vom persönlichen Verzicht" right
    | .heirsLimitedLiability .. =>
      if (d.excludedInheritanceBenefit r asOf).established then .bottom
      else gap heirSource "Eigenständige Einrede außerhalb bloßer Erbenhaftung bleibt zu prüfen"
    | .unknown => gap defencesSource "Art und Voraussetzungen der Einrede des Hauptschuldners"
    | .disputed => fact defencesSource "Rechtliche Einordnung der Einrede des Hauptschuldners ist streitig" .disputed]

def Defence.survivesDebtorWaiver (d : Defence) (r : Review) (asOf : Tick) : Guard :=
  .all [d.available r asOf,fact waiverSource "Nur der Hauptschuldner hat auf diese konkrete bestehende Einrede verzichtet"
    d.debtorWaivedThisDefence]

structure SharedLiability where
  key : SuretyKey
  second : SuretyKey
  part : String
  firstCoveredInThatPart : Datum Nat := .unknown
  secondCoveredInThatPart : Datum Nat := .unknown
  sameUnderlyingCoveredPart : Evidence := .unknown
  deriving Repr

def SharedLiability.overlap (s : SharedLiability) (first second : Review) (asOf : Tick) : Guard × Option Nat :=
  let checked := Guard.all [first.active asOf,second.active asOf,
    .check "Zwei unterschiedliche Bürgen decken dieselbe Hauptverbindlichkeit"
      (s.key == first.key && s.second == second.key && s.key.surety != s.second.surety &&
        s.key.forDebt == s.second.forDebt && !s.part.isEmpty),
    fact cosuretiesSource "Die Geldbeträge beider Bürgen decken dieselbe abgegrenzte Teilposition" s.sameUnderlyingCoveredPart,
    s.firstCoveredInThatPart.checked "Erster für diesen Teil gedeckter Betrag in Cent" [cosuretiesSource]
      (fun amount => .check "Positiver erster Betrag" (0 < amount)),
    s.secondCoveredInThatPart.checked "Zweiter für diesen Teil gedeckter Betrag in Cent" [cosuretiesSource]
      (fun amount => .check "Positiver zweiter Betrag" (0 < amount))]
  (checked,if checked.established then do
    let firstAmount ← s.firstCoveredInThatPart.value?
    let secondAmount ← s.secondCoveredInThatPart.value?
    return min firstAmount secondAmount
  else none)

structure AvoidanceRight where
  debt : PrincipalKey
  bearer : String
  toAvoid : String
  asOf : Tick
  principalDebtorCanStillAvoidThisTransaction : Evidence := .unknown
  deriving Repr

def AvoidanceRight.withholds (a : AvoidanceRight) (r : Review) (asOf : Tick) : Guard := .all [
  r.active asOf,
  .check "Anfechtungsrecht gehört zum Hauptschuldner und dem der verbürgten Schuld zugrunde liegenden Rechtsgeschäft"
    (a.debt == r.key.forDebt && a.bearer == r.key.forDebt.debtor && a.toAvoid == r.key.forDebt.relation &&
      a.asOf == asOf),
  fact voidableSource "Dieses Anfechtungsrecht steht dem Hauptschuldner im Prüfzeitpunkt noch zu"
    a.principalDebtorCanStillAvoidThisTransaction]

structure CreditorSetoff where
  reviewed : SetOff.Facts
  debtorCounterclaimCurrentlyDue : Evidence := .unknown
  amountsCoverTheSameMonetaryPart : Evidence := .unknown
  deriving Repr

def CreditorSetoff.available (s : CreditorSetoff) (r : Review) (asOf : Tick) : Guard :=
  let p := s.reviewed.current
  .all [r.active asOf,
    .check "Aufrechnungsposition gehört dem Gläubiger und genau der gesicherten Hauptforderung"
      (p.claims.active.obligation == r.key.forDebt.obligation &&
        p.claims.active.debtor == r.key.forDebt.debtor &&
        p.claims.active.creditor == r.key.forDebt.creditor &&
        p.atTime == asOf && s.reviewed.asOf == asOf),
    s.reviewed.ability,
    fact setoffSource "Die Forderung des Hauptschuldners gegen den Gläubiger ist fällig"
      s.debtorCounterclaimCurrentlyDue]

def CreditorSetoff.protectedExtent (s : CreditorSetoff) (l : LiabilityLedger) (r : Review) (asOf : Tick) : Guard × Option Nat :=
  let p := s.reviewed.current
  let (cover,maximum) := l.amount r asOf
  let (extent,amount) := match s.reviewed.amounts with
    | some known =>
      (.all [known.atPosition p,.check "Die Beträge sind in Cent bestimmt" (known.unit == "Cent")],known.overlap)
    | none => (gap setoffSource "Zuordenbare Beträge beider aufrechenbaren Forderungen",none)
  let g := Guard.all [s.available r asOf,cover,extent,
    fact setoffSource "Die aufrechenbaren Beträge und der Bürgschaftsumfang beziehen sich auf denselben rechtlich festgestellten Schuldteil"
      s.amountsCoverTheSameMonetaryPart]
  (g,if g.established then do
    let liability ← maximum
    let offset ← amount
    return min liability offset
  else none)

end GermanLegalLean.BGB.SuretyScopeAndDefences
