import GermanLegalLean.Statutes.BGB.ConsumerWithdrawalBasics
import GermanLegalLean.Statutes.BGB.Obligations

namespace GermanLegalLean.BGB.WithdrawalCompensationBasis

open ConsumerWithdrawalBasics (Notice RightBasis Deadline)
open Obligations (Datum)
open PerformanceBreach (Occurrence)
open AvoidanceGrounds (Moment)
open WorkContracts (fact gap)

structure Identifiers where
  contract : String
  consumer : String
  business : String
  deriving Repr, BEq

structure ExternalExercise where
  contract : Identifiers
  originalDeclaration : String
  withdrawal : Occurrence
  legalBasis : String
  effectiveForThisContract : Evidence := .unknown
  legallyRelevantEffectTime : Datum Tick := .unknown
  deriving Repr

inductive Exercise where
  | fromSection355 (right : RightBasis) (notice : Notice) (deadline : Deadline)
  | externallyAssessed (determination : ExternalExercise)
  deriving Repr

structure Context where
  withdrawal : ConsumerWithdrawalBasics.Context
  sales : ConsumerContractScope.SalesHistory
  exercise : Exercise
  deriving Repr

def Context.ref (c : Context) : Identifiers :=
  let agreement := c.withdrawal.contract
  ⟨agreement.id,agreement.customer,agreement.business⟩

def Context.distribution (c : Context) : ConsumerContractScope.Facts :=
  {c.withdrawal.contractFacts with sales := c.sales}

def Context.exerciseOfRight (c : Context) (source : String) : Guard × Option Tick :=
  let (g,when) := match c.exercise with
    | .fromSection355 right notice deadline =>
      (notice.relief c.withdrawal right deadline,(notice.received c.withdrawal).2)
    | .externallyAssessed f =>
      if f.contract != c.ref || f.originalDeclaration != c.withdrawal.originalDeclaration.name then
        (gap source "Externer Wirksamkeitsbefund betrifft diese Verbraucher- und Vertragserklärung",none)
      else
        let consistent := match f.legallyRelevantEffectTime.value? with
          | some atTime => if atTime < f.withdrawal.atTime || c.withdrawal.asOf < atTime then
              fact source "Zeitpunkt der Rechtswirkung widerspricht dem bestätigten Widerrufsvorgang oder Bewertungszeitpunkt" .disputed
            else .top
          | none => .top
        (.all [.check "Zugeordneter Widerruf und gesetzliche Rechtsgrundlage sind bezeichnet"
          (!f.withdrawal.name.isEmpty && f.withdrawal.name != f.originalDeclaration && !f.legalBasis.isEmpty),
          f.withdrawal.observed c.withdrawal.asOf "Konkrete Ausübung des gesetzlichen Widerrufsrechts" [source],
          .check "Der konkret belegte Widerruf folgt auf die ursprüngliche Vertragserklärung"
            (c.withdrawal.originalDeclaration.atTime ≤ f.withdrawal.atTime),
          consistent,
          fact source ("Rechtlich zugeordneter wirksamer Widerruf nach " ++ f.legalBasis) f.effectiveForThisContract],
          f.legallyRelevantEffectTime.value?)
  let applied := Guard.all [c.withdrawal.namedDeclaration,g]
  (applied,if applied.established then when else none)

def Context.effectTime (c : Context) (source : String) : Guard × Option Tick :=
  let (g,when) := c.exerciseOfRight source
  let recorded := match c.exercise,when with
    | _,some _ => .top
    | .externallyAssessed proof,none =>
      proof.legallyRelevantEffectTime.checked "Rechtlich maßgeblicher Wirkungszeitpunkt des konkreten Widerrufs" [source]
        (fun _ => .top)
    | _,none => gap source "Rechtlich maßgeblicher Wirkungszeitpunkt des konkreten Widerrufs"
  let verified := Guard.all [g,recorded]
  (verified,if verified.established then when else none)

def Context.declarationEvent (c : Context) : Occurrence :=
  match c.exercise with
  | .fromSection355 _ notice _ => notice.made
  | .externallyAssessed assessment => assessment.withdrawal

def linkedEventDates (a b : Occurrence) (asOf : Tick) (source : String) : Guard :=
  if a.established == .yes && b.established == .yes && a.atTime ≤ asOf && b.atTime ≤ asOf &&
      !a.name.isEmpty && a.name == b.name && a.atTime != b.atTime then
    fact source "Derselben positiv belegten Ereigniskennung sind verschiedene Zeiten zugeordnet" .disputed
  else .top

def Context.coherentEvent (c : Context) (event : Occurrence) (source : String) : Guard := .all [
  linkedEventDates event c.withdrawal.originalDeclaration c.withdrawal.asOf source,
  linkedEventDates event c.declarationEvent c.withdrawal.asOf source]

structure PreciseCents where
  numerator : Nat
  denominator : Nat
  deriving DecidableEq, Repr

def PreciseCents.ofNat (cents : Nat) : PreciseCents := ⟨cents,1⟩

def PreciseCents.fromRatio (n d : Nat) : Option PreciseCents :=
  if d == 0 then none
  else
    let divisor := n.gcd d
    some ⟨n / divisor,d / divisor⟩

def PreciseCents.text (c : PreciseCents) : String :=
  if c.denominator == 1 then s!"{c.numerator} Cent"
  else s!"{c.numerator}/{c.denominator} Cent"

def highPriceConsistent (agreedTotal : Datum Nat) (disproportionatelyHigh : Evidence) (source : String) : Guard :=
  if agreedTotal.value? == some 0 && disproportionatelyHigh == .yes then
    fact source "Der mit null Cent festgestellte Gesamtpreis kann kein unverhältnismäßig hoher Gesamtpreis sein" .disputed
  else .top

structure Portion where
  contract : Identifiers
  subject : String
  performedUnits : Datum Nat := .unknown
  contractedUnits : Datum Nat := .unknown
  unitsApplicableToExactlyThisAgreementAndPerformance : Evidence := .unknown
  deriving Repr

def Portion.amount (share : Portion) (c : Context) (subject source : String) (total : Datum Nat) :
    Guard × Option PreciseCents :=
  let g := Guard.all [
    .check "Anteil und vereinbarter Preis betreffen genau diese Leistung aus diesem Vertrag"
      (!subject.isEmpty && share.contract == c.ref && share.subject == subject),
    fact source "Anteil und Gesamtleistung sind nach rechtlich belegten vergleichbaren Maßstäben gemessen"
      share.unitsApplicableToExactlyThisAgreementAndPerformance,
    share.performedUnits.checked "Tatsächlich erbrachter Anteil in fachlich vergleichbaren Einheiten" [source] (fun actual =>
      share.contractedUnits.checked "Gesamte geschuldete Leistung in denselben Einheiten" [source] (fun full =>
        if full == 0 || actual > full then
          fact source "Gemeldeter Anteil und Gesamtleistung bilden keinen konsistenten Anteil" .disputed
        else .top)),
    total.checked "Vereinbarter Gesamtpreis in Cent" [source] (fun _ => .top)]
  (g,if !g.established then none else do
    let performed ← share.performedUnits.value?
    let full ← share.contractedUnits.value?
    let price ← total.value?
    PreciseCents.fromRatio (price * performed) full)

structure ActualPortion where
  contract : Identifiers
  subject : String
  started : Occurrence
  lastRendered : Occurrence
  serviceRenderedByThisTraderForThisContract : Evidence := .unknown
  renderedByEffectiveWithdrawalAtSharedTick : Evidence := .unknown
  deriving Repr

def ActualPortion.upToWithdrawal (p : ActualPortion) (c : Context) (source : String) : Guard :=
  let (effect,atTime) := c.effectTime source
  .all [effect,
    .check "Tatsächlich erbrachte Leistung ist dem bezeichneten Vertrag und Leistungsgegenstand zugeordnet"
      (p.contract == c.ref && !p.subject.isEmpty && !p.started.name.isEmpty && !p.lastRendered.name.isEmpty),
    p.started.observed c.withdrawal.asOf "Tatsächlicher Beginn genau dieser Leistung" [source],
    p.lastRendered.observed c.withdrawal.asOf "Letzte für den Anspruch berücksichtigte Leistung" [source],
    c.coherentEvent p.started source,c.coherentEvent p.lastRendered source,
    fact source "Unternehmer hat diese bezeichnete Teilleistung aus diesem Vertrag tatsächlich erbracht"
      p.serviceRenderedByThisTraderForThisContract,
    if p.started.name == p.lastRendered.name && p.started.atTime != p.lastRendered.atTime then
      fact source "Zeitangaben für dieselbe Kennung der Leistungserbringung widersprechen sich" .disputed
    else .check "Berücksichtigte Teilleistung liegt frühestens bei ihrem Beginn und bei oder nach Vertragsschluss"
      (c.withdrawal.contract.atTime ≤ p.started.atTime && p.started.atTime ≤ p.lastRendered.atTime),
    match atTime with
    | some time =>
      if p.lastRendered.atTime == time then
        fact source "Berücksichtigte Leistung lag bei gleicher Zeitmarke nachweislich bis zum Wirksamwerden des Widerrufs vor"
          p.renderedByEffectiveWithdrawalAtSharedTick
      else .check "Berücksichtigte Leistung lag beim rechtlich maßgeblichen Widerruf bereits vor" (p.lastRendered.atTime < time)
    | none => gap source "Rechtlich maßgeblicher Zeitpunkt für den bis zum Widerruf erbrachten Anteil"]

structure ConsumerMessage where
  contract : Identifiers
  subject : String
  declared : Occurrence
  correctPartiesAndContent : Evidence := .unknown
  earlierAtSharedTick : Evidence := .unknown
  medium : Form.DeclarationFacts := {}
  deriving Repr

def ConsumerMessage.bound (m : ConsumerMessage) (c : Context) (subject source label : String) : Guard := .all [
  .check "Erklärung ist derselben Person, dem Vertrag sowie dieser Leistung zugeordnet"
    (!m.declared.name.isEmpty && m.contract == c.ref && subject == m.subject && !subject.isEmpty),
  m.declared.observed c.withdrawal.asOf label [source],
  c.coherentEvent m.declared source,
  fact source label m.correctPartiesAndContent]

def ConsumerMessage.before (m : ConsumerMessage) (later : Occurrence) (source : String) : Guard :=
  if m.declared.established == .yes && later.established == .yes && m.declared.name == later.name then
    if m.declared.atTime != later.atTime || m.earlierAtSharedTick == .yes then
      fact source "Der Erklärung und dem angeblich späteren Leistungsbeginn ist dieselbe positiv belegte Ereigniskennung zugeordnet" .disputed
    else .check "Ein und derselbe Vorgang kann sich nicht selbst zeitlich vorausgehen" false
  else if m.declared.atTime == later.atTime then
    fact source "Reihenfolge von Erklärung und Leistungsbeginn bei gleicher Zeitmarke" m.earlierAtSharedTick
  else .check "Maßgebliche Erklärung wurde vor Leistungsbeginn abgegeben" (m.declared.atTime < later.atTime)

end GermanLegalLean.BGB.WithdrawalCompensationBasis
