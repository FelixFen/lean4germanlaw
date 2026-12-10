import GermanLegalLean.Statutes.BGB.DocumentaryDirections

namespace GermanLegalLean.BGB.DirectionPerformance

open DocumentaryDirections
open SuretyAgreement (PrincipalKey fact gap followedBy)
open PerformanceBreach (Occurrence Record)
open Obligations (Datum)

abbrev creditToDraweeSource := "bgb.787.1.1.actual-performance-reduces-the-drawees-debt-to-the-issuer"
abbrev noAutomaticDutySource := "bgb.787.2.1.the-drawees-debt-alone-does-not-require-acceptance-or-performance"
abbrev creditToIssuerSource := "bgb.788.1.performance-by-the-issuer-occurs-only-when-the-drawee-performs"

inductive Measure where
  | money (currency : String)
  | securities (description : String)
  | fungibles (description : String)
  deriving BEq, Repr

def Measure.matches (m : Measure) (p : RequestedProperty) : Bool := match m,p with
  | .money a,.money b | .securities a,.securities b | .fungibles a,.fungibles b _ => a == b && !a.isEmpty
  | _,_ => false

structure ActualPerformance where
  key : Key
  paidBy : String
  paidTo : String
  performed : Occurrence
  measure : Measure
  quantity : Datum Nat := .unknown
  legallyPerformingThisActualDirection : Evidence := .unknown
  occursAfterDeliveryAtSameTime : Evidence := .unknown
  deriving Repr

def ActualPerformance.qualified (p : ActualPerformance) (d : Direction) (asOf : Tick) (source : String) : Guard :=
  if p.key != d.key || p.paidBy != d.key.drawee || p.paidTo != d.key.beneficiary then
    gap source "Die tatsächliche Leistung muss vom Angewiesenen an den konkreten Anweisungsempfänger erfolgen"
  else .all [
    d.deliveredWithAuthority asOf source,
    p.performed.observed asOf "Tatsächliche Erfüllung durch den Angewiesenen" [source],
    followedBy d.delivered.physicallyGiven p.performed p.occursAfterDeliveryAtSameTime source,
    .check "Erfüllte Währung, Wertpapiere oder Sacherfordernisse entsprechen der angewiesenen Leistung"
      (p.measure.matches d.property),
    match p.quantity.value? with
    | some 0 => fact source "Bewirkte Leistung und ausdrücklich vollständig fehlender Leistungsumfang widersprechen sich"
        (if p.legallyPerformingThisActualDirection == .yes then .disputed else .no)
    | _ => .top,
    fact source "Die nachgewiesene Handlung zählt als Erfüllung aus genau der bezeichneten Anweisung"
      p.legallyPerformingThisActualDirection]

structure DraweeDebt where
  direction : Key
  obligation : PrincipalKey
  measure : Measure
  legallyBindsDraweeToIssuer : Evidence := .unknown
  issuedByWayOfThisDebt : Evidence := .unknown
  deriving Repr

def DraweeDebt.related (l : DraweeDebt) (d : Direction) (asOf : Tick) (source : String) : Guard :=
  if l.direction != d.key || l.obligation.debtor != d.key.drawee || l.obligation.creditor != d.key.issuer ||
     !l.obligation.identified then
    gap source "Schuld des konkreten Angewiesenen gegenüber dem Anweisenden"
  else .all [
    d.deliveredWithAuthority asOf source,
    .check "Maßeinheit der konkreten Deckungsschuld entspricht der angewiesenen Leistung" (l.measure.matches d.property),
    fact source "Die konkrete Schuld des Angewiesenen gegenüber dem Anweisenden ist festgestellt"
      l.legallyBindsDraweeToIssuer]

structure ExtinguishmentLedger where
  debt : PrincipalKey
  payment : String
  timeOfPayment : Tick
  measure : Measure
  priorOutstanding : Datum Nat := .unknown
  legallyThisAllocation : Evidence := .unknown
  deriving Repr

def ExtinguishmentLedger.credited (e : ExtinguishmentLedger) (l : DraweeDebt) (p : ActualPerformance)
    (d : Direction) (asOf : Tick) : Guard × Option Nat :=
  let src := creditToDraweeSource
  let g := Guard.all [
    l.related d asOf src,p.qualified d asOf src,
    fact src "Die Anweisung lautete rechtlich auf genau diese Schuld im Deckungsverhältnis" l.issuedByWayOfThisDebt,
    .check "Das Tilgungskonto erfasst dieselbe Deckungsschuld und die belegte konkrete Leistung zu ihrer Zeit"
      (e.debt == l.obligation && e.payment == p.performed.name && e.timeOfPayment == p.performed.atTime &&
        e.measure == p.measure && l.measure == p.measure),
    e.priorOutstanding.checked "Offene Schuld unmittelbar vor der Leistung" [src]
      (fun n => .check "Ein positiver Teil der Deckungsschuld ist offen" (0 < n)),
    p.quantity.checked "Belegte Menge der erfüllungswirksam zugeordneten Leistung" [src]
      (fun n => .check "Ein positiver Teil der angewiesenen Leistung wurde erfüllt" (0 < n)),
    fact src "Erfüllungszuordnung der bezeichneten Leistung gerade auf die Deckungsschuld ist rechtlich belegt"
      e.legallyThisAllocation]
  let amount := do
    let performed ← p.quantity.value?
    let outstanding ← e.priorOutstanding.value?
    return min performed outstanding
  (g, if g.established then amount else none)

def DraweeDebt.noDutyFromDebtAlone (l : DraweeDebt) (d : Direction) (asOf : Tick) : Guard :=
  l.related d asOf noAutomaticDutySource

structure IssuersPurpose where
  direction : Key
  payer : String
  beneficiary : String
  underlyingPerformance : String
  gaveDirectionForEffectingThisPerformance : Evidence := .unknown
  deriving Repr

def IssuersPurpose.linked (i : IssuersPurpose) (d : Direction) (asOf : Tick) : Guard :=
  if i.direction != d.key || i.payer != d.key.issuer || i.beneficiary != d.key.beneficiary ||
     i.underlyingPerformance.isEmpty then
    gap creditToIssuerSource "Bezeichneter Leistungszweck des Anweisenden gegenüber dem konkreten Anweisungsempfänger"
  else .all [
    d.deliveredWithAuthority asOf creditToIssuerSource,
    fact creditToIssuerSource "Die konkrete Anweisung dient gerade der Erfüllung dieses Leistungszwecks des Anweisenden"
      i.gaveDirectionForEffectingThisPerformance]

def IssuersPurpose.effect (i : IssuersPurpose) (d : Direction) (p : Record ActualPerformance)
    (asOf : Tick) : Guard × Option Tick :=
  let g := Guard.all [
    i.linked d asOf,
    p.guard "Tatsächliche dem Leistungszweck zugeordnete Leistung des Angewiesenen"
      [creditToIssuerSource] (fun e => e.qualified d asOf creditToIssuerSource)]
  (g, if g.established then p.selected.map (·.performed.atTime) else none)

end GermanLegalLean.BGB.DirectionPerformance
