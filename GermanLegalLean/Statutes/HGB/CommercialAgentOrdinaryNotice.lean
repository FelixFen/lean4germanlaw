import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.CommercialAgentOrdinaryNotice

open BGB.Deadlines (Date)
open BGB.AvoidanceGrounds (Moment Observation)
open Std.Time

abbrev tierSource := "hgb.89.1.1.tier"
abbrev sixSource := "hgb.89.1.2.six"
abbrev endpointSource := "hgb.89.1.3.endpoint"
abbrev extensionSource := "hgb.89.2.1.extension"
abbrev paritySource := "hgb.89.2.2.parity"
abbrev continuationSource := "hgb.89.3.1.continuation"
abbrev totalSource := "hgb.89.3.2.total"

inductive Term where
  | indefinite
  | fixed (ends : Date) (continuedByAgent continuedByPrincipal : Evidence)
  deriving Repr

inductive Party where | principal | agent deriving BEq, Repr

inductive EndConvention where
  | monthEnd | anyDay | fixedDay (dayOfMonth : Nat) | other (permitsTarget : Evidence)
  deriving Repr

structure Review where
  assessment : CompanyRegister.Assessment
  agencyWithinScope : Evidence
  start : Date
  term : Term
  received : Date
  target : Date
  terminating : Party
  agreedAgentMonths : Nat
  agreedPrincipalMonths : Nat
  endpoint : EndConvention
  deriving Repr

def Review.scope (r : Review) : Guard := .all [
  r.assessment.scope tierSource,
  .fact "Ein Handelsvertreterverhältnis im Anwendungsbereich der ordentlichen Hauptberufsfristen besteht" r.agencyWithinScope [tierSource],
  .check "Der Zugang liegt zwischen Vertragsbeginn und Prüfzeitpunkt"
    ((compare r.start r.received).isLE && (compare r.received r.assessment.asOf.day).isLE)]

def Review.continued (r : Review) : Guard := .all [
  r.scope,
  match r.term with
  | .indefinite => .bottom
  | .fixed ends byAgent byPrincipal => .all [
      .check "Die Befristung ist vor Zugang abgelaufen" ((compare r.start ends).isLE && (compare ends r.received).isLT),
      .fact "Der Vertreter hat den Vertrag nach Ablauf fortgesetzt" byAgent [continuationSource],
      .fact "Der Unternehmer hat den Vertrag nach Ablauf fortgesetzt" byPrincipal [continuationSource]]]

def Review.indefinite (r : Review) : Guard :=
  match r.term with
  | .indefinite => r.scope
  | .fixed .. => r.continued

def Review.minimumMonths (r : Review) : Nat :=
  if (compare r.received (r.start.addMonthsClip 12)).isLT then 1
  else if (compare r.received (r.start.addMonthsClip 24)).isLT then 2
  else if (compare r.received (r.start.addMonthsClip 60)).isLT then 3
  else 6

def Review.firstFive (r : Review) : Guard := .all [r.indefinite,
  .check "Die Kündigung fällt in die ersten fünf Vertragsjahre" (r.minimumMonths < 6)]

def Review.afterFive (r : Review) : Guard := .all [r.indefinite,
  .check "Fünf Vertragsjahre sind bei Zugang vollendet" (r.minimumMonths == 6)]

def Review.effectiveMonths (r : Review) : Nat :=
  let agentMonths := max r.minimumMonths r.agreedAgentMonths
  match r.terminating with
  | .principal => max agentMonths r.agreedPrincipalMonths
  | .agent => agentMonths

def Review.extended (r : Review) : Guard := .all [r.indefinite,
  .check "Die wirksame Frist des Kündigenden ist durch Vereinbarung länger als die gesetzliche Mindestfrist"
    (r.minimumMonths < r.effectiveMonths)]

def Review.principalSteppedUp (r : Review) : Guard := .all [r.indefinite,
  .check "Die für den Unternehmer vorgesehene Frist unterschreitet die wirksame Vertreterfrist"
    (r.terminating == .principal && max r.minimumMonths r.agreedPrincipalMonths < r.agreedAgentMonths)]

def Review.permittedDay (r : Review) : Guard := .all [r.indefinite,
  match r.endpoint with
  | .monthEnd => .check "Der Endtermin ist der letzte Kalendertag des Monats"
      (r.target == (BGB.Deadlines.interpretMonthTerm r.target.year r.target.month .last).lastDay)
  | .anyDay => .top
  | .fixedDay day => .check "Der Termin entspricht dem wirksam vereinbarten Monatstag"
      (r.target.day.val.toNat == day)
  | .other permits => .fact "Die wirksame abweichende Terminvereinbarung erlaubt den konkreten Endtermin" permits [endpointSource]]

def Review.permittedTermination (r : Review) : Guard := .all [
  r.permittedDay,
  .check "Die für den Kündigenden maßgebliche Anzahl von Kalendermonaten ist eingehalten"
    ((compare (r.received.addMonthsClip (Month.Offset.ofNat r.effectiveMonths)) r.target).isLE)]

def Review.overallDurationUsed (r : Review) : Guard := .all [r.continued, r.permittedTermination]

end GermanLegalLean.HGB.CommercialAgentOrdinaryNotice
