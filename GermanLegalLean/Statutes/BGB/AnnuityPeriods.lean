import GermanLegalLean.Statutes.BGB.SuretyAgreement

namespace GermanLegalLean.BGB.AnnuityPeriods

open Obligations (Datum)
open PerformanceBreach (Occurrence)
open SuretyAgreement (fact gap)

abbrev advanceSource := "bgb.760.1.1.annuity_is_due_in_advance"
abbrev monetarySource := "bgb.760.2.1.cash_annuity_is_paid_three_months_in_advance"
abbrev inKindSource := "bgb.760.2.1.nature_and_purpose_determine_the_other_advance_period"
abbrev survivorSource := "bgb.760.3.1.full_period_is_due_if_the_creditor_survives_to_its_start"

structure AnnuityKey where
  entitlement : String
  debtor : String
  creditor : String
  deriving BEq, Repr

inductive PeriodKind where
  | money (currency : String) (threeMonthsByTheApplicableCalendar : Evidence)
  | other (performance : String) (periodDefinedByNatureAndPurpose : Evidence)
  deriving Repr

structure Period where
  key : AnnuityKey
  interval : String
  startingAt : Tick
  endingAt : Tick
  kind : PeriodKind
  totalMoneyForThePeriod : Datum Nat := .unknown
  deriving Repr

def Period.advance (period : Period) (key : AnnuityKey) (underlying : Guard) : Guard :=
  .all [underlying,
    .check "Der Vorauszahlungsabschnitt gehört zur konkret geschuldeten Rente mit bestimmten Beteiligten und Grenzen"
      (period.key == key && ![key.entitlement,key.creditor,key.debtor,period.interval].any String.isEmpty &&
        key.creditor != key.debtor && period.startingAt < period.endingAt)]

def Period.determined (period : Period) (key : AnnuityKey) (underlying : Guard) (citation : Option String := none) : Guard :=
  .all [period.advance key underlying,
    match period.kind with
    | .money unit threeMonths =>
      .all [.check "Die Währung der geschuldeten Geldrente ist bestimmt" !unit.isEmpty,
        fact (citation.getD monetarySource) "Beginn und Ende dieses Abschnitts entsprechen drei rechtlich bestimmten Monaten" threeMonths]
    | .other performance suitable =>
      .all [.check "Die konkrete sonstige Leistung ist bezeichnet" !performance.isEmpty,
        fact (citation.getD inKindSource) "Beschaffenheit und Zweck dieser Leistung bestimmen genau diesen Vorauszahlungsabschnitt" suitable]]

def Period.advanceBy (period : Period) (key : AnnuityKey) (underlying : Guard) (citation : Option String := none) : Option Tick :=
  if (period.determined key underlying citation).established then some period.startingAt else none

inductive LifeEvidence where
  | observedAtStart (person : String) (interval : String) (atTime : Tick) (alive : Evidence)
  | establishedDeath (person : String) (death : Occurrence) (diedAfterStartAtEqualMark : Evidence)
  | unknown | disputed
  deriving Repr

def LifeEvidence.survivedStart (life : LifeEvidence) (period : Period) (asOf : Tick) (source : String) : Guard :=
  let sameCreditor (person : String) := !person.isEmpty && person == period.key.creditor
  if period.startingAt > asOf then gap source "Überleben am noch ausstehenden Abschnittsbeginn"
  else match life with
    | .observedAtStart person interval atTime alive =>
      if sameCreditor person && interval == period.interval && atTime == period.startingAt then
        fact source "Der Rentengläubiger hat den Beginn dieses Abschnitts erlebt" alive
      else gap source "Überleben gerade der berechtigten Person zu Beginn desselben Abschnitts"
    | .establishedDeath person death order =>
      if sameCreditor person && death.atTime ≤ asOf then
        .all [death.observed asOf "Festgestellter Zeitpunkt des Todes des Rentengläubigers" [source],
          if period.startingAt == death.atTime then
            fact source "Die berechtigte Person hat bei gemeinsamer Zeitmarke den Beginn des Abschnitts noch erlebt" order
          else .check "Der Tod der berechtigten Person trat nach Beginn des Abschnitts ein" (period.startingAt < death.atTime)]
      else gap source "Bis zum Stichtag festgestellter Sterbezeitpunkt der konkret rentenberechtigten Person"
    | .unknown => gap source "Ob die konkret berechtigte Person den Abschnittsbeginn erlebt hat"
    | .disputed => fact source "Überleben der berechtigten Person am Abschnittsbeginn ist streitig" .disputed

def Period.fullAmount (period : Period) (key : AnnuityKey) (underlying : Guard) (life : LifeEvidence) (asOf : Tick)
    (citation : Option String := none) : Guard :=
  .all [period.determined key underlying citation,life.survivedStart period asOf (citation.getD survivorSource)]

def Period.moneyForWholePeriod (period : Period) (key : AnnuityKey) (underlying : Guard) (life : LifeEvidence)
    (asOf : Tick) (citation : Option String := none) : Datum Nat :=
  if (period.fullAmount key underlying life asOf citation).established then
    match period.kind with
    | .money .. => period.totalMoneyForThePeriod
    | .other .. => .unknown
  else .unknown

end GermanLegalLean.BGB.AnnuityPeriods
