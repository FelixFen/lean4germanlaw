import GermanLegalLean.Statutes.HGB.PartnershipManagement
import Std.Internal.Rat

namespace GermanLegalLean.HGB.PartnershipAnnualAccounts

open BGB.AvoidanceGrounds (Moment Observation)
open Std.Internal (Rat mkRat)

abbrev preparationSource := "hgb.120.1.1.managers-prepare-annual-accounts"
abbrev allocationSource := "hgb.120.1.2.determine-each-partners-share"
abbrev creditSource := "hgb.120.2.1.credit-profit-to-capital-share"
abbrev debitSource := "hgb.120.2.1.debit-loss-from-capital-share"

structure FiscalYear where
  id : String
  closes : Moment
  deriving Repr

structure Accounts where
  companyId : String
  fiscalYearId : String
  statementId : String
  prepared : Observation
  balanceSheet : Evidence
  incomeStatement : Evidence
  netCents : Int
  netAmountProven : Evidence
  deriving Repr

def Accounts.inScope (a : Accounts) (g : PartnershipManagement.Governance) (year : FiscalYear) : Guard := .all [
  g.scope,
  let atClose := { g.company with business := { g.company.business with atTime := year.closes } }
  atClose.isGeneralPartnership,
  .check "Gesellschaft, Geschäftsjahr und konkreter Abschluss sind bestimmt"
    (!year.id.isEmpty && !a.statementId.isEmpty && g.companyId == a.companyId && year.id == a.fiscalYearId),
  .check "Der Abschlussstichtag liegt im Prüfzeitraum" (year.closes.noLaterThan g.asOf)]

def Accounts.preparationOwedBy (a : Accounts) (g : PartnershipManagement.Governance) (year : FiscalYear)
    (person : String) : Guard := .all [
  a.inScope g year,
  g.managerById person preparationSource]

def Accounts.complete (a : Accounts) (g : PartnershipManagement.Governance) (year : FiscalYear)
    (source : String) : Guard := .all [
  a.inScope g year,
  a.prepared.seen g.asOf "Der Jahresabschluss ist bis zum Prüfzeitpunkt aufgestellt" [source],
  PartnershipChallengeProcedure.ordered (.occurred year.closes) a.prepared source,
  .fact "Eine Bilanz für das Geschäftsjahr ist aufgestellt" a.balanceSheet [source],
  .fact "Eine Gewinn- und Verlustrechnung für das Geschäftsjahr ist aufgestellt" a.incomeStatement [source]]

structure Weight where
  partner : String
  units : Nat
  deriving Repr

inductive Terms where
  | agreed (weights : List Weight)
  | absent | unknown | disputed
  deriving Repr

structure Distribution where
  participation : Terms
  agreedContributionValues : Terms
  statuteApplies : Evidence
  deriving Repr

def Weight.valid (weights : List Weight) (members : List String) : Bool :=
  let ids := weights.map Weight.partner
  ids.length == members.length && ids.eraseDups.length == ids.length &&
    members.all ids.contains && 0 < (weights.map Weight.units).sum

def Distribution.select (d : Distribution) (members : List String) : Option (List Weight) :=
  match d.participation with
  | .agreed weights => if Weight.valid weights members then some weights else none
  | .absent =>
    match d.agreedContributionValues with
    | .agreed weights => if Weight.valid weights members then some weights else none
    | .absent => some (members.map fun id => ⟨id,1⟩)
    | .unknown | .disputed => none
  | .unknown | .disputed => none

def Distribution.weights (d : Distribution) (g : PartnershipManagement.Governance) : Option (List Weight) :=
  if d.statuteApplies == .yes && g.scope.established then
    d.select (g.roster.map PartnershipManagement.Office.partner)
  else none

def Accounts.shareCents (a : Accounts) (g : PartnershipManagement.Governance) (year : FiscalYear)
    (d : Distribution) (person : String) : Option Rat := do
  if !(a.complete g year allocationSource).established || a.netAmountProven != .yes then none
  else
    let weights ← d.weights g
    let weight ← weights.find? (·.partner == person)
    return mkRat (a.netCents * Int.ofNat weight.units) (weights.map Weight.units).sum

def Accounts.determinesShares (a : Accounts) (g : PartnershipManagement.Governance) (year : FiscalYear)
    (d : Distribution) : Guard := .all [
  a.complete g year allocationSource,
  .fact "Das handelsrechtliche Jahresergebnis ist zuverlässig festgestellt" a.netAmountProven [allocationSource],
  .fact "Der gesetzliche Verteilungsmaßstab ist anwendbar" d.statuteApplies [allocationSource],
  match d.select (g.roster.map PartnershipManagement.Office.partner) with
  | some _ => .top
  | none => .fact "Die vorrangige Beteiligungsquote, Beitragsquote oder Kopfteilung ist ungeklärt"
      .unknown [allocationSource]]

structure CapitalAccount where
  partner : String
  openingCents : Rat
  openingAmountProven : Evidence
  deriving Repr

def CapitalAccount.resultDelta (c : CapitalAccount) (a : Accounts) (g : PartnershipManagement.Governance)
    (year : FiscalYear) (d : Distribution) : Option Rat :=
  a.shareCents g year d c.partner

def CapitalAccount.afterAllocation (c : CapitalAccount) (a : Accounts) (g : PartnershipManagement.Governance)
    (year : FiscalYear) (d : Distribution) : Option Rat := do
  if c.openingAmountProven != .yes then none
  else return c.openingCents + (← c.resultDelta a g year d)

def CapitalAccount.adjustsInDirection (c : CapitalAccount) (a : Accounts) (g : PartnershipManagement.Governance)
    (year : FiscalYear) (d : Distribution) (profit : Bool) : Guard :=
  let source := if profit then creditSource else debitSource
  .all [a.determinesShares g year d,
    .check "Der Kapitalanteil ist dem beteiligten Gesellschafter zugeordnet"
      (g.roster.any (·.partner == c.partner)),
    match c.resultDelta a g year d with
    | some share => .check "Das zuzurechnende Ergebnis verändert den Kapitalanteil in der betreffenden Richtung"
        (if profit then 0 < share else share < 0)
    | none => .fact "Der einzeln zuzurechnende Betrag ist noch ungeklärt" .unknown [source]]

end GermanLegalLean.HGB.PartnershipAnnualAccounts
