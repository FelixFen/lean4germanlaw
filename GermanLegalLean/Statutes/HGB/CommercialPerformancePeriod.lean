import GermanLegalLean.Statutes.HGB.CommercialTransactionEffects

namespace GermanLegalLean.HGB.CommercialPerformancePeriod

open BGB.Deadlines

abbrev seasonSource := "hgb.359.1.1.local-trade-usage-interprets-seasonal-date"
abbrev eightDaysSource := "hgb.359.2.1.eight-full-days"

inductive Term where
  | spring | autumn | comparableSeason (expression : String) | numberedDays (count : Nat)
  | other | unresolved
  deriving BEq, Repr

structure Review where
  transaction : CommercialTransactionEffects.Transaction
  term : Term
  interpretationInDoubt : Evidence
  deriving Repr

def Review.scope (r : Review) (source : String) : Guard := .all [
  r.transaction.atLeastOne,
  .fact "Eine vorrangige eindeutige Vertragsauslegung ist nicht festgestellt" r.interpretationInDoubt [source]]

def Term.seasonal : Term → Guard
  | .spring | .autumn => .top
  | .comparableSeason expression =>
    .check "Eine vergleichbare saisonale Leistungszeit ist bezeichnet" (!expression.isEmpty)
  | .unresolved => .fact "Wortlaut der vereinbarten Leistungszeit ist ungeklärt" .unknown [seasonSource]
  | _ => .bottom

structure PlaceUsage where
  place : String
  term : Term
  earliest : Date
  latest : Date
  applicable : Evidence
  deriving Repr

def Review.localUsageGoverns (r : Review) (performancePlace : String) (u : PlaceUsage) : Guard := .all [
  r.scope seasonSource,
  r.term.seasonal,
  .check "Der Handelsgebrauch betrifft genau den Leistungsort und die vereinbarte Zeitangabe"
    (!performancePlace.isEmpty && u.place == performancePlace && u.term == r.term),
  .check "Der aus dem Handelsgebrauch ermittelte Zeitraum ist geordnet" ((compare u.earliest u.latest).isLE),
  .fact "Der bezeichnete Handelsgebrauch gilt für das konkrete Geschäft"
    u.applicable [seasonSource]]

def Review.seasonalDateFits (r : Review) (performancePlace : String) (u : PlaceUsage)
    (candidate : Date) : Guard := .all [
  r.localUsageGoverns performancePlace u,
  .check "Die geprüfte Leistungszeit liegt im aus dem Ortsgebrauch ermittelten Zeitraum"
    ((compare u.earliest candidate).isLE && (compare candidate u.latest).isLE)]

def Review.fullEightDays (r : Review) : Guard := .all [
  r.scope eightDaysSource,
  match r.term with
  | .numberedDays count => .check "Die Parteien haben eine Frist von genau acht Tagen vereinbart" (count == 8)
  | .unresolved => .fact "Die vereinbarte Fristlänge ist ungeklärt" .unknown [eightDaysSource]
  | _ => .bottom]

def Review.rawLastDay (r : Review) (start : Date) (basis : StartBasis) : Option Date :=
  if r.fullEightDays.established then
    match periodEnd start basis (.days 8) with
    | .ok result => some result.lastDay
    | .error _ => none
  else none

end GermanLegalLean.HGB.CommercialPerformancePeriod
