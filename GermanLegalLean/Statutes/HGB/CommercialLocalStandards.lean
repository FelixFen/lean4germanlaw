import GermanLegalLean.Statutes.HGB.CommercialTransactionEffects

namespace GermanLegalLean.HGB.CommercialLocalStandards

abbrev localSource := "hgb.361.1.local-measures-and-standards-as-contractual-default"

inductive Dimension where
  | measure | weight | currency | timeReckoning | distance | other | unresolved
  deriving BEq, Repr

def Dimension.covered : Dimension → Guard
  | .measure | .weight | .currency | .timeReckoning | .distance => .top
  | .other => .bottom
  | .unresolved => .fact "Art der auszulegenden Angabe ist ungeklärt" .unknown [localSource]

structure Review where
  transaction : CommercialTransactionEffects.Transaction
  performancePlace : String
  dimension : Dimension
  interpretationInDoubt : Evidence
  deriving Repr

structure LocalStandard where
  place : String
  dimension : Dimension
  value : String
  inForceThere : Evidence
  deriving Repr

def Review.localStandardGoverns (r : Review) (s : LocalStandard) : Guard := .all [
  r.transaction.atLeastOne,
  r.dimension.covered,
  .fact "Für diese Dimension besteht nach Auslegung des Vertrags ein Zweifel"
    r.interpretationInDoubt [localSource],
  .check "Der Maßstab betrifft dieselbe Dimension am Ort der konkreten Vertragserfüllung"
    (!r.performancePlace.isEmpty && s.place == r.performancePlace && s.dimension == r.dimension &&
      !s.value.isEmpty),
  .fact "Der bezeichnete Maßstab gilt am Erfüllungsort für diesen Vorgang" s.inForceThere [localSource]]

def Review.matchesLocalStandard (r : Review) (s : LocalStandard) (candidate : String) : Guard := .all [
  r.localStandardGoverns s,
  .check "Die geprüfte Auslegung entspricht dem am Erfüllungsort geltenden Maßstab"
    (!candidate.isEmpty && candidate == s.value)]

end GermanLegalLean.HGB.CommercialLocalStandards
