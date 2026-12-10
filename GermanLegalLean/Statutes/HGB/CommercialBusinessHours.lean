import GermanLegalLean.Statutes.HGB.CommercialTransactionEffects

namespace GermanLegalLean.HGB.CommercialBusinessHours

open BGB.AvoidanceGrounds (Moment)

abbrev renderingSource := "hgb.358.1.rendering-during-usual-business-hours"
abbrev demandSource := "hgb.358.1.demand-during-usual-business-hours"

structure Review where
  transaction : CommercialTransactionEffects.Transaction
  performancePlace : String
  atTime : Moment
  withinUsualBusinessHours : Evidence
  displacedByApplicableTerms : Evidence
  deriving Repr

def Review.scope (r : Review) (side : CommercialTransactionEffects.Side) (source : String) : Guard := .all [
  .check "Der Leistungsort ist bestimmt" (!r.performancePlace.isEmpty),
  r.transaction.ruleApplies .extendsToBoth side,
  .check "Der Leistungszeitpunkt liegt im Prüfzeitraum" (r.atTime.noLaterThan r.transaction.deal.assessment.asOf),
  match r.transaction.deal.made.when? with
  | some time => .check "Der Leistungszeitpunkt folgt dem Geschäft" (time.noLaterThan r.atTime)
  | none => .fact "Beginn des Geschäfts ist ungeklärt" .unknown [source],
  .deny (.fact "Eine vorrangige Regelung verdrängt die gewöhnliche Geschäftszeit"
    r.displacedByApplicableTerms [source])]

def Review.withinWindow (r : Review) (side : CommercialTransactionEffects.Side) (source : String) : Guard := .all [
  r.scope side source,
  .fact ("Für den konkreten Leistungsort und Vorgang liegt gewöhnliche Geschäftszeit vor: " ++ r.performancePlace)
    r.withinUsualBusinessHours [source]]

def Review.renderingWithinBusinessHours (r : Review) : Guard := r.withinWindow .first renderingSource

def Review.demandWithinBusinessHours (r : Review) : Guard := r.withinWindow .second demandSource

end GermanLegalLean.HGB.CommercialBusinessHours
