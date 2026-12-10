import GermanLegalLean.Statutes.BGB.ConstructionWithdrawalClock

namespace GermanLegalLean.BGB.ConstructionWithdrawalValue

open ConsumerBuildingDescription (ConstructionContext)
open AvoidanceGrounds (Moment)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open WorkContracts (fact gap)

abbrev obligationSource := "bgb.357e.1.value-for-performance-that-cannot-be-returned"
abbrev priceSource := "bgb.357e.2.agreed-remuneration-as-value-basis"
abbrev marketSource := "bgb.357e.3.market-value-if-agreed-remuneration-disproportionate"

inductive ExerciseBasis where
  | constructionRight (clockScope : ConstructionWithdrawalClock.Scope)
  | otherRight (rightAlsoTriggersSection357e : Evidence)
  | unknown | disputed
  deriving Repr

structure Exercise where
  contract : String
  consumer : String
  builder : String
  event : Occurrence
  basis : ExerciseBasis
  legallyEffectiveExerciseAtThisTime : Evidence := .unknown
  deriving Repr

def Exercise.applies (w : Exercise) (c : ConstructionContext) : Guard := .all [
  .check "Widerruf betrifft den bezeichneten Verbraucherbauvertrag und genau diese Parteien"
    (w.contract == c.contract.id && w.consumer == c.contract.customer && w.builder == c.contract.business &&
      !w.event.name.isEmpty && c.contract.atTime ≤ w.event.atTime),
  w.event.observed c.asOf "Rechtlich abgegrenzter Widerrufsvorgang" [obligationSource],
  fact obligationSource "Widerruf wurde für genau diesen Vertrag und zu dieser Zeit wirksam ausgeübt"
    w.legallyEffectiveExerciseAtThisTime,
  match w.basis with
  | .constructionRight scope =>
    if scope.construction.contract.id != c.contract.id || scope.construction.contract.customer != c.contract.customer ||
       scope.construction.contract.business != c.contract.business || scope.construction.contract.atTime != c.contract.atTime ||
       scope.construction.project.id != c.project.id || scope.construction.asOf != c.asOf then
      gap obligationSource "Geprüftes Recht und Ausübung betreffen denselben Vertrag am selben Bewertungszeitpunkt"
    else
      let embedded := scope.qualified obligationSource
      let current := {scope with construction := c}.qualified obligationSource
      if (embedded.established && current.established false) || (current.established && embedded.established false) ||
          (embedded.gaps ++ current.gaps).any (·.evidence == .disputed) then
        fact obligationSource "Zugeordnete Akten widersprechen sich über das Bestehen des besonderen Widerrufsrechts" .disputed
      else .any [current,embedded]
  | .otherRight assessed => .all [c.qualifies,
    fact obligationSource "Ein anderer wirksam ausgeübter Widerruf fällt für genau diesen Vertrag unter § 357e" assessed]
  | .unknown => .all [c.qualifies,gap obligationSource "Widerrufsgrund und die für ihn anwendbaren Rechtsfolgen sind geprüft"]
  | .disputed => .all [c.qualifies,fact obligationSource "Rechtsgrund des Widerrufs ist streitig" .disputed]]

structure RenderedWork where
  contract : String
  portion : String
  performance : Occurrence
  legallyRenderedForThisContract : Evidence := .unknown
  priorDespiteEqualMark : Evidence := .unknown
  returnExcludedByNature : Evidence := .unknown
  deriving Repr

def RenderedWork.owedValue (work : RenderedWork) (w : Exercise) (c : ConstructionContext) : Guard := .all [
  w.applies c,
  .check "Konkret erbrachte Bauleistung ist diesem Verbraucherbauvertrag zugeordnet und bezeichnet"
    (work.contract == c.contract.id && !work.portion.isEmpty && !work.performance.name.isEmpty),
  (if work.performance.name == w.event.name then
    fact obligationSource "Bauleistung und Widerruf werden unter derselben Ereigniskennung als verschiedene Vorgänge angegeben" .disputed
   else .top),
  work.performance.observed c.asOf "Bezeichnete Bauleistung wurde tatsächlich erbracht" [obligationSource],
  fact obligationSource "Die konkret bezeichnete Teilleistung wurde dem Verbraucher aus diesem Vertrag erbracht"
    work.legallyRenderedForThisContract,
  (if work.performance.atTime == w.event.atTime then
    fact obligationSource "Die Leistung wurde trotz gleicher Zeitmarke spätestens bis zum Widerruf erbracht" work.priorDespiteEqualMark
   else .check "Die bezeichnete Teilleistung wurde vor dem Widerruf erbracht"
      (work.performance.atTime < w.event.atTime)),
  fact obligationSource "Rückgewähr der Teilleistung ist nach ihrer Natur ausgeschlossen" work.returnExcludedByNature]

structure Appraisal where
  contract : String
  portion : String
  agreedCents : Datum Nat
  amountCorrectlyAllocated : Evidence := .unknown
  disproportionatelyHigh : Evidence := .unknown
  marketCents : Datum Nat
  marketValueForRenderedPortion : Evidence := .unknown
  deriving Repr

def Appraisal.allocated (a : Appraisal) (work : RenderedWork) (source : String) : Guard :=
  if a.contract == work.contract && a.portion == work.portion then .top
  else gap source "Wertbefund ist genau der bis zum Widerruf erbrachten und nicht rückgabefähigen Teilleistung zugeordnet"

def Appraisal.onAgreedAmount (a : Appraisal) (work : RenderedWork) (w : Exercise) (c : ConstructionContext) : Guard := .all [
  work.owedValue w c,a.allocated work priceSource,
  fact priceSource "Vergütung ist für genau die erbrachte Leistung vereinbart oder ihr rechnerisch zugeordnet" a.amountCorrectlyAllocated,
  .deny (fact priceSource "Vereinbarte Vergütung ist für die bezeichnete Leistung unverhältnismäßig hoch" a.disproportionatelyHigh),
  a.agreedCents.checked "Vereinbarte Vergütung für die bezeichnete Leistung in Cent" [priceSource] (fun _ => .top)]

def Appraisal.onMarketValue (a : Appraisal) (work : RenderedWork) (w : Exercise) (c : ConstructionContext) : Guard := .all [
  work.owedValue w c,a.allocated work marketSource,
  fact marketSource "Vereinbarte Vergütung ist für diese Teilleistung unverhältnismäßig hoch"
    a.disproportionatelyHigh,
  fact marketSource "Marktwert ist für genau die erbrachte Teilleistung zugeordnet" a.marketValueForRenderedPortion,
  a.marketCents.checked "Marktwert der erbrachten Leistung in Cent" [marketSource] (fun _ => .top)]

inductive Calculation where
  | agreed (cents : Nat)
  | market (cents : Nat)
  deriving DecidableEq, Repr

def Appraisal.amount (a : Appraisal) (work : RenderedWork) (w : Exercise) (c : ConstructionContext) :
    Option Calculation :=
  if (a.onMarketValue work w c).established then a.marketCents.value?.map .market
  else if (a.onAgreedAmount work w c).established then a.agreedCents.value?.map .agreed
  else none

end GermanLegalLean.BGB.ConstructionWithdrawalValue
