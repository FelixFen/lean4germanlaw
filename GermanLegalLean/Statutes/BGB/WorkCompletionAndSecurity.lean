import GermanLegalLean.Statutes.BGB.WorkDefectLimitation
import GermanLegalLean.Statutes.BGB.WorkRemuneration
import GermanLegalLean.Statutes.BGB.WorkRiskAndEnding

namespace GermanLegalLean.BGB.WorkCompletionAndSecurity

open AvoidanceGrounds (Moment Observation)
open Obligations (Datum)
open ServiceContractDuration (dates earlier fact gap)
open WorkAcceptance (Scope Key Completion Acceptance)
open WorkRemuneration (Fee Maturity)
open WorkRiskAndEnding (LossReview AllocableWorkFailure PriorWorkCosts)
open WorkDefectLimitation (AcceptanceStart)
open WorkContracts (WorkRef Review)

abbrev completionSource := "bgb.646.1.completion-in-place-of-excluded-acceptance"
abbrev pledgeSource := "bgb.647.1.work-contractors-lien-in-customers-movable"
abbrev shipMortgageSource := "bgb.647a.1.shipyard-can-demand-ship-mortgage"
abbrev unfinishedShipSource := "bgb.647a.2.ship-mortgage-only-for-rendered-part-and-expenses-before-completion"
abbrev excludesPledgeSource := "bgb.647a.3.no-section-647-in-the-shipyard-case"

structure CompletionInLieu where
  id : String
  completion : Completion
  acceptanceExcludedByNature : Evidence := .unknown
  legallyCompleteForThisQuestion : Evidence := .unknown
  deriving Repr

def CompletionInLieu.applies (c : CompletionInLieu) (s : Scope) : Guard := .all [
  s.bound c.completion.key completionSource,
  fact completionSource "Eine Abnahme dieses Werks ist nach seiner Beschaffenheit ausgeschlossen"
    c.acceptanceExcludedByNature]

def CompletionInLieu.qualified (c : CompletionInLieu) (s : Scope) : Guard := .all [
  c.applies s,.check "Der rechtlich zu bewertende Vollendungsvorgang ist bezeichnet" !c.id.isEmpty,
  c.completion.established s completionSource,
  fact completionSource "Der bezeichnete Vorgang ist die rechtlich maßgebliche Vollendung dieses Werks"
    c.legallyCompleteForThisQuestion]

def CompletionInLieu.forLimitation (c : CompletionInLieu) (s : Scope) : Option AcceptanceStart :=
  if (c.qualified s).established && s.part == .whole then some ⟨s.context.ref,c.id,c.completion.occurred,
    .substituteByCompletion c.acceptanceExcludedByNature c.legallyCompleteForThisQuestion⟩ else none

def CompletionInLieu.forRemuneration (c : CompletionInLieu) (f : Fee) (s : Scope) : Maturity :=
  ⟨f.key,f.id,c.completion.occurred.when?,f.amountCents.value?,
    .all [c.qualified s,f.bound s completionSource]⟩

structure InterestAtCompletion where
  key : Key
  feeId : String
  stillUnpaid : Evidence := .unknown
  deferred : Evidence := .unknown
  deriving Repr

def CompletionInLieu.forInterest (c : CompletionInLieu) (i : InterestAtCompletion)
    (f : Fee) (s : Scope) : Guard := .all [
  c.qualified s,f.bound s completionSource,
  .check "Die Zinsprüfung bei Vollendung betrifft denselben Vergütungsanspruch"
    (i.key == f.key && i.feeId == f.id),
  fact WorkRemuneration.interestSource "Die Vergütung ist in Geld festgesetzt" f.fixedInMoney,
  fact WorkRemuneration.interestSource "Die Geldvergütung ist bei Vollendung noch nicht entrichtet" i.stillUnpaid,
  .deny (fact WorkRemuneration.interestSource "Die Geldvergütung ist bei Vollendung gestundet" i.deferred)]

def CompletionInLieu.consistentAcceptance (c : CompletionInLieu) (l : LossReview) (s : Scope) : Guard :=
  match l.acceptance with
  | .found (some accepted) =>
    if (c.applies s).established && (accepted.checked s completionSource).established then
      fact completionSource "Für dasselbe Werk sind der Ausschluss und eine rechtswirksame Abnahme belegt" .disputed
    else .top
  | _ => .top

private def CompletionInLieu.chronology (c : CompletionInLieu) (l : LossReview) (s : Scope) : Guard :=
  match c.completion.occurred,l.loss with
  | .disputed,_ | _,.disputed => fact completionSource "Reihenfolge von Vollendung und Verlust ist streitig" .disputed
  | .absent,.occurred _ =>
    if c.completion.workActuallyFinished == .yes || c.legallyCompleteForThisQuestion == .yes then
      fact completionSource "Die Vollendung des Werks ist zugleich festgestellt und ausgeschlossen" .disputed
    else if c.completion.workActuallyFinished == .disputed || c.legallyCompleteForThisQuestion == .disputed then
      fact completionSource "Die Vollendung des Werks ist streitig" .disputed
    else fact completionSource "Eine Vollendung bis zum Prüfzeitpunkt ist ausdrücklich ausgeschlossen" .no
  | .occurred complete,.occurred loss =>
    let candidate := c.qualified s
    if candidate.established then
      if complete.noLaterThan loss && loss.noLaterThan complete then
        gap completionSource "Reihenfolge von Vollendung und Verlust bei gleicher Zeitmarke"
      else .all [candidate,.check "Die rechtliche Vollendung liegt vor dem Verlust" (earlier complete loss)]
    else if candidate.established false then
      gap completionSource "Der bezeichnete Vorgang ist als Vollendung widerlegt. Die Vollendung im maßgeblichen Zeitraum ist noch zu prüfen."
    else candidate
  | _,_ => gap completionSource "Reihenfolge von Vollendung und Verlust ist bestimmt"

def CompletionInLieu.beforeLoss (c : CompletionInLieu) (l : LossReview) (s : Scope) : Guard := .all [
  c.applies s,l.identified s completionSource,c.consistentAcceptance l s,c.chronology l s]

def CompletionInLieu.contractorRisk (c : CompletionInLieu) (l : LossReview) (s : Scope) : Guard := .all [
  l.accidental s completionSource,
  c.applies s,c.consistentAcceptance l s,
  .deny (.any [c.beforeLoss l s,l.afterDefault s,l.afterDispatch s])]

def CompletionInLieu.exposureBeforeLoss (c : CompletionInLieu) (l : LossReview) (s : Scope) : Guard := .all [
  l.accidental s completionSource,c.beforeLoss l s]

def CompletionInLieu.forFailure (c : CompletionInLieu) (f : AllocableWorkFailure) (s : Scope) : Guard :=
  -- Evaluate the § 645 trigger with legally inapplicable acceptance replaced by completion.
  let substituted := {f with incident.acceptance := .found none}
  .all [c.applies s,c.consistentAcceptance f.incident s,
    substituted.costsOwed s,.deny (c.beforeLoss f.incident s)]

structure WorkClaim where
  key : Key
  id : String
  owedByThisCustomerUnderWorkContract : Evidence := .unknown
  deriving Repr

def WorkClaim.binding (c : WorkClaim) (s : Scope) (source : String) : Guard := .all [
  s.bound c.key source,.check "Die zu sichernde Forderung ist bezeichnet" !c.id.isEmpty,
  fact source "Die Forderung besteht gegen den Besteller aus genau diesem Werkvertrag"
    c.owedByThisCustomerUnderWorkContract]

inductive PossessionBasis where
  | duringManufacture (sameThingManufacturedByContractor : Evidence)
  | forRepair (sameThingTakenToRepairByContractor : Evidence)
  | other | unknown | disputed
  deriving Repr

structure LienFacts where
  claim : WorkClaim
  physicalThing : String
  holder : String
  tookPossession : Observation
  atCreation : Observation
  thingBelongsToThisWork : Evidence := .unknown
  qualifiesAsMovableThing : Evidence := .unknown
  customerOwnsThingAtCreation : Evidence := .unknown
  legallyHoldsThingAtCreation : Evidence := .unknown
  route : PossessionBasis := .unknown
  deriving Repr

inductive ShipWork where
  | shipbuilding (constructionIsTheMortgageObject : Evidence)
  | repair (shipBelongsToCustomer : Evidence)
  | other | unknown | disputed
  deriving Repr

structure ShipyardFacts where
  key : Key
  vesselId : String
  personOperatingYard : String
  yardId : String
  operatorInScope : Evidence := .unknown
  tellsSameIdentifiedShipWork : Evidence := .unknown
  nature : ShipWork := .unknown
  wholeWorkComplete : Evidence := .unknown
  deriving Repr

def ShipyardFacts.scope (y : ShipyardFacts) (s : Scope) (source : String) : Guard := .all [
  s.bound y.key source,
  .check "Schiffswerft und ihr Inhaber im bezeichneten Vertrag sind identifiziert"
    (!y.yardId.isEmpty && y.personOperatingYard == s.context.ref.contractor && !y.vesselId.isEmpty),
  fact source "Der Anspruchsteller ist für diesen Werkvertrag Inhaber der bezeichneten Schiffswerft"
    y.operatorInScope,
  fact source "Forderung und Sicherheit betreffen gerade das dem Vertrag zugeordnete Schiff oder Schiffsbauwerk"
    y.tellsSameIdentifiedShipWork,
  match y.nature with
  | .shipbuilding qualified => fact source "Das Schiffsbauwerk ist gerade der bezeichnete Hypothekengegenstand" qualified
  | .repair owned => fact source "Das konkret auszubessernde Schiff gehört dem Besteller" owned
  | .other => .bottom
  | .unknown => gap source "Bau oder Ausbesserung des bezeichneten Schiffs"
  | .disputed => fact source "Einordnung des konkreten Werftvertrags ist streitig" .disputed]

def ShipyardFacts.demand (y : ShipyardFacts) (s : Scope) (c : WorkClaim) : Guard := .all [
  y.scope s shipMortgageSource,c.binding s shipMortgageSource]

def ShipyardFacts.fullCoverage (y : ShipyardFacts) (s : Scope) (c : WorkClaim) : Guard := .all [
  y.demand s c,
  fact shipMortgageSource "Das konkret bezeichnete Schiffswerk ist vollendet" y.wholeWorkComplete]

def ShipyardFacts.toDate (y : ShipyardFacts) (s : Scope) (c : WorkClaim) : Guard := .all [
  y.scope s unfinishedShipSource,c.binding s unfinishedShipSource,
  .deny (fact unfinishedShipSource "Das konkret bezeichnete Schiffswerk ist vollendet" y.wholeWorkComplete)]

def ShipyardFacts.partialCoverage (y : ShipyardFacts) (s : Scope) (c : WorkClaim)
    (amount : PriorWorkCosts) : Option Nat :=
  amount.amount s unfinishedShipSource (y.toDate s c)

def ShipyardFacts.excludesLien (y : ShipyardFacts) (s : Scope) : Guard :=
  y.scope s excludesPledgeSource

inductive ShipyardAssessment where
  | documented (record : ShipyardFacts)
  | inapplicable (determinedForThisThing : Evidence)
  | unknown | disputed
  deriving Repr

def LienFacts.shipyardException (l : LienFacts) (s : Scope) : ShipyardAssessment → Guard
  | .documented y =>
    if y.key == l.claim.key && y.vesselId == l.physicalThing then y.excludesLien s
    else gap excludesPledgeSource "Werftbefund betrifft genau die Sache des geprüften Pfandrechts"
  | .inapplicable .yes => .deny (fact excludesPledgeSource
    "Die besondere Werftregel ist für diesen Vorgang und Gegenstand ausgeschlossen" .yes)
  | .inapplicable .disputed => fact excludesPledgeSource
    "Ausschluss der Werftregel für diesen Vorgang und Gegenstand ist streitig" .disputed
  | .inapplicable _ => gap excludesPledgeSource "Ausschluss der Werftregel für diesen Vorgang und Gegenstand ist belegt"
  | .unknown => gap excludesPledgeSource "Anwendbarkeit der Werftregel auf die betreffende Sache ist geprüft"
  | .disputed => fact excludesPledgeSource "Anwendbarkeit der Werftregel auf die betreffende Sache ist streitig" .disputed

def LienFacts.arises (l : LienFacts) (s : Scope) (shipyard : ShipyardAssessment) : Guard := .all [
  l.claim.binding s pledgeSource,
  .check "Bewegliche Sache und besitzender Unternehmer sind eindeutig zugeordnet"
    (!l.physicalThing.isEmpty && l.holder == s.context.ref.contractor),
  l.atCreation.seen s.context.asOf "Der geprüfte Entstehungszeitpunkt ist eingetreten" [pledgeSource],
  dates s.context.concluded l.atCreation Moment.noLaterThan pledgeSource
    "Der Werkvertrag besteht zum geprüften Entstehungszeitpunkt",
  dates l.tookPossession l.atCreation Moment.noLaterThan pledgeSource
    "Der Unternehmer hat den Besitz an der bezeichneten Sache bis dahin erlangt",
  fact pledgeSource "Die Sache gehört zu der ausgeführten Herstellung oder Ausbesserung" l.thingBelongsToThisWork,
  fact pledgeSource "Die Sache ist beweglich" l.qualifiesAsMovableThing,
  fact pledgeSource "Zum geprüften Entstehungszeitpunkt gehört dieselbe Sache dem Besteller" l.customerOwnsThingAtCreation,
  fact pledgeSource "Der Unternehmer hat zum geprüften Entstehungszeitpunkt Besitz an der Sache" l.legallyHoldsThingAtCreation,
  .deny (l.shipyardException s shipyard),
  match l.route with
  | .duringManufacture proven => fact pledgeSource "Besitz wurde bei Herstellung genau dieser Sache erlangt" proven
  | .forRepair proven => fact pledgeSource "Besitz wurde zum Zweck der Ausbesserung genau dieser Sache erlangt" proven
  | .other => .bottom
  | .unknown => gap pledgeSource "Die rechtlich maßgebliche Art der Besitzverschaffung ist belegt"
  | .disputed => fact pledgeSource "Der Zusammenhang von Besitzverschaffung und Werkleistung ist streitig" .disputed]

end GermanLegalLean.BGB.WorkCompletionAndSecurity
