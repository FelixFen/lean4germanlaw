import GermanLegalLean.Statutes.HGB.SilentPartnership

namespace GermanLegalLean.HGB.SilentPartnershipInsolvency

open BGB.AvoidanceGrounds (Moment Observation)

abbrev claimSource := "hgb.236.1.1.claim-for-surplus-contribution-in-insolvency"
abbrev arrearsSource := "hgb.236.2.1.arrears-to-estate-up-to-uncovered-loss"

structure Opening where
  debtor : String
  courtOpening : Observation
  deriving Repr

/-- Die Beteiligungsrechnung enthält die wirksam geleistete und für das Verfahren
    anzurechnende Einlage sowie den rechtswirksam zugeordneten Verlustanteil.
    Forderungsrang, Anmeldung und vertragliche Eigenkapitalpflichten erfordern
    eine gesonderte Prüfung. -/
structure Review where
  participation : SilentPartnership.Participation
  asOf : Moment
  opening : Opening
  accountRelevantToOpening : Evidence
  statutoryContributionClaimApplies : Evidence
  statutoryArrearsDutyApplies : Evidence
  paidContributionCents : Option Nat
  allocatedLossCents : Option Nat
  deriving Repr

def Review.assessment (r : Review) : CompanyRegister.Assessment :=
  { r.participation.assessment with asOf := r.asOf }

def Review.afterOpening (r : Review) (source : String) : Guard := .all [
  r.participation.inScope source,
  .check "Das Insolvenzverfahren betrifft das Vermögen des Inhabers dieses Handelsgeschäfts"
    (r.opening.debtor == r.participation.operation.business.operator),
  r.opening.courtOpening.seen r.asOf "Das Insolvenzverfahren ist gerichtlich eröffnet" [source],
  match r.opening.courtOpening.when? with
  | some opened => .check "Die festgestellte stille Beteiligung liegt bei oder vor Verfahrenseröffnung"
      (r.participation.operation.atTime.noLaterThan opened)
  | none => .fact "Zeitliche Zuordnung von Beteiligung und Verfahrenseröffnung" .unknown [source],
  .fact "Die angesetzte Beteiligungsrechnung ist für dieses eröffnete Verfahren maßgeblich"
    r.accountRelevantToOpening [source]]

def Review.claimScope (r : Review) : Guard := .all [
  r.afterOpening claimSource,
  .fact "Für die geprüfte Einlageforderung gilt § 236 Abs. 1 HGB"
    r.statutoryContributionClaimApplies [claimSource]]

def Review.creditAfterLossCents (r : Review) : Option Nat := do
  let paid ← r.paidContributionCents
  let loss ← r.allocatedLossCents
  return paid - loss

def Review.mayAssertContributionClaim (r : Review) : Guard := .all [
  r.claimScope,
  match r.creditAfterLossCents with
  | some credit => .check "Die geleistete Einlage übersteigt den zugeordneten Verlustanteil" (credit > 0)
  | none => .fact "Geleistete Einlage oder zugeordneter Verlustanteil ist noch nicht ermittelt" .unknown [claimSource]]

def Review.insolvencyClaimCents (r : Review) : Option Nat :=
  if r.claimScope.established then r.creditAfterLossCents else none

inductive ArrearsBasis where
  | dueAtOpening
  | dueByAssessment
  | unresolved
  deriving Repr

/-- Beide Beträge erfassen nur die am Prüfzeitpunkt weiterhin unbezahlten Raten.
    Die erste Summe erfasst die bereits bei Eröffnung fälligen Raten, die zweite
    auch die später bis zum Prüfzeitpunkt fällig gewordenen Raten. -/
structure Arrears where
  unpaidDueAtOpeningCents : Nat
  unpaidDueByAssessmentCents : Nat
  basis : ArrearsBasis
  deriving Repr

def Review.uncoveredLossCents (r : Review) : Option Nat := do
  let paid ← r.paidContributionCents
  let loss ← r.allocatedLossCents
  return loss - paid

def Review.arrearsScope (r : Review) : Guard := .all [
  r.afterOpening arrearsSource,
  .fact "Für die geprüfte Einzahlung gilt die gesetzliche Verlustdeckungsgrenze nach § 236 Abs. 2 HGB"
    r.statutoryArrearsDutyApplies [arrearsSource]]

/-- Bei streitiger Auslegung begrenzen beide Stichtage den möglichen Betrag.
    Stimmen die Grenzen überein, hängt der Betrag nicht von der Auslegung ab. -/
def Arrears.lossCoverageBounds (a : Arrears) (uncoveredLoss : Nat) : Option (Nat × Nat) :=
  if a.unpaidDueAtOpeningCents ≤ a.unpaidDueByAssessmentCents then
    let atOpening := min a.unpaidDueAtOpeningCents uncoveredLoss
    let byAssessment := min a.unpaidDueByAssessmentCents uncoveredLoss
    some (match a.basis with
      | .dueAtOpening => (atOpening, atOpening)
      | .dueByAssessment => (byAssessment, byAssessment)
      | .unresolved => (atOpening, byAssessment))
  else
    none

def Review.lossCoverageBounds (r : Review) (arrears : Option Arrears) : Option (Nat × Nat) := do
  let loss ← r.uncoveredLossCents
  if loss == 0 then return (0, 0)
  let a ← arrears
  a.lossCoverageBounds loss

def Review.mustPayArrearsToEstate (r : Review) (arrears : Option Arrears) : Guard := .all [
  r.arrearsScope,
  match r.lossCoverageBounds arrears with
  | some (lower, upper) =>
    if lower > 0 || upper == 0 then
      .check "Rückständige Einlage ist zur Deckung des ungedeckten Verlustanteils erforderlich" (lower > 0)
    else
      .fact "Die Einzahlungspflicht hängt von der rechtlich maßgeblichen Fälligkeit der Restbeträge ab"
        .unknown [arrearsSource]
  | none => .fact "Rückständige Einlage oder ungedeckter Verlustanteil ist noch nicht ermittelt"
      .unknown [arrearsSource]]

def Review.arrearsPaymentCents (r : Review) (arrears : Option Arrears) : Option Nat := do
  if !r.arrearsScope.established then none else
    let (lower, upper) ← r.lossCoverageBounds arrears
    if lower == upper then some lower else none

end GermanLegalLean.HGB.SilentPartnershipInsolvency
