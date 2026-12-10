import GermanLegalLean.Statutes.HGB.Commission383

namespace GermanLegalLean.HGB.Commission393

abbrev riskSource := "hgb.393.1.1.agent-bears-unauthorised-credit-risk"
abbrev customSource := "hgb.393.2.1.local-custom-allows-price-deferral"
abbrev paymentSource := "hgb.393.3.1.immediate-price-on-unauthorised-credit-sale"
abbrev cashSource := "hgb.393.3.2.lower-cash-equivalent"
abbrev differenceSource := "hgb.393.3.2.price-difference-under-section-386"

inductive Accommodation where
  | advance | purchasePriceDeferral | otherCredit | none | unresolved
  deriving Repr

inductive Limit where
  | none | fixed (cents : Nat) | unresolved
  deriving Repr

structure Credit where
  commission : Commission383.Contract
  recipient : String
  kind : Accommodation
  granted : BGB.AvoidanceGrounds.Observation
  principalConsent : Evidence
  localTradeCustomAtTransaction : Evidence
  contraryPrincipalDirection : Evidence
  creditSaleConcluded : Evidence
  creditSalePriceCents : Nat
  hypotheticalCashPriceCents : Option Nat
  effectiveMinimum : Limit
  deriving Repr

def Credit.scope (c : Credit) (source : String) : Guard := .all [
  c.commission.qualifies,
  .check "Die Kreditbegünstigung betrifft einen bestimmten Dritten"
    (!c.recipient.isEmpty && c.recipient != c.commission.agent && c.recipient != c.commission.principal),
  c.granted.seen c.commission.assessment.asOf "Der Vorschuss oder Kredit wurde bis zum Prüfzeitpunkt gewährt" [source]]

def Credit.customPermits (c : Credit) : Guard := .all [
  c.scope customSource,
  match c.kind with
  | .purchasePriceDeferral => .top
  | .advance | .otherCredit | .none => .bottom
  | .unresolved => .fact "Ob eine Kaufpreisstundung vorliegt, ist ungeklärt" .unknown [customSource],
  .fact "Handelsgebrauch am Ort des Geschäfts sieht Kaufpreisstundung vor"
    c.localTradeCustomAtTransaction [customSource],
  .deny (.fact "Der Kommittent hat eine entgegenstehende Bestimmung getroffen"
    c.contraryPrincipalDirection [customSource])]

def Credit.agentBearsRisk (c : Credit) : Guard := .all [
  c.scope riskSource,
  match c.kind with
  | .advance | .purchasePriceDeferral | .otherCredit => .top
  | .none => .bottom
  | .unresolved => .fact "Ob Vorschuss oder Kredit gewährt wurde, ist ungeklärt" .unknown [riskSource],
  .deny (.fact "Der Kommittent hat der konkreten Gewährung zugestimmt" c.principalConsent [riskSource]),
  .deny c.customPermits]

def Credit.immediatePayment (c : Credit) : Guard := .all [
  c.agentBearsRisk,
  match c.commission.direction with
  | .sale => .top
  | .purchase | .other => .bottom
  | .unresolved => .fact "Ob es sich um eine Verkaufskommission handelt, ist ungeklärt" .unknown [paymentSource],
  match c.kind with
  | .purchasePriceDeferral | .otherCredit => .top
  | .advance | .none => .bottom
  | .unresolved => .fact "Ob ein Verkauf auf Kredit vorliegt, ist ungeklärt" .unknown [paymentSource],
  .fact "Der Kommissionär hat den Verkauf auf Kredit abgeschlossen" c.creditSaleConcluded [paymentSource],
  .check "Der vereinbarte Kaufpreis ist positiv" (c.creditSalePriceCents > 0)]

def Credit.lowerCashPrice (c : Credit) : Guard := .all [
  c.immediatePayment,
  match c.hypotheticalCashPriceCents with
  | some cash => .check "Der bei Barverkauf erzielbare Preis ist niedriger als der Kreditpreis"
      (cash > 0 && cash < c.creditSalePriceCents)
  | none => .fact "Der vergleichbare Barverkaufspreis ist ungeklärt" .unknown [cashSource]]

def Credit.additionalDifference (c : Credit) : Guard := .all [
  c.lowerCashPrice,
  match c.hypotheticalCashPriceCents, c.effectiveMinimum with
  | some cash, .fixed minimum => .check "Der Barverkaufspreis unterschreitet den gesetzten Mindestpreis"
      (cash < minimum)
  | _, .none => .bottom
  | _, _ => .fact "Eine bezifferbare Abweichung vom gesetzten Mindestpreis ist ungeklärt"
      .unknown [differenceSource]]

def Credit.purchasePriceCents (c : Credit) : Option Nat :=
  if c.immediatePayment.established then
    (c.hypotheticalCashPriceCents.filter (· > 0)).map (min c.creditSalePriceCents)
  else none

def Credit.differenceCents (c : Credit) : Option Nat :=
  if c.additionalDifference.established then
    match c.hypotheticalCashPriceCents, c.effectiveMinimum with
    | some cash, .fixed minimum => some (minimum - cash)
    | _, _ => none
  else none

end GermanLegalLean.HGB.Commission393
