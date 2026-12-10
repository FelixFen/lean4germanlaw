import GermanLegalLean.Statutes.HGB.SilentPartnershipSharing

namespace GermanLegalLean.HGB.SilentPartnershipAnnual

open Std.Internal (Rat mkRat)

open BGB.AvoidanceGrounds (Observation)

abbrev closingSource := "hgb.232.1.1.annual-profit-and-loss-calculation"
abbrev payoutSource := "hgb.232.1.1.distribute-allocated-profit"
abbrev lossCapSource := "hgb.232.2.1.loss-share-capped-at-contribution"
abbrev receivedProfitSource := "hgb.232.2.2.no-repayment-of-profit-for-later-loss"
abbrev replenishmentSource := "hgb.232.2.2.profit-first-replenishes-loss-depleted-contribution"
abbrev retainedSource := "hgb.232.3.1.unwithdrawn-profit-does-not-increase-contribution-unless-agreed"

inductive FiscalResult where
  | determined (amountCents : Int) | unknown | disputed
  deriving Repr

def FiscalResult.amount? : FiscalResult → Option Int
  | .determined amount => some amount
  | .unknown | .disputed => none

def FiscalResult.sign (r : FiscalResult) (predicate : Int → Bool) (source : String) : Guard :=
  match r with
  | .determined amount => .check "Das festgestellte Geschäftsergebnis hat das für den Befund erforderliche Vorzeichen" (predicate amount)
  | .unknown => .fact "Das Geschäftsergebnis des abgeschlossenen Jahres ist ungeklärt" .unknown [source]
  | .disputed => .fact "Das Geschäftsergebnis des abgeschlossenen Jahres ist streitig" .disputed [source]

/-- Das gesetzliche Einlagekonto wird getrennt von einem etwa vereinbarten zusätzlichen
    Verlustvortrag geführt. Über die Einlage hinausgehende Verrechnungspositionen sind
    kein geschuldeter Einlagebetrag und bleiben in der Regelabrechnung unberücksichtigt. -/
structure Ledger where
  paidCents : Nat
  outstandingCents : Nat
  unrecoveredLossCents : Rat
  earlierProfitReceivedCents : Nat
  proved : Evidence
  deriving Repr

def Ledger.contributionCents (l : Ledger) : Rat :=
  mkRat (Int.ofNat (l.paidCents + l.outstandingCents)) 1

private def lower (first second : Rat) : Rat :=
  if first ≤ second then first else second

def Ledger.balances (l : Ledger) (source : String) : Guard := .all [
  .fact "Die Einlage, ihr verlustbedingter Minderbetrag und der frühere Gewinnbezug sind belegt" l.proved [source],
  .check "Der vorgetragene Verlust liegt innerhalb des ursprünglichen Einlagebetrags"
    (0 ≤ l.unrecoveredLossCents && l.unrecoveredLossCents ≤ l.contributionCents)]

structure Review where
  terms : SilentPartnershipSharing.Terms
  financialYear : String
  yearClosed : Observation
  statutoryAnnualAccountingApplies : Evidence
  result : FiscalResult
  ledger : Ledger
  withdrawnFromCurrentDistributableProfitCents : Option Rat
  capitalisationAgreed : Evidence
  deriving Repr

def Review.calculationRequired (r : Review) : Guard := .all [
  r.terms.scope closingSource,
  .check "Das konkrete Geschäftsjahr ist bezeichnet" (!r.financialYear.isEmpty),
  r.yearClosed.seen r.terms.assessment.asOf "Das Geschäftsjahr ist abgelaufen" [closingSource],
  .fact "Für dieses Geschäftsjahr gelten die gesetzlichen Abrechnungsregeln"
    r.statutoryAnnualAccountingApplies [closingSource]]

def Review.nominalProfitCents (r : Review) : Option Rat := do
  let amount ← r.result.amount?
  let fraction ← r.terms.effectiveFraction .profit
  return mkRat (max amount 0) 1 * fraction

def Review.nominalLossCents (r : Review) : Option Rat := do
  let amount ← r.result.amount?
  let fraction ← r.terms.effectiveFraction .loss
  return mkRat (max (-amount) 0) 1 * fraction

private def supportedNumber (value : Option Rat) (description source : String) (predicate : Rat → Bool) : Guard :=
  match value with
  | some amount => .check description (predicate amount)
  | none => .fact description .unknown [source]

def Review.lossParticipatesSubjectToCap (r : Review) : Guard := .all [
  r.calculationRequired,
  r.result.sign (· < 0) lossCapSource,
  r.ledger.balances lossCapSource,
  supportedNumber r.nominalLossCents "Ein positiver rechnerischer Verlustanteil ist ermittelt" lossCapSource (· > 0)]

def Review.chargeableLossCents (r : Review) : Option Rat := do
  if !r.lossParticipatesSubjectToCap.established then none else
    let amount ← r.nominalLossCents
    return lower amount (r.ledger.contributionCents - r.ledger.unrecoveredLossCents)

def Review.noRecoveryOfPreviouslyPaidProfit (r : Review) : Guard := .all [
  r.calculationRequired,
  r.result.sign (· < 0) receivedProfitSource,
  .fact "Der frühere Gewinnbezug ist belegt" r.ledger.proved [receivedProfitSource],
  .check "Ein Gewinn wurde bereits in einem früheren Zeitraum bezogen" (r.ledger.earlierProfitReceivedCents > 0)]

def Review.profitAccount (r : Review) (source : String) : Guard := .all [
  r.calculationRequired,
  r.result.sign (· > 0) source,
  r.ledger.balances source,
  supportedNumber r.nominalProfitCents "Ein positiver rechnerischer Gewinnanteil ist ermittelt" source (· > 0)]

def Review.replenishesContribution (r : Review) : Guard := .all [
  r.profitAccount replenishmentSource,
  .check "Die Einlage ist durch noch nicht gedeckten Verlust vermindert" (r.ledger.unrecoveredLossCents > 0)]

def Review.replenishmentCents (r : Review) : Option Rat := do
  if !((r.profitAccount replenishmentSource).established) then none else
    let share ← r.nominalProfitCents
    return lower share r.ledger.unrecoveredLossCents

def Review.distributableProfitCents (r : Review) : Option Rat := do
  if !((r.profitAccount payoutSource).established) then none else
    let share ← r.nominalProfitCents
    return share - lower share r.ledger.unrecoveredLossCents

def Review.payoutAvailable (r : Review) : Guard := .all [
  r.profitAccount payoutSource,
  supportedNumber r.distributableProfitCents "Nach der Verlustdeckung verbleibt ein auszahlbarer Gewinnanteil" payoutSource (· > 0)]

def Review.unwithdrawnProfitCents (r : Review) : Option Rat := do
  let distributable ← r.distributableProfitCents
  let withdrawn ← r.withdrawnFromCurrentDistributableProfitCents
  if 0 ≤ withdrawn && withdrawn ≤ distributable then some (distributable - withdrawn) else none

def Review.withUnwithdrawnProfit (r : Review) : Guard := .all [
  r.payoutAvailable,
  supportedNumber r.unwithdrawnProfitCents "Ein verwendungsfähiger Gewinnbetrag ist nicht erhoben worden"
    retainedSource (· > 0)]

def Review.retentionWithoutIncrease (r : Review) : Guard := .all [
  r.withUnwithdrawnProfit,
  .deny (.fact "Eine wirksame abweichende Vereinbarung zur Einlageerhöhung ist festgestellt"
    r.capitalisationAgreed [retainedSource])]

def Review.retentionIncreasesByAgreement (r : Review) : Guard := .all [
  r.withUnwithdrawnProfit,
  .fact "Der Vertrag sieht die Einlageerhöhung durch den nicht erhobenen Gewinn vor"
    r.capitalisationAgreed [retainedSource]]

end GermanLegalLean.HGB.SilentPartnershipAnnual
