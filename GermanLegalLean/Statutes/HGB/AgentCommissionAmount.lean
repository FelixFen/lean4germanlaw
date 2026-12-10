import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.AgentCommissionAmount

abbrev rateSource := "hgb.87b.1.1.customary-rate"
abbrev basisSource := "hgb.87b.2.1.payable-consideration"
abbrev cashSource := "hgb.87b.2.2.cash-discount"
abbrev chargesSource := "hgb.87b.2.2.incidental-charges"
abbrev vatSource := "hgb.87b.2.3.statutory-vat-disclosure"
abbrev durationSource := "hgb.87b.3.1.fixed-duration"
abbrev initialSource := "hgb.87b.3.2.first-termination-period"
abbrev renewalSource := "hgb.87b.3.2.renewed-period"

structure Rate where
  numerator : Nat
  denominator : Nat
  deriving Repr

inductive RateChoice where
  | fixed (rate : Rate)
  | customary (rate : Option Rate)
  | unresolved
  deriving Repr

def RateChoice.resolved : RateChoice → Option Rate
  | .fixed rate | .customary (some rate) => if rate.denominator > 0 then some rate else none
  | _ => none

inductive CostTreatment where
  | included | chargedSeparatelyToCustomer | vatDisclosureOnly | unresolved
  deriving BEq, Repr

structure Cost where
  cents : Nat
  treatment : CostTreatment
  deriving Repr

def Cost.includedCents (c : Cost) : Option Nat :=
  match c.treatment with
  | .included | .vatDisclosureOnly => some c.cents
  | .chargedSeparatelyToCustomer => some 0
  | .unresolved => none

/-- Getrennte Betragskomponenten. Hauptentgelt nach tatsächlich genommenem Skonto
    und ohne die in costs bereits aufgeführten Kosten. -/
structure Installment where
  principalCentsAfterCashDiscount : Nat
  cashDiscountCents : Nat
  costs : List Cost
  deriving Repr

def Installment.basis (p : Installment) : Option Nat := do
  let components ← p.costs.mapM Cost.includedCents
  return p.principalCentsAfterCashDiscount + p.cashDiscountCents + components.sum

structure Renewal where
  /-- Ausschließlich Entgelte des nächsten Abschnitts bis zum nächsten maßgeblichen Kündigungstermin. -/
  installments : List Installment
  continued : Evidence
  deriving Repr

inductive Contract where
  | transaction (price : Installment)
  | fixedUse (entireTerm : List Installment)
  | indefiniteUse (toFirstThirdPartyTermination : List Installment) (later : List Renewal)
  | unresolved
  deriving Repr

structure Review where
  assessment : CompanyRegister.Assessment
  entitledUnder87 : Evidence
  payableByPrincipalOrCustomer : Evidence
  rate : RateChoice
  proposedRate : Rate
  contract : Contract
  /-- 0 für das Ausgangsgeschäft, 1 für den ersten Fortsetzungszeitraum usw. -/
  period : Nat
  proposedBasisCents : Nat
  deriving Repr

def Review.scope (r : Review) (source : String) : Guard := .all [
  r.assessment.scope source,
  .fact "Ein provisionsfähiges Geschäft ist bestimmt" r.entitledUnder87 [source]]

def Review.customaryRate (r : Review) : Guard := .all [
  r.scope rateSource,
  match r.rate with
  | .customary (some actual) =>
    .check "Der angesetzte Satz entspricht dem üblichen Satz"
      (actual.denominator > 0 && r.proposedRate.denominator > 0 &&
       actual.numerator * r.proposedRate.denominator == r.proposedRate.numerator * actual.denominator)
  | .customary none | .unresolved => .fact "Festlegung oder üblicher Satz ist ungeklärt" .unknown [rateSource]
  | .fixed _ => .bottom]

def Review.installments (r : Review) : Option (List Installment) :=
  match r.contract, r.period with
  | .transaction price, 0 => some [price]
  | .fixedUse prices, 0 | .indefiniteUse prices _, 0 => some prices
  | .indefiniteUse _ later, idx + 1 => (later[idx]?).map Renewal.installments
  | _, _ => none

def Review.applicablePeriod (r : Review) : Guard :=
  match r.contract, r.period with
  | .transaction _, 0 | .fixedUse _, 0 | .indefiniteUse _ _, 0 => .top
  | .indefiniteUse _ later, idx + 1 =>
    if idx < later.length then
      .all ((later.take (idx + 1)).map fun period =>
        .fact "Der Nutzungsvertrag besteht über den jeweiligen Kündigungszeitpunkt hinaus fort"
          period.continued [renewalSource])
    else .bottom
  | .unresolved, _ => .fact "Vertragsdauer oder Kündigungsperioden sind ungeklärt" .unknown [durationSource,initialSource]
  | _, _ => .bottom

def Review.basisCents (r : Review) : Option Nat := do
  let prices ← r.installments
  let amounts ← prices.mapM Installment.basis
  return amounts.sum

def Review.proposedBasisCorrect (r : Review) : Guard := .all [
  r.scope basisSource,r.applicablePeriod,
  .fact "Es handelt sich um das vom Dritten oder Unternehmer geschuldete Entgelt" r.payableByPrincipalOrCustomer [basisSource],
  match r.basisCents with
  | some amount => .check "Die angegebene Grundlage entspricht dem maßgeblichen Entgelt" (amount == r.proposedBasisCents)
  | none => .fact "Einzubeziehende Kostenbestandteile oder Beträge sind ungeklärt" .unknown [basisSource]]

def Review.correctCashTreatment (r : Review) : Guard := .all [
  r.proposedBasisCorrect,
  .check "Mindestens eine Rate des geprüften Abschnitts enthält einen tatsächlich gewährten Barzahlungsnachlass"
    ((r.installments.getD []).any (fun p => p.cashDiscountCents > 0))]

def Review.correctCostTreatment (r : Review) : Guard := .all [
  r.proposedBasisCorrect,
  .check "Die geprüften Entgeltbestandteile enthalten Nebenkosten"
    ((r.installments.getD []).any (fun p => !p.costs.isEmpty))]

def Review.correctVatTreatment (r : Review) : Guard := .all [
  r.proposedBasisCorrect,
  .check "Umsatzsteuer ist lediglich nach steuerrechtlichen Vorgaben gesondert ausgewiesen"
    ((r.installments.getD []).any (fun p => p.costs.any (fun c => c.treatment == .vatDisclosureOnly)))]

def Review.fixedPeriod (r : Review) : Guard := .all [
  r.proposedBasisCorrect,match r.contract with
  | .fixedUse _ => .top | .unresolved => .fact "Festlaufzeit ist ungeklärt" .unknown [durationSource] | _ => .bottom]

def Review.initialIndefinitePeriod (r : Review) : Guard := .all [
  r.proposedBasisCorrect,
  .check "Geprüft wird der erste Zeitraum" (r.period == 0),
  match r.contract with
  | .indefiniteUse _ _ => .top | .unresolved => .fact "Unbestimmte Vertragsdauer" .unknown [initialSource] | _ => .bottom]

def Review.continuedPeriod (r : Review) : Guard := .all [
  r.proposedBasisCorrect,
  .check "Geprüft wird ein weiterer Kündigungsabschnitt" (r.period > 0),
  match r.contract with
  | .indefiniteUse _ _ => .top | .unresolved => .fact "Fortsetzung eines unbefristeten Vertrags" .unknown [renewalSource] | _ => .bottom]

/-- Exakter Betrag als Zähler/Nenner in Cent ohne Rundung. -/
def Review.exactCommission (r : Review) : Option (Nat × Nat) := do
  if !(r.scope basisSource).established || !r.applicablePeriod.established ||
     !((Guard.fact "Geschuldetes Entgelt" r.payableByPrincipalOrCustomer [basisSource]).established) then none else
    let amount ← r.basisCents
    let rate ← r.rate.resolved
    return (amount * rate.numerator, rate.denominator)

end GermanLegalLean.HGB.AgentCommissionAmount
