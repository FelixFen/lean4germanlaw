import GermanLegalLean.Statutes.HGB.CommercialSale

namespace GermanLegalLean.HGB.WeightPricing

abbrev exactTareSource := "hgb.380.1.1.weight-price-excludes-packaging-by-default"
abbrev fixedTareSource := "hgb.380.2.1.fixed-or-proportional-tare"
abbrev allowanceSource := "hgb.380.2.1.buyer-weight-allowance"
abbrev compensationSource := "hgb.380.2.1.compensation-for-defective-parts"

inductive Term (α : Type) where
  | absent | known (value : α) | unknown | disputed
  deriving Repr

inductive LocalUsage (α : Type) where
  | absent | unknown | disputed
  | established (place : String) (term : α) (appliesToThisTradeAndGoods : Evidence)
  deriving Repr

/-- Absence means that the inquiry ruled out an applicable term. -/
structure Terms (α : Type) where
  contract : Term α
  usage : LocalUsage α
  deriving Repr

def LocalUsage.atPlace (u : LocalUsage α) (place : Option String) : Term α :=
  match u with
  | .absent => .absent
  | .unknown => .unknown
  | .disputed => .disputed
  | .established location term relevant =>
    match place with
    | none => .unknown
    | some sellerPlace =>
      if sellerPlace.isEmpty || location.isEmpty then .unknown
      else if location != sellerPlace then .absent
      else match relevant with
      | .yes => .known term
      | .no => .absent
      | .unknown => .unknown
      | .disputed => .disputed

def Terms.governing (t : Terms α) (place : Option String) : Term α :=
  match t.contract with
  | .absent => t.usage.atPlace place
  | term => term

def Term.matches [BEq α] (t : Term α) (claimed : α) (description source : String)
    (equivalent : α → α → Bool := (· == ·)) : Guard :=
  match t with
  | .absent => .fact (description ++ " ist weder vereinbart noch am Erfüllungsort handelsüblich") .no [source]
  | .known value => .fact description (if equivalent claimed value then .yes else .no) [source]
  | .unknown => .fact description .unknown [source]
  | .disputed => .fact description .disputed [source]

structure Fraction where
  numerator : Nat
  denominator : Nat
  deriving BEq, Repr

def Fraction.equivalent (a b : Fraction) : Bool :=
  a.denominator > 0 && b.denominator > 0 && a.numerator * b.denominator == b.numerator * a.denominator

inductive Tare where
  | exact | gross | fixed (grams : Nat) | proportional (share : Fraction)
  deriving BEq, Repr

def Tare.valid : Tare → Bool
  | .proportional share => share.denominator > 0 && share.numerator ≤ share.denominator
  | _ => true

def Tare.equivalent (a b : Tare) : Bool :=
  match a, b with
  | .proportional left, .proportional right => left.equivalent right
  | _, _ => a == b

structure Review where
  sale : CommercialSale.Review
  lot : String
  priceByWeight : Evidence
  sellerPerformancePlace : Option String
  tare : Terms Tare
  grossGrams : Option Nat
  packageGrams : Option Nat
  weightAllowanceGrams : Terms Nat
  compensationCents : Terms Nat
  defectiveOrUnusableParts : Evidence
  deriving Repr

def Review.scope (r : Review) (source : String) : Guard := .all [
  r.sale.handelskauf source,
  .check "Das Gewicht bezieht sich auf ein bestimmtes Los des Handelskaufs" !r.lot.isEmpty,
  .fact "Der Kaufpreis ist nach dem Gewicht der Ware zu berechnen" r.priceByWeight [source]]

def Review.governingTare (r : Review) : Term Tare :=
  match r.tare.governing r.sellerPerformancePlace with
  | .absent => .known .exact
  | term => term

def Review.tareMethod (r : Review) (expected : Tare) (source : String) : Guard := .all [
  r.scope source,
  .check "Der abgefragte Ansatz ist als Tara mathematisch zulässig" expected.valid,
  r.governingTare.matches expected "Dieses Verfahren bestimmt das Abzugsgewicht" source Tare.equivalent]

def Review.exactTare (r : Review) : Guard := r.tareMethod .exact exactTareSource

def Review.fixedOrProportionalTare (r : Review) : Guard :=
  match r.governingTare with
  | .known (.fixed grams) => r.tareMethod (.fixed grams) fixedTareSource
  | .known (.proportional share) => r.tareMethod (.proportional share) fixedTareSource
  | .unknown => .all [r.scope fixedTareSource,
    .fact "Ein fester oder verhältnismäßiger Taraabzug ist ungeklärt" .unknown [fixedTareSource]]
  | .disputed => .all [r.scope fixedTareSource,
    .fact "Ein fester oder verhältnismäßiger Taraabzug ist streitig" .disputed [fixedTareSource]]
  | _ => .bottom

private def tareFraction (method : Tare) (gross : Nat) (measured : Option Nat) : Option Fraction :=
  match method with
  | .exact => measured.map fun mass => ⟨mass,1⟩
  | .gross => some ⟨0,1⟩
  | .fixed mass => some ⟨mass,1⟩
  | .proportional share => some ⟨gross * share.numerator,share.denominator⟩

def Review.billableWeight (r : Review) (claimed : Fraction) : Guard := .all [
  r.scope exactTareSource,
  .check "Das beanspruchte Gewicht hat einen zulässigen Nenner" (claimed.denominator > 0),
  match r.governingTare, r.grossGrams with
  | .known method, some gross => .all [
    r.tareMethod method exactTareSource,
    match tareFraction method gross r.packageGrams with
    | none => .fact "Das tatsächliche Gewicht der Verpackung ist ungeklärt" .unknown [exactTareSource]
    | some deduction =>
      let max := gross * deduction.denominator
      .all [
        .check "Der Taraabzug überschreitet das Bruttogewicht nicht" (deduction.numerator ≤ max),
        .check "Preisgewicht nach Taraabzug in Gramm ohne Rundung"
          (claimed.equivalent ⟨max - deduction.numerator, deduction.denominator⟩)]]
  | .disputed, _ => .fact "Die maßgebliche Tararegel ist streitig" .disputed [exactTareSource,fixedTareSource]
  | _, _ => .fact "Maßgebliche Tararegel oder Bruttogewicht ist ungeklärt" .unknown [exactTareSource,fixedTareSource]]

def Review.buyerWeightAllowance (r : Review) (grams : Nat) : Guard := .all [
  r.scope allowanceSource,
  .check "Der Gutgewichtsvorteil des Käufers hat ein positives Gewicht" (grams > 0),
  (r.weightAllowanceGrams.governing r.sellerPerformancePlace).matches grams
    "Das Gutgewicht in Gramm ist für den Käufer maßgeblich" allowanceSource]

def Review.compensation (r : Review) (cents : Nat) : Guard := .all [
  r.scope compensationSource,
  .fact "Das bezeichnete Los enthält schadhafte oder unbrauchbare Teile"
    r.defectiveOrUnusableParts [compensationSource],
  .check "Die angefragte Refaktie ist eine positive Geldvergütung" (cents > 0),
  (r.compensationCents.governing r.sellerPerformancePlace).matches cents
    "Die vereinbarte oder handelsübliche Refaktie entspricht diesem Centbetrag" compensationSource]

end GermanLegalLean.HGB.WeightPricing
