import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.SilentPartnershipSharing

open Std.Internal (Rat)

abbrev defaultSource := "hgb.231.1.1.appropriate-share-if-undetermined"
abbrev lossExclusionSource := "hgb.231.2.1.contract-may-exclude-loss-share"
abbrev profitProtectionSource := "hgb.231.2.1.contract-cannot-exclude-profit-share"

inductive Side where
  | profit | loss
  deriving BEq, Repr

/-- Die Einordnung als unbestimmt setzt voraus, dass die Quote auch durch Auslegung
    des Gesellschaftsvertrags nicht festgestellt werden kann. -/
inductive Term where
  | fixed (fraction : Rat) | unspecified | unknown | disputed
  deriving Repr

def Term.unspecifiedProved (t : Term) : Guard :=
  match t with
  | .unspecified => .top
  | .fixed _ => .bottom
  | .unknown => .fact "Ob sich der Anteil auch durch Auslegung aus dem Gesellschaftsvertrag ergibt, ist ungeklärt" .unknown [defaultSource]
  | .disputed => .fact "Ob sich der Anteil auch durch Auslegung aus dem Gesellschaftsvertrag ergibt, ist streitig" .disputed [defaultSource]

def Term.excludes (t : Term) (source : String) : Guard :=
  match t with
  | .fixed fraction => .check "Die festgestellte Regelung setzt die Beteiligung auf null" (fraction == 0)
  | .unspecified => .bottom
  | .unknown => .fact "Ein vertraglicher Ausschluss der Beteiligung ist ungeklärt" .unknown [source]
  | .disputed => .fact "Ein vertraglicher Ausschluss der Beteiligung ist streitig" .disputed [source]

structure Terms where
  assessment : CompanyRegister.Assessment
  proprietor : String
  silentPartner : String
  silentPartnership : Evidence
  profit : Term
  loss : Term
  appropriateProfit : Option Rat
  appropriateLoss : Option Rat
  deriving Repr

def Terms.scope (t : Terms) (source : String) : Guard := .all [
  t.assessment.scope source,
  .check "Geschäftsinhaber und stiller Gesellschafter sind verschieden und bezeichnet"
    (!t.proprietor.isEmpty && !t.silentPartner.isEmpty && t.proprietor != t.silentPartner),
  .fact "Es besteht die bezeichnete stille Gesellschaft" t.silentPartnership [source]]

def Terms.term (t : Terms) : Side → Term
  | .profit => t.profit
  | .loss => t.loss

def Terms.appropriateFraction (t : Terms) : Side → Option Rat
  | .profit => t.appropriateProfit
  | .loss => t.appropriateLoss

def Terms.appropriateShareControls (t : Terms) (side : Side) : Guard := .all [
  t.scope defaultSource,
  (t.term side).unspecifiedProved]

def Terms.mayExcludeLoss (t : Terms) : Guard := .all [
  t.scope lossExclusionSource,
  t.loss.excludes lossExclusionSource]

def Terms.profitExclusionIneffective (t : Terms) : Guard := .all [
  t.scope profitProtectionSource,
  t.profit.excludes profitProtectionSource]

def validFraction (side : Side) (fraction : Rat) : Bool :=
  if side == .profit then 0 < fraction && fraction ≤ 1
  else 0 ≤ fraction && fraction ≤ 1

/-- Der angemessene Anteil ist nach den konkreten Umständen zu ermitteln. Eine unwirksame
    Ausschlussklausel liefert keine automatische Entscheidung über den restlichen Vertrag. -/
def Terms.effectiveFraction (t : Terms) (side : Side) : Option Rat := do
  let source := if side == .profit then profitProtectionSource else lossExclusionSource
  if !((t.scope source).established) then none else
    let fraction ← match t.term side with
      | .fixed fraction => some fraction
      | .unspecified => t.appropriateFraction side
      | .unknown | .disputed => none
    if validFraction side fraction then some fraction else none

end GermanLegalLean.HGB.SilentPartnershipSharing
