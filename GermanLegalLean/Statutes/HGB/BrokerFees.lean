import GermanLegalLean.Statutes.HGB.BrokerReceipt

namespace GermanLegalLean.HGB.BrokerFees

abbrev feeSource := "hgb.99.1.half-shares-absent-agreement-or-divergent-local-usage"

/-- Relative Anteile am Gesamtlohn. Auch ungerade Centbeträge werden als Bruch geprüft. -/
structure Allocation where
  firstWeight : Nat
  secondWeight : Nat
  deriving Repr

def Allocation.total (a : Allocation) : Nat := a.firstWeight + a.secondWeight

inductive Rule where
  | absent | known (shares : Allocation) | unresolved
  deriving Repr

def Rule.exists : Rule → Guard
  | .absent => .bottom
  | .known shares => if shares.total > 0 then .top else .fact "Verteilungsquote ist unbestimmt" .unknown [feeSource]
  | .unresolved => .fact "Feststellung einer einschlägigen Verteilungsregel ist offen" .unknown [feeSource]

def Rule.divergesFromHalf : Rule → Guard
  | .absent => .bottom
  | .known shares => if shares.total > 0 then
      .check "Die örtliche Quote weicht von der Halbteilung ab" (shares.firstWeight != shares.secondWeight)
    else .fact "Örtliche Quote ist unbestimmt" .unknown [feeSource]
  | .unresolved => .fact "Ob ein abweichender Ortsgebrauch besteht, ist ungeklärt" .unknown [feeSource]

structure Review where
  deal : BrokerReceipt.Deal
  feeOwed : Evidence
  feeCents : Nat
  agreement : Rule
  localUsage : Rule
  deriving Repr

def Review.scope (r : Review) : Guard := .all [
  r.deal.inScope feeSource,
  .fact "Für diesen Vermittlungsvorgang steht ein zu verteilender Maklerlohn fest" r.feeOwed [feeSource]]

def Review.halfByStatute (r : Review) : Guard := .all [
  r.scope, .deny r.agreement.exists, .deny r.localUsage.divergesFromHalf]

def Review.agreementGoverns (r : Review) : Guard := .all [r.scope,r.agreement.exists]

def Review.usageGoverns (r : Review) : Guard := .all [
  r.scope, .deny r.agreement.exists, r.localUsage.divergesFromHalf]

def Review.shareEquals (r : Review) (party : String) (num den : Nat) : Guard :=
  let checkShares := fun (shares : Allocation) =>
    .check "Der geprüfte Betrag entspricht genau der Quote dieser Partei am gesamten Maklerlohn"
      (r.deal.isParty party && den > 0 && shares.total > 0 &&
        num * shares.total == r.feeCents * (if party == r.deal.firstParty then shares.firstWeight else shares.secondWeight) * den)
  let byRule := fun (rule : Rule) =>
    match rule with
    | .known shares => if shares.total > 0 then checkShares shares else .fact "Anteil nicht bestimmbar" .unknown [feeSource]
    | .absent => .bottom
    | .unresolved => .fact "Verteilungsquote ist offen" .unknown [feeSource]
  .all [.check "Betrag und Vertragspartei sind bestimmt" (den > 0 && r.deal.isParty party),
    .any [.all [r.halfByStatute,checkShares ⟨1,1⟩],
      .all [r.agreementGoverns,byRule r.agreement], .all [r.usageGoverns,byRule r.localUsage]]]

end GermanLegalLean.HGB.BrokerFees
