import GermanLegalLean.Statutes.HGB.CommercialTransactionPresumptions

namespace GermanLegalLean.HGB.CommercialTransactionEffects

open CommercialTransactionPresumptions (Review)

abbrev extensionSource := "hgb.345.1.commercial-rules-extend-to-both-parties"
abbrev exceptionSource := "hgb.345.1.special-rule-prevails"

inductive Side where
  | first | second
  deriving BEq, Repr

inductive Scope where
  | extendsToBoth | bilateralCommercial | commercialForAffectedParty | excluded | unresolved
  deriving Repr

structure Transaction where
  deal : CommercialTransaction.Deal
  first : Review
  second : Review
  deriving Repr

def Transaction.eligible (t : Transaction) (source : String) : Guard := .all [
  t.deal.occurred source,
  .check "Das Rechtsgeschäft hat zwei verschiedene Beteiligte mit demselben Geschäftsbezug"
    (!t.first.party.id.isEmpty && !t.second.party.id.isEmpty &&
      t.first.party.id != t.second.party.id && t.first.deal.id == t.deal.id && t.second.deal.id == t.deal.id),
  match t.deal.kind with
  | .legalTransaction => .top
  | .unresolved => .fact "Der Vorgang ist ein zweiseitig zu beurteilendes Rechtsgeschäft" .unknown [source]
  | _ => .bottom]

def Transaction.commercial (t : Transaction) (side : Side) : Guard :=
  let facts := match side with | .first => t.first | .second => t.second
  { facts with deal := t.deal }.classifiedCommercial

def Transaction.atLeastOne (t : Transaction) : Guard :=
  .all [t.eligible extensionSource, .any [t.commercial .first, t.commercial .second]]

def Transaction.forBoth (t : Transaction) : Guard :=
  .all [t.eligible exceptionSource, t.commercial .first, t.commercial .second]

def Transaction.ruleApplies (t : Transaction) (scope : Scope) (side : Side) : Guard :=
  match scope with
  | .extendsToBoth => t.atLeastOne
  | .bilateralCommercial => t.forBoth
  | .commercialForAffectedParty => .all [t.eligible exceptionSource, t.commercial side]
  | .excluded => .bottom
  | .unresolved => .all [
    t.atLeastOne,
    .fact "Die Reichweite der einschlägigen handelsrechtlichen Sondervorschrift ist ungeklärt"
      .unknown [exceptionSource]]

def Transaction.displacesGeneralExtension (t : Transaction) (scope : Scope) : Guard := .all [
  t.atLeastOne,
  match scope with
  | .bilateralCommercial | .commercialForAffectedParty | .excluded => .top
  | .extendsToBoth => .bottom
  | .unresolved => .fact "Ob die Sondervorschrift eine andere Regel trifft, ist ungeklärt" .unknown [exceptionSource]]

end GermanLegalLean.HGB.CommercialTransactionEffects
