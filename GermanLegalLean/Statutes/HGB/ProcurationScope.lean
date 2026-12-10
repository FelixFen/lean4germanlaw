import GermanLegalLean.Statutes.HGB.ProcurationGrant

namespace GermanLegalLean.HGB.ProcurationScope

open BGB.AvoidanceGrounds (Moment Observation)

abbrev businessSource := "hgb.49.1.1.covers-judicial-and-extrajudicial-commercial-acts"
abbrev propertySource := "hgb.49.2.1.special-authority-for-land-transfer-or-encumbrance"

inductive PropertyAct where
  | transfer | encumbrance
  deriving BEq, Repr

inductive Transaction where
  | judicial | extrajudicial | landPurchase
  | landDisposition (act : PropertyAct) (plot : String) (belongsToPrincipal : Evidence)
  | foundational | personal | unresolved
  deriving Repr

def Transaction.commercialType (t : Transaction) (commercialConnection : Evidence) : Guard :=
  match t with
  | .judicial | .extrajudicial | .landPurchase | .landDisposition _ _ _ =>
    .fact "Das Geschäft gehört zu den Rechtsgeschäften, die ein Handelsgewerbe mit sich bringen kann"
      commercialConnection [businessSource]
  | .foundational | .personal => .bottom
  | .unresolved => .fact "Einordnung des Geschäfts als betriebliches Handelsgeschäft ist ungeklärt"
    .unknown [businessSource]

inductive PropertyInterpretation where
  | regardlessOfOwner | principalPlotsOnly | unresolved
  deriving Repr

def Transaction.needsSpecialGrant (t : Transaction) (reading : PropertyInterpretation) : Guard :=
  match t with
  | .landDisposition _ _ ownership =>
    match reading with
    | .regardlessOfOwner => .top
    | .principalPlotsOnly =>
      .fact "Das Grundstück gehört dem Prinzipal und fällt nach der gewählten Auslegung unter die Ausnahme"
        ownership [propertySource]
    | .unresolved => .fact "Reichweite des Grundstücksvorbehalts bei atypischen Eigentumsverhältnissen" .unknown [propertySource]
  | .unresolved => .fact "Ob eine Grundstücksveräußerung oder Belastung vorliegt, ist ungeklärt" .unknown [propertySource]
  | _ => .bottom

structure SpecialGrant where
  principal : String
  authorisedProcurists : List String
  coveredActs : List PropertyAct
  coveredPlots : Option (List String)
  effective : Observation
  attributableToPrincipal : Evidence
  deriving Repr

structure Review where
  grant : ProcurationGrant.Grant
  actingFor : String
  signers : List String
  atTime : Moment
  transaction : Transaction
  commercialConnection : Evidence
  grantStillInForce : Evidence
  interpretation : PropertyInterpretation
  specialGrant : Option SpecialGrant
  deriving Repr

def Review.procurationOperates (r : Review) : Guard :=
  let grant := { r.grant with operation := { r.grant.operation with atTime := r.atTime } }
  .all [
    grant.effective,
    .check "Das Geschäft wird im Namen des Inhabers vorgenommen"
      (r.actingFor == grant.operation.business.operator),
    .fact "Die Prokura besteht zum Zeitpunkt des Rechtsgeschäfts fort" r.grantStillInForce [businessSource],
    match grant.mode with
    | .individual person => .check "Der einzelvertretungsberechtigte Prokurist handelt" (r.signers == [person])
    | .collective persons => .check "Alle zur Gesamtvertretung erforderlichen Prokuristen wirken mit"
      (r.signers.eraseDups.length == persons.length && persons.all r.signers.contains)
    | .unresolved => .fact "Art der Vertretungsbefugnis ist ungeklärt" .unknown [businessSource]]

def Review.baseScope (r : Review) : Guard :=
  .all [r.procurationOperates, r.transaction.commercialType r.commercialConnection]

def Review.specialGrantCovers (r : Review) : Guard :=
  match r.transaction, r.specialGrant with
  | .landDisposition act plot _, some s => .all [
    .check "Die gesonderte Befugnis erfasst Prinzipal, Mitwirkende, Grundstück und Grundstücksgeschäft"
      (!plot.isEmpty && s.principal == r.actingFor && !r.signers.isEmpty && r.signers.all s.authorisedProcurists.contains &&
        s.coveredActs.contains act && (s.coveredPlots.map (·.contains plot)).getD true),
    s.effective.seen r.atTime "Die besondere Befugnis bestand beim Grundstücksgeschäft" [propertySource],
    .fact "Die besondere Befugnis ist dem Prinzipal zuzurechnen" s.attributableToPrincipal [propertySource]]
  | _, _ => .bottom

def Review.propertyRestriction (r : Review) : Guard :=
  r.transaction.needsSpecialGrant r.interpretation

def Review.authorised (r : Review) : Guard := .all [
  r.baseScope,
  .any [.deny r.propertyRestriction, r.specialGrantCovers]]

end GermanLegalLean.HGB.ProcurationScope
