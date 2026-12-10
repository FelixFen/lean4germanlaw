import GermanLegalLean.Statutes.HGB.CommercialFirm
import GermanLegalLean.Statutes.BGB.Representation

namespace GermanLegalLean.HGB.CommercialAuthority

open BGB.AvoidanceGrounds (Moment Observation)

abbrev ordinarySource := "hgb.54.1.1.ordinary-scope-of-commercial-authority"
abbrev specialSource := "hgb.54.2.1.transactions-requiring-special-authority"
abbrev restrictionSource := "hgb.54.3.1.known-or-negligently-unknown-restrictions"

inductive Mandate where
  | business
  | transactionType (kind : String)
  | particularTransactions (ids : List String)
  | unresolved
  deriving Repr

structure Grant where
  operation : CommercialBusiness.Assessment
  merchantBasis : CommercialFirm.MerchantBasis
  agent : String
  mandate : Mandate
  recipient : BGB.Representation.Recipient
  received : Observation
  conferredByAuthorisedPerson : Evidence
  authorityWithoutProcuration : Evidence
  inForce : Evidence
  deriving Repr

/-- A special statutory reference may supply its own basis for applying § 54. -/
def Grant.effectiveAt (g : Grant) (atTime : Moment) (businessBasis : Option Guard := none) : Guard := .all [
  g.operation.identityScope ordinarySource,
  businessBasis.getD (g.merchantBasis.establishes g.operation ordinarySource),
  .check "Die bestellte Vertretungsperson ist bestimmt und vom Inhaber verschieden"
    (!g.agent.isEmpty && g.agent != g.operation.business.operator),
  BGB.Representation.permissibleRecipient ordinarySource g.recipient,
  g.received.seen atTime "Die Handlungsvollmacht wurde bis zum Geschäft wirksam erklärt" [ordinarySource],
  .fact "Eine hierzu befugte Person hat die Vollmacht ausdrücklich oder schlüssig erteilt"
    g.conferredByAuthorisedPerson [ordinarySource],
  .fact "Die konkrete Ermächtigung ist als Handlungsvollmacht erteilt"
    g.authorityWithoutProcuration [ordinarySource],
  .fact "Die Handlungsvollmacht bestand im Geschäftszeitpunkt" g.inForce [ordinarySource]]

inductive TransactionKind where
  | ordinary | landTransfer | landEncumbrance | billOfExchange | borrowing | litigation | unresolved
  deriving BEq, Repr

def TransactionKind.requiresSpecialGrant : TransactionKind → Guard
  | .ordinary => .bottom
  | .landTransfer | .landEncumbrance | .billOfExchange | .borrowing | .litigation => .top
  | .unresolved => .fact "Einordnung in die gesetzlichen Ausnahmegeschäfte ist ungeklärt" .unknown [specialSource]

structure Transaction where
  id : String
  category : String
  kind : TransactionKind
  normallyIncidentalTo : List String
  customaryForMandate : Evidence
  deriving Repr

def Mandate.covers (m : Mandate) (t : Transaction) : Guard :=
  match m with
  | .business => .fact "Der Vorgang ist bei diesem Handelsgewerbe gewöhnlich" t.customaryForMandate [ordinarySource]
  | .transactionType category => .all [
    .check "Das Geschäft gehört zur bezeichneten Art oder dient ihrer Vornahme"
      (!category.isEmpty && (category == t.category || t.normallyIncidentalTo.contains category)),
    .fact "Der Vorgang ist für die übertragene Geschäftsart gewöhnlich" t.customaryForMandate [ordinarySource]]
  | .particularTransactions ids => .any [
    .check "Das Geschäft ist durch die Einzelerteilung bezeichnet" (ids.contains t.id),
    .all [
      .check "Das Geschäft dient der Vornahme eines der bezeichneten Einzelgeschäfte"
        (ids.any t.normallyIncidentalTo.contains),
      .fact "Der Vorgang gehört gewöhnlich zur Vornahme des bezeichneten Geschäfts"
        t.customaryForMandate [ordinarySource]]]
  | .unresolved => .fact "Art und Umfang der erteilten Handlungsvollmacht sind ungeklärt" .unknown [ordinarySource]

structure SpecialGrant where
  principal : String
  agent : String
  kinds : List TransactionKind
  transactionIds : Option (List String)
  effective : Observation
  grantedForAct : Evidence
  inForce : Evidence
  deriving Repr

structure Restriction where
  concernsTransaction : Evidence
  known : Evidence
  oughtToKnow : Evidence
  deriving Repr

def Restriction.opposable (r : Restriction) : Guard := .all [
  .fact "Eine sonstige Beschränkung erfasst gerade diesen Vorgang" r.concernsTransaction [restrictionSource],
  .any [
    .fact "Der Dritte kannte die Beschränkung beim Geschäft" r.known [restrictionSource],
    .fact "Der Dritte musste die Beschränkung beim Geschäft kennen" r.oughtToKnow [restrictionSource]]]

structure Review where
  grant : Grant
  actingFor : String
  agent : String
  thirdParty : String
  atTime : Moment
  transaction : Transaction
  specialGrant : Option SpecialGrant
  restrictions : List Restriction
  deriving Repr

def Review.scope (r : Review) (businessBasis : Option Guard := none) : Guard := .all [
  r.grant.effectiveAt r.atTime businessBasis,
  .check "Vertretener, Bevollmächtigter, Geschäftsgegner und konkret geprüftes Geschäft sind bezeichnet"
    (r.actingFor == r.grant.operation.business.operator && r.agent == r.grant.agent &&
      !r.thirdParty.isEmpty && r.thirdParty != r.actingFor && !r.transaction.id.isEmpty)]

def Review.ordinaryExtent (r : Review) : Guard :=
  .all [r.scope, r.grant.mandate.covers r.transaction]

def Review.specialGrantCovers (r : Review) : Guard :=
  match r.specialGrant with
  | none => .bottom
  | some special => .all [
    r.transaction.kind.requiresSpecialGrant,
    .check "Die besondere Ermächtigung erfasst Prinzipal, Handelnden und das konkrete Geschäft"
      (special.principal == r.actingFor && special.agent == r.agent && special.kinds.contains r.transaction.kind &&
        (special.transactionIds.map (·.contains r.transaction.id)).getD true),
    special.effective.seen r.atTime "Die besondere Ermächtigung wurde bis zum Geschäft wirksam" [specialSource],
    .fact "Die besondere Ermächtigung für das Ausnahmegeschäft ist rechtlich erteilt"
      special.grantedForAct [specialSource],
    .fact "Die besondere Ermächtigung besteht beim Geschäft fort" special.inForce [specialSource]]

def Review.authorityBeforeOtherRestrictions (r : Review) (businessBasis : Option Guard := none) : Guard := .all [
  r.scope businessBasis,
  .any [
    .all [r.grant.mandate.covers r.transaction, .deny r.transaction.kind.requiresSpecialGrant],
    r.specialGrantCovers]]

def Review.otherRestrictionOpposable (r : Review) (businessBasis : Option Guard := none) : Guard := .all [
  r.authorityBeforeOtherRestrictions businessBasis,
  .any (r.restrictions.map Restriction.opposable)]

def Review.authorisedTowardsThirdParty (r : Review) (businessBasis : Option Guard := none) : Guard := .all [
  r.authorityBeforeOtherRestrictions businessBasis,
  .deny (r.otherRestrictionOpposable businessBasis)]

end GermanLegalLean.HGB.CommercialAuthority
