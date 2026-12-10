import GermanLegalLean.Statutes.HGB.CommercialAuthority

namespace GermanLegalLean.HGB.CommercialAuthorityTransfer

open BGB.AvoidanceGrounds (Moment Observation)

abbrev transferSource := "hgb.58.1.holders-consent-required-to-transfer-commercial-authority"

inductive Transaction where
  | assignment | independentGrant | subauthority | unresolved
  deriving Repr

structure Consent where
  principal : String
  transferId : String
  fromAgent : String
  toAgent : String
  effective : Observation
  attributableToHolder : Evidence
  remainsEffectiveForTransfer : Evidence
  deriving Repr

structure Review where
  grant : CommercialAuthority.Grant
  transferId : String
  transferor : String
  transferee : String
  asOf : Moment
  attempted : Observation
  transaction : Transaction
  consent : Option Consent
  deriving Repr

def Review.requiresConsent (r : Review) : Guard := .all [
  match r.transaction with
  | .assignment => .top
  | .independentGrant | .subauthority => .bottom
  | .unresolved => .fact "Eigene Vollmacht soll übertragen werden" .unknown [transferSource],
  .check "Die bestellte Person will ihre Vollmacht auf eine bestimmte andere Person übertragen"
    (!r.transferId.isEmpty && r.transferor == r.grant.agent && !r.transferee.isEmpty &&
      r.transferee != r.transferor && r.transferee != r.grant.operation.business.operator),
  r.attempted.seen r.asOf "Die Übertragung ist bis zum Prüfzeitpunkt erklärt" [transferSource],
  match r.attempted.when? with
  | some attempted => r.grant.effectiveAt attempted
  | none => .fact "Bestand der Handlungsvollmacht bei der versuchten Übertragung" .unknown [transferSource]]

def Review.holderConsent (r : Review) : Guard :=
  match r.consent with
  | none => .bottom
  | some consent => .all [
    .check "Die Zustimmung erfasst Inhaber, Übertragungsvorgang und beide Bevollmächtigte"
      (consent.principal == r.grant.operation.business.operator && consent.transferId == r.transferId &&
        consent.fromAgent == r.transferor && consent.toAgent == r.transferee),
    consent.effective.seen r.asOf "Die Einwilligung oder Genehmigung ist bis zum Prüfzeitpunkt wirksam" [transferSource],
    .fact "Die wirksame Zustimmung ist dem Inhaber des Handelsgeschäfts zuzurechnen"
      consent.attributableToHolder [transferSource],
    .fact "Die Zustimmung wirkt für den konkreten Übertragungsvorgang fort"
      consent.remainsEffectiveForTransfer [transferSource]]

def Review.canTransfer (r : Review) : Guard := .all [r.requiresConsent, r.holderConsent]

def Review.barredForLackOfConsent (r : Review) : Guard := .all [r.requiresConsent, .deny r.holderConsent]

end GermanLegalLean.HGB.CommercialAuthorityTransfer
