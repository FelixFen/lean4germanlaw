import GermanLegalLean.Statutes.HGB.CommercialAuthority

namespace GermanLegalLean.HGB.FieldCommercialAuthority

open BGB.AvoidanceGrounds (Observation)

abbrev scopeSource := "hgb.55.1.1.section-54-applies-to-outside-representatives"
abbrev amendmentSource := "hgb.55.2.1.contract-closing-authority-does-not-cover-amendment"
abbrev paymentSource := "hgb.55.3.1.authorisation-required-to-receive-payments"
abbrev noticeSource := "hgb.55.4.1.receiving-defect-related-notices"
abbrev evidenceSource := "hgb.55.4.1.asserting-rights-to-preserve-evidence"

inductive Role where
  | commercialAgent (qualifies : Evidence)
  | commercialEmployee (employed : Evidence) (entrustedToCloseOutside : Evidence)
  | other | unresolved
  deriving Repr

def Role.inScope : Role → Guard
  | .commercialAgent qualifies => .fact "Die Person ist Handelsvertreter nach § 84 HGB" qualifies [scopeSource]
  | .commercialEmployee employed entrusted => .all [
    .fact "Die Person ist Handlungsgehilfe des Prinzipals" employed [scopeSource],
    .fact "Der Gehilfe ist mit Abschlüssen außerhalb des Betriebes im Namen des Prinzipals betraut"
      entrusted [scopeSource]]
  | .other => .bottom
  | .unresolved => .fact "Die Stellung der vertretenden Person ist ungeklärt" .unknown [scopeSource]

inductive ExtraPowerKind where
  | amendContract | extendPaymentPeriod | collectPayment
  deriving BEq, Repr

structure ExtraPower where
  principal : String
  agent : String
  kind : ExtraPowerKind
  contracts : Option (List String)
  effective : Observation
  grantedAndSubsisting : Evidence
  deriving Repr

inductive Act where
  | closeContract
  | amendContract
  | extendPaymentPeriod
  | collectPayment
  | receiveDefectNotice
  | receiveGoodsAtDisposalNotice
  | receiveOtherNotice (assertsOrPreservesDefectRight : Evidence)
  | preserveEvidence (principalHasRight : Evidence)
  | other
  deriving Repr

structure Review where
  authority : CommercialAuthority.Review
  role : Role
  entrustedToClose : Evidence
  contract : String
  concludedForPrincipal : Evidence
  act : Act
  extraPowers : List ExtraPower
  deriving Repr

def Review.appliesSection54 (r : Review) (businessBasis : Option Guard := none) : Guard := .all [
  r.authority.scope businessBasis,
  r.role.inScope,
  .fact "Die Person ist zum Geschäftsabschluss im Namen des Prinzipals bevollmächtigt" r.entrustedToClose [scopeSource]]

def Review.mayClose (r : Review) (businessBasis : Option Guard := none) : Guard :=
  match r.act with
  | .closeContract => .all [r.appliesSection54 businessBasis,r.authority.authorisedTowardsThirdParty businessBasis]
  | _ => .bottom

def Review.existingContract (r : Review) (source : String) (businessBasis : Option Guard := none) : Guard := .all [
  r.appliesSection54 businessBasis,
  .check "Der Vertrag ist bestimmt" (!r.contract.isEmpty),
  .fact "Der Vertrag ist bereits für den betreffenden Prinzipal abgeschlossen" r.concludedForPrincipal [source]]

def ExtraPower.covers (p : ExtraPower) (r : Review) (kind : ExtraPowerKind) (source : String) : Guard := .all [
  .check "Die gesonderte Vollmacht erfasst Prinzipal, Vertreter, Handlung und Vertrag"
    (p.principal == r.authority.actingFor && p.agent == r.authority.agent && p.kind == kind &&
      (p.contracts.map (·.contains r.contract)).getD true),
  p.effective.seen r.authority.atTime "Die gesonderte Vollmacht wurde bis zur Handlung wirksam" [source],
  .fact "Die gesonderte Vollmacht wurde wirksam erteilt und besteht fort" p.grantedAndSubsisting [source]]

def Act.amendmentKind : Act → Option ExtraPowerKind
  | .amendContract => some .amendContract
  | .extendPaymentPeriod => some .extendPaymentPeriod
  | _ => none

def Review.closingPowerInsufficient (r : Review) (businessBasis : Option Guard := none) : Guard := .all [
  r.existingContract amendmentSource businessBasis,
  .check "Die beabsichtigte Änderung betrifft einen bereits abgeschlossenen Vertrag, etwa durch eine nachträgliche Zahlungsfrist"
    r.act.amendmentKind.isSome]

def Review.mayAmend (r : Review) (businessBasis : Option Guard := none) : Guard :=
  match r.act.amendmentKind with
  | none => .bottom
  | some kind => .all [
    r.closingPowerInsufficient businessBasis,
    .any (r.extraPowers.map (fun p => p.covers r kind amendmentSource))]

def Review.mayCollect (r : Review) (businessBasis : Option Guard := none) : Guard :=
  match r.act with
  | .collectPayment => .all [
    r.existingContract paymentSource businessBasis,
    .any (r.extraPowers.map (fun p => p.covers r .collectPayment paymentSource))]
  | _ => .bottom

def Act.qualifiesForDefectReception (act : Act) (source : String := noticeSource) : Guard :=
  match act with
  | .receiveDefectNotice | .receiveGoodsAtDisposalNotice => .top
  | .receiveOtherNotice asserts => .fact "Die ähnliche Erklärung macht Mängelrechte geltend oder behält sie vor"
      asserts [source]
  | _ => .bottom

def Review.mayReceiveNotice (r : Review) : Guard := .all [
  r.existingContract noticeSource, r.act.qualifiesForDefectReception]

def Review.mayPreserveEvidence (r : Review) : Guard := .all [
  r.existingContract evidenceSource,
  match r.act with
  | .preserveEvidence hasRight => .fact "Das geltend gemachte Recht auf Beweissicherung steht dem Prinzipal zu"
      hasRight [evidenceSource]
  | _ => .bottom]

end GermanLegalLean.HGB.FieldCommercialAuthority
