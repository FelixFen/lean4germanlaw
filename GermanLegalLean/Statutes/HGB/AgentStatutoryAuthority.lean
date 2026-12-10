import GermanLegalLean.Statutes.HGB.CommercialAgentStatus
import GermanLegalLean.Statutes.HGB.FieldCommercialAuthority

namespace GermanLegalLean.HGB.AgentStatutoryAuthority

abbrev extensionSource := "hgb.91.1.1.section-55-for-nonmerchant-principal"
abbrev independenceSource := "hgb.91.2.1.statutory-reception-even-without-closing-power"
abbrev defectSource := "hgb.91.2.1.receive-notice-of-defects"
abbrev goodsSource := "hgb.91.2.1.receive-goods-placed-at-disposal-notice"
abbrev equivalentSource := "hgb.91.2.1.receive-equivalent-defect-related-declarations"
abbrev evidenceSource := "hgb.91.2.1.assert-principal-rights-to-preserve-evidence"
abbrev restrictionSource := "hgb.91.2.2.restriction-opposable-if-known-or-chargeable"

structure Review where
  relationship : CommercialAgentStatus.Relationship
  field : FieldCommercialAuthority.Review
  principalIsNotMerchant : Evidence
  actConcernsPrincipalBusiness : Evidence
  passiveRestrictions : List CommercialAuthority.Restriction
  deriving Repr

def Review.context (r : Review) (source : String) : Guard :=
  let a := r.field.authority
  .all [
    r.relationship.isCommercialAgent,
    .check "Unternehmer und Handelsvertreter stimmen mit den Beteiligten des konkreten Vorgangs überein"
      (a.actingFor == r.relationship.principal && a.agent == r.relationship.operation.business.operator),
    .check "Dritter und Geschäft sind bestimmt und der Vorgang liegt bis zum Prüfzeitpunkt vor"
      (!a.thirdParty.isEmpty && a.thirdParty != a.actingFor && a.thirdParty != a.agent &&
        !a.transaction.id.isEmpty && a.atTime.noLaterThan r.relationship.assessment.asOf),
    .fact "Der Vorgang betrifft das vom Vertreter betreute Geschäft des Unternehmers" r.actConcernsPrincipalBusiness [source]]

def Review.nonmerchantReferent (r : Review) : Option Guard := some (.all [
  r.context extensionSource,
  .fact "Der Unternehmer ist kein Kaufmann" r.principalIsNotMerchant [extensionSource]])

def Review.asFieldAgent (r : Review) : FieldCommercialAuthority.Review :=
  { r.field with role := .commercialAgent .yes }

def Review.section55Applies (r : Review) : Guard :=
  r.asFieldAgent.appliesSection54 r.nonmerchantReferent

def Review.mayClose (r : Review) : Guard :=
  r.asFieldAgent.mayClose r.nonmerchantReferent

def Review.closingPowerInsufficient (r : Review) : Guard :=
  r.asFieldAgent.closingPowerInsufficient r.nonmerchantReferent

def Review.mayAmend (r : Review) : Guard :=
  r.asFieldAgent.mayAmend r.nonmerchantReferent

def Review.mayCollect (r : Review) : Guard :=
  r.asFieldAgent.mayCollect r.nonmerchantReferent

def Review.noticeAuthority (r : Review) : Guard := .all [
  r.context defectSource,
  r.field.act.qualifiesForDefectReception equivalentSource]

def Review.evidenceAuthority (r : Review) : Guard := .all [
  r.context evidenceSource,
  match r.field.act with
  | .preserveEvidence hasRight =>
    .fact "Das konkrete Recht auf Beweissicherung steht dem Unternehmer zu" hasRight [evidenceSource]
  | _ => .bottom]

def Review.restrictionOpposable (r : Review) : Guard := .all [
  .any [r.noticeAuthority,r.evidenceAuthority],
  .any (r.passiveRestrictions.map fun restriction => .all [
    .fact "Die wirksame Beschränkung erfasst gerade diese Empfangs- oder Beweissicherungsbefugnis"
      restriction.concernsTransaction [restrictionSource],
    .any [
      .fact "Der Dritte kannte die Beschränkung beim geprüften Vorgang" restriction.known [restrictionSource],
      .fact "Der Dritte musste die Beschränkung beim geprüften Vorgang kennen" restriction.oughtToKnow [restrictionSource]]])]

def Review.mayReceiveNotice (r : Review) : Guard :=
  .all [r.noticeAuthority,.deny r.restrictionOpposable]

def Review.receptionWithoutClosingPower (r : Review) : Guard := .all [
  r.mayReceiveNotice,
  .deny (.fact "Eine Abschlussvollmacht ist erteilt" r.field.entrustedToClose [independenceSource])]

def Review.receivesDefectNotice (r : Review) : Guard :=
  match r.field.act with
  | .receiveDefectNotice => r.mayReceiveNotice
  | _ => .bottom

def Review.receivesGoodsAtDisposal (r : Review) : Guard :=
  match r.field.act with
  | .receiveGoodsAtDisposalNotice => r.mayReceiveNotice
  | _ => .bottom

def Review.receivesEquivalentNotice (r : Review) : Guard :=
  match r.field.act with
  | .receiveOtherNotice _ => r.mayReceiveNotice
  | _ => .bottom

def Review.mayPreserveEvidence (r : Review) : Guard :=
  .all [r.evidenceAuthority,.deny r.restrictionOpposable]

end GermanLegalLean.HGB.AgentStatutoryAuthority
