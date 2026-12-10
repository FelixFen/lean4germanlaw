import GermanLegalLean.Statutes.HGB.CommercialEmployeeTerms
import GermanLegalLean.Statutes.HGB.FieldCommercialAuthority

namespace GermanLegalLean.HGB.EmployeeMediationAuthority

open BGB.AvoidanceGrounds (Moment Observation)

abbrev noticeSource := "hgb.75g.1.mediation-notice-reception"
abbrev evidenceSource := "hgb.75g.1.mediation-evidence-preservation"
abbrev restrictionSource := "hgb.75g.2.known-or-negligently-unknown-restrictions"

structure Review where
  relationship : CommercialEmployeeTerms.Relationship
  entrustedToMediateOutside : Evidence
  principalForContract : String
  contract : String
  thirdParty : String
  act : FieldCommercialAuthority.Act
  restriction : CommercialAuthority.Restriction
  deriving Repr

def Review.assessment (r : Review) : CompanyRegister.Assessment :=
  ⟨r.relationship.employee,r.relationship.operation.atTime,r.relationship.operation.pinnedVersionApplies⟩

def Review.scope (r : Review) : Guard := .all [r.relationship.qualifies,
  .fact "Der Gehilfe vermittelt auftragsgemäß Geschäfte außerhalb des Betriebs für den Prinzipal"
    r.entrustedToMediateOutside [noticeSource],
  .check "Das Geschäft betrifft diesen Prinzipal und einen bestimmten Dritten"
    (r.principalForContract == r.relationship.operation.business.operator && !r.contract.isEmpty &&
      !r.thirdParty.isEmpty && r.thirdParty != r.principalForContract && r.thirdParty != r.relationship.employee)]

def Review.noticeAuthority (r : Review) : Guard := .all [r.scope,
  match r.act with
  | .receiveDefectNotice | .receiveGoodsAtDisposalNotice => .top
  | .receiveOtherNotice preserves =>
    .fact "Die ähnliche Erklärung macht Mängelrechte geltend oder behält sie vor" preserves [noticeSource]
  | _ => .bottom]

def Review.evidenceAuthority (r : Review) : Guard := .all [r.scope,
  match r.act with
  | .preserveEvidence entitled =>
    .fact "Das geltend gemachte Recht auf Sicherung des Beweises steht dem Prinzipal zu" entitled [evidenceSource]
  | _ => .bottom]

def Review.restrictionOpposable (r : Review) : Guard := .all [
  .any [r.noticeAuthority,r.evidenceAuthority],r.restriction.opposable]

def Review.effectiveTowardsThirdParty (r : Review) : Guard := .all [
  .any [r.noticeAuthority,r.evidenceAuthority],.deny r.restrictionOpposable]

end GermanLegalLean.HGB.EmployeeMediationAuthority
