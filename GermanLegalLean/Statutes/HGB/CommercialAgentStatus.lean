import GermanLegalLean.Statutes.HGB.CompanyRegister
import GermanLegalLean.Statutes.HGB.CommercialBusiness

namespace GermanLegalLean.HGB.CommercialAgentStatus

abbrev statusSource := "hgb.84.1.1.independent-agent-continuously-engaged"
abbrev independenceSource := "hgb.84.1.2.substantial-freedom-of-activity-and-time"
abbrev employeeSource := "hgb.84.2.1.employee-when-not-independent"
abbrev principalSource := "hgb.84.3.1.agent-may-be-principal"
abbrev smallTradeSource := "hgb.84.4.1.small-business-included"

inductive Mandate where
  | mediate | concludeForPrincipal | actInOwnName | other | unresolved
  deriving Repr

structure Relationship where
  operation : CommercialBusiness.Assessment
  principal : String
  principalIsEntrepreneur : Evidence
  continuingMandate : Evidence
  mandate : Mandate
  freedomOfActivity : Evidence
  freedomOfTime : Evidence
  principalIsAgent : Evidence
  deriving Repr

def Relationship.assessment (r : Relationship) : CompanyRegister.Assessment :=
  ⟨r.operation.business.operator ++ " für " ++ r.principal,r.operation.atTime,r.operation.pinnedVersionApplies⟩

def Relationship.entrusted (r : Relationship) : Guard := .all [
  r.operation.identityScope statusSource,
  .check "Es handelt sich um einen anderen, bestimmten Unternehmer"
    (!r.principal.isEmpty && r.principal != r.operation.business.operator),
  .fact "Der Auftraggeber ist für dieses Geschäft Unternehmer" r.principalIsEntrepreneur [statusSource],
  .fact "Der Auftrag ist auf eine ständige Tätigkeit gerichtet" r.continuingMandate [statusSource],
  match r.mandate with
  | .mediate | .concludeForPrincipal => .top
  | .actInOwnName | .other => .bottom
  | .unresolved => .fact "Vermittlung oder Abschluss im Namen des Auftraggebers ist ungeklärt" .unknown [statusSource]]

def Relationship.independent (r : Relationship) : Guard := .all [
  r.operation.identityScope independenceSource,
  .fact "Die Tätigkeit kann im Wesentlichen frei gestaltet werden" r.freedomOfActivity [independenceSource],
  .fact "Die Arbeitszeit kann im Wesentlichen frei bestimmt werden" r.freedomOfTime [independenceSource]]

def Relationship.isCommercialAgent (r : Relationship) : Guard := .all [
  r.entrusted, r.operation.trade statusSource, r.independent]

def Relationship.isEmployee (r : Relationship) : Guard := .all [r.entrusted, .deny r.independent]

def Relationship.agentAsPrincipal (r : Relationship) : Guard := .all [
  r.isCommercialAgent,
  .fact "Der Auftraggeber ist selbst Handelsvertreter" r.principalIsAgent [principalSource]]

def Relationship.smallBusinessIncluded (r : Relationship) : Guard := .all [
  r.isCommercialAgent, r.operation.smallTrade smallTradeSource]

end GermanLegalLean.HGB.CommercialAgentStatus
