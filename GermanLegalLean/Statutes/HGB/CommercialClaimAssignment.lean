import GermanLegalLean.Statutes.HGB.CommercialTransaction

namespace GermanLegalLean.HGB.CommercialClaimAssignment

open BGB.AvoidanceGrounds (Observation)
open CommercialTransaction (Deal Party)

abbrev validitySource := "hgb.354a.1.1.assignment-despite-prohibition"
abbrev dischargeSource := "hgb.354a.1.2.discharge-to-assignor"
abbrev divergenceSource := "hgb.354a.1.3.deviation-invalid"
abbrev loanSource := "hgb.354a.2.1.credit-institution-loan-excluded"

inductive DebtorKind where
  | privateLaw | publicEntity | publicSpecialAssets | unresolved
  deriving Repr

structure Review where
  assess : CompanyRegister.Assessment
  deal : Deal
  originalCreditor : Party
  debtor : Party
  assignee : String
  monetaryClaimFromDeal : Evidence
  contractualAssignmentProhibition : Evidence
  otherwiseValidAssignment : Evidence
  assignment : Observation
  debtorKind : DebtorKind
  loanClaim : Evidence
  creditorIsCreditInstitution : Evidence
  performance : Observation
  otherwiseProperPerformanceToAssignor : Evidence
  knowingSpecificWaiverAfterAssignment : Evidence
  contraryAgreement : Evidence
  deriving Repr

private def Review.inScope (r : Review) : Guard := .all [
  r.assess.scope validitySource,
  r.deal.occurred validitySource,
  match r.deal.kind with
  | .legalTransaction => .top
  | .unresolved => .fact "Rechtsgeschäft als Forderungsgrundlage" .unknown [validitySource]
  | _ => .bottom,
  .check "Gläubiger, Schuldner und neuer Gläubiger sind bezeichnet"
    (!r.originalCreditor.id.isEmpty && !r.debtor.id.isEmpty && !r.assignee.isEmpty &&
      r.originalCreditor.id != r.debtor.id && r.originalCreditor.id != r.assignee),
  .fact "Das bezeichnete Rechtsgeschäft begründet eine Geldforderung" r.monetaryClaimFromDeal [validitySource],
  .fact "Die Abtretbarkeit ist gemäß § 399 BGB durch Vereinbarung mit dem Schuldner ausgeschlossen"
    r.contractualAssignmentProhibition [validitySource],
  .any [
    .all [r.deal.isCommercialFor r.originalCreditor, r.deal.isCommercialFor r.debtor],
    match r.debtorKind with
    | .publicEntity | .publicSpecialAssets => .top
    | .privateLaw => .bottom
    | .unresolved => .fact "Öffentlich-rechtliche Rechtsform des Schuldners" .unknown [validitySource]]]

def Review.loanExcluded (r : Review) : Guard := .all [
  r.assess.scope loanSource,
  .fact "Die abzutretende Forderung stammt aus einem Darlehensvertrag" r.loanClaim [loanSource],
  .fact "Der bisherige Gläubiger ist ein Kreditinstitut im Sinne des KWG"
    r.creditorIsCreditInstitution [loanSource]]

def Review.validDespiteProhibition (r : Review) : Guard := .all [
  r.inScope,
  .deny r.loanExcluded,
  r.assignment.seen r.assess.asOf "Abtretung" [validitySource],
  .fact "Die Abtretung erfüllt die übrigen Wirksamkeitsvoraussetzungen"
    r.otherwiseValidAssignment [validitySource]]

def Review.dischargedToAssignor (r : Review) : Guard := .all [
  r.validDespiteProhibition,
  r.performance.seen r.assess.asOf "Leistung an den bisherigen Gläubiger" [dischargeSource],
  match r.assignment.when?, r.performance.when? with
  | some assigned, some performed =>
    .check "Die Leistung erfolgte nach der Abtretung" (assigned.noLaterThan performed)
  | _, _ => .top,
  .fact "Der Schuldner hat im Übrigen ordnungsgemäß an den bisherigen Gläubiger geleistet"
    r.otherwiseProperPerformanceToAssignor [dischargeSource],
  .deny (.fact "Der Schuldner hat nach Kenntnis der konkreten Abtretung wirksam auf die Option verzichtet"
    r.knowingSpecificWaiverAfterAssignment [dischargeSource])]

def Review.deviationInvalid (r : Review) : Guard := .all [
  r.inScope,
  .deny r.loanExcluded,
  .fact "Die bezeichnete Vereinbarung soll von Abs. 1 abweichen" r.contraryAgreement [divergenceSource]]

end GermanLegalLean.HGB.CommercialClaimAssignment
