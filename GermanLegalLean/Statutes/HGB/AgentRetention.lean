import GermanLegalLean.Statutes.HGB.CommercialAgentStatus
import GermanLegalLean.Statutes.BGB.RetentionAndEnforcement

namespace GermanLegalLean.HGB.AgentRetention

abbrev waiverSource := "hgb.88a.1.1.advance-waiver-of-statutory-retention-barred"
abbrev restrictionSource := "hgb.88a.2.1.post-termination-restriction-for-supplied-materials"
abbrev claimsSource := "hgb.88a.2.1.only-due-commission-or-expenses"

open BGB.AvoidanceGrounds (Observation)

inductive Waiver where
  | none | inAdvance (statutory : Evidence) | afterArising
  deriving Repr
inductive ClaimKind where
  | commission | reimbursement | other
  deriving BEq, Repr
inductive Basis where
  | section273 (facts : BGB.RetentionAndEnforcement.Facts)
  | otherGeneralRule (ground : String) (effective : Evidence)
  deriving Repr
structure Review where
  relationship : CommercialAgentStatus.Relationship
  waiver : Waiver
  termination : Observation
  item : String
  suppliedDocument : String
  suppliedUnder86a : Evidence
  claim : BGB.CreditorDefault.Performance
  kind : ClaimKind
  due : Observation
  basis : Basis
  deriving Repr

def Review.advanceWaiverIneffective (r : Review) : Guard := .all [
  r.relationship.isCommercialAgent,
  match r.waiver with
  | .inAdvance statutory => .fact "Der Vorausverzicht betrifft ein gesetzliches Recht" statutory [waiverSource]
  | _ => .bottom]

def Review.specialRestrictionApplies (r : Review) : Guard := .all [
  r.relationship.isCommercialAgent,
  r.termination.seen r.relationship.assessment.asOf "Das Vertreterverhältnis wurde beendet" [restrictionSource],
  .check "Gerade die bereitgestellte Unterlage wird zurückbehalten" (!r.item.isEmpty && r.item == r.suppliedDocument),
  .fact "Die Unterlage wurde dem Vertreter nach § 86a Abs. 1 zur Verfügung gestellt" r.suppliedUnder86a [restrictionSource]]

-- Die Quellenakte zu § 88a verankert die im HGB-Bericht wiederverwendeten BGB-Voraussetzungen.
private def retentionEvidence : Guard → Guard
  | .atom premise =>
    .atom { premise with sources := (premise.sources.map fun source =>
      if source.startsWith "bgb.273." then restrictionSource else source).eraseDups }
  | .constant value => .constant value
  | .neg condition => .neg (retentionEvidence condition)
  | .conj left right => .conj (retentionEvidence left) (retentionEvidence right)
  | .disj left right => .disj (retentionEvidence left) (retentionEvidence right)

def Review.baseRight (r : Review) : Guard :=
  match r.basis with
  | .section273 f => .all [
    .check "Herausgabepflicht, Gegenanspruch, Parteien und Prüfzeitpunkt stimmen überein"
      (f.case.key.subject == r.item && f.case.key.debtor == r.relationship.operation.business.operator &&
       f.case.key.creditor == r.relationship.principal && f.counter.key == r.claim &&
       some f.case.asOf == r.relationship.assessment.asOf.tick?),
    retentionEvidence f.effective]
  | .otherGeneralRule ground effective => .all [
    .check "Die anderweitige allgemeine Rechtsgrundlage ist bestimmt" (!ground.isEmpty),
    .fact "Das anderweitige Recht ist für diese Unterlage, Forderung und Parteien wirksam" effective [restrictionSource]]

def Review.retentionAfterEnd (r : Review) : Guard := .all [
  r.specialRestrictionApplies, r.baseRight, r.claim.scope,
  .check "Der Gegenanspruch steht dem Vertreter gegen den Unternehmer zu"
    (r.claim.creditor == r.relationship.operation.business.operator && r.claim.debtor == r.relationship.principal),
  .check "Gegenanspruch auf Provision oder Aufwendungsersatz" (r.kind == .commission || r.kind == .reimbursement),
  r.due.seen r.relationship.assessment.asOf "Der Gegenanspruch ist fällig" [claimsSource]]

end GermanLegalLean.HGB.AgentRetention
