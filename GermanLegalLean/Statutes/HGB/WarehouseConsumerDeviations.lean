import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.WarehouseConsumerDeviations

abbrev protectedSource := "hgb.475h.1.1.no-adverse-deviation-for-consumer"

structure Depositor where
  id : String
  naturalPerson : Evidence
  predominantlyPrivatePurpose : Evidence
  deriving Repr

def Depositor.consumer (p : Depositor) : Guard := .all [
  .check "Die einlagernde Person ist bestimmt" (!p.id.isEmpty),
  .fact "Der Einlagerer ist eine natürliche Person" p.naturalPerson [protectedSource],
  .fact "Der Zweck des Lagervertrags ist überwiegend weder gewerblich noch selbständig beruflich"
    p.predominantlyPrivatePurpose [protectedSource]]

inductive Rule where
  | limitation | receiptLossLiability | other | unresolved
  deriving Repr

def Rule.protected : Rule → Guard
  | .limitation | .receiptLossLiability => .top
  | .other => .bottom
  | .unresolved => .fact "Welche Vorschrift die Vereinbarung betrifft, ist ungeklärt" .unknown [protectedSource]

inductive Impact where
  | shorterLimitation (statutoryDays agreedDays : Nat)
  | reducedCompensation (statutoryCents agreedCents : Nat)
  | otherImpact (worse : Evidence)
  deriving Repr

def Impact.disadvantagesFor (i : Impact) (rule : Rule) : Guard :=
  match i, rule with
  | .shorterLimitation statutory agreed, .limitation =>
    .check "Die vereinbarte Frist in Tagen ist kürzer als die berechnete gesetzliche Frist" (agreed < statutory)
  | .reducedCompensation recoverable agreed, .receiptLossLiability =>
    .check "Der aus der geschützten Haftung ersatzfähige Betrag wird vertraglich herabgesetzt" (agreed < recoverable)
  | .otherImpact worse, _ =>
    .fact "Die konkrete Abweichung ist für den Verbraucher nachteilig" worse [protectedSource]
  | _, .unresolved => .fact "Die betroffene Regelung und die Wirkung des Nachteils sind ungeklärt" .unknown [protectedSource]
  | _, _ => .bottom

structure Agreement where
  assessment : CompanyRegister.Assessment
  depositor : Depositor
  agreementId : String
  affectsDepositorAgreement : Evidence
  rule : Rule
  impact : Impact
  deriving Repr

def Agreement.prohibitedDeviation (a : Agreement) : Guard := .all [
  a.assessment.scope protectedSource,
  .check "Die abweichende Vereinbarung ist bezeichnet" (!a.agreementId.isEmpty),
  .fact "Die Vereinbarung betrifft den konkreten Lagervertrag dieses Einlagerers" a.affectsDepositorAgreement [protectedSource],
  a.depositor.consumer,
  a.rule.protected,
  a.impact.disadvantagesFor a.rule]

end GermanLegalLean.HGB.WarehouseConsumerDeviations
