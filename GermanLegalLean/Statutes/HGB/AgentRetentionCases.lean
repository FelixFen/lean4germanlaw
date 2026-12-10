import GermanLegalLean.Statutes.HGB.AgentRetention
import GermanLegalLean.Statutes.HGB.CommercialAgentStatusCases

namespace GermanLegalLean.HGB.AgentRetention
namespace Examples

def agent := CommercialAgentStatus.Examples.regular
def ended : BGB.AvoidanceGrounds.Observation := .occurred ⟨date("2026-03-01"),0⟩
def atDay := agent.assessment.asOf.tick?.getD 0
def returnDoc : BGB.CreditorDefault.Performance := ⟨"Vertretervertrag","Rückgabe","Muster V",agent.operation.business.operator,agent.principal⟩
def commission : BGB.CreditorDefault.Performance := ⟨"Vertretervertrag","Provision","Abschluss K7",agent.principal,agent.operation.business.operator⟩
def costs : BGB.CreditorDefault.Performance := { commission with item := "Aufwendungsersatz" }
def damages : BGB.CreditorDefault.Performance := { commission with item := "Schadensersatz" }
def basisFor (p : BGB.CreditorDefault.Performance) : BGB.RetentionAndEnforcement.Facts :=
  let f := BGB.RetentionAndEnforcement.Examples.general
  { f with case := { f.case with key := returnDoc, asOf := atDay }, counter := { f.counter with key := p } }

def base : Review := ⟨agent,.none,ended,returnDoc.subject,returnDoc.subject,.yes,commission,.commission,ended,.section273 (basisFor commission)⟩
def waiver : Review := { base with waiver := .inAdvance .yes }
def later : Review := { base with waiver := .afterArising }
def contractual : Review := { base with waiver := .inAdvance .no }
def otherClaim : Review := { base with kind := .other, claim := damages, basis := .section273 (basisFor damages) }
def ongoing : Review := { base with termination := .absent }
def ownMaterial : Review := { base with suppliedUnder86a := .no }
def differentItem : Review := { base with item := "Werkzeug" }
def endOpen : Review := { base with termination := .disputed }
def expense : Review := { base with kind := .reimbursement, claim := costs, basis := .section273 (basisFor costs) }
def immature : Review := { base with due := .occurred ⟨date("2027-01-01"),0⟩ }
def missingGround : Review := { base with basis := .section273 { basisFor commission with claimFollowsFromSameLegalRelation := .no } }
def wrongCreditor : Review := { base with claim := { commission with creditor := "anderes Unternehmen" } }
def dueOpen : Review := { base with due := .unknown }

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem advance_waiver_of_statutory_retention_barred_cases :
    (waiver.advanceWaiverIneffective).established ∧
    (later.advanceWaiverIneffective).established false ∧
    (contractual.advanceWaiverIneffective).established false ∧
    (base.advanceWaiverIneffective).established false := by decide

theorem post_termination_restriction_for_supplied_materials_cases :
    (base.specialRestrictionApplies).established ∧
    (otherClaim.specialRestrictionApplies).established ∧
    (ongoing.specialRestrictionApplies).established false ∧
    (ownMaterial.specialRestrictionApplies).established false ∧
    (differentItem.specialRestrictionApplies).established false ∧
    !((endOpen.specialRestrictionApplies).established || (endOpen.specialRestrictionApplies).established false) := by decide

theorem only_due_commission_or_expenses_cases :
    (base.retentionAfterEnd).established ∧
    (expense.retentionAfterEnd).established ∧
    (otherClaim.retentionAfterEnd).established false ∧
    (immature.retentionAfterEnd).established false ∧
    (missingGround.retentionAfterEnd).established false ∧
    (wrongCreditor.retentionAfterEnd).established false ∧
    !((dueOpen.retentionAfterEnd).established || (dueOpen.retentionAfterEnd).established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a : CompanyRegister.Assessment := r.relationship.assessment
  ⟨"hgb-agent-retention-" ++ id,details,[
    a.finding waiverSource [waiverSource] "Der Vorausverzicht auf das gesetzliche Zurückbehaltungsrecht ist unwirksam" (r.advanceWaiverIneffective),
    a.finding restrictionSource [restrictionSource] "Die Beschränkung erfasst die nach Vertragsende zurückzuhaltende Unterlage" (r.specialRestrictionApplies),
    a.finding claimsSource [claimsSource] "Der Vertreter kann die Unterlage aufgrund des bezeichneten fälligen Gegenanspruchs zurückbehalten" (r.retentionAfterEnd)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "base" "Nach Vertragsende wird ein bereitgestelltes Muster wegen fälliger Provision zurückbehalten. § 273 BGB ist erfüllt." base,
  row "waiver" "Ein vorab erklärter Verzicht betrifft die gesetzlichen Zurückbehaltungsrechte." waiver,
  row "later" "Die Erklärung erfolgt erst nach Entstehung des konkreten Rechts." later,
  row "contractual" "Der Verzicht betrifft nur ein vertraglich geschaffenes Recht." contractual,
  row "other-claim" "Der Vertreter hat einen fälligen Schadensersatzanspruch aus demselben Verhältnis." otherClaim,
  row "ongoing" "Der Vertretervertrag besteht weiterhin." ongoing,
  row "own-material" "Es handelt sich um eine selbst beschaffte Unterlage." ownMaterial,
  row "different-item" "Der Vertreter hält einen anderen Gegenstand zurück." differentItem,
  row "end-open" "Die Parteien streiten über die Vertragsbeendigung." endOpen,
  row "expense" "Der fällige Anspruch betrifft konkret entstandene ersatzfähige Aufwendungen." expense,
  row "immature" "Die Provision wird erst nach dem Stichtag fällig." immature,
  row "missing-ground" "Für diesen Sachverhalt ergibt sich aus den allgemeinen Vorschriften kein Zurückbehaltungsrecht." missingGround,
  row "wrong-creditor" "Die zu sichernde Forderung gehört einem Dritten." wrongCreditor,
  row "due-open" "Der konkrete Fälligkeitszeitpunkt ist ungeklärt." dueOpen
]

end Examples

def package : BGB.Package :=
  ⟨"agent-retention","Zurückbehaltungsrechte des Handelsvertreters nach § 88a HGB",Examples.cases⟩

end GermanLegalLean.HGB.AgentRetention
