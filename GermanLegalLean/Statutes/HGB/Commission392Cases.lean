import GermanLegalLean.Statutes.HGB.Commission392
import GermanLegalLean.Statutes.HGB.Commission383Cases

namespace GermanLegalLean.HGB.Commission392
namespace Examples

def commission := Commission383.Examples.contract
def claim : Claim := ⟨commission,"Kaufpreisbeleg 4","Becker Anlagen",.yes,.yes⟩
def assigned : Assignment := ⟨claim.claimId,commission.principal,.occurred ⟨date("2026-07-07"),0⟩,.yes⟩
def unassigned : Assignment := { assigned with transfer := .absent }
def laterAssignment : Assignment := { assigned with transfer := .occurred ⟨date("2026-12-11"),0⟩ }
def invalidAssignment : Assignment := { assigned with validAndStillEffective := .no }
def unknownAssignment : Assignment := { assigned with validAndStillEffective := .disputed }
def unrelatedAssignment : Assignment := { assigned with claimId := "Kaufpreisbeleg 7" }
def toSomeoneElse : Assignment := { assigned with assignee := "Gläubiger Bank" }
def collateralClaim : Claim := { claim with aroseFromExecution := .no }
def extinguished : Claim := { claim with remainsExtant := .no }

theorem debit_relation_requires_effective_transfer_of_that_claim_to_principal :
    (claim.assertableAgainstDebtor assigned).established ∧ (claim.assertableAgainstDebtor unassigned).established false ∧
    (claim.assertableAgainstDebtor laterAssignment).established false ∧ (claim.assertableAgainstDebtor invalidAssignment).established false ∧
    (claim.assertableAgainstDebtor unrelatedAssignment).established false ∧ (claim.assertableAgainstDebtor toSomeoneElse).established false ∧
    !((claim.assertableAgainstDebtor unknownAssignment).established || (claim.assertableAgainstDebtor unknownAssignment).established false) := by decide

theorem internal_allocation_without_assignment_is_limited_to_execution_claim_and_role :
    (claim.allocatedToPrincipal .agent).established ∧ (claim.allocatedToPrincipal .agentCreditor).established ∧
    (claim.allocatedToPrincipal .executionDebtor).established false ∧ (claim.allocatedToPrincipal .unrelated).established false ∧
    (collateralClaim.allocatedToPrincipal .agentCreditor).established false ∧ (extinguished.allocatedToPrincipal .agent).established false := by decide

private def row (id description : String) (c : Claim) (assignment : Assignment := assigned)
    (role : CounterpartyRole := .agent) : BGB.PackageCase :=
  let a := c.commission.assessment
  ⟨"hgb-commission-392-" ++ id,description,[
    a.finding debtorSource [debtorSource] "Der Kommittent kann die Forderung gegenüber dem Drittschuldner nach der Abtretung geltend machen"
      (c.assertableAgainstDebtor assignment),
    a.finding allocationSource [allocationSource] "Im geprüften Verhältnis gilt die Forderung bereits als Forderung des Kommittenten"
      (c.allocatedToPrincipal role)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "valid-assignment" "Die Forderung aus dem Kommissionskauf ist wirksam an den Kommittenten abgetreten worden." claim,
  row "unassigned" "Ohne Abtretung fehlt die Befugnis gegenüber dem Drittschuldner. Im Verhältnis zum Kommissionär bleibt die Zuordnung bestehen." claim unassigned,
  row "agent-creditor" "Ein Gläubiger des Kommissionärs greift auf die noch nicht abgetretene Ausführungsforderung zu." claim unassigned .agentCreditor,
  row "execution-debtor" "Im Verhältnis zum Drittschuldner des Ausführungsgeschäfts greift die interne Forderungszuordnung nicht." claim unassigned .executionDebtor,
  row "role-open" "Die Stellung der Gegenpartei als Gläubiger des Kommissionärs bleibt ungeklärt." claim unassigned .unresolved,
  row "assignment-after-assessment" "Die Abtretung liegt nach dem Bewertungsstichtag." claim laterAssignment,
  row "invalid-assignment" "Den Parteien liegt eine unwirksame Abtretung vor." claim invalidAssignment,
  row "assignment-disputed" "Die Wirksamkeit der Abtretung ist streitig." claim unknownAssignment,
  row "other-claim" "Die erklärten Abtretungen betreffen eine andere Forderung." claim unrelatedAssignment,
  row "other-assignee" "Die Erklärung benennt eine Bank statt des Kommittenten als Zessionarin." claim toSomeoneElse,
  row "independent-claim" "Der Anspruch entstammt einem eigenständigen Geschäft des Kommissionärs." collateralClaim,
  row "discharged-claim" "Die Forderung ist bereits erloschen." extinguished
]

end Examples

def package : BGB.Package :=
  ⟨"commission-392","Abtretung und relative Zuordnung von Forderungen aus dem Ausführungsgeschäft nach § 392 HGB",Examples.cases⟩

end GermanLegalLean.HGB.Commission392
