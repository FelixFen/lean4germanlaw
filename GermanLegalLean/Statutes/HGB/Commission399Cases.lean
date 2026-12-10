import GermanLegalLean.Statutes.HGB.Commission399
import GermanLegalLean.Statutes.HGB.Commission397Cases

namespace GermanLegalLean.HGB.Commission399
namespace Examples

def contract := Commission397.Examples.contract
def executionReceivable : Receivable := ⟨"Forderung 11",contract.id,contract.subjectId,"Käufer GmbH",.yes,.yes,.yes,.yes⟩
def beforePrincipal : Review :=
  ⟨contract,Commission397.Examples.linkedClaim,executionReceivable,.principal contract.principal,.yes⟩
def beforeCreditor : Review := { beforePrincipal with competitor := .creditorOf contract.principal }
def runningAccount : Review := { beforeCreditor with claim := Commission397.Examples.runningClaim }
def wrongCompetitor : Review := { beforeCreditor with competitor := .creditorOf contract.agent }
def foreignBusiness : Review :=
  { beforeCreditor with receivable := { executionReceivable with commissionId := "Kommission B" } }
def onAgentAccount : Review :=
  { beforeCreditor with receivable := { executionReceivable with forPrincipalAccount := .no } }
def payableOpen : Review := { beforeCreditor with receivable := { executionReceivable with payable := .unknown } }
def payableNo : Review := { beforeCreditor with receivable := { executionReceivable with payable := .no } }
def notDue : Review := { beforeCreditor with securedClaimDue := .no }
def collectionExcluded : Review :=
  { beforeCreditor with receivable := { executionReceivable with agentCanCollect := .no } }
def wrongClaim : Review := { beforeCreditor with claim := { beforeCreditor.claim with relatedGoodsId := "Warenlos 77" } }

theorem right_from_receivable_runs_against_principal_and_principal_creditors :
    beforePrincipal.priority.established ∧ beforeCreditor.priority.established ∧ runningAccount.priority.established ∧
    wrongCompetitor.priority.established false ∧ wrongClaim.priority.established false := by decide

theorem receivable_must_arise_from_matching_execution_for_principal :
    foreignBusiness.priority.established false ∧ onAgentAccount.priority.established false ∧
    payableNo.priority.established false ∧ notDue.priority.established false ∧
    collectionExcluded.priority.established false ∧
    !(payableOpen.priority.established || payableOpen.priority.established false) := by decide

private def row (id description : String) (r : Review) : BGB.PackageCase :=
  let a := r.contract.assessment
  ⟨"hgb-commission-399-" ++ id,description,[
    a.finding prioritySource [prioritySource] "Der Kommissionär darf sich für die gesicherte Forderung vorrangig aus der Ausführungsforderung befriedigen"
      r.priority],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "priority-before-principal" "Der Kommittent und der Kommissionär beanspruchen dieselbe Forderung aus dem Ausführungsgeschäft." beforePrincipal,
  row "priority-before-principal-creditor" "Ein Gläubiger des Kommittenten beansprucht die Forderung aus dem Ausführungsgeschäft." beforeCreditor,
  row "running-account-secured" "Der Kommissionär beansprucht Befriedigung für eine Forderung aus laufender Rechnung in Kommissionsgeschäften." runningAccount,
  row "creditor-of-agent" "Ein Gläubiger des Kommissionärs beansprucht die Ausführungsforderung." wrongCompetitor,
  row "different-business" "Die Forderung des Dritten beruht auf einer anderen Kommission." foreignBusiness,
  row "own-account-business" "Das Geschäft, aus dem die Forderung folgt, ist für eigene Rechnung des Kommissionärs geschlossen." onAgentAccount,
  row "collectibility-unresolved" "Ob die Ausführungsforderung zur Befriedigung verfügbar ist, steht noch nicht fest." payableOpen,
  row "receivable-no-longer-available" "Die Forderung aus dem Ausführungsgeschäft steht zur Befriedigung nicht mehr zur Verfügung." payableNo,
  row "own-claim-not-due" "Die gesicherte Forderung des Kommissionärs ist noch nicht fällig." notDue,
  row "cannot-collect" "Der Kommissionär ist für die konkrete Ausführungsforderung nicht einziehungsbefugt." collectionExcluded,
  row "not-a-secured-claim" "Die zu deckende Provision betrifft ein anderes Gut außerhalb einer laufenden Rechnung." wrongClaim
]

end Examples

def package : BGB.Package :=
  ⟨"commission-399","Befriedigungsvorrang aus Forderungen des Ausführungsgeschäfts nach § 399 HGB",Examples.cases⟩

end GermanLegalLean.HGB.Commission399
