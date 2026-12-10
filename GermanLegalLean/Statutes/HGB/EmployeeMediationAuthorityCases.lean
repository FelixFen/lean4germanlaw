import GermanLegalLean.Statutes.HGB.EmployeeMediationAuthority
import GermanLegalLean.Statutes.HGB.EmployeeNoncompeteCases
namespace GermanLegalLean.HGB.EmployeeMediationAuthority

namespace Examples

open BGB.AvoidanceGrounds (Moment Observation)

def defect : Review :=
  ⟨EmployeeNoncompete.Examples.relationship,.yes,EmployeeNoncompete.Examples.relationship.operation.business.operator,
    "Kaufvertrag 5","Einkäuferin Weber",.receiveDefectNotice,⟨.yes,.no,.no⟩⟩
def atDisposal := { defect with act := .receiveGoodsAtDisposalNotice }
def rightsReserved := { defect with act := .receiveOtherNotice .yes }
def otherNotice := { defect with act := .receiveOtherNotice .no }
def noClosing := { defect with act := .closeContract }
def prove := { defect with act := .preserveEvidence .yes }
def noProofRight := { defect with act := .preserveEvidence .no }
def inside := { prove with entrustedToMediateOutside := .no }
def knew := { defect with restriction := ⟨.yes,.yes,.no⟩ }
def negligent := { prove with restriction := ⟨.yes,.no,.yes⟩ }
def differentRestriction := { prove with restriction := ⟨.no,.yes,.yes⟩ }
def knowledgeOpen := { defect with restriction := ⟨.yes,.no,.unknown⟩ }
def wrongPrincipal := { prove with principalForContract := "Fremder Prinzipal" }

set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem outside_mediator_receives_defect_notices :
    defect.noticeAuthority.established ∧ atDisposal.noticeAuthority.established ∧ rightsReserved.noticeAuthority.established ∧ otherNotice.noticeAuthority.established false ∧ noClosing.noticeAuthority.established false := by decide

theorem proof_preservation_requires_existing_right :
    prove.evidenceAuthority.established ∧ noProofRight.evidenceAuthority.established false ∧ inside.evidenceAuthority.established false ∧ wrongPrincipal.evidenceAuthority.established false := by decide

theorem restrictions_require_relevance_and_knowledge_or_negligence :
    knew.restrictionOpposable.established ∧ negligent.restrictionOpposable.established ∧
    defect.effectiveTowardsThirdParty.established ∧ differentRestriction.effectiveTowardsThirdParty.established ∧
    !(knowledgeOpen.effectiveTowardsThirdParty.established || knowledgeOpen.effectiveTowardsThirdParty.established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a := r.assessment
  ⟨"hgb-employee-mediation-authority-" ++ id,details,[
    a.finding noticeSource [noticeSource] "Der vermittelnde Außendienstgehilfe darf die bezeichnete Mängelerklärung entgegennehmen" (r.noticeAuthority),
    a.finding evidenceSource [evidenceSource] "Der vermittelnde Außendienstgehilfe darf das Beweissicherungsrecht des Prinzipals geltend machen" (r.evidenceAuthority),
    a.finding restrictionSource [restrictionSource] "Die Beschränkung wirkt gegenüber dem bezeichneten Dritten" (r.restrictionOpposable)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "defect" "Der Außendienstgehilfe nimmt eine Mängelanzeige entgegen." defect,
  row "disposal" "Der Käufer stellt die mangelhafte Ware zur Verfügung." atDisposal,
  row "reservation" "Die ähnliche Erklärung behält Rechte wegen mangelhafter Leistung vor." rightsReserved,
  row "other-notice" "Die Erklärung betrifft einen anderen Gegenstand." otherNotice,
  row "conclusion" "Der Vermittler will allein aus § 75g einen Vertrag schließen." noClosing,
  row "preserve" "Der Vermittler sichert Beweise für seinen berechtigten Prinzipal." prove,
  row "no-right" "Das beanspruchte Beweissicherungsrecht steht dem Prinzipal nicht zu." noProofRight,
  row "inside" "Der Gehilfe vermittelt nur im Betrieb." inside,
  row "known" "Die Käuferin kennt die konkrete Beschränkung." knew,
  row "negligence" "Die Käuferin muss die konkrete Beschränkung kennen." negligent,
  row "different" "Die bekannte Beschränkung betrifft eine andere Handlung." differentRestriction,
  row "open" "Kennenmüssen ist ungeklärt." knowledgeOpen,
  row "wrong-principal" "Das Geschäft gehört zu einem anderen Prinzipal." wrongPrincipal
]

end Examples

def package : BGB.Package :=
  ⟨"employee-mediation-authority","Rechte des vermittelnden Handlungsgehilfen nach § 75g HGB",Examples.cases⟩

end GermanLegalLean.HGB.EmployeeMediationAuthority
