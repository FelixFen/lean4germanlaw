import GermanLegalLean.Statutes.HGB.CommercialAgentContractRecord
import GermanLegalLean.Statutes.HGB.CommercialAgentStatusCases

namespace GermanLegalLean.HGB.CommercialAgentContractRecord
namespace Examples

def agent := CommercialAgentStatus.Examples.regular
def complete : Record := ⟨agent.principal,.yes,["Gebiet","Provision","Gebietsänderung"],.yes⟩

def agentRequest : Review := ⟨agent,.yes,agent.operation.business.operator,["Gebiet","Provision"],["Gebietsänderung"],some complete,.no⟩
def principalRequest : Review := { agentRequest with requestingParty := agent.principal, document := some { complete with signer := agent.operation.business.operator } }
def laterOmitted : Review := { agentRequest with document := some { complete with containsTerms := agentRequest.agreedTerms } }
def unsigned : Review := { agentRequest with document := some { complete with authenticSignature := .no } }
def ownSignature : Review := { agentRequest with document := some { complete with signer := agentRequest.requestingParty } }
def alteredTerms : Review := { agentRequest with document := some { complete with accuratelyRecordsTerms := .no } }
def waiver : Review := { agentRequest with exclusionAgreed := .yes }
def outsider : Review := { waiver with requestingParty := "Nachbarbetrieb" }
def notConcluded : Review := { agentRequest with concluded := .no }
def disputedAgreement : Review := { agentRequest with concluded := .disputed }

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem either_party_can_request_signed_record_cases :
    (agentRequest.rightToRecord).established ∧
    (principalRequest.rightToRecord).established ∧
    (laterOmitted.rightToRecord).established ∧
    (outsider.rightToRecord).established false ∧
    (notConcluded.rightToRecord).established false ∧
    !((disputedAgreement.rightToRecord).established || (disputedAgreement.rightToRecord).established false) := by decide

theorem record_includes_subsequent_agreements_cases :
    (agentRequest.recordSatisfies).established ∧
    (principalRequest.recordSatisfies).established ∧
    (laterOmitted.recordSatisfies).established false ∧
    (unsigned.recordSatisfies).established false ∧
    (ownSignature.recordSatisfies).established false ∧
    (alteredTerms.recordSatisfies).established false := by decide

theorem exclusion_of_documentation_right_ineffective_cases :
    (waiver.exclusionIneffective).established ∧
    (agentRequest.exclusionIneffective).established false ∧
    (outsider.exclusionIneffective).established false := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a : CompanyRegister.Assessment := r.relationship.assessment
  ⟨"hgb-agent-contract-record-" ++ id,details,[
    a.finding documentSource [documentSource] "Der Vertragspartei steht das Dokumentationsrecht zu" (r.rightToRecord),
    a.finding contentSource [contentSource] "Die vom anderen Teil unterzeichnete Urkunde erfasst die geschuldeten Inhalte" (r.recordSatisfies),
    a.finding exclusionSource [exclusionSource] "Der vereinbarte Ausschluss des Dokumentationsrechts ist unwirksam" (r.exclusionIneffective)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "agent-request" "Die vom Unternehmer unterschriebene Urkunde erfasst Vertrag und Nachtrag." agentRequest,
  row "principal-request" "Der Unternehmer erhält die vom Vertreter unterschriebene vollständige Urkunde." principalRequest,
  row "later-omitted" "Die Gebietsänderung fehlt im unterzeichneten Dokument." laterOmitted,
  row "unsigned" "Die Vertragsabschrift trägt keine zurechenbare Unterschrift." unsigned,
  row "own-signature" "Nur die verlangende Partei hat unterschrieben." ownSignature,
  row "altered-terms" "Die Bezeichnungen sind vollständig, doch ein vereinbarter Inhalt wurde verändert." alteredTerms,
  row "waiver" "Ein Vertragszusatz soll jedes spätere Urkundenverlangen ausschließen." waiver,
  row "outsider" "Ein Dritter verlangt eine Vertragsurkunde für sich." outsider,
  row "not-concluded" "Die Parteien verhandeln noch, ein Vertrag kam nicht zustande." notConcluded,
  row "disputed-agreement" "Der behauptete Vertragsschluss ist streitig." disputedAgreement
]

end Examples

def package : BGB.Package :=
  ⟨"agent-contract-record","Beurkundung des Handelsvertretervertrags nach § 85 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialAgentContractRecord
