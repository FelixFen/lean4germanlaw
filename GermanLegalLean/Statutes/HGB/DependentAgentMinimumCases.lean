import GermanLegalLean.Statutes.HGB.DependentAgentMinimum

namespace GermanLegalLean.HGB.DependentAgentMinimum
namespace Examples

def assessment : CompanyRegister.Assessment := ⟨"Vertreterin Voss",⟨date("2026-03-15"),0⟩,.yes⟩
def order : Ordinance := ⟨.yes,.yes,.yes,.yes,.yes,.yes,none,.no⟩
def single : Review := ⟨assessment,.yes,.yes,.no,none,order,.restrictsMinimum⟩
def workload : Review := { single with exclusivityByContract := .no, otherPrincipalsImpossibleGivenWork := .yes }
def free : Review := { single with exclusivityByContract := .no }
def unknownWork : Review := { free with otherPrincipalsImpossibleGivenWork := .unknown }
def noAccord : Review := { single with ordinance := { order with agreementEconomicsMinistry := .no } }
def noHearing : Review := { single with ordinance := { order with heardAgentAssociations := .no } }
def noOrder : Review := { single with ordinance := { order with effectiveAndApplicable := .no } }
def ordinary : Review := { single with term := .meetsOrExceedsMinimum }
def group : Network := ⟨["Nord","Süd"],.yes,.yes,.no,.yes⟩
def pooledOrder : Ordinance := { order with allocation := some .joint, internalRecourse := .yes }
def networkCase : Review := { free with network := some group, ordinance := pooledOrder }
def community : Review := { networkCase with network := some { group with sameInsuranceGroup := .no, organisationalCommunity := .yes } }
def unlinked : Review := { networkCase with network := some { group with linkedTermination := .no } }
def proportional : Review := { networkCase with ordinance := { order with allocation := some (.apportioned [("Nord",6000),("Süd",4000)]) } }
def sole : Review := { networkCase with ordinance := { order with allocation := some (.sole "Süd") } }
def outsider : Review := { networkCase with ordinance := { order with allocation := some (.sole "West") } }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem dependence_can_be_contractual_or_factual :
    single.singlePrincipal.established ∧ workload.singlePrincipal.established ∧ free.singlePrincipal.established false ∧
    !(unknownWork.singlePrincipal.established || unknownWork.singlePrincipal.established false) := by decide

theorem regulation_requires_process_and_an_applicable_floor_to_bind_parties :
    single.maySetMinimum.established ∧ noAccord.maySetMinimum.established false ∧ noHearing.maySetMinimum.established false ∧
    noOrder.maySetMinimum.established ∧ noOrder.contractualReductionBarred.established false ∧
    single.contractualReductionBarred.established ∧ ordinary.contractualReductionBarred.established false := by decide

theorem linked_group_or_community_contracts_extend_the_regime :
    networkCase.connectedInsuranceMandates.established ∧ community.connectedInsuranceMandates.established ∧
    unlinked.connectedInsuranceMandates.established false ∧ networkCase.maySetMinimum.established := by decide

theorem ordinance_may_allocate_external_liability_and_internal_recourse :
    networkCase.regulatedLiability.established ∧ proportional.regulatedLiability.established ∧ sole.regulatedLiability.established ∧
    outsider.regulatedLiability.established false ∧ networkCase.regulatedRecourse.established ∧ sole.regulatedRecourse.established false := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  ⟨"hgb-dependent-agent-minimum-" ++ id,details,[
    r.assessment.finding dependencySource [dependencySource] "Ein vertraglich oder tatsächlich gebundener Einfirmenvertreter ist erfasst." r.singlePrincipal,
    r.assessment.finding regulationSource [regulationSource] "Die Untergrenze kann durch Rechtsverordnung ohne Zustimmung des Bundesrates festgesetzt werden." r.maySetMinimum,
    r.assessment.finding bindingSource [bindingSource] "Die Klausel schließt die festgesetzte Mindestleistung aus oder beschränkt sie." r.contractualReductionBarred,
    r.assessment.finding networkSource [networkSource] "Die Versicherungsverträge erfüllen den Erweiterungstatbestand." r.connectedInsuranceMandates,
    r.assessment.finding allocationSource [allocationSource] "Die Verordnung regelt die Schuldnerschaft der beteiligten Versicherer." r.regulatedLiability,
    r.assessment.finding recourseSource [recourseSource] "Die Verordnung regelt den Ausgleich zwischen den Versicherern." r.regulatedRecourse],
    r.assessment.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "contractually-exclusive" "Der Vertrag untersagt weitere Vertretungen. Eine wirksame Untergrenze wird vertraglich beschränkt." single,
  row "full-workload" "Die verlangte Tätigkeit lässt nach ihrer Art und ihrem Umfang tatsächlich keinen weiteren Auftrag zu." workload,
  row "voluntarily-exclusive" "Ein freiwillig allein tätiger Vertreter könnte weitere Aufträge übernehmen." free,
  row "unknown-workload" "Die tatsächliche Auslastung ist ungeklärt." unknownWork,
  row "without-ministerial-agreement" "Das Wirtschaftsressort hat kein Einvernehmen erklärt." noAccord,
  row "without-agent-hearing" "Die Verbände der Handelsvertreter wurden nicht angehört." noHearing,
  row "no-effective-regulation" "Die Verordnungsermächtigung liegt vor. Es fehlt eine wirksame Festsetzung für die Gruppe." noOrder,
  row "contract-above-floor" "Die vereinbarten Leistungen erreichen die festgesetzte Untergrenze." ordinary,
  row "insurance-group" "Die Verträge mit zwei Konzernversicherern enden im Zweifel zusammen. Eine wirksame Verordnung sieht Gesamtschuld und Innenausgleich vor." networkCase,
  row "organisational-community" "Die Versicherer bilden eine Organisationsgemeinschaft." community,
  row "unrelated-termination" "Die Verträge mit den Konzernversicherern enden voneinander unabhängig." unlinked,
  row "pro-rata" "Die Verordnung weist sechzig und vierzig Prozent den beiden Versicherern zu." proportional,
  row "sole-insurer" "Die Verordnung bestimmt einen einzelnen vertretenen Versicherer zum Schuldner." sole,
  row "unrelated-insurer" "Die angegebene Verteilung benennt einen Dritten." outsider
]

end Examples

def package : BGB.Package :=
  ⟨"dependent-agent-minimum","Mindestleistungen für gebundene Handelsvertreter nach § 92a HGB",Examples.cases⟩

end GermanLegalLean.HGB.DependentAgentMinimum
