import GermanLegalLean.Statutes.HGB.EmployeeCompetition
import GermanLegalLean.Statutes.HGB.ProcurationGrantCases

namespace GermanLegalLean.HGB.EmployeeCompetition
namespace Examples

def base := ProcurationGrant.Examples.direct
def employee : CommercialEmployeeTerms.Relationship := ⟨base.operation,base.merchantBasis,"Anna Kurz",.yes,.yes,.yes⟩
def operation : Review := ⟨employee,.operatesCommercialBusiness,.yes,.yes,.no,.no,.no,.no,.no⟩
def own : Review := { operation with activity := .ownAccountDeal }
def third : Review := { own with activity := .thirdPartyDeal }
def employedRival : Review := { third with activity := .competitiveEmployment }
def existing : Review := { operation with businessExistedAtHiring := .yes, principalKnewAtHiring := .yes, withinOriginalBusiness := .yes }
def closeAgreed : Review := { existing with expresslyAgreedToClose := .yes }
def enlarged : Review := { existing with withinOriginalBusiness := .no }
def unrelated : Review := { operation with sameTrade := .no }
def noDanger : Review := { operation with competitiveDanger := .no }
def preparation : Review := { operation with activity := .merePreparation }
def uncompetitiveHelp : Review := { third with activity := .auxiliaryWithoutCompetition }
def approved : Review := { third with priorConsentToAct := .yes }
def disputed : Review := { existing with principalKnewAtHiring := .disputed }

theorem competing_business_requires_competitive_connection : operation.prohibitedOperation.established ∧
    unrelated.prohibitedOperation.established false ∧ noDanger.prohibitedOperation.established false ∧
    preparation.breaches.established false := by decide

theorem transactions_extend_to_own_and_foreign_accounts : own.prohibitedDealings.established ∧
    third.prohibitedDealings.established ∧ employedRival.prohibitedDealings.established ∧
    uncompetitiveHelp.breaches.established false ∧ approved.breaches.established false := by decide

theorem knowledge_at_hiring_does_not_cover_expansion_or_agreed_closure :
    existing.deemedConsent.established ∧ existing.breaches.established false ∧
    closeAgreed.deemedConsent.established false ∧ closeAgreed.breaches.established ∧
    enlarged.breaches.established ∧ !disputed.breaches.established ∧ !(disputed.breaches.established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a : CompanyRegister.Assessment := ⟨r.relationship.employee,r.relationship.operation.atTime,r.relationship.operation.pinnedVersionApplies⟩
  ⟨"hgb-employee-competition-" ++ id,details,[
    a.finding operationSource [operationSource] "Der Betrieb des Handelsgewerbes verletzt das Wettbewerbsverbot" r.prohibitedOperation,
    a.finding dealingSource [dealingSource] "Die Tätigkeit für eigene oder fremde Rechnung verletzt das Wettbewerbsverbot" r.prohibitedDealings,
    a.finding presumedSource [presumedSource] "Die Einwilligung in den bei Anstellung bekannten Betrieb gilt als erteilt" r.deemedConsent],
    a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "rival-business" "Der Gehilfe betreibt unmittelbar ein konkurrierendes Handelsgewerbe." operation,
  row "own-deal" "Der Gehilfe schließt ein konkurrierendes Geschäft für sich ab." own,
  row "foreign-deal" "Der Gehilfe schließt ein konkurrierendes Geschäft für einen Dritten ab." third,
  row "employment" "Die Nebentätigkeit unterstützt unmittelbar einen Wettbewerber." employedRival,
  row "known-existing" "Der bei Einstellung bekannte Betrieb wird unverändert weitergeführt." existing,
  row "agreed-closure" "Beide Seiten haben die Aufgabe des bisherigen Betriebs ausdrücklich vereinbart." closeAgreed,
  row "expanded" "Die neue Tätigkeit überschreitet den Umfang des bekannten Betriebs." enlarged,
  row "different-sector" "Das Nebengewerbe gehört zu einem anderen Handelszweig." unrelated,
  row "no-danger" "Es fehlt die Gefährdung der Wettbewerbsinteressen." noDanger,
  row "preparation" "Die Gründung wird ohne Eingriff in die Wettbewerbsinteressen bloß vorbereitet." preparation,
  row "helper" "Die Hilfstätigkeit hat keinen Wettbewerbsbezug." uncompetitiveHelp,
  row "consent" "Der Prinzipal hat vorab wirksam eingewilligt." approved,
  row "knowledge-disputed" "Kenntnis des Prinzipals bei der Einstellung ist streitig." disputed
]

end Examples

def package : BGB.Package := ⟨"employee-competition","Wettbewerbsverbot im bestehenden Dienstverhältnis nach § 60 HGB",Examples.cases⟩

end GermanLegalLean.HGB.EmployeeCompetition
