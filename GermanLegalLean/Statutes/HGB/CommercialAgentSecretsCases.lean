import GermanLegalLean.Statutes.HGB.CommercialAgentSecrets

namespace GermanLegalLean.HGB.CommercialAgentSecrets.Examples

open BGB.Deadlines (Date)
open BGB.AvoidanceGrounds (Moment Observation)
open Std.Time

def baseReview : Review := ⟨⟨"Geschäftsgeheimnis eines Herstellers",⟨date("2026-03-20"),0⟩,.yes⟩,
  .yes,.businessSecret,.yes,.yes,.no,.use,.occurred ⟨date("2026-03-18"),0⟩,
  .occurred ⟨date("2026-02-28"),86399⟩,.yes⟩
def disclosed := { baseReview with act := .discloseToAnother }
def factory := { disclosed with knowledge := .operatingSecret, entrusted := .no, learnedAsSecretThroughAgency := .yes }
def independent := { baseReview with entrusted := .no }
def publicInfo := { baseReview with knowledge := .publicInformation }
def noLongerSecret := { baseReview with stillSecret := .no }
def ordinarySkill := { baseReview with knowledge := .generalExperience }
def possession := { baseReview with act := .retain }
def permitted := { baseReview with conflictsWithCommercialStandards := .no }
def ongoing := { baseReview with contractEnd := .absent }
def unresolved := { baseReview with conflictsWithCommercialStandards := .disputed }

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem secret_and_acquisition :
    baseReview.protected.established ∧ factory.protected.established ∧ independent.protected.established false ∧ publicInfo.protected.established false ∧ ordinarySkill.protected.established false := by decide

theorem uses_and_communications :
    baseReview.prohibitedUse.established ∧ disclosed.prohibitedUse.established false ∧ disclosed.prohibitedDisclosure.established ∧ possession.prohibitedDisclosure.established false := by decide

theorem commercial_assessment :
    disclosed.contraryConduct.established ∧ permitted.contraryConduct.established false ∧ !(unresolved.contraryConduct.established || unresolved.contraryConduct.established false) := by decide

theorem post_contract_and_ongoing :
    ongoing.prohibitedUse.established ∧ ongoing.postContractBreach.established false ∧ factory.postContractBreach.established := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  ⟨"hgb-agent-secrets-" ++ id,details,[
    r.assessment.finding secretSource [secretSource] "Die Information gehört zum geschützten Geheimnisbestand" r.protected,
    r.assessment.finding useSource [useSource] "Die konkrete Verwertung ist untersagt" r.prohibitedUse,
    r.assessment.finding disclosureSource [disclosureSource] "Die konkrete Mitteilung ist untersagt" r.prohibitedDisclosure,
    r.assessment.finding standardSource [standardSource] "Die Handlung an einem geschützten Geheimnis widerspricht der Berufsauffassung" r.contraryConduct,
    r.assessment.finding afterSource [afterSource] "Die Geheimnispflicht ist nach Vertragsende verletzt" r.postContractBreach],
    r.assessment.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "baseReview" "Nach Vertragsende nutzt der Vertreter anvertraute geheime Konditionen." baseReview,
  row "disclosed" "Er übermittelt die Konditionen einem Wettbewerber." disclosed,
  row "factory" "Ein Produktionsverfahren wurde ihm erst durch seine Tätigkeit als geheim bekannt." factory,
  row "independent" "Die Kenntnis stammt ausschließlich von einer unabhängigen Quelle." independent,
  row "publicInfo" "Die verwendete Information ist öffentlich zugänglich." publicInfo,
  row "noLongerSecret" "Die frühere Kalkulation ist bei Verwendung bereits offengelegt." noLongerSecret,
  row "ordinarySkill" "Der Vertreter setzt seine allgemeine Berufserfahrung ein." ordinarySkill,
  row "possession" "Allein die weitere Kenntnis des Geheimnisses ist festgestellt." possession,
  row "permitted" "Eine autorisierte Weiterverwendung entspricht nach allen Umständen der Berufsauffassung." permitted,
  row "ongoing" "Die unbefugte Verwertung erfolgt im fortbestehenden Vertragsverhältnis." ongoing,
  row "unresolved" "Der Widerspruch zur Berufsauffassung ist streitig." unresolved
]

end GermanLegalLean.HGB.CommercialAgentSecrets.Examples

namespace GermanLegalLean.HGB.CommercialAgentSecrets

def package : BGB.Package := ⟨"agent-secrets","Geschäfts- und Betriebsgeheimnisse nach § 90 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialAgentSecrets
