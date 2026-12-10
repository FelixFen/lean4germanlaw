import GermanLegalLean.Statutes.HGB.Commission402
import GermanLegalLean.Statutes.HGB.Commission383Cases

namespace GermanLegalLean.HGB.Commission402
namespace Examples

def clause : Clause := ⟨Commission383.Examples.contract,.yes,.priceAccounting,.yes,.yes⟩
def closingPrice : Clause := { clause with target := .afterMarketClose }
def chosenRate : Clause := { clause with target := .specifiedRate }
def officialPrice : Clause := { clause with target := .officialPrice }
def diligentPrice : Clause := { clause with target := .betterObtainablePrice }
def earlierTrade : Clause := { clause with target := .earlierThirdPartyPrice }
def excludesSelfEntry : Clause := { clause with target := .selfEntryAuthority }
def noticeDeferral : Clause := { clause with target := .other }
def favourable : Clause := { clause with adverseToPrincipal := .no }
def disputedAdverse : Clause := { clause with adverseToPrincipal := .disputed }
def noDeparture : Clause := { clause with departsFromRule := .no }
def noAgreement : Clause := { clause with agreedByParties := .no }
def uncertainTarget : Clause := { clause with target := .unknown }

theorem subsections_of_400_and_401_are_all_protected :
    clause.prohibitedDeviation.established ∧ closingPrice.prohibitedDeviation.established ∧
    chosenRate.prohibitedDeviation.established ∧ officialPrice.prohibitedDeviation.established ∧
    diligentPrice.prohibitedDeviation.established ∧ earlierTrade.prohibitedDeviation.established := by decide

theorem only_agreed_adverse_deviations_from_list_are_barred :
    excludesSelfEntry.prohibitedDeviation.established false ∧ noticeDeferral.prohibitedDeviation.established false ∧
    favourable.prohibitedDeviation.established false ∧ noDeparture.prohibitedDeviation.established false ∧
    noAgreement.prohibitedDeviation.established false ∧
    !(disputedAdverse.prohibitedDeviation.established || disputedAdverse.prohibitedDeviation.established false) := by decide

private def row (id description : String) (c : Clause) : BGB.PackageCase :=
  let a := c.contract.assessment
  ⟨"hgb-commission-402-" ++ id,description,[
    a.finding protectedPriceRulesSource [protectedPriceRulesSource]
      "§ 402 HGB steht der vereinbarten nachteiligen Abweichung entgegen" c.prohibitedDeviation],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "accounting" "Die Abrede nimmt dem Kommittenten den gesetzlichen Nachweis zur Einhaltung des Marktpreises." clause,
  row "closing-price" "Ein Nachteil gegenüber dem Börsenschlusskurs soll vertraglich erlaubt sein." closingPrice,
  row "specified-rate" "Der vereinbarte Ausführungskurs soll nachteilig durch einen anderen Kurs ersetzt werden." chosenRate,
  row "official-price" "Die Abrede gestattet einen ungünstigeren als den amtlich festgestellten Preis." officialPrice,
  row "attainable-price" "Der nach pflichtmäßiger Sorgfalt erreichbare Preisvorteil soll beim Kommissionär verbleiben." diligentPrice,
  row "earlier-market-trade" "Die Vereinbarung lässt eine für den Kommittenten ungünstigere Abrechnung zu als das frühere Marktgeschäft." earlierTrade,
  row "no-self-entry" "Der Kommittent schließt den Selbsteintritt nach § 400 Abs. 1 aus." excludesSelfEntry,
  row "different-protection" "Die Abrede betrifft den Zeitpunkt der Erklärung über die Ausführungsart nach § 405." noticeDeferral,
  row "principal-benefits" "Die Abweichung verbessert den gesetzlichen Preismaßstab zugunsten des Kommittenten." favourable,
  row "disputed-detriment" "Eine Benachteiligung des Kommittenten ist streitig." disputedAdverse,
  row "no-deviation" "Die Preisabrede wiederholt den gesetzlichen Maßstab für dieses Geschäft." noDeparture,
  row "unilateral-proposal" "Ein Vertragsvorschlag mit nachteiligem Preis ist noch nicht angenommen." noAgreement,
  row "uncertain-scope" "Welche Schutzregel die Abrede ändert, ist ungeklärt." uncertainTarget
]

end Examples

def package : BGB.Package :=
  ⟨"commission-402","Zwingender Schutz vor nachteiliger Preisabrede nach § 402 HGB",Examples.cases⟩

end GermanLegalLean.HGB.Commission402
