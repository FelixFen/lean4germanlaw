import GermanLegalLean.Statutes.HGB.Commission387
import GermanLegalLean.Statutes.HGB.Commission384Cases

namespace GermanLegalLean.HGB.Commission387
namespace Examples

def review : Review := ⟨Commission384.Examples.execution,.yes,.no,.yes,some 10000,some 11000⟩
def purchaseExecution : Commission384.Execution :=
  { review.execution with
    commission := { review.execution.commission with direction := .purchase }
    transaction := "Einkauf E1" }
def cheaperPurchase : Review := { review with execution := purchaseExecution, actualCents := some 9000 }
def dearerPurchase : Review := { cheaperPurchase with actualCents := some 11000 }
def atLimit : Review := { review with actualCents := some 10000 }
def worseSale : Review := { review with actualCents := some 9000 }
def nonpriceBenefit : Review := { atLimit with otherTermsMoreFavourable := .yes }
def termsUnknown : Review := { review with governingTermsDetermined := .unknown }
def unlikePrices : Review := { review with comparablePrices := .no }
def noPriceEvidence : Review := { review with actualCents := none }

theorem business_advantage_is_allocated_to_principal :
    review.principalEntitledToBenefit.established ∧ cheaperPurchase.principalEntitledToBenefit.established ∧
    nonpriceBenefit.principalEntitledToBenefit.established ∧ worseSale.principalEntitledToBenefit.established false ∧
    !(termsUnknown.principalEntitledToBenefit.established || termsUnknown.principalEntitledToBenefit.established false) := by decide

theorem price_advantage_depends_on_direction_and_equivalent_price_basis :
    review.priceAdvantage = some 1000 ∧ cheaperPurchase.priceAdvantage = some 1000 ∧
    atLimit.priceFavourable.established false ∧ dearerPurchase.priceFavourable.established false ∧
    unlikePrices.priceFavourable.established false ∧
    !(noPriceEvidence.priceFavourable.established || noPriceEvidence.priceFavourable.established false) := by decide

private def row (id description : String) (r : Review) : BGB.PackageCase :=
  let a := r.execution.commission.assessment
  ⟨"hgb-commission-387-" ++ id,description,[
    a.finding benefitSource [benefitSource] "Der Vorteil aus den besseren Abschlussbedingungen steht dem Kommittenten zu" (r.principalEntitledToBenefit),
    a.finding priceSource [priceSource] "Der Preis ist im Vergleich zur Vorgabe für den Kommittenten günstiger" (r.priceFavourable)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "higher-sale-price" "Das Warenlos wird über dem wirksamen Mindestpreis verkauft." review,
  row "lower-purchase-price" "Die Ware wird unter dem wirksamen Höchstpreis eingekauft." cheaperPurchase,
  row "higher-purchase-price" "Die Ware wird über dem Höchstpreis eingekauft." dearerPurchase,
  row "same-price" "Der erreichte Preis entspricht den Vorgaben exakt." atLimit,
  row "worse-price" "Der erzielte Verkaufspreis liegt unter dem Mindestpreis." worseSale,
  row "better-nonprice-terms" "Bei gleichem Preis sind die sonstigen Abschlussbedingungen für den Kommittenten besser." nonpriceBenefit,
  row "operative-terms-open" "Ob die angegebene Preisgrenze für den Vorgang verbindlich war, bleibt offen." termsUnknown,
  row "unlike-price-basis" "Der Angebotspreis bezieht sich auf eine andere Menge." unlikePrices,
  row "price-missing" "Der tatsächliche Preis ist noch ungeklärt." noPriceEvidence
]

end Examples

def package : BGB.Package := ⟨"commission-387","Vorteilhafter Abschluss für Rechnung des Kommittenten nach § 387 HGB",Examples.cases⟩

end GermanLegalLean.HGB.Commission387
