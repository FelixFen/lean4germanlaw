import GermanLegalLean.Statutes.HGB.ShopAuthority
import GermanLegalLean.Statutes.HGB.CommercialAuthorityCases

namespace GermanLegalLean.HGB.ShopAuthority
namespace Examples

def base := CommercialAuthority.Examples.review
def shop : Review := ⟨base.grant.operation,base.grant.merchantBasis,.shop .yes,base.actingFor,base.agent,base.thirdParty,
  .yes,.yes,.sale,.yes,[]⟩
def warehouse : Review := { shop with premises := .warehouse .yes }
def closedWarehouse : Review := { warehouse with premises := .warehouse .no }
def noShop : Review := { shop with premises := .other }
def withoutOwnerKnowledge : Review := { shop with placedByOwner := .no }
def dutiesNotVisible : Review := { shop with servesCustomersAtPremises := .no }
def wrongPrincipal : Review := { shop with actingFor := "Andere Inhaberin" }
def purchase : Review := { shop with act := .purchase }
def atypicalSale : Review := { shop with actCustomaryHere := .no }
def unusualnessOpen : Review := { shop with actCustomaryHere := .unknown }
def payment : Review := { shop with act := .receivePayment }
def delivery : Review := { warehouse with act := .receiveGoods }
def declaration : Review := { shop with act := .receiveBusinessDeclaration }
def atypicalReceipt : Review := { payment with actCustomaryHere := .no }
def hiddenLimit : Review := { payment with actualRestrictions := [⟨.yes,.no,.no⟩] }
def obviousCashierNotice : Review := { payment with actualRestrictions := [⟨.yes,.no,.yes⟩] }
def knowsNoAuthority : Review := { shop with actualRestrictions := [⟨.yes,.yes,.no⟩] }
def knowledgeOpen : Review := { payment with actualRestrictions := [⟨.yes,.unknown,.no⟩] }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem customary_sales_require_qualifying_premises_and_owner_assent :
    shop.apparentSaleAuthority.established ∧ warehouse.apparentSaleAuthority.established ∧
    closedWarehouse.apparentSaleAuthority.established false ∧ withoutOwnerKnowledge.apparentSaleAuthority.established false ∧
    dutiesNotVisible.apparentSaleAuthority.established false ∧ atypicalSale.apparentSaleAuthority.established false ∧
    purchase.apparentSaleAuthority.established false := by decide

theorem customary_receipts_cover_payments_goods_and_related_declarations :
    payment.apparentReceiptAuthority.established ∧ delivery.apparentReceiptAuthority.established ∧
    declaration.apparentReceiptAuthority.established ∧ atypicalReceipt.apparentReceiptAuthority.established false ∧
    purchase.apparentReceiptAuthority.established false := by decide

theorem knowledge_or_chargeable_ignorance_defeats_apparent_authority :
    hiddenLimit.apparentReceiptAuthority.established ∧ obviousCashierNotice.apparentReceiptAuthority.established false ∧
    knowsNoAuthority.apparentSaleAuthority.established false ∧
    !(knowledgeOpen.apparentReceiptAuthority.established || knowledgeOpen.apparentReceiptAuthority.established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a : CompanyRegister.Assessment := ⟨r.actingFor,r.operation.atTime,r.operation.pinnedVersionApplies⟩
  ⟨"hgb-shop-authority-" ++ id,details,[
    a.finding saleSource [saleSource] "Die Person gilt für den üblichen Verkauf als bevollmächtigt" r.apparentSaleAuthority,
    a.finding receiptSource [receiptSource] "Die Person gilt für die gewöhnliche Empfangnahme als bevollmächtigt" r.apparentReceiptAuthority,
    a.finding "good-faith-reliance" [saleSource,receiptSource,CommercialAuthority.restrictionSource]
      "Eine fehlende oder eingeschränkte Vollmacht ist dem Dritten aufgrund seiner Kenntnislage nicht entgegenzuhalten"
      r.relianceAllowed],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "shop-sale" "Die sichtbar im Ladengeschäft eingesetzte Verkäuferin verkauft Ware im üblichen Rahmen." shop,
  row "warehouse-sale" "Der mit Wissen und Willen des Inhabers eingesetzte Mitarbeiter verkauft Ware im offenen Lager." warehouse,
  row "closed-warehouse" "Das Lager ist für Kundschaft nicht geöffnet." closedWarehouse,
  row "other-premises" "Der Ort ist weder Laden noch offenes Warenlager." noShop,
  row "no-owner-assent" "Die Person tritt ohne Wissen oder Willen des Ladeninhabers als Ladenmitarbeiter auf." withoutOwnerKnowledge,
  row "no-customer-facing-activity" "Die Person ist intern tätig und nicht mit den einschlägigen Verrichtungen im Kundenverkehr betraut." dutiesNotVisible,
  row "wrong-principal" "Der Handelnde gibt an, für einen anderen als den Inhaber der Verkaufsstätte tätig zu sein." wrongPrincipal,
  row "purchase" "Der Mitarbeiter kauft Ware für den Inhaber an." purchase,
  row "atypical-sale" "Die Veräußerung der Ladeneinrichtung ist für dieses Geschäft nicht gewöhnlich." atypicalSale,
  row "custom-open" "Die Verkehrsüblichkeit des Verkaufs ist ungeklärt." unusualnessOpen,
  row "payment" "Die Mitarbeiterin nimmt im Laden gewöhnlich Kaufpreiszahlungen entgegen." payment,
  row "goods" "Die Mitarbeiterin nimmt im offenen Warenlager Ware entgegen, wie es dort üblich ist." delivery,
  row "declaration" "Die Mitarbeiterin nimmt eine geschäftsübliche Erklärung zu einem Ladenverkauf entgegen." declaration,
  row "atypical-receipt" "Die Zahlung außerhalb der üblichen Abläufe ist für dieses Geschäft atypisch." atypicalReceipt,
  row "hidden-limit" "Der Kunde kannte eine tatsächliche interne Beschränkung ohne Fahrlässigkeit nicht." hiddenLimit,
  row "cashier-notice" "Ein deutliches Schild verlangt Zahlung an der Kasse. Der Kunde musste das erkennen." obviousCashierNotice,
  row "known-lack-of-authority" "Der Käufer weiß, dass der Mitarbeiter für den Verkauf keine Vollmacht hat." knowsNoAuthority,
  row "knowledge-open" "Ob der Kunde die interne Einschränkung tatsächlich kannte, bleibt offen." knowledgeOpen
]

end Examples

def package : BGB.Package :=
  ⟨"shop-authority","Übliche Verkäufe und Empfangnahmen im Laden oder offenen Warenlager nach § 56 HGB",Examples.cases⟩

end GermanLegalLean.HGB.ShopAuthority
