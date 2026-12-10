import GermanLegalLean.Statutes.HGB.Commission406
import GermanLegalLean.Statutes.HGB.Commission383Cases

namespace GermanLegalLean.HGB.Commission406
namespace Examples

def a := Commission383.Examples.contract.assessment
def otherTransaction : Engagement :=
  ⟨a,"Auftrag A","Kern Handelsservice","Linden Technik","Maschinenmietvertrag",
    .yes,.yes,.yes,.yes,.yes,.yes,.yes,.yes,.no,.no,.no,.no⟩
def uncertainKind : Engagement := { otherTransaction with transactionDifferentFrom383 := .unknown }
def ordinarySale : Engagement := { otherTransaction with transactionDifferentFrom383 := .no }
def incidentalSale : Engagement := { ordinarySale with actorIsCommissionAgent := .no, partOfProfessionalCommissionActivity := .no }
def incidentalOther : Engagement := { otherTransaction with actorIsCommissionAgent := .no, partOfProfessionalCommissionActivity := .no }
def privateActivity : Engagement := { incidentalSale with partOfAgentsCommercialBusiness := .no }
def unrelatedProfessional : Engagement := { otherTransaction with partOfAgentsCommercialBusiness := .no }
def ownAccount : Engagement := { incidentalSale with forPrincipalsAccount := .no }
def accountDisputed : Engagement := { incidentalSale with forPrincipalsAccount := .disputed }
def merchantUnknown : Engagement := { incidentalSale with actorIsMerchant := .unknown }
def representative : Engagement := { otherTransaction with inOwnName := .no }
def customProduct : Engagement :=
  { incidentalOther with
    subjectId := "Passgenaue Sondermaschine"
    deliveryOfMovable := .yes
    nonFungible := .yes
    needsManufacture := .yes
    manufacturerMustProcureMaterials := .yes }
def smallProfessional : Engagement :=
  { customProduct with
    actorIsCommissionAgent := .yes
    partOfProfessionalCommissionActivity := .yes
    actorIsMerchant := .no
    partOfAgentsCommercialBusiness := .no }
def fungibleProduct : Engagement := { customProduct with nonFungible := .no }
def land : Engagement := { customProduct with deliveryOfMovable := .no }
def readyMade : Engagement := { customProduct with needsManufacture := .no }
def suppliedMaterials : Engagement := { customProduct with manufacturerMustProcureMaterials := .no }
def materialsOpen : Engagement := { customProduct with manufacturerMustProcureMaterials := .unknown }
def privateManufacturer : Engagement := { customProduct with actorIsMerchant := .no }

theorem another_type_is_covered_in_professional_commission_business :
    otherTransaction.otherTransactionOfCommissionAgent.established ∧
    ordinarySale.otherTransactionOfCommissionAgent.established false ∧
    incidentalOther.otherTransactionOfCommissionAgent.established false ∧
    unrelatedProfessional.otherTransactionOfCommissionAgent.established false ∧
    representative.otherTransactionOfCommissionAgent.established false ∧
    !(uncertainKind.otherTransactionOfCommissionAgent.established ||
      uncertainKind.otherTransactionOfCommissionAgent.established false) := by decide

theorem occasional_transaction_requires_merchant_business_and_foreign_account :
    incidentalSale.incidentalCommissionOfMerchant.established ∧
    incidentalOther.incidentalCommissionOfMerchant.established ∧
    ordinarySale.incidentalCommissionOfMerchant.established false ∧
    privateActivity.incidentalCommissionOfMerchant.established false ∧
    ownAccount.incidentalCommissionOfMerchant.established false ∧
    !(accountDisputed.incidentalCommissionOfMerchant.established ||
      accountDisputed.incidentalCommissionOfMerchant.established false) := by decide

theorem custom_movable_and_procuring_material_are_decisive :
    customProduct.equivalentToPurchaseOrSaleCommission.established ∧
    smallProfessional.equivalentToPurchaseOrSaleCommission.established ∧
    fungibleProduct.equivalentToPurchaseOrSaleCommission.established false ∧
    land.equivalentToPurchaseOrSaleCommission.established false ∧
    readyMade.equivalentToPurchaseOrSaleCommission.established false ∧
    suppliedMaterials.equivalentToPurchaseOrSaleCommission.established false ∧
    privateManufacturer.equivalentToPurchaseOrSaleCommission.established false ∧
    !(materialsOpen.equivalentToPurchaseOrSaleCommission.established ||
      materialsOpen.equivalentToPurchaseOrSaleCommission.established false) := by decide

private def row (id description : String) (e : Engagement) : BGB.PackageCase :=
  let a := e.assessment
  ⟨"hgb-commission-406-" ++ id,description,[
    a.finding differentTransactionSource [differentTransactionSource]
      "Das im Betrieb übernommene andere Geschäft des Kommissionärs unterliegt dem Kommissionsabschnitt"
      e.otherTransactionOfCommissionAgent,
    a.finding occasionalCommissionSource [occasionalCommissionSource]
      "Das im Betrieb übernommene Geschäft des Gelegenheitskommissionärs unterliegt dem Kommissionsabschnitt"
      e.incidentalCommissionOfMerchant,
    a.finding productionSource [productionSource]
      "Der Lieferauftrag ist einer Einkaufskommission oder Verkaufskommission gleichgestellt"
      e.equivalentToPurchaseOrSaleCommission],
    a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "professional-other-transaction" "Ein Kommissionär übernimmt einen Mietvertrag im eigenen Namen für fremde Rechnung als Teil seines Handelsgewerbes." otherTransaction,
  row "transaction-kind-open" "Es ist noch ungeklärt, ob der gewerbsmäßige Kommissionär ein Geschäft anderer Art übernommen hat." uncertainKind,
  row "professional-usual-sale" "Ein gewerbsmäßiger Verkaufskommissionär übernimmt eine Verkaufskommission nach § 383." ordinarySale,
  row "merchant-one-off-sale" "Ein Kaufmann übernimmt eine einzelne Verkaufskommission im Betrieb seines Handelsgewerbes." incidentalSale,
  row "merchant-other-transaction" "Ein Kaufmann übernimmt als Gelegenheitskommissionär einen im Betrieb anfallenden Mietvertrag." incidentalOther,
  row "private-activity" "Ein Kaufmann übernimmt das Geschäft ausschließlich in seinem privaten Bereich." privateActivity,
  row "professional-private-activity" "Ein Kommissionär übernimmt den Mietvertrag außerhalb seines Handelsgewerbes." unrelatedProfessional,
  row "own-account-fixed-price" "Ein Händler verkauft zum Festpreis auf eigene Rechnung." ownAccount,
  row "economic-account-disputed" "Die Zuordnung der wirtschaftlichen Rechnung ist streitig." accountDisputed,
  row "merchant-status-open" "Die Kaufmannseigenschaft eines gelegentlich Handelnden ist noch ungeklärt." merchantUnknown,
  row "express-agency" "Der Vertreter schließt den Vertrag im Namen des Auftraggebers." representative,
  row "custom-manufactured-movable" "Der Unternehmer soll eine passgenaue bewegliche Sondermaschine aus selbst zu beschaffendem Material liefern." customProduct,
  row "small-professional-commission" "Ein nicht eingetragener Kleingewerbetrieb übernimmt die Sonderanfertigung im Rahmen seiner gewerbsmäßigen Kommissionstätigkeit." smallProfessional,
  row "fungible-product" "Die herzustellende und zu liefernde Ware ist vertretbar." fungibleProduct,
  row "property" "Gegenstand ist ein Bauwerk als Bestandteil eines Grundstücks." land,
  row "already-produced" "Die Sondermaschine steht fertig zur Lieferung bereit." readyMade,
  row "materials-by-customer" "Das Material wird vom Besteller gestellt." suppliedMaterials,
  row "materials-open" "Wer das Material beschaffen muss, steht noch nicht fest." materialsOpen,
  row "private-agent" "Eine Person ohne Kaufmannseigenschaft und ohne gewerbsmäßige Kommission übernimmt einen einzelnen Auftrag." privateManufacturer
]

end Examples

def package : BGB.Package :=
  ⟨"commission-406","Uneigentliche Kommission, Gelegenheitskommission und Werklieferung nach § 406 HGB",Examples.cases⟩

end GermanLegalLean.HGB.Commission406
