import GermanLegalLean.Statutes.HGB.Commission391
import GermanLegalLean.Statutes.HGB.Commission383Cases

namespace GermanLegalLean.HGB.Commission391
namespace Examples

def commission : Commission383.Contract := { Commission383.Examples.contract with direction := .purchase }
def purchase : Purchase := ⟨commission,.yes,.yes,"Becker Anlagen",commission.subjectId,.occurred ⟨date("2026-06-07"),0⟩⟩
def privatePrincipal : Purchase := { purchase with principalBusiness := .no }
def sale : Purchase := { purchase with commission := Commission383.Examples.contract }
def commerceDisputed : Purchase := { purchase with agentBusiness := .disputed }
def notDelivered : Purchase := { purchase with delivered := .absent }
def promptNotice : Defect := ⟨.yes,.yes,.absent,.yes,.yes,.no,.yes,.yes,.no⟩
def lateNotice : Defect := { promptNotice with noticePromptAfterDelivery := .no }
def claimBeforeEnd : Defect := { lateNotice with noticeDeadlinePassed := .no }
def timelyButMisdirected : Defect := { promptNotice with addressedToAgent := .no }
def hidden : Defect := { promptNotice with ascertainableOnProperExamination := .no, noticePromptAfterDelivery := .no }
def discovered : Defect := { hidden with detectedLater := .occurred ⟨date("2026-07-10"),0⟩, noticePromptAfterDiscovery := .yes }
def lateAfterDiscovery : Defect := { discovered with noticePromptAfterDiscovery := .no }
def concealed : Defect := { lateNotice with fraudulentlyConcealedByAgent := .yes }
def goods : ObjectedGoods := ⟨.yes,.yes,.yes,.yes,.yes⟩
def samePlace : ObjectedGoods := { goods with dispatchedFromAnotherPlace := .no }
def noUrgency : ObjectedGoods := { goods with imminentDanger := .no }
def improperSale : ObjectedGoods := { goods with satisfiesSection373SaleConditions := .no }
def supplierClaim : SellerClaim := ⟨purchase.supplier,purchase.goods,.yes,.yes⟩
def noSupplierRights : SellerClaim := { supplierClaim with assignableRightsRemainAgainstSeller := .no }

theorem appropriate_notice_depends_on_actual_defect_and_timing :
    (promptNotice.examinationRequired purchase).established ∧ (promptNotice.timelyNotice purchase).established ∧
    (promptNotice.examinationRequired notDelivered).established false ∧ (lateNotice.deemedApproved purchase).established ∧
    (timelyButMisdirected.timelyNotice purchase).established false ∧ (hidden.deemedApproved purchase).established false ∧
    (discovered.timelyNotice purchase).established ∧ (lateAfterDiscovery.deemedApproved purchase).established ∧
    (concealed.deemedApproved purchase).established false ∧ (claimBeforeEnd.deemedApproved purchase).established false := by decide

theorem bilateral_purchase_and_specific_sale_requirements_apply :
    purchase.scope.established ∧ privatePrincipal.scope.established false ∧ sale.scope.established false ∧
    !(commerceDisputed.scope.established || commerceDisputed.scope.established false) ∧
    (goods.custodyRequired purchase).established ∧ (goods.salePermitted purchase).established ∧
    (samePlace.custodyRequired purchase).established false ∧ (noUrgency.salePermitted purchase).established false ∧
    (improperSale.salePermitted purchase).established false := by decide

theorem late_notice_does_not_destroy_existing_assignment_claim :
    (lateNotice.deemedApproved purchase).established ∧ (supplierClaim.assignmentProtected purchase).established ∧
    (noSupplierRights.assignmentProtected purchase).established false := by decide

private def row (id description : String) (p : Purchase) (d : Defect := promptNotice)
    (g : ObjectedGoods := goods) (s : SellerClaim := supplierClaim) : BGB.PackageCase :=
  let a := p.commission.assessment
  ⟨"hgb-commission-391-" ++ id,description,[
    a.finding scopeSource [scopeSource] "Die einkaufende Kommission ist für beide Parteien Handelsgeschäft" p.scope,
    a.finding "examination" [inspectionSource] "Der Kommittent muss das abgelieferte Gut im ordnungsmäßigen Geschäftsgang untersuchen"
      (d.examinationRequired p),
    a.finding inspectionSource [inspectionSource] "Der Kommittent hat den Mangel rechtzeitig gegenüber dem Kommissionär gerügt"
      (d.timelyNotice p),
    a.finding approvalSource [approvalSource] "Der Mangel gilt im Kommissionsverhältnis als genehmigt"
      (d.deemedApproved p),
    a.finding custodySource [custodySource] "Der Kommittent muss das beanstandete Gut einstweilen aufbewahren"
      (g.custodyRequired p),
    a.finding saleSource [saleSource] "Ein Selbsthilfeverkauf des beanstandeten Gutes ist bei drohendem Verderb zulässig"
      (g.salePermitted p),
    a.finding assignmentSource [assignmentSource] "Der Anspruch auf Abtretung der bestehenden Drittrechte bleibt von einer verspäteten Rüge unberührt"
      (s.assignmentProtected p)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "bilateral-trade" "Das Gut wurde abgeliefert und ein erkennbarer Mangel rechtzeitig beim Kommissionär gerügt." purchase,
  row "private-principal" "Der Kommittent erteilt den Auftrag außerhalb eines Handelsgeschäfts." privatePrincipal,
  row "sale-commission" "Der Kommissionär verkauft Ware für Rechnung des Kommittenten." sale,
  row "trade-status-open" "Die handelsgeschäftliche Zuordnung auf einer Seite ist streitig." commerceDisputed,
  row "awaiting-delivery" "Die Ware ist beim Kommittenten noch nicht abgeliefert." notDelivered,
  row "late-notice" "Die Rüge über einen erkennbaren Mangel wird erst nach Fristablauf abgesandt." purchase (d := lateNotice),
  row "period-still-open" "Eine Rüge fehlt, die maßgebliche Rügefrist läuft noch." purchase (d := claimBeforeEnd),
  row "wrong-recipient" "Die rechtzeitig abgesandte Rüge geht an den Lieferanten des Kommissionärs." purchase (d := timelyButMisdirected),
  row "latent-defect-not-found" "Der Untersuchung war der verdeckte Mangel nicht zugänglich, entdeckt wurde er noch nicht." purchase (d := hidden),
  row "notice-after-discovery" "Ein verdeckter Mangel wird nach seiner späteren Entdeckung unverzüglich gerügt." purchase (d := discovered),
  row "late-after-discovery" "Ein verdeckter Mangel wird verspätet nach seiner Entdeckung gerügt." purchase (d := lateAfterDiscovery),
  row "fraudulent-concealment" "Der Kommissionär hat den gerügten Mangel arglistig verschwiegen." purchase (d := concealed),
  row "goods-from-same-place" "Das beanstandete Gut wurde nicht von einem anderen Ort übersandt." purchase (g := samePlace),
  row "no-imminent-danger" "Die Ware ist verderblich, Gefahr im Verzug wurde widerlegt." purchase (g := noUrgency),
  row "noncompliant-sale" "Die Durchführung des vorgesehenen Verkaufs missachtet § 373 HGB." purchase (g := improperSale),
  row "no-supplier-rights" "Dem Kommissionär stehen gegen seinen Lieferanten keine abtretbaren Rechte mehr zu." purchase (s := noSupplierRights)
]

end Examples

def package : BGB.Package :=
  ⟨"commission-391","Mängelrüge, Aufbewahrung, Verkauf und Abtretung bei der Einkaufskommission nach § 391 HGB",Examples.cases⟩

end GermanLegalLean.HGB.Commission391
