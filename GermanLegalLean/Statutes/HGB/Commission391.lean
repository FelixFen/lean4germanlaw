import GermanLegalLean.Statutes.HGB.Commission383

namespace GermanLegalLean.HGB.Commission391

abbrev scopeSource := "hgb.391.1.1.bilateral-commercial-purchase-commission"
abbrev inspectionSource := "hgb.391.1.1.examination-and-notice"
abbrev approvalSource := "hgb.391.1.1.acceptance-fiction"
abbrev custodySource := "hgb.391.1.1.temporary-custody"
abbrev saleSource := "hgb.391.1.1.sale-under-threat-of-spoilage"
abbrev assignmentSource := "hgb.391.1.2.late-notice-preserves-assignment-claim"

structure Purchase where
  commission : Commission383.Contract
  agentBusiness : Evidence
  principalBusiness : Evidence
  supplier : String
  goods : String
  delivered : BGB.AvoidanceGrounds.Observation
  deriving Repr

def Purchase.scope (p : Purchase) : Guard := .all [
  p.commission.qualifies,
  match p.commission.direction with
  | .purchase => .top
  | .sale | .other => .bottom
  | .unresolved => .fact "Die Kommission betrifft einen Einkauf" .unknown [scopeSource],
  p.commission.matchingTransaction p.commission.id p.goods,
  .fact "Die Einkaufskommission ist für den Kommissionär ein Handelsgeschäft" p.agentBusiness [scopeSource],
  .fact "Die Einkaufskommission ist für den Kommittenten ein Handelsgeschäft" p.principalBusiness [scopeSource]]

structure Defect where
  existsInDeliveredGoods : Evidence
  ascertainableOnProperExamination : Evidence
  detectedLater : BGB.AvoidanceGrounds.Observation
  commercialExaminationPracticable : Evidence
  noticePromptAfterDelivery : Evidence
  noticePromptAfterDiscovery : Evidence
  addressedToAgent : Evidence
  noticeDeadlinePassed : Evidence
  fraudulentlyConcealedByAgent : Evidence
  deriving Repr

def Defect.examinationRequired (d : Defect) (p : Purchase) : Guard := .all [
  p.scope,
  p.delivered.seen p.commission.assessment.asOf "Das Gut wurde dem Kommittenten abgeliefert" [inspectionSource],
  .fact "Unverzügliche Untersuchung ist nach ordnungsmäßigem Geschäftsgang tunlich"
    d.commercialExaminationPracticable [inspectionSource]]

def Defect.defectRequiringNotice (d : Defect) (p : Purchase) : Guard := .all [
  p.scope,
  p.delivered.seen p.commission.assessment.asOf "Das Gut wurde dem Kommittenten abgeliefert" [inspectionSource],
  .fact "Ein Mangel am abgelieferten Gut besteht" d.existsInDeliveredGoods [inspectionSource],
  .any [
    .all [
      d.examinationRequired p,
      .fact "Der Mangel war bei ordnungsmäßiger Untersuchung erkennbar"
        d.ascertainableOnProperExamination [inspectionSource]],
    d.detectedLater.seen p.commission.assessment.asOf "Der Mangel wurde später entdeckt" [inspectionSource]]]

def Defect.timelyNotice (d : Defect) (p : Purchase) : Guard := .all [
  d.defectRequiringNotice p,
  .fact "Die Mängelrüge ist an den Kommissionär gerichtet" d.addressedToAgent [inspectionSource],
  .any [
    .all [
      d.examinationRequired p,
      .fact "Der Mangel war sofort bei ordnungsmäßiger Untersuchung erkennbar" d.ascertainableOnProperExamination
        [inspectionSource],
      .fact "Die Rüge wurde ab Ablieferung und tunlicher Untersuchung unverzüglich abgesandt"
        d.noticePromptAfterDelivery [inspectionSource]],
    .all [
      .deny (.all [
        d.examinationRequired p,
        .fact "Der Mangel war bei Untersuchung erkennbar" d.ascertainableOnProperExamination [inspectionSource]]),
      d.detectedLater.seen p.commission.assessment.asOf "Der nicht erkennbare Mangel wurde später entdeckt" [inspectionSource],
      .fact "Die Rüge wurde nach späterer Entdeckung unverzüglich abgesandt"
        d.noticePromptAfterDiscovery [inspectionSource]]]]

def Defect.deemedApproved (d : Defect) (p : Purchase) : Guard := .all [
  d.defectRequiringNotice p,
  .deny (d.timelyNotice p),
  .fact "Die maßgebliche Rügefrist ist am Bewertungsstichtag bereits abgelaufen" d.noticeDeadlinePassed [approvalSource],
  .deny (.fact "Der Kommissionär hat den betreffenden Mangel arglistig verschwiegen"
    d.fraudulentlyConcealedByAgent [approvalSource])]

structure ObjectedGoods where
  objected : Evidence
  dispatchedFromAnotherPlace : Evidence
  perishable : Evidence
  imminentDanger : Evidence
  satisfiesSection373SaleConditions : Evidence
  deriving Repr

def ObjectedGoods.custodyRequired (g : ObjectedGoods) (p : Purchase) : Guard := .all [
  p.scope,
  p.delivered.seen p.commission.assessment.asOf "Das beanstandete Gut wurde abgeliefert" [custodySource],
  .fact "Der Kommittent hat das übersandte Gut beanstandet" g.objected [custodySource],
  .fact "Die Übersendung erfolgte von einem anderen Ort" g.dispatchedFromAnotherPlace [custodySource]]

def ObjectedGoods.salePermitted (g : ObjectedGoods) (p : Purchase) : Guard := .all [
  g.custodyRequired p,
  .fact "Das Gut droht zu verderben" g.perishable [saleSource],
  .fact "Es besteht Gefahr im Verzug" g.imminentDanger [saleSource],
  .fact "Der Verkauf beachtet die einschlägigen Anforderungen des § 373 HGB"
    g.satisfiesSection373SaleConditions [saleSource]]

structure SellerClaim where
  seller : String
  goods : String
  agentBoughtForPrincipal : Evidence
  assignableRightsRemainAgainstSeller : Evidence
  deriving Repr

def SellerClaim.assignmentProtected (s : SellerClaim) (p : Purchase) : Guard := .all [
  p.scope,
  .check "Der Anspruch betrifft den Lieferanten und das Gut dieses Ausführungsgeschäfts"
    (!s.seller.isEmpty && s.seller != p.commission.agent && s.seller == p.supplier && s.goods == p.goods),
  .fact "Der Kommissionär hat das Gut beim Dritten für Rechnung des Kommittenten erworben"
    s.agentBoughtForPrincipal [assignmentSource],
  .fact "Dem Kommissionär stehen insoweit abtretbare Rechte gegen diesen Dritten zu"
    s.assignableRightsRemainAgainstSeller [assignmentSource]]

end GermanLegalLean.HGB.Commission391
