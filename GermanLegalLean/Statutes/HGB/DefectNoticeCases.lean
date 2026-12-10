import GermanLegalLean.Statutes.HGB.DefectNotice

namespace GermanLegalLean.HGB.DefectNotice
namespace Examples

open BGB.AvoidanceGrounds (Moment Observation)

def deliveryDay : Moment := ⟨date("2026-03-16"),0⟩
def inspectionDay : Moment := ⟨date("2026-03-17"),0⟩
def apparentLast : Moment := ⟨date("2026-03-18"),0⟩
def discoveryDay : Moment := ⟨date("2026-04-04"),0⟩
def latentLast : Moment := ⟨date("2026-04-06"),0⟩
def delivery : Delivery := ⟨CommercialSale.baseline.id,"Los 1",.occurred deliveryDay,.yes,.yes⟩
def sampleInspection : Inspection := ⟨delivery.lotId,.occurred inspectionDay,.yes⟩
def visibleDefect : Defect := ⟨"Mangel 1",delivery.lotId,.yes,.yes,.occurred inspectionDay⟩
def hiddenDefect : Defect := { visibleDefect with detectableByProperInspection := .no, known := .occurred discoveryDay }
def notice : Notice :=
  ⟨delivery.saleId,delivery.lotId,visibleDefect.id,.occurred apparentLast,
    .occurred ⟨date("2026-03-20"),0⟩,.yes,.yes,.yes,.yes⟩
def prompt : Review :=
  ⟨CommercialSale.baseline,delivery,visibleDefect,.yes,.yes,.occurred inspectionDay,.occurred apparentLast,
    .occurred latentLast,some sampleInspection,[notice],none⟩
def noNotice : Review := { prompt with notices := [] }
def transitLost : Notice := { notice with received := .absent, reachesSellerOrRepresentative := .no }
def lost : Review := { prompt with notices := [transitLost] }
def pending : Review := { prompt with notices := [{ notice with received := .unknown }] }
def late : Notice := { notice with sent := notice.received }
def tooLate : Review := { prompt with notices := [late] }
def unclear : Review := { prompt with notices := [{ notice with sufficientlySpecific := .no }] }
def wrongLot : Review := { prompt with notices := [{ notice with lotId := "Los 2" }] }
def wrongDefect : Review := { prompt with notices := [{ notice with defectId := "Mangel 2" }] }
def wrongRecipient : Review := { prompt with notices := [{ notice with reachesSellerOrRepresentative := .no }] }
def stillWithin : Review :=
  { noNotice with sale := { noNotice.sale with assessment := { noNotice.sale.assessment with asOf := apparentLast } } }
def notDelivered : Review := { prompt with delivery := { delivery with inBuyersControlForInspection := .no } }
def incomplete : Review := { prompt with delivery := { delivery with completeDeliveryOfLot := .no } }
def commercialBuyerOnly := { prompt.sale with sellerBusiness := ⟨.no,.no,.no⟩ }
def unilateral : Review := { prompt with sale := commercialBuyerOnly }
def sellerScopeOpen := { prompt.sale with sellerBusiness := ⟨.yes,.unknown,.unknown⟩ }
def scopeOpen : Review := { prompt with sale := sellerScopeOpen }
def reasonableInspectionOpen : Review := { prompt with inspectionReasonablyFeasible := .unknown }
def inapplicableByAgreement : Review := { noNotice with statutoryRulesApply := .no }
def noReasonableInspection : Review := { prompt with inspectionReasonablyFeasible := .no }
def badInspection : Review := { noNotice with inspection := some { sampleInspection with appropriateForGoods := .no } }
def latent : Review := { noNotice with defect := hiddenDefect }
def latentUndiscovered : Review := { latent with defect := { hiddenDefect with known := .absent } }
def latentNotice : Notice := { notice with sent := .occurred latentLast, received := .occurred ⟨date("2026-04-09"),0⟩ }
def latentPreserved : Review := { latent with notices := [latentNotice] }
def latentLate : Review := { latent with notices := [{ latentNotice with sent := latentNotice.received }] }
def concealment : Concealment := ⟨visibleDefect.id,.yes,.yes,.yes,.yes⟩
def fraud : Review := { noNotice with concealment := some concealment }
def otherFraud : Review := { noNotice with concealment := some { concealment with defectId := "Mangel 2" } }
def knowledgeAlone : Review := { noNotice with concealment := some { concealment with knowinglyWithheldFromUnawareBuyer := .no } }
def latentFraud : Review := { latent with concealment := some concealment }

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem investigation_depends_on_bilateral_business_complete_delivery_and_feasibility :
    prompt.inspectionRequired.established ∧ prompt.inspectedAsRequired.established ∧
    notDelivered.inspectionRequired.established false ∧ incomplete.inspectionRequired.established false ∧
    unilateral.inspectionRequired.established false ∧ noReasonableInspection.inspectionRequired.established false ∧
    badInspection.inspectedAsRequired.established false ∧
    !(scopeOpen.inspectionRequired.established || scopeOpen.inspectionRequired.established false) := by decide

theorem apparent_defect_requires_notice_and_untimeliness_after_window_implies_approval :
    prompt.apparentNoticeRequired.established ∧ prompt.apparentNoticeTimely.established ∧
    noNotice.apparentDefectDeemedApproved.established ∧ tooLate.apparentDefectDeemedApproved.established ∧
    stillWithin.apparentDefectDeemedApproved.established false ∧
    inapplicableByAgreement.apparentDefectDeemedApproved.established false ∧
    wrongLot.apparentNoticeTimely.established false := by decide

theorem latent_defect_has_a_discovery_based_deadline :
    latent.latentException.established ∧ latent.apparentDefectDeemedApproved.established false ∧
    prompt.latentException.established false ∧ latent.latentNoticeRequired.established ∧
    latent.latentDefectDeemedApproved.established ∧ latentLate.latentDefectDeemedApproved.established ∧
    latentUndiscovered.latentNoticeRequired.established false ∧ latentUndiscovered.latentDefectDeemedApproved.established false ∧
    latentPreserved.latentNoticeTimely.established ∧ latentPreserved.latentDefectDeemedApproved.established false := by decide

theorem dispatch_not_receipt_determines_timeliness_but_notice_still_reaches_seller :
    prompt.rightsPreservedByDispatch.established ∧ lost.rightsPreservedByDispatch.established false ∧
    wrongRecipient.rightsPreservedByDispatch.established false ∧ wrongDefect.rightsPreservedByDispatch.established false ∧
    unclear.rightsPreservedByDispatch.established false ∧
    !(pending.apparentDefectDeemedApproved.established || pending.apparentDefectDeemedApproved.established false) := by decide

theorem fraudulent_concealment_blocks_reliance_only_for_that_defect :
    fraud.fraudBarsReliance.established ∧ fraud.apparentDefectDeemedApproved.established false ∧
    latentFraud.latentDefectDeemedApproved.established false ∧
    otherFraud.fraudBarsReliance.established false ∧ otherFraud.apparentDefectDeemedApproved.established ∧
    knowledgeAlone.fraudBarsReliance.established false ∧ knowledgeAlone.apparentDefectDeemedApproved.established := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let check := r.sale.assessment
  ⟨"hgb-defect-notice-" ++ id,details,[
    check.finding inspectSource [inspectSource] "Die Untersuchung ist nach Ablieferung im ordnungsmäßigen Geschäftsgang geboten"
      r.inspectionRequired,
    check.finding "inspection-performed" [inspectSource] "Die gebotene Untersuchung wurde angemessen und unverzüglich vorgenommen"
      r.inspectedAsRequired,
    check.finding noticeSource [noticeSource] "Der durch ordnungsmäßige Untersuchung erkennbare Mangel ist unverzüglich anzuzeigen"
      r.apparentNoticeRequired,
    check.finding apparentApprovalSource [apparentApprovalSource] "Die Ware gilt hinsichtlich des erkennbaren Mangels als genehmigt"
      r.apparentDefectDeemedApproved,
    check.finding latentExceptionSource [latentExceptionSource] "Die Genehmigungsfiktion für erkennbare Mängel greift wegen Nichterkennbarkeit nicht ein"
      r.latentException,
    check.finding latentNoticeSource [latentNoticeSource] "Die Entdeckung des zuvor nicht erkennbaren Mangels löst die Rügeobliegenheit aus"
      r.latentNoticeRequired,
    check.finding latentApprovalSource [latentApprovalSource] "Die Ware gilt hinsichtlich des später entdeckten Mangels als genehmigt"
      r.latentDefectDeemedApproved,
    check.finding dispatchSource [dispatchSource] "Die Rüge wahrt die Rechte wegen rechtzeitiger Absendung und wirksamem Zugang"
      r.rightsPreservedByDispatch,
    check.finding concealmentSource [concealmentSource] "Das arglistige Verschweigen sperrt die Berufung auf § 377 HGB"
      r.fraudBarsReliance],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "later-delivery-of-timely-notice" "Die hinreichend bestimmte Rüge wird fristgerecht abgesandt und erreicht die Verkäuferin nach Fristablauf." prompt,
  row "apparent-no-notice" "Der Mangel war bei ordnungsmäßiger Prüfung erkennbar. Nach Ablauf der Rügefrist fehlt eine Anzeige." noNotice,
  row "lost-notice" "Der rechtzeitig abgesandte Brief erreicht die Verkäuferin nachweislich nicht." lost,
  row "receipt-open" "Die Absendung ist rechtzeitig belegt. Der Zugang der Rüge ist noch offen." pending,
  row "late-notice" "Die bestimmte Rüge wird nach dem maßgeblichen Zeitpunkt abgesandt." tooLate,
  row "vague-notice" "Die Mitteilung enthält keine hinreichend bestimmte Beanstandung für die Verkäuferin." unclear,
  row "wrong-lot" "Die Anzeige betrifft ausschließlich eine andere Lieferung." wrongLot,
  row "wrong-defect" "Die Anzeige betrifft ausschließlich einen anderen Mangel derselben Lieferung." wrongDefect,
  row "wrong-recipient" "Die Anzeige erreicht eine Person ohne Empfangsberechtigung." wrongRecipient,
  row "initial-window-open" "Die Rügefrist für den erkennbaren Mangel läuft noch." stillWithin,
  row "no-delivery" "Die Ware ist noch nicht zur Untersuchung in den Machtbereich des Käufers gelangt." notDelivered,
  row "incomplete-delivery" "Ein zur Untersuchung notwendiger Teil derselben unvollständig abgelieferten Partie fehlt." incomplete,
  row "only-one-merchant" "Der Kauf ist nur für den Käufer Handelsgeschäft." unilateral,
  row "merchant-purpose-open" "Die Geschäftsbezogenheit auf Seiten der Verkäuferin ist ungeklärt." scopeOpen,
  row "inspection-feasibility-open" "Ob eine Untersuchung nach dem ordnungsmäßigen Geschäftsgang tunlich war, ist ungeklärt." reasonableInspectionOpen,
  row "valid-departure" "Eine für gerade diesen Fall wirksame Abrede schließt die gesetzliche Rügeregel aus." inapplicableByAgreement,
  row "inspection-not-feasible" "Die Untersuchung war im ordnungsmäßigen Geschäftsgang nicht tunlich." noReasonableInspection,
  row "improper-inspection" "Die vorgenommene Untersuchung blieb hinter den zumutbaren Maßnahmen zurück." badInspection,
  row "hidden-discovered-no-notice" "Der nicht erkennbare Mangel wird später entdeckt. Seine Rügefrist ist ohne Anzeige abgelaufen." latent,
  row "hidden-not-discovered" "Der nicht erkennbare Mangel ist noch nicht entdeckt." latentUndiscovered,
  row "hidden-timely-notice" "Der Käufer sendet die zutreffende Anzeige rechtzeitig nach der Entdeckung ab." latentPreserved,
  row "hidden-late-notice" "Die Rüge wird erst nach der maßgeblichen Frist ab Entdeckung abgesandt." latentLate,
  row "fraud" "Die Verkäuferin hat den offenbarungspflichtigen Mangel arglistig verschwiegen." fraud,
  row "fraud-other-defect" "Das arglistige Verschweigen betrifft einen anderen Mangel." otherFraud,
  row "knowledge-alone" "Die Verkäuferin kannte den Mangel. Ein arglistiges Verschweigen ist widerlegt." knowledgeAlone,
  row "concealed-hidden-defect" "Die Verkäuferin hat den später entdeckten Mangel arglistig verschwiegen." latentFraud
]

end Examples

def package : BGB.Package :=
  ⟨"defect-notice","Untersuchung, Mängelanzeige und Genehmigungsfiktion nach § 377 HGB",Examples.cases⟩

end GermanLegalLean.HGB.DefectNotice
