import GermanLegalLean.Statutes.HGB.CommercialSale

namespace GermanLegalLean.HGB.DefectNotice

open BGB.AvoidanceGrounds (Moment Observation)

abbrev inspectSource := "hgb.377.1.1.prompt-inspection-after-delivery"
abbrev noticeSource := "hgb.377.1.1.prompt-notice-of-apparent-defect"
abbrev apparentApprovalSource := "hgb.377.2.1.deemed-approval-for-apparent-defect"
abbrev latentExceptionSource := "hgb.377.2.1.no-approval-for-undetectable-defect"
abbrev latentNoticeSource := "hgb.377.3.1.prompt-notice-after-discovery"
abbrev latentApprovalSource := "hgb.377.3.1.deemed-approval-for-latent-defect"
abbrev dispatchSource := "hgb.377.4.1.timely-dispatch-preserves-rights"
abbrev concealmentSource := "hgb.377.5.1.fraudulent-concealment-bars-reliance"

structure Delivery where
  saleId : String
  lotId : String
  happened : Observation
  inBuyersControlForInspection : Evidence
  completeDeliveryOfLot : Evidence
  deriving Repr

structure Inspection where
  lotId : String
  finished : Observation
  appropriateForGoods : Evidence
  deriving Repr

structure Defect where
  id : String
  lotId : String
  legallyRelevant : Evidence
  detectableByProperInspection : Evidence
  known : Observation
  deriving Repr

structure Notice where
  saleId : String
  lotId : String
  defectId : String
  sent : Observation
  received : Observation
  attributableToBuyer : Evidence
  reachesSellerOrRepresentative : Evidence
  sufficientlySpecific : Evidence
  suitableTransmission : Evidence
  deriving Repr

structure Concealment where
  defectId : String
  attributableToSeller : Evidence
  disclosureRequired : Evidence
  sellerAwareOfDefectOrAcceptedPossibility : Evidence
  knowinglyWithheldFromUnawareBuyer : Evidence
  deriving Repr

structure Review where
  sale : CommercialSale.Review
  delivery : Delivery
  defect : Defect
  statutoryRulesApply : Evidence
  inspectionReasonablyFeasible : Evidence
  inspectionDeadline : Observation
  apparentNoticeDeadline : Observation
  latentNoticeDeadline : Observation
  inspection : Option Inspection
  notices : List Notice
  concealment : Option Concealment
  deriving Repr

def Review.applies (r : Review) (source : String) : Guard := .all [
  r.sale.bilateral source,
  .fact "Die gesetzliche Untersuchungs- und Rügeobliegenheit gilt für den Fall"
    r.statutoryRulesApply [source]]

def Review.deliveryEstablished (r : Review) (source : String) : Guard := .all [
  r.applies source,
  .check "Die Ablieferung betrifft die bezeichnete Lieferung aus diesem Vertrag"
    (r.delivery.saleId == r.sale.id && !r.delivery.lotId.isEmpty),
  r.delivery.happened.seen r.sale.assessment.asOf "Die Lieferung wurde abgeliefert" [source],
  .fact "Die Lieferung gelangte zur möglichen Untersuchung in den Machtbereich des Käufers"
    r.delivery.inBuyersControlForInspection [source],
  .fact "Die selbständig zu beurteilende Lieferung wurde vollständig abgeliefert"
    r.delivery.completeDeliveryOfLot [source]]

def ordered (first later : Observation) (source : String) : Guard :=
  match first.when?, later.when? with
  | some start, some finish => .check "Die für die Beurteilung erforderliche zeitliche Reihenfolge ist gewahrt"
      (start.noLaterThan finish)
  | _, _ => .fact "Die maßgebliche zeitliche Reihenfolge ist ungeklärt" .unknown [source]

def Review.inspectionRequired (r : Review) : Guard := .all [
  r.deliveryEstablished inspectSource,
  .fact "Eine Untersuchung ist nach ordnungsmäßigem Geschäftsgang tunlich"
    r.inspectionReasonablyFeasible [inspectSource]]

def Review.inspectedAsRequired (r : Review) : Guard :=
  match r.inspection with
  | none => .bottom
  | some i => .all [
    r.inspectionRequired,
    .check "Die Untersuchung erfasste diese Lieferung" (i.lotId == r.delivery.lotId),
    i.finished.seen r.sale.assessment.asOf "Die Untersuchung wurde abgeschlossen" [inspectSource],
    ordered r.delivery.happened i.finished inspectSource,
    ordered i.finished r.inspectionDeadline inspectSource,
    .fact "Art und Umfang der Untersuchung genügen im ordnungsmäßigen Geschäftsgang"
      i.appropriateForGoods [inspectSource]]

def Review.defectInScope (r : Review) (source : String) : Guard := .all [
  r.deliveryEstablished source,
  .check "Der bezeichnete Mangel betrifft genau diese Lieferung"
    (!r.defect.id.isEmpty && r.defect.lotId == r.delivery.lotId),
  .fact "Die Beanstandung betrifft einen im konkreten Kauf rechtserheblichen Mangel"
    r.defect.legallyRelevant [source]]

def Review.detectable (r : Review) (source : String) : Guard := .all [
  .fact "Die maßgebliche Untersuchung ist nach ordnungsmäßigem Geschäftsgang tunlich"
    r.inspectionReasonablyFeasible [source],
  .fact "Der Mangel war bei einer solchen Untersuchung erkennbar"
    r.defect.detectableByProperInspection [source]]

def Review.discoveryEstablished (r : Review) (source : String) : Guard := .all [
  r.defect.known.seen r.sale.assessment.asOf "Der Käufer hat den Mangel erkannt" [source],
  ordered r.delivery.happened r.defect.known source]

def Review.apparentNoticeRequired (r : Review) : Guard := .all [
  r.defectInScope noticeSource,
  r.detectable noticeSource]

def Review.latentException (r : Review) : Guard := .all [
  r.defectInScope latentExceptionSource,
  .deny (r.detectable latentExceptionSource)]

def Review.latentNoticeRequired (r : Review) : Guard := .all [
  r.latentException, r.discoveryEstablished latentNoticeSource]

def Notice.validlyDispatched (n : Notice) (r : Review) : Guard := .all [
  .check "Die Anzeige bezeichnet diesen Kauf, diese Lieferung und diesen Mangel"
    (n.saleId == r.sale.id && n.lotId == r.delivery.lotId && n.defectId == r.defect.id),
  n.sent.seen r.sale.assessment.asOf "Die Mängelanzeige wurde abgesandt oder unmittelbar erklärt" [dispatchSource],
  .fact "Die Anzeige stammt vom Käufer oder wird ihm zugerechnet" n.attributableToBuyer [dispatchSource],
  .fact "Die Anzeige bezeichnet die Beanstandung hinreichend bestimmt" n.sufficientlySpecific [dispatchSource],
  .fact "Der Übermittlungsweg eignet sich für die Anzeige gegenüber dem Verkäufer"
    n.suitableTransmission [dispatchSource]]

def Notice.receiptEstablished (n : Notice) (r : Review) : Guard :=
  match n.received.when? with
  | some time =>
    if time.noLaterThan r.sale.assessment.asOf then
      n.received.seen r.sale.assessment.asOf "Die Anzeige ging dem Verkäufer oder Empfangsberechtigten zu"
        [dispatchSource]
    else .fact "Der Zugang der abgesandten Anzeige steht zum Prüfzeitpunkt noch aus" .unknown [dispatchSource]
  | none => n.received.seen r.sale.assessment.asOf "Die Anzeige ging dem Verkäufer oder Empfangsberechtigten zu"
      [dispatchSource]

def Notice.timelyEffective (n : Notice) (r : Review) (opening closing : Observation) : Guard := .all [
  n.validlyDispatched r, ordered opening n.sent dispatchSource, ordered n.sent closing dispatchSource,
  n.receiptEstablished r,
  .fact "Die Anzeige ist dem Verkäufer oder seinem Empfangsberechtigten zugegangen"
    n.reachesSellerOrRepresentative [dispatchSource],
  ordered n.sent n.received dispatchSource]

def Review.noticeWithin (r : Review) (opening closing : Observation) : Guard :=
  .any (r.notices.map fun notice => notice.timelyEffective r opening closing)

def Review.deadlinePassed (r : Review) (deadline : Observation) (source : String) : Guard :=
  match deadline.when? with
  | some time => .check "Der letzte für die Absendung zulässige Zeitpunkt ist abgelaufen"
      (!r.sale.assessment.asOf.noLaterThan time)
  | none => .fact "Der Ablauf der maßgeblichen Rügefrist ist ungeklärt" .unknown [source]

def Review.fraudBarsReliance (r : Review) : Guard := .all [
  r.defectInScope concealmentSource,
  match r.concealment with
  | none => .bottom
  | some fraud => .all [
    .check "Das Verschweigen bezieht sich auf genau diesen Mangel" (fraud.defectId == r.defect.id),
    .fact "Das Verschweigen ist dem Verkäufer zuzurechnen" fraud.attributableToSeller [concealmentSource],
    .fact "Der Mangel war gegenüber dem Käufer offenbarungspflichtig" fraud.disclosureRequired [concealmentSource],
    .fact "Der Verkäufer kannte den Mangel oder hielt ihn für möglich und nahm ihn billigend in Kauf"
      fraud.sellerAwareOfDefectOrAcceptedPossibility [concealmentSource],
    .fact "Der Verkäufer verschwieg den Mangel arglistig gegenüber dem Käufer"
      fraud.knowinglyWithheldFromUnawareBuyer [concealmentSource]]]

def Review.apparentNoticeTimely (r : Review) : Guard := .all [
  r.apparentNoticeRequired,
  r.noticeWithin r.delivery.happened r.apparentNoticeDeadline]

def Review.latentNoticeTimely (r : Review) : Guard := .all [
  r.latentNoticeRequired,
  r.noticeWithin r.defect.known r.latentNoticeDeadline]

def Review.rightsPreservedByDispatch (r : Review) : Guard :=
  .any [r.apparentNoticeTimely, r.latentNoticeTimely]

def Review.apparentDefectDeemedApproved (r : Review) : Guard := .all [
  r.defectInScope apparentApprovalSource,
  r.detectable apparentApprovalSource,
  r.deadlinePassed r.apparentNoticeDeadline apparentApprovalSource,
  .deny r.apparentNoticeTimely, .deny r.fraudBarsReliance]

def Review.latentDefectDeemedApproved (r : Review) : Guard := .all [
  r.latentNoticeRequired,
  r.deadlinePassed r.latentNoticeDeadline latentApprovalSource,
  .deny r.latentNoticeTimely, .deny r.fraudBarsReliance]

end GermanLegalLean.HGB.DefectNotice
