import GermanLegalLean.Statutes.HGB.BrokerClosingNote

namespace GermanLegalLean.HGB.BrokerSamples

open BGB.AvoidanceGrounds (Moment Observation)

abbrev custodySource := "hgb.96.1.custody-of-entrusted-sample-until-settlement"
abbrev markingSource := "hgb.96.2.identifying-mark-on-sample"

structure Receipt where
  sampleId : String
  saleId : String
  recipient : String
  handedOver : Observation
  deriving Repr

structure Acceptance where
  saleId : String
  receivedByBuyer : Observation
  objectionToQuality : Evidence
  deriving Repr

structure Settlement where
  saleId : String
  settled : Observation
  derivesFromOtherResolution : Evidence
  deriving Repr

structure Mark where
  sampleId : String
  sign : String
  identifiesThisSample : Evidence
  applied : Observation
  deriving Repr

structure Review where
  status : BrokerStatus.Review
  saleId : String
  soldByItsIntermediation : Observation
  soldBySample : Evidence
  sampleId : String
  receipt : Receipt
  dispensation : BrokerClosingNote.Dispensation
  acceptance : Acceptance
  otherSettlement : Settlement
  sampleInCustody : Evidence
  mark : Option Mark
  deriving Repr

def Review.entrustedSample (r : Review) : Guard := .all [
  r.status.hasBrokerStatus,
  match r.status.object with | .goods => .top | _ => .bottom,
  .fact "Die Ware wurde durch Vermittlung dieses Maklers nach der bezeichneten Probe verkauft"
    r.soldBySample [custodySource],
  r.soldByItsIntermediation.seen r.status.assessment.asOf "Der vermittelte Verkauf ist abgeschlossen" [custodySource],
  .check "Die Übergabe betrifft diesen Verkauf, die konkrete Probe und den Makler als Empfänger"
    (!r.saleId.isEmpty && !r.sampleId.isEmpty && r.receipt.saleId == r.saleId &&
      r.receipt.sampleId == r.sampleId && r.receipt.recipient == r.status.assessment.subject),
  r.receipt.handedOver.seen r.status.assessment.asOf "Die Probe wurde dem Makler übergeben" [custodySource],
  .deny (r.dispensation.applies custodySource)]

def Review.acceptedWithoutQualityObjection (r : Review) : Guard := .all [
  .check "Die Annahme der Ware gehört zum konkreten Verkauf" (r.acceptance.saleId == r.saleId),
  BrokerClosingNote.afterEvent r.soldByItsIntermediation r.acceptance.receivedByBuyer r.status.assessment.asOf custodySource,
  .deny (.fact "Bei Annahme erhebt der Käufer eine Einwendung gegen die Beschaffenheit der Ware"
    r.acceptance.objectionToQuality [custodySource])]

def Review.otherwiseSettled (r : Review) : Guard := .all [
  .check "Die anderweitige Erledigung gehört zum konkreten Verkauf" (r.otherSettlement.saleId == r.saleId),
  BrokerClosingNote.afterEvent r.soldByItsIntermediation r.otherSettlement.settled r.status.assessment.asOf custodySource,
  .fact "Das Geschäft hat sich auf andere Weise erledigt" r.otherSettlement.derivesFromOtherResolution [custodySource]]

def Review.custodyDue (r : Review) : Guard := .all [
  r.entrustedSample,
  .deny (.any [r.acceptedWithoutQualityObjection, r.otherwiseSettled])]

def Review.custodyAtReview (r : Review) : Guard := .all [
  r.custodyDue,
  .fact "Der Makler bewahrt die übergebene Probe noch auf" r.sampleInCustody [custodySource]]

def Review.identifiablyMarked (r : Review) : Guard :=
  match r.mark with
  | none => .bottom
  | some m => .all [
    r.custodyDue,
    .check "Ein Zeichen ist an der bezeichneten Probe angebracht" (m.sampleId == r.sampleId && !m.sign.isEmpty),
    m.applied.seen r.status.assessment.asOf "Die Probe trägt das Zeichen im Prüfzeitpunkt" [markingSource],
    .fact "Das Zeichen macht die Probe für diesen Verkauf kenntlich" m.identifiesThisSample [markingSource]]

end GermanLegalLean.HGB.BrokerSamples
