import GermanLegalLean.Statutes.HGB.Commission383

namespace GermanLegalLean.HGB.Commission388

open BGB.AvoidanceGrounds (Observation)

abbrev carrierSource := "hgb.388.1.1.safeguard-carrier-claims"
abbrev proofSource := "hgb.388.1.1.preserve-proof-of-condition"
abbrev noticeSource := "hgb.388.1.1.prompt-notice-to-principal"
abbrev damagesSource := "hgb.388.1.1.damages-for-omission"
abbrev saleSource := "hgb.388.2.1.emergency-sale-under-section-373"
abbrev saleNoticeSource := "hgb.388.2.1.emergency-sale-information"

structure Delivery where
  commission : Commission383.Contract
  deliveredGood : String
  delivered : Observation
  sentToCommissionAgent : Evidence
  carrier : String
  defectApparentAtDelivery : Evidence
  rightsAgainstCarrierPreserved : Evidence
  conditionDocumented : Evidence
  principalInformedPromptly : Evidence
  lossFromOmission : Evidence
  deriving Repr

def Delivery.scope (d : Delivery) (source : String) : Guard := .all [
  d.commission.qualifies,
  .check "Das zugesendete Gut gehört zum geprüften Auftrag" (d.deliveredGood == d.commission.subjectId),
  .fact "Das Gut wurde dem Kommissionär zugesendet" d.sentToCommissionAgent [source],
  d.delivered.seen d.commission.assessment.asOf "Das Gut wurde abgeliefert" [source]]

def Delivery.apparentDefect (d : Delivery) (source : String) : Guard := .all [
  d.scope source,
  .fact "Bei der Ablieferung ist eine Beschädigung oder ein Mangel äußerlich erkennbar"
    d.defectApparentAtDelivery [source]]

def Delivery.preservedCarrierRights (d : Delivery) : Guard := .all [
  d.apparentDefect carrierSource,
  .check "Der Frachtführer oder Schiffer ist identifiziert" (!d.carrier.isEmpty),
  .fact "Der Kommissionär hat die konkreten Rechte gegen den Frachtführer oder Schiffer gewahrt"
    d.rightsAgainstCarrierPreserved [carrierSource]]

def Delivery.preservedProof (d : Delivery) : Guard := .all [
  d.apparentDefect proofSource,
  .fact "Der Kommissionär hat den abgelieferten Zustand beweiskräftig festgehalten" d.conditionDocumented [proofSource]]

def Delivery.gavePromptNotice (d : Delivery) : Guard := .all [
  d.apparentDefect noticeSource,
  .fact "Der Kommittent wurde unverzüglich über den Zustand unterrichtet" d.principalInformedPromptly [noticeSource]]

def Delivery.liableForOmission (d : Delivery) : Guard := .all [
  d.apparentDefect damagesSource,
  .any [.deny (d.preservedCarrierRights),.deny (d.preservedProof),.deny (d.gavePromptNotice)],
  .fact "Die Unterlassung hat den geltend gemachten Schaden verursacht" d.lossFromOmission [damagesSource]]

inductive SaleMethod where
  | auction
  | privateSale (marketPrice : Evidence) (publiclyAuthorisedSeller : Evidence) (atRunningPrice : Evidence)
  | other | unresolved
  deriving Repr

structure EmergencySale where
  delivery : Delivery
  atRiskOfSpoilage : Evidence
  laterChangeThreatensDepreciation : Evidence
  noTimeToObtainInstruction : Evidence
  principalDelaysInstructions : Evidence
  method : SaleMethod
  previousWarning : Evidence
  spoilageWithDangerInDelay : Evidence
  warningImpracticable : Evidence
  forPrincipalsAccount : Evidence
  auctionNoticeComplete : Evidence
  auctionNoticeImpracticable : Evidence
  promptSaleReport : Evidence
  saleReportImpracticable : Evidence
  deriving Repr

def EmergencySale.followedSaleProcedure (s : EmergencySale) : Guard := .all [
  match s.method with
  | .auction => .top
  | .privateSale market authorised current =>
      .all [.fact "Das Gut hat einen Börsen- oder Marktpreis" market [saleSource],
        .fact "Die verkaufende Person ist öffentlich ermächtigt" authorised [saleSource],
        .fact "Der freihändige Verkauf erfolgt zum laufenden Preis" current [saleSource]]
  | .other => .bottom
  | .unresolved => .fact "Die Art des Verkaufs steht nicht fest" .unknown [saleSource],
  .any [.fact "Der Verkauf wurde vorher angedroht" s.previousWarning [saleSource],
    .all [.fact "Das Gut ist dem Verderb ausgesetzt" s.atRiskOfSpoilage [saleSource],
      .fact "Bei Verderbsgefahr ist Gefahr im Verzug" s.spoilageWithDangerInDelay [saleSource]],
    .fact "Eine Androhung ist aus anderen Gründen untunlich" s.warningImpracticable [saleSource]],
  .fact "Der Verkauf erfolgt für Rechnung des Kommittenten" s.forPrincipalsAccount [saleSource]]

def EmergencySale.allowed (s : EmergencySale) : Guard := .all [
  s.delivery.scope saleSource,
  .any [.fact "Das Gut ist dem Verderb ausgesetzt" s.atRiskOfSpoilage [saleSource],
    .fact "Spätere Veränderungen lassen eine Entwertung befürchten" s.laterChangeThreatensDepreciation [saleSource]],
  .any [.fact "Es bleibt keine Zeit für eine Verfügung des Kommittenten" s.noTimeToObtainInstruction [saleSource],
    .fact "Der Kommittent ist mit der Verfügung säumig" s.principalDelaysInstructions [saleSource]],
  s.followedSaleProcedure]

def EmergencySale.noticeCompliant (s : EmergencySale) : Guard := .all [
  s.allowed,
  match s.method with
  | .auction => .any [
      .fact "Der Kommittent erhält vorher die gesetzlichen Angaben zur öffentlichen Versteigerung"
        s.auctionNoticeComplete [saleNoticeSource],
      .fact "Die vorherige Mitteilung wäre untunlich" s.auctionNoticeImpracticable [saleNoticeSource]]
  | .privateSale .. => .top
  | .other => .bottom
  | .unresolved => .fact "Die Art des Verkaufs steht nicht fest" .unknown [saleNoticeSource],
  .any [.fact "Der vollzogene Verkauf wurde dem Kommittenten unverzüglich mitgeteilt"
      s.promptSaleReport [saleNoticeSource],
    .fact "Die nachträgliche Mitteilung wäre untunlich" s.saleReportImpracticable [saleNoticeSource]]]

end GermanLegalLean.HGB.Commission388
