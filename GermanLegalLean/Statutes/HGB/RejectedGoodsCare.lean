import GermanLegalLean.Statutes.HGB.SelfHelpSale

namespace GermanLegalLean.HGB.RejectedGoodsCare

open BGB.AvoidanceGrounds (Moment Observation)

abbrev careSource := "hgb.379.1.1.temporary-safekeeping-by-buyer"
abbrev emergencySource := "hgb.379.2.1.emergency-sale-by-buyer"

structure Review where
  trade : CommercialSale.Review
  item : String
  dispatchPlace : Option String
  destinationPlace : Option String
  dispatchedToBuyerAt : Observation
  objectedAt : Observation
  objectionCoversThisShipment : Evidence
  buyerCustody : Evidence
  refusalUnjustified : Evidence
  safekeepingPossibleAndReasonable : Evidence
  sellerHadReasonableOpportunity : Evidence
  goodsKeptSafe : Evidence
  deriving Repr

private def distinctPlaces (r : Review) : Guard :=
  match r.dispatchPlace, r.destinationPlace with
  | some dispatch, some destination =>
    .check "Die Ware wurde von einem anderen Ort an den Käufer übersandt"
      (!dispatch.isEmpty && !destination.isEmpty && dispatch != destination)
  | _, _ => .fact "Herkunfts- oder Bestimmungsort der Sendung ist ungeklärt" .unknown [careSource]

def Review.shipmentObjectedAt (r : Review) (atTime : Moment) : Guard := .all [
  r.trade.bilateral careSource,
  .check "Die betroffene Ware ist bezeichnet und der Zeitpunkt liegt bis zum Stichtag"
    (!r.item.isEmpty && atTime.noLaterThan r.trade.assessment.asOf),
  distinctPlaces r,
  r.dispatchedToBuyerAt.seen atTime "Übersendung dieser Ware an den Käufer" [careSource],
  r.objectedAt.seen atTime "Beanstandung der Ware durch den Käufer" [careSource],
  .fact "Die Beanstandung bezieht sich auf die bezeichnete Sendung" r.objectionCoversThisShipment [careSource],
  match r.dispatchedToBuyerAt.when?, r.objectedAt.when? with
  | some dispatch, some complaint => .check "Die Beanstandung liegt nach oder bei der Übersendung"
      (dispatch.noLaterThan complaint)
  | _, _ => .top]

def Review.safekeepingDutyAt (r : Review) (atTime : Moment) : Guard := .all [
  r.shipmentObjectedAt atTime,
  .any [
    .fact "Der Käufer hat Gewahrsam an der beanstandeten Ware" r.buyerCustody [careSource],
    .fact "Der Käufer hat die Entgegennahme der Ware ohne Rechtfertigung verweigert"
      r.refusalUnjustified [careSource]],
  .fact "Die Sicherung der Ware ist dem Käufer möglich und zumutbar"
    r.safekeepingPossibleAndReasonable [careSource],
  .deny (.fact "Der Verkäufer hatte hinreichend Gelegenheit, sich selbst um die Ware zu kümmern"
    r.sellerHadReasonableOpportunity [careSource])]

def Review.safekeepingDuty (r : Review) : Guard :=
  r.safekeepingDutyAt r.trade.assessment.asOf

def Review.safekeepingFulfilled (r : Review) : Guard := .all [
  r.safekeepingDuty,
  .fact "Der Käufer hat die Ware während der Aufbewahrungspflicht ausreichend gesichert" r.goodsKeptSafe [careSource]]

structure EmergencySale where
  tradeId : String
  item : String
  disposingParty : String
  procedure : SelfHelpSale.Procedure
  completed : Evidence
  priorOmissionCausedDamage : Evidence
  completionOmissionCausedDamage : Evidence
  completionNoticeOverdue : Evidence
  deriving Repr

def EmergencySale.emergencyEntitlement (s : EmergencySale) (r : Review) : Guard := .all [
  r.safekeepingDutyAt s.procedure.saleAt,
  .check "Der handelnde Käufer verkauft die beanstandete Ware aus demselben Kauf"
    (s.tradeId == r.trade.id && s.item == r.item && s.disposingParty == r.trade.buyer),
  .fact "Die beanstandete Ware ist dem Verderb ausgesetzt" s.procedure.perishable [emergencySource],
  .fact "Der Aufschub des Notverkaufs ist mit Gefahr verbunden" s.procedure.dangerInDelay [emergencySource]]

def EmergencySale.permitted (s : EmergencySale) (r : Review) : Guard :=
  .all [s.emergencyEntitlement r, s.procedure.permitted]

def EmergencySale.sellersAccount (s : EmergencySale) (r : Review) : Guard := .all [
  s.permitted r,
  .fact "Der Notverkauf wurde vollzogen" s.completed [emergencySource, SelfHelpSale.accountSource]]

def EmergencySale.partiesMayBid (s : EmergencySale) (r : Review) : Guard :=
  .all [s.permitted r, s.procedure.method.mayBid]

def EmergencySale.auctionInformationRequired (s : EmergencySale) (r : Review) : Guard := .all [
  s.emergencyEntitlement r, s.procedure.auctionNoticeDuty, .deny s.procedure.priorNoticeExcused]

def EmergencySale.completionInformationRequired (s : EmergencySale) (r : Review) : Guard := .all [
  s.emergencyEntitlement r, s.procedure.completionNoticeDuty, .deny s.procedure.completionNoticeExcused,
  .fact "Der Käufer hat die Ware verkauft" s.completed [emergencySource, SelfHelpSale.completionNoticeSource]]

def EmergencySale.damagesFromNoticeOmission (s : EmergencySale) (r : Review) : Guard := .any [
  .all [s.auctionInformationRequired r, .deny s.procedure.priorNoticeGiven,
    .fact "Der Käufer hat die Ware verkauft" s.completed [emergencySource, SelfHelpSale.damageSource],
    .fact "Die fehlende Information vor der Versteigerung hat diesen Schaden verursacht"
      s.priorOmissionCausedDamage [emergencySource, SelfHelpSale.damageSource]],
  .all [s.completionInformationRequired r,
    .deny (s.procedure.completionNoticeGiven r.trade.assessment),
    .fact "Die Zeit zur unverzüglichen Nachricht an den Verkäufer ist verstrichen"
      s.completionNoticeOverdue [emergencySource, SelfHelpSale.damageSource],
    .fact "Die fehlende Nachricht vom Verkauf hat diesen Schaden verursacht"
      s.completionOmissionCausedDamage [emergencySource, SelfHelpSale.damageSource]]]

end GermanLegalLean.HGB.RejectedGoodsCare
