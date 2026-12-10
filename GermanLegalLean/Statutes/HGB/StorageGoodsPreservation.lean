import GermanLegalLean.Statutes.HGB.StorageContract

namespace GermanLegalLean.HGB.StorageGoodsPreservation

open BGB.AvoidanceGrounds (Moment Observation)

abbrev accessSource := "hgb.471.1.1.depositor-access-in-business-hours"
abbrev ownWorksSource := "hgb.471.1.2.warehouse-may-maintain-and-must-in-pooling"
abbrev directionsSource := "hgb.471.2.1.notify-and-seek-directions"
abbrev measuresSource := "hgb.471.2.2.appropriate-measures-after-wait"
abbrev saleSource := "hgb.471.2.3.appropriate-sale-and-notice-routing"

inductive AccessPurpose where
  | inspection | takeSample | maintenance | other
  deriving Repr

structure Visit where
  contract : StorageContract.Review
  visitor : String
  purpose : AccessPurpose
  businessHours : Evidence
  worksNecessary : Evidence
  deriving Repr

def Visit.mustBeAllowed (v : Visit) : Guard := .all [
  v.contract.contractScope accessSource,
  .check "Der Besuch betrifft den berechtigten Einlagerer" (v.visitor == v.contract.depositor),
  .fact "Der Besuch findet während der Geschäftsstunden statt" v.businessHours [accessSource],
  match v.purpose with
  | .inspection | .takeSample => .top
  | .maintenance => .fact "Die Handlungen sind zur Erhaltung des Gutes notwendig" v.worksNecessary [accessSource]
  | .other => .bottom]

structure Maintenance where
  contract : StorageContract.Review
  requiredToPreserve : Evidence
  pooledStorage : Evidence
  deriving Repr

def Maintenance.warehouseMayAct (m : Maintenance) : Guard := .all [
  m.contract.contractScope ownWorksSource,
  .fact "Die Arbeiten sind für die Erhaltung des Gutes erforderlich" m.requiredToPreserve [ownWorksSource]]

def Maintenance.warehouseMustAct (m : Maintenance) : Guard := .all [
  m.warehouseMayAct,
  .fact "Das Gut befindet sich in einer Sammellagerung" m.pooledStorage [ownWorksSource]]

inductive ReceiptStatus where
  | notIssued
  | issued (lastKnownHolder : String) (legitimation : Evidence)
  | openStatus
  deriving Repr

structure Deterioration where
  contract : StorageContract.Review
  goodsReceived : Observation
  riskAssessedAt : Observation
  changeOccurred : Evidence
  changeExpected : Evidence
  lossExpected : Evidence
  goodsDamageExpected : Evidence
  warehouseDamageExpected : Evidence
  receiptStatus : ReceiptStatus
  deriving Repr

def observedInOrder (earlier later : Observation) (asOf : Moment)
    (topic source : String) (strict : Bool := false) : Guard := .all [
  later.seen asOf topic [source],
  match earlier.when?, later.when? with
  | some a, some b => .check "Die erforderliche zeitliche Reihenfolge ist gewahrt"
      (a.noLaterThan b && (!strict || !b.noLaterThan a))
  | _, _ => .fact "Die zeitliche Reihenfolge der erforderlichen Tatsachen ist ungeklärt" .unknown [source]]

def Deterioration.triggersAction (r : Deterioration) (source : String) : Guard := .all [
  r.contract.contractScope source,
  r.goodsReceived.seen r.contract.assessment.asOf "Das Gut ist beim Lagerhalter eingegangen" [source],
  observedInOrder r.goodsReceived r.riskAssessedAt r.contract.assessment.asOf
    "Die Veränderung oder die daraus folgende Gefahr ist nach dem Empfang festgestellt" source true,
  .any [.fact "Eine Veränderung ist bereits entstanden" r.changeOccurred [source],
    .fact "Eine Veränderung des Gutes ist zu befürchten" r.changeExpected [source]],
  .any [.fact "Der Verlust des Gutes ist zu erwarten" r.lossExpected [source],
    .fact "Die Beschädigung des Gutes ist zu erwarten" r.goodsDamageExpected [source],
    .fact "Ein Schaden des Lagerhalters ist zu erwarten" r.warehouseDamageExpected [source]]]

def Deterioration.correctRecipient (r : Deterioration) (recipient source : String) : Guard :=
  match r.receiptStatus with
  | .notIssued => .check "Bei fehlendem Lagerschein ist der Einlagerer Adressat" (recipient == r.contract.depositor)
  | .issued holder legitimation => .all [
      .fact "Der zuletzt bekannt gewordene Besitzer ist nach dem Lagerschein legitimiert" legitimation [source],
      .check "Die Mitteilung richtet sich an den zuletzt bekannten legitimierten Besitzer"
        (!holder.isEmpty && recipient == holder)]
  | .openStatus => .fact "Die Ausstellung des Lagerscheins und der richtige Adressat sind ungeklärt" .unknown [source]

structure Directions where
  recipient : String
  soughtAt : Observation
  notifiedOfRisk : Evidence
  withoutCulpableDelay : Evidence
  instructionsRequested : Evidence
  unobtainableWithinAppropriateTime : Evidence
  deriving Repr

def Directions.complies (d : Directions) (r : Deterioration) : Guard := .all [
  r.triggersAction directionsSource,
  r.correctRecipient d.recipient directionsSource,
  observedInOrder r.riskAssessedAt d.soughtAt r.contract.assessment.asOf
    "Mitteilung und Bitte um Weisung sind erfolgt" directionsSource,
  .fact "Die Mitteilung beschreibt die Veränderung oder die Gefahr" d.notifiedOfRisk [directionsSource],
  .fact "Der Lagerhalter benachrichtigt ohne schuldhaftes Zögern" d.withoutCulpableDelay [directionsSource],
  .fact "Der Lagerhalter holt Weisungen des richtigen Adressaten ein" d.instructionsRequested [directionsSource]]

def Directions.mustTakeMeasures (d : Directions) (r : Deterioration) : Guard := .all [
  r.triggersAction measuresSource,
  .fact "Innerhalb angemessener Zeit waren Weisungen des richtigen Adressaten nicht zu erlangen"
    d.unobtainableWithinAppropriateTime [measuresSource]]

def Directions.appropriateMeasuresTaken (d : Directions) (r : Deterioration)
    (acted : Observation) (objectivelyAppropriate : Evidence) : Guard := .all [
  d.mustTakeMeasures r,
  observedInOrder r.riskAssessedAt acted r.contract.assessment.asOf
    "Der Lagerhalter hat Maßnahmen zur Erhaltung des Gutes getroffen" measuresSource,
  .fact "Die konkret getroffenen Maßnahmen waren objektiv angemessen" objectivelyAppropriate [measuresSource]]

inductive SaleMethod where
  | publicAuction (authorizedAuctioneer : Evidence)
  | privateSale (exchangeOrMarketPrice authorizedIntermediary currentPrice : Evidence)
  | other
  deriving Repr

structure SaleMessage where
  recipient : String
  atTime : Observation
  sufficientContent : Evidence
  deriving Repr

structure Sale where
  method : SaleMethod
  saleAt : Observation
  objectivelyAppropriate : Evidence
  warning : SaleMessage
  perishable : Evidence
  dangerInDelay : Evidence
  warningImpracticable : Evidence
  auctionDetails : SaleMessage
  auctionNoticeImpracticable : Evidence
  completion : SaleMessage
  completionNoticeImpracticable : Evidence
  completionPrompt : Evidence
  deriving Repr

def Sale.methodSatisfies373 (s : Sale) : Guard :=
  match s.method with
  | .publicAuction authorized =>
      .fact "Eine zur öffentlichen Versteigerung befugte Person führt die Versteigerung durch" authorized [saleSource]
  | .privateSale marketPrice intermediary currentPrice => .all [
      .fact "Das Lagergut hat einen Börsen- oder Marktpreis" marketPrice [saleSource],
      .fact "Die beauftragte Person ist für den freihändigen Verkauf öffentlich befugt" intermediary [saleSource],
      .fact "Der Verkauf erfolgt zum laufenden Preis" currentPrice [saleSource]]
  | .other => .bottom

def Sale.warnsCorrectly (s : Sale) (r : Deterioration) : Guard := .any [
  .all [r.correctRecipient s.warning.recipient saleSource,
    observedInOrder r.riskAssessedAt s.warning.atTime r.contract.assessment.asOf "Der Verkauf ist angedroht" saleSource,
    observedInOrder s.warning.atTime s.saleAt r.contract.assessment.asOf "Der Verkauf ist der Androhung nachgefolgt" saleSource true,
    .fact "Die Androhung bezeichnet den beabsichtigten Verkauf" s.warning.sufficientContent [saleSource]],
  .all [.fact "Die Ware ist dem Verderb ausgesetzt" s.perishable [saleSource],
    .fact "Mit der Wartezeit wäre Gefahr verbunden" s.dangerInDelay [saleSource]],
  .fact "Die Androhung ist aus anderen Gründen untunlich" s.warningImpracticable [saleSource]]

def Sale.auctionNotified (s : Sale) (r : Deterioration) : Guard :=
  match s.method with
  | .publicAuction _ => .any [
      .all [r.correctRecipient s.auctionDetails.recipient saleSource,
        s.auctionDetails.atTime.seen r.contract.assessment.asOf "Die Versteigerungsinformationen wurden mitgeteilt" [saleSource],
        observedInOrder s.auctionDetails.atTime s.saleAt r.contract.assessment.asOf
          "Die Versteigerung folgt erst nach Mitteilung der Pflichtinformationen" saleSource true,
        .fact "Die Angaben nach § 383 Abs. 3 Nr. 1 bis 3 BGB wurden mitgeteilt" s.auctionDetails.sufficientContent [saleSource]],
      .fact "Die Mitteilung der Versteigerungsinformationen ist untunlich" s.auctionNoticeImpracticable [saleSource]]
  | _ => .top

def Sale.completionNotified (s : Sale) (r : Deterioration) : Guard := .any [
  .all [r.correctRecipient s.completion.recipient saleSource,
    observedInOrder s.saleAt s.completion.atTime r.contract.assessment.asOf
      "Der vollzogene Verkauf wurde mitgeteilt" saleSource,
    .fact "Die Mitteilung bezeichnet den vollzogenen Verkauf" s.completion.sufficientContent [saleSource],
    .fact "Die Verkaufsnachricht erfolgt unverzüglich" s.completionPrompt [saleSource]],
  .fact "Die Mitteilung des vollzogenen Verkaufs ist untunlich" s.completionNoticeImpracticable [saleSource]]

def Sale.entitled (s : Sale) (r : Deterioration) (d : Directions) : Guard := .all [
  d.appropriateMeasuresTaken r s.saleAt s.objectivelyAppropriate,
  s.methodSatisfies373,
  s.warnsCorrectly r,
  s.auctionNotified r]

def Sale.complies (s : Sale) (r : Deterioration) (d : Directions) : Guard := .all [
  s.entitled r d, s.completionNotified r]

end GermanLegalLean.HGB.StorageGoodsPreservation
