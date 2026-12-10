import GermanLegalLean.Statutes.BGB.ConsumerWithdrawalBasics
import GermanLegalLean.Statutes.BGB.ConstructionWithdrawalClock
import GermanLegalLean.Statutes.BGB.DigitalProductScope

namespace GermanLegalLean.BGB.ConsumerWithdrawalRestitution

open ConsumerWithdrawalBasics (Notice RightBasis Deadline Returner PerformanceReceipt ReturnDeadline)
open ConstructionWithdrawalClock (EndTreatment)
open AvoidanceGrounds (Moment)
open PerformanceBreach (Occurrence Record)
open Obligations (Datum)
open WorkContracts (fact gap)

abbrev timeSource := "bgb.357.1.1.return-within-fourteen-days"
abbrev deliverySource := "bgb.357.2.1.refund-original-delivery-payments"
abbrev upgradeSource := "bgb.357.2.2.extra-delivery-costs-excluded"
abbrev methodSource := "bgb.357.3.1.repayment-uses-the-original-means"
abbrev alternativeSource := "bgb.357.3.2.express-costless-alternative"
abbrev withholdSource := "bgb.357.4.1.retain-until-goods-or-dispatch-proof"
abbrev withholdCollectionSource := "bgb.357.4.2.collection-offer-excludes-withholding"
abbrev returnCostSource := "bgb.357.5.1.consumer-return-costs-after-disclosure"
abbrev traderCostSource := "bgb.357.5.2.trader-assumption-excludes-consumer-burden"
abbrev offerSource := "bgb.357.6.1.collection-offer-excludes-return-dispatch-duty"
abbrev houseSource := "bgb.357.7.1.collect-non-postable-goods-delivered-at-home-on-conclusion"
abbrev digitalSource := "bgb.357.8.1.corresponding-digital-use-and-content-rules"

structure Review where
  sales : ConsumerContractScope.Facts
  withdrawal : ConsumerWithdrawalBasics.Context
  right : RightBasis
  notice : Notice
  deadline : Deadline
  specialRestitutionLawApplies : Evidence := .unknown
  deriving Repr

def Review.scope (r : Review) (source : String) : Guard :=
  let s := r.sales.contract
  let x := r.withdrawal.contract
  .all [.check "Vertriebsakte, Vertrag und Verbraucherwiderruf sind für dieselben Parteien und Zeitpunkte verbunden"
      (s.id == x.id && s.customer == x.customer && s.business == x.business &&
        s.atTime == x.atTime && r.sales.asOf == r.withdrawal.asOf),
    r.sales.base,.any [r.sales.offPremises,r.sales.distance],.deny r.sales.financeKind.guard,
    fact source "Die jeweilige Fassung der Rückgewährvorschrift ist für diesen Widerruf anwendbar"
      r.specialRestitutionLawApplies,
    r.notice.relief r.withdrawal r.right r.deadline]

structure ReturnClock where
  side : Returner
  calendarStart : Moment
  endTreatment : EndTreatment
  deriving Repr

def ReturnClock.limit (t : ReturnClock) (r : Review) (item : PerformanceReceipt) : Guard × Option Deadlines.Date :=
  let statutory := ReturnDeadline.mk r.withdrawal.contract.id t.side "§ 357 Absatz 1 BGB" .yes none none .unknown
  let (anchor,legal) := statutory.starts r.withdrawal r.notice r.right r.deadline
  let checked := Guard.all [r.scope timeSource,anchor,
    item.returnWithoutUndueDelay r.withdrawal t.side r.notice r.right r.deadline,
    match legal,t.calendarStart.tick? with
    | some relevant,some reported =>
      if relevant == reported then .top else
        fact timeSource "Empfang oder Abgabe des Widerrufs und daraus abgeleiteter Rückgewährkalender widersprechen sich" .disputed
    | _,_ => gap timeSource "Maßgeblicher Fristbeginn und zugeordneter Kalendertag der Partei"]
  match Deadlines.periodEnd t.calendarStart.day .event (.days 14) with
  | .ok regular =>
    let (legalEnd,last) := t.endTreatment.last regular timeSource
    let bound := Guard.all [checked,legalEnd]
    (bound,if bound.established then last else none)
  | .error _ => (.all [checked,gap timeSource "Kalendarisches Ende nach vierzehn Tagen"],none)

structure OriginalDeliveryCosts where
  payment : PerformanceReceipt
  attributableToThisOutboundDelivery : Evidence := .unknown
  paidCents : Datum Nat := .unknown
  deriving Repr

def OriginalDeliveryCosts.repayable (p : OriginalDeliveryCosts) (r : Review) : Guard := .all [
  r.scope deliverySource,p.payment.returnWithoutUndueDelay r.withdrawal .business r.notice r.right r.deadline,
  fact deliverySource "Die Zahlung betraf die ursprüngliche Lieferung aus diesem Vertrag" p.attributableToThisOutboundDelivery]

structure DeliveryUpgrade where
  sameCharge : String
  alternative : String
  standard : String
  offeredStandardCents : Datum Nat := .unknown
  consumerChoseThisAlternative : Evidence := .unknown
  standardWasCheapestOffered : Evidence := .unknown
  deriving Repr

def DeliveryUpgrade.comparable (u : DeliveryUpgrade) (p : OriginalDeliveryCosts) (r : Review) : Guard :=
  .all [p.repayable r,
    .check "Gewählte Lieferart und günstigste angebotene Standardlieferung gehören zur selben Zahlungsposition"
      (u.sameCharge == p.payment.item && !u.alternative.isEmpty && !u.standard.isEmpty && u.alternative != u.standard),
    fact upgradeSource "Verbraucher hat tatsächlich die bezeichnete andere Lieferart gewählt" u.consumerChoseThisAlternative,
    fact upgradeSource "Die Standardlieferung war die günstigste vom Unternehmer angebotene Art" u.standardWasCheapestOffered]

def DeliveryUpgrade.excess (u : DeliveryUpgrade) (p : OriginalDeliveryCosts) (r : Review) : Guard × Option Nat :=
  let checked := Guard.all [u.comparable p r,
    p.paidCents.checked "Für die gewählte Lieferung gezahlte Cent" [deliverySource] (fun actual =>
      u.offeredStandardCents.checked "Centbetrag der günstigsten angebotenen Standardlieferung" [upgradeSource]
        (fun standard => .check "Die Wahl verursachte einen zusätzlichen Lieferbetrag" (standard < actual)))]
  let difference := do
    let paid ← p.paidCents.value?
    let standard ← u.offeredStandardCents.value?
    return paid - standard
  (checked,if checked.established then difference else none)

inductive UpgradeHistory where
  | noAdditionalCosts (confirmed : Evidence)
  | separatelyKnown (choice : DeliveryUpgrade)
  | unknown | disputed
  deriving Repr

def OriginalDeliveryCosts.refundAmount (p : OriginalDeliveryCosts) (r : Review) (entry : UpgradeHistory) : Guard × Option Nat :=
  let (scope, amount) := match entry with
    | .noAdditionalCosts confirmed =>
      (fact deliverySource "Akte schließt zusätzliche Kosten aufgrund einer Wahl gegenüber der Standardlieferung aus" confirmed,
        p.paidCents.value?)
    | .separatelyKnown u =>
      (.all [u.comparable p r,u.offeredStandardCents.checked "Belegter Preis der günstigsten Standardlieferung" [upgradeSource] (fun _ => .top)],
        min <$> p.paidCents.value? <*> u.offeredStandardCents.value?)
    | .unknown => (gap upgradeSource "Wahl und Betrag möglicher zusätzlicher Lieferkosten",none)
    | .disputed => (fact upgradeSource "Zusätzliche Lieferkosten der alternativen Wahl sind streitig" .disputed,none)
  let checked := Guard.all [p.repayable r,scope,
    p.paidCents.checked "Gezahlter Lieferkostenbetrag" [deliverySource] (fun paid => .check "Ein positiver Betrag ging ein" (0 < paid))]
  (checked,if checked.established then amount else none)

structure RefundMethod where
  receivedPayment : PerformanceReceipt
  usedInitially : Datum String := .unknown
  usedForRefund : Datum String := .unknown
  agreedForRefund : Datum String := .unknown
  separateAgreement : Evidence := .unknown
  noConsumerCostFromAgreedMethod : Evidence := .unknown
  agreedAt : Option Occurrence := none
  refundAt : Option Occurrence := none
  agreementAlreadyEffectiveAtSharedMark : Evidence := .unknown
  originalPaymentBeforeRefundAtSharedMark : Evidence := .unknown
  deriving Repr

private def RefundMethod.agreedInTime (m : RefundMethod) (r : Review) : Guard :=
  match m.agreedAt,m.refundAt with
  | some agreement,some repayment =>
    let bound := Guard.all [
      .check "Vereinbarung und tatsächliche Rückzahlung sind konkret bezeichnet"
        (!agreement.name.isEmpty && !repayment.name.isEmpty),
      agreement.observed r.withdrawal.asOf "Ausdrückliche Zahlungsmittelvereinbarung" [alternativeSource],
      repayment.observed r.withdrawal.asOf "Durchgeführte Rückzahlung mit dem angegebenen Mittel" [methodSource]]
    if !bound.established then bound
    else .all [bound,
      if agreement.name == repayment.name && agreement.atTime != repayment.atTime then
        fact alternativeSource "Vereinbarungs- und Zahlungsvorgang teilen dieselbe Kennung trotz widersprechender Daten" .disputed
      else if agreement.atTime == repayment.atTime then
        fact alternativeSource "Vereinbarung ist bei gleicher Zeitmarke tatsächlich spätestens bei Rückzahlung wirksam"
          m.agreementAlreadyEffectiveAtSharedMark
      else .check "Ausdrückliche Vereinbarung für das andere Mittel bestand bereits bei der Rückzahlung"
        (agreement.atTime < repayment.atTime)]
  | _,_ => gap alternativeSource "Rechtlich erhebliche Reihenfolge von Vereinbarung und Rückzahlung"

def RefundMethod.exception (m : RefundMethod) (r : Review) : Guard := .all [
  r.scope alternativeSource,m.receivedPayment.bound r.withdrawal .business,
  fact alternativeSource "Die Beteiligten vereinbarten für diese Rückzahlung ausdrücklich das andere Mittel" m.separateAgreement,
  fact alternativeSource "Durch den Wechsel entstehen dem Verbraucher keine Kosten" m.noConsumerCostFromAgreedMethod,
  m.agreedInTime r]

def RefundMethod.sameRequired (m : RefundMethod) (r : Review) : Guard := .all [
  r.scope methodSource,m.receivedPayment.bound r.withdrawal .business,.deny (m.exception r)]

private def RefundMethod.paymentReversed (m : RefundMethod) (r : Review) : Guard :=
  match m.refundAt with
  | none => gap methodSource "Konkret ausgeführte Rückzahlung ist nachgewiesen"
  | some repayment =>
    let original := m.receivedPayment.arrival
    let actual := Guard.all [.check "Rückzahlung ist als Vorgang bezeichnet" !repayment.name.isEmpty,
      repayment.observed r.withdrawal.asOf "Konkret bewirkte Rückzahlung" [methodSource]]
    if !actual.established || original.established != .yes then actual
    else .all [actual,
      if original.name == repayment.name && original.atTime != repayment.atTime then
        fact methodSource "Ursprüngliche Zahlung und Rückzahlung teilen dieselbe Kennung trotz verschiedener Zeitpunkte"
          .disputed
      else if original.atTime == repayment.atTime then
        fact methodSource "Ursprüngliche Zahlung ging bei gleicher Zeitmarke noch vor der Rückzahlung ein"
          m.originalPaymentBeforeRefundAtSharedMark
      else .check "Die bezeichnete Rückzahlung folgt auf die ursprüngliche Zahlung" (original.atTime < repayment.atTime)]

def RefundMethod.complies (m : RefundMethod) (r : Review) : Guard := .all [
  r.scope methodSource,m.receivedPayment.bound r.withdrawal .business,
  m.paymentReversed r,
  m.usedForRefund.checked "Für diese Rückzahlung benutztes Zahlungsmittel" [methodSource] (fun returned => .any [
    .all [m.exception r,m.agreedForRefund.checked "Ausdrücklich vereinbartes Rückzahlungsmittel" [alternativeSource] (fun agreed =>
      .check "Der Unternehmer verwendete das konkret vereinbarte Mittel" (!agreed.isEmpty && agreed == returned))],
    m.usedInitially.checked "Für diese Zahlung benutztes Zahlungsmittel" [methodSource] (fun original =>
      .check "Dasselbe Zahlungsmittel wurde für Zahlung und Rückzahlung verwendet" (!original.isEmpty && original == returned))])]

structure CollectionOffer where
  contract : String
  item : String
  business : String
  offered : Occurrence
  proposalStillAppliesToThisReturn : Evidence := .unknown
  deriving Repr

def CollectionOffer.qualifies (o : CollectionOffer) (p : PerformanceReceipt) (r : Review) (source : String) : Guard := .all [
  .check "Anbieter, Vertragskennung und Ware stimmen mit dem zugeordneten Abholangebot überein"
    (o.contract == r.withdrawal.contract.id && o.item == p.item && o.business == r.withdrawal.contract.business && !o.offered.name.isEmpty),
  o.offered.observed r.withdrawal.asOf "Konkretes Angebot des Unternehmers, die Ware abzuholen" [source],
  fact source "Abholangebot gilt noch für die konkret geprüfte Rückgewähr" o.proposalStillAppliesToThisReturn]

structure ReturnedGoods where
  original : PerformanceReceipt
  collection : Record CollectionOffer := {}
  deriving Repr

def ReturnedGoods.scope (g : ReturnedGoods) (r : Review) (source : String) : Guard := .all [
  r.scope source,g.original.returnWithoutUndueDelay r.withdrawal .consumer r.notice r.right r.deadline,
  fact source "Empfangene und bezeichnete Leistung ist eine Ware" g.original.isGoods]

def ReturnedGoods.collectionOffered (g : ReturnedGoods) (r : Review) (source : String) : Guard :=
  g.collection.guard "Abholung gerade dieser Ware durch den Unternehmer angeboten" [source]
    (·.qualifies g.original r source)

def ReturnedGoods.dispatchNotRequired (g : ReturnedGoods) (r : Review) : Guard :=
  .all [g.scope r offerSource,g.collectionOffered r offerSource]

structure DispatchProof where
  contract : String
  item : String
  consumer : String
  business : String
  dispatched : Occurrence
  proofDelivered : Occurrence
  verifiesThisShipment : Evidence := .unknown
  deriving Repr

def DispatchProof.qualifies (p : DispatchProof) (g : ReturnedGoods) (r : Review) : Guard := .all [
  .check "Rücksendebeleg ist der versandten Ware und den richtigen Vertragsbeteiligten zugeordnet"
    (p.contract == r.withdrawal.contract.id && p.item == g.original.item &&
      p.consumer == r.withdrawal.contract.customer && p.business == r.withdrawal.contract.business &&
      !p.dispatched.name.isEmpty && !p.proofDelivered.name.isEmpty),
  p.dispatched.observed r.withdrawal.asOf "Tatsächlicher Rückversand der bezeichneten Ware" [withholdSource],
  p.proofDelivered.observed r.withdrawal.asOf "Tatsächlich dem Unternehmer erbrachter Versandnachweis" [withholdSource],
  if p.dispatched.name == p.proofDelivered.name && p.dispatched.atTime != p.proofDelivered.atTime then
    fact withholdSource "Versand und Zustellung des Belegs tragen dieselbe Kennung mit unterschiedlichen Zeitpunkten" .disputed
  else .check "Der Versand liegt zwischen ursprünglichem Empfang und nachgewiesener Vorlage"
    (g.original.arrival.atTime ≤ p.dispatched.atTime && p.dispatched.atTime ≤ p.proofDelivered.atTime),
  fact withholdSource "Der eingereichte Beleg weist genau diese Rücksendung nach" p.verifiesThisShipment]

structure RefundHold where
  goods : ReturnedGoods
  consumerGoodsSale : Evidence := .unknown
  traderReceived : Record PerformanceReceipt := {}
  proofOfDispatch : Record DispatchProof := {}
  deriving Repr

def RefundHold.availableProof (h : RefundHold) (r : Review) : Guard := .any [
  h.traderReceived.guard "Unternehmer hat genau diese Ware tatsächlich zurückerhalten" [withholdSource] (fun received => .all [
    received.bound r.withdrawal .business,
    .check "Zurückgegeben ist die konkret empfangene Ware"
      (received.item == h.goods.original.item && h.goods.original.arrival.atTime ≤ received.arrival.atTime)]),
  h.proofOfDispatch.guard "Verbraucher hat den Rückversand genau dieser Ware nachgewiesen" [withholdSource]
    (·.qualifies h.goods r)]

def RefundHold.collectionDisplaces (h : RefundHold) (r : Review) : Guard := .all [
  h.goods.scope r withholdCollectionSource,
  fact withholdCollectionSource "Der ursprüngliche Vertrag ist ein Verbrauchsgüterkauf" h.consumerGoodsSale,
  h.goods.collectionOffered r withholdCollectionSource]

def RefundHold.canWithhold (h : RefundHold) (r : Review) : Guard := .all [
  h.goods.scope r withholdSource,
  fact withholdSource "Der ursprüngliche Vertrag ist ein Verbrauchsgüterkauf" h.consumerGoodsSale,
  .deny (h.availableProof r),.deny (h.goods.collectionOffered r withholdCollectionSource)]

structure ReturnCostReview where
  goods : ReturnedGoods
  position : String
  costOfSendingThisItemBackDirectly : Evidence := .unknown
  informedAsIn246aOneTwoTwo : Evidence := .unknown
  traderAgreedToBearThisCost : Evidence := .unknown
  deriving Repr

def ReturnCostReview.articleScope (c : ReturnCostReview) (r : Review) (source : String) : Guard := .all [
  c.goods.scope r source,.check "Die betroffene unmittelbare Kostenposition ist bezeichnet" !c.position.isEmpty,
  fact source "Die Ausgabe ist eine unmittelbare Folge des Rückversands gerade dieser empfangenen Ware"
    c.costOfSendingThisItemBackDirectly]

def ReturnCostReview.undertakingDisplaces (c : ReturnCostReview) (r : Review) : Guard := .all [
  c.articleScope r traderCostSource,
  fact traderCostSource "Unternehmer hat die konkrete Rücksendekostenposition übernommen" c.traderAgreedToBearThisCost]

def ReturnCostReview.consumerBears (c : ReturnCostReview) (r : Review) : Guard := .all [
  c.articleScope r returnCostSource,
  fact returnCostSource "Verbraucher wurde nach Art. 246a § 1 Abs. 2 S. 1 Nr. 2 EGBGB für diese Pflicht unterrichtet"
    c.informedAsIn246aOneTwoTwo,
  .deny (fact traderCostSource "Unternehmer hat die konkrete Rücksendekostenposition übernommen" c.traderAgreedToBearThisCost)]

structure HomeDelivery where
  goods : ReturnedGoods
  dwelling : String
  deliveredToThisConsumersHome : Evidence := .unknown
  cannotBeReturnedByPostDueToGoodsNature : Evidence := .unknown
  deriving Repr

def HomeDelivery.mustCollectAtOwnExpense (d : HomeDelivery) (r : Review) : Guard := .all [
  d.goods.scope r houseSource,r.sales.offPremises,
  .check "Die Wohnung ist bezeichnet und die Ware kam zum Zeitpunkt des Vertragsschlusses an"
    (!d.dwelling.isEmpty && d.goods.original.arrival.atTime == r.sales.contract.atTime),
  fact houseSource "Ware wurde in die konkret bezeichnete Wohnung dieses Verbrauchers gebracht" d.deliveredToThisConsumersHome,
  fact houseSource "Eine Rücksendung per Post scheidet wegen der konkreten Beschaffenheit der Ware aus"
    d.cannotBeReturnedByPostDueToGoodsNature]

def Review.digitalRulesApply (r : Review) (digital : DigitalProductScope.Context) : Guard :=
  let c := r.withdrawal.contract
  .all [r.scope digitalSource,.check "Digitalprodukt gehört zu demselben widerrufenen Vertrag und denselben Zeitbezügen"
      (digital.contract.id == c.id && digital.contract.customer == c.customer && digital.contract.business == c.business &&
        digital.contract.atTime == c.atTime && digital.asOf == r.withdrawal.asOf && !digital.product.id.isEmpty),
    digital.product.kind.digital,
    fact digitalSource "Bereitstellung des bezeichneten digitalen Produkts ist eine konkrete Vertragspflicht"
      digital.product.objectOfPromisedSupplyByTrader]

end GermanLegalLean.BGB.ConsumerWithdrawalRestitution
