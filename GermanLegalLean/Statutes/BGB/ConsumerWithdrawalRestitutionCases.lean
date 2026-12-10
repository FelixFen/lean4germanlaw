import GermanLegalLean.Statutes.BGB.ConsumerWithdrawalRestitution

namespace GermanLegalLean.BGB.ConsumerWithdrawalRestitutionCases

open Std.Time
open AvoidanceGrounds (Moment)
open ConsumerWithdrawalBasics (Notice PerformanceReceipt)
open ConsumerWithdrawalRestitution
open PerformanceBreach (Occurrence)

private def day (d : Day.Ordinal) : Moment := ⟨PlainDate.ofYearMonthDayClip 2031 3 d,0⟩
private def tick (d : Day.Ordinal) : Tick := (day d).tick?.getD 0
private def occurred (label : String) (d : Day.Ordinal) : Occurrence := ⟨label,tick d,.yes⟩

private def id := "Vertrag K19"
private def buyer := "Enna Voss"
private def seller := "Hofbedarf H"
private def original := occurred "Bestellung K19" 5
private def declared := occurred "Widerruf K19" 10

private def sale : ConsumerContractScope.Facts := {
  contract := ⟨id,buyer,seller,tick 5,.yes,.yes,.given .yes,.given .yes,.yes⟩,asOf := tick 31,
  financeKind := .outside,
  sales := {
    faceAtConclusion := ⟨none,.yes⟩,
    distanceAtConclusion := ⟨some ⟨original,.business,.email,.yes⟩,.yes⟩,
    consumerOffer := ⟨none,.yes⟩,precedingApproach := ⟨none,.yes⟩,trip := ⟨none,.yes⟩,
    negotiationsExhaustive := .yes,organisedDistanceSalesOrService := .yes } }

private def letter : Notice := {
  contract := id,sourceDeclaration := original.name,made := declared,consumer := buyer,business := seller,
  clearlyWithdrawsThisDeclaration := .yes,
  delivery := some (.assessed ⟨declared.name,seller,⟨declared.atTime,tick 12,.yes,.yes⟩,.yes⟩),
  dispatch := some ⟨declared.name,buyer,seller,occurred "Widerruf K19 abgesandt" 10⟩ }

private def review : Review := ⟨sale,⟨sale.contract,sale.asOf,original,.yes⟩,
  .separatelyAssessed ⟨id,buyer,seller,"§ 312g Abs. 1 BGB",sale.asOf,.yes⟩,letter,
  ⟨id,.separatelyAssessed "§§ 355 und 356 BGB" (tick 23 - 1) .yes⟩,.yes⟩

private def item := "Verpackte Bronzeleuchte L19"
private def paid : PerformanceReceipt := ⟨id,"Versandposition P19",seller,buyer,occurred "Versandkosten eingegangen" 5,.yes,.no⟩
private def goods : PerformanceReceipt := ⟨id,item,buyer,seller,occurred "Leuchte beim Verbraucher" 8,.yes,.yes⟩
private def payment : OriginalDeliveryCosts := ⟨paid,.yes,.found 1500⟩
private def upgrade : DeliveryUpgrade := ⟨paid.item,"Expresssendung","Normales Paket",.found 600,.yes,.yes⟩
private def method : RefundMethod := {
  receivedPayment := paid,usedInitially := .found "Bankkarte",usedForRefund := .found "Bankkarte",
  separateAgreement := .no,refundAt := some (occurred "Rückzahlung K19" 16) }
private def changed : RefundMethod := {method with
  usedForRefund := .found "Überweisung",
  agreedForRefund := .found "Überweisung",separateAgreement := .yes,noConsumerCostFromAgreedMethod := .yes,
  agreedAt := some (occurred "Vereinbarung Überweisung K19" 14)}
private def noPickup : ReturnedGoods := ⟨goods,⟨none,.yes⟩⟩
private def pickup : ReturnedGoods := {noPickup with
  collection := ⟨some ⟨id,item,seller,occurred "Unternehmer bietet Abholung an" 13,.yes⟩,.yes⟩}
private def noReturn : RefundHold := ⟨noPickup,.yes,⟨none,.yes⟩,⟨none,.yes⟩⟩
private def dispatch : DispatchProof := ⟨id,item,buyer,seller,
  occurred "Rücksendung der Leuchte" 15,occurred "Beleg beim Unternehmer" 16,.yes⟩
private def traderReceipt : PerformanceReceipt := ⟨id,item,seller,buyer,occurred "Leuchte beim Unternehmer" 18,.yes,.yes⟩
private def fees : ReturnCostReview := ⟨noPickup,"Direkte Portokosten für L19",.yes,.yes,.no⟩
private def homeSales : ConsumerContractScope.SalesHistory := {sale.sales with
  faceAtConclusion := ⟨some ⟨original,.business,ConsumerContractScope.Examples.street,.yes⟩,.yes⟩,
  distanceAtConclusion := ⟨none,.yes⟩,organisedDistanceSalesOrService := .no}
private def direct : Review := {review with sales.sales := homeSales}
private def atHome : HomeDelivery := ⟨{noPickup with original.arrival := occurred "Leuchte in Ennas Wohnung" 5},
  "Ennas Wohnung H1",.yes,.yes⟩
private def digital : DigitalProductScope.Context := {
  contract := sale.contract,asOf := sale.asOf,
  product := ⟨"Leuchtendesign als Bildschirmdatei",.content ⟨.yes,.yes⟩,.yes,.no,.noPhysicalCarrier⟩ }

private def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxHeartbeats 24000000
set_option maxRecDepth 11000

theorem the_two_return_dates_use_making_and_receipt_of_the_same_effective_withdrawal :
    (ReturnClock.limit ⟨.consumer,day 10,.calendarEnd .yes⟩ review goods).2 = some (day 24).day ∧
    (ReturnClock.limit ⟨.business,day 12,.calendarEnd .yes⟩ review paid).2 = some (day 26).day ∧
    openIssue (ReturnClock.limit ⟨.business,day 10,.calendarEnd .yes⟩ review paid).1 ∧
    openIssue (ReturnClock.limit ⟨.consumer,day 10,.unknown⟩ review goods).1 ∧
    (ReturnClock.limit ⟨.business,day 12,.calendarEnd .yes⟩ review goods).1.established false := by decide

theorem standard_outbound_costs_remain_when_the_actual_upgrade_excess_is_excluded :
    (payment.repayable review).established ∧
    (payment.refundAmount review (.noAdditionalCosts .yes)).2 = some 1500 ∧
    (upgrade.excess payment review).2 = some 900 ∧
    (payment.refundAmount review (.separatelyKnown upgrade)).2 = some 600 ∧
    (payment.refundAmount review (.separatelyKnown {upgrade with offeredStandardCents := .found 1500})).2 = some 1500 ∧
    ({upgrade with offeredStandardCents := .found 1500}.excess payment review).1.established false ∧
    openIssue (payment.refundAmount review .unknown).1 ∧
    ({upgrade with sameCharge := "Andere Zahlung"}.excess payment review).2 = none := by decide

theorem the_refund_uses_the_original_or_the_exact_expressly_agreed_costless_means :
    (method.sameRequired review).established ∧ (method.complies review).established ∧
    (changed.exception review).established ∧ (changed.complies review).established ∧
    (changed.sameRequired review).established false ∧
    ({changed with usedForRefund := .found "Gutschein"}.complies review).established false ∧
    openIssue ({changed with usedForRefund := .unknown}.complies review) ∧
    ({changed with noConsumerCostFromAgreedMethod := .no}.complies review).established false := by decide

theorem the_costless_payment_agreement_must_be_effective_for_the_actual_refund :
    let subsequent := {changed with agreedAt := some (occurred "Vereinbarung erst nach Überweisung" 19)}
    let sameMark := {changed with agreedAt := some (occurred "Gleiche Zeitmarke zur Rückzahlung" 16)}
    (subsequent.exception review).established false ∧
    (subsequent.complies review).established false ∧
    openIssue (sameMark.complies review) ∧
    ({sameMark with agreementAlreadyEffectiveAtSharedMark := .yes}.complies review).established := by decide

theorem an_earlier_payment_or_unsequenced_same_mark_does_not_prove_actual_refund :
    let early := {method with refundAt := some (occurred "Buchung vor ursprünglicher Zahlung" 4)}
    let sameMark := {method with refundAt := some (occurred "Auszahlung bei gleicher Zeitmarke" 5)}
    (early.complies review).established false ∧ openIssue (sameMark.complies review) ∧
    ({sameMark with originalPaymentBeforeRefundAtSharedMark := .yes}.complies review).established := by decide

theorem return_or_proof_of_dispatch_or_collection_offer_independently_ends_withholding :
    (noReturn.canWithhold review).established ∧
    ({noReturn with proofOfDispatch := ⟨some dispatch,.yes⟩}.canWithhold review).established false ∧
    ({noReturn with traderReceived := ⟨some traderReceipt,.yes⟩}.canWithhold review).established false ∧
    ({noReturn with goods := pickup}.collectionDisplaces review).established ∧
    ({noReturn with goods := pickup}.canWithhold review).established false ∧
    openIssue ({noReturn with proofOfDispatch := {}}.canWithhold review) ∧
    (pickup.dispatchNotRequired review).established := by decide

theorem return_costs_are_allocated_only_after_disclosure_and_without_trader_assumption :
    (fees.consumerBears review).established ∧
    ({fees with informedAsIn246aOneTwoTwo := .no}.consumerBears review).established false ∧
    openIssue ({fees with informedAsIn246aOneTwoTwo := .unknown}.consumerBears review) ∧
    ({fees with traderAgreedToBearThisCost := .yes}.undertakingDisplaces review).established ∧
    ({fees with traderAgreedToBearThisCost := .yes}.consumerBears review).established false := by decide

theorem home_collection_at_the_traders_expense_requires_same_time_and_nonpostal_goods :
    (atHome.mustCollectAtOwnExpense direct).established ∧
    (atHome.mustCollectAtOwnExpense review).established false ∧
    ({atHome with goods.original.arrival := occurred "Verspätete Lieferung in die Wohnung" 7}.mustCollectAtOwnExpense direct).established false ∧
    ({atHome with cannotBeReturnedByPostDueToGoodsNature := .no}.mustCollectAtOwnExpense direct).established false ∧
    (review.digitalRulesApply digital).established ∧
    (review.digitalRulesApply {digital with contract.id := "Fremdes Digitalgeschäft"}).established false := by decide

private def casePrefix := "consumer-withdrawal-restitution-"

private def finding (subject id source conclusion : String) (g : Guard) (atTime : Option Tick := none) : Branch String :=
  ⟨casePrefix ++ id,[source],subject,conclusion,g,if g.established then atTime else none⟩

private def elapsed (r : Review) (clock : ReturnClock) (p : PerformanceReceipt) : Branch String :=
  let (condition,last) := clock.limit r p
  let branchId := match clock.side with
    | .consumer => "consumer-fourteen-day-limit"
    | .business => "business-fourteen-day-limit"
  finding p.item branchId timeSource
    (last.elim "Letzter Tag der Rückgewährfrist bleibt zu ermitteln."
      (fun day => s!"Der letzte Tag für diese Rückgewähr ist der {Deadlines.dateText day}."))
    condition (last.bind fun day => (⟨day,86399⟩ : Moment).tick?)

private def cents (statement : String) (amount : Option Nat) : String :=
  amount.elim statement (fun paid => s!"{statement} Der ermittelte Betrag beträgt {paid} Cent.")

private def demo (caseId explain : String) (r : Review := review) (history : UpgradeHistory := .separatelyKnown upgrade)
    (repayment : RefundMethod := changed) (hold : RefundHold := noReturn) (cost : ReturnCostReview := fees)
    (home : HomeDelivery := atHome) (product : DigitalProductScope.Context := digital) : PackageCase :=
  let (repay,actual) := payment.refundAmount r history
  let (excluded,extra) := match history with
    | .separatelyKnown supplied => supplied.excess payment r
    | .noAdditionalCosts .yes => (.bottom,none)
    | .disputed => (.fact "Wahl der teureren Versandart und Zusatzkosten sind streitig" .disputed [upgradeSource],none)
    | _ => (.fact "Wahl der anderen Lieferart und Zusatzkosten sind zu prüfen" .unknown [upgradeSource],none)
  let subject := r.withdrawal.contract.id
  ⟨casePrefix ++ caseId,explain,[
    elapsed r ⟨.consumer,day 10,.calendarEnd .yes⟩ goods,
    elapsed r ⟨.business,day 12,.calendarEnd .yes⟩ paid,
    finding subject "refund-of-original-delivery" deliverySource "Die Zahlung für die ursprüngliche Lieferung ist im gesetzlichen Umfang zu erstatten."
      (payment.repayable r),
    finding subject "amount-of-outbound-refund" deliverySource (cents "Die Höhe der Versandkostenerstattung ist bestimmt." actual) repay,
    finding subject "excess-for-alternative-delivery" upgradeSource (cents "Die wahlbedingten Zusatzkosten der ursprünglichen Lieferung sind vom Ersatz ausgenommen." extra) excluded,
    finding subject "same-means-required" methodSource "Der Unternehmer muss dasselbe Zahlungsmittel wie bei der ursprünglichen Zahlung verwenden."
      (repayment.sameRequired r),
    finding subject "replacement-method" alternativeSource "Die ausdrückliche Vereinbarung eines anderen Zahlungsmittels trägt die gesetzliche Ausnahme."
      (repayment.exception r),
    finding subject "actual-repayment-method-complies" methodSource "Die nachgewiesene Rückzahlung verwendet ein zulässiges Zahlungsmittel."
      (repayment.complies r),
    finding hold.goods.original.item "holds-refund" withholdSource "Der Unternehmer kann die Rückzahlung bis zum Erhalt der Ware oder eines Versandnachweises verweigern."
      (hold.canWithhold r),
    finding hold.goods.original.item "collection-excludes-hold" withholdCollectionSource "Das belegte Abholangebot verdrängt das Recht, deswegen die Rückzahlung zu verweigern."
      (hold.collectionDisplaces r),
    finding cost.goods.original.item "consumer-pays-return-postage" returnCostSource "Die Verbraucherin trägt die konkret bezeichneten unmittelbaren Rücksendekosten."
      (cost.consumerBears r),
    finding cost.goods.original.item "trader-pays-return-postage" traderCostSource "Die konkrete Kostenübernahme verdrängt die Pflicht der Verbraucherin."
      (cost.undertakingDisplaces r),
    finding hold.goods.original.item "offer-displaces-dispatch-duty" offerSource "Wegen des konkreten Abholangebots muss die Verbraucherin die Ware nicht versenden."
      (hold.goods.dispatchNotRequired r),
    finding home.goods.original.item "must-collect-non-postable" houseSource "Der Unternehmer muss diese Ware auf eigene Kosten abholen."
      (home.mustCollectAtOwnExpense r),
    finding product.product.id "use-and-content-rules" digitalSource "Die Nutzungs- und Inhaltsregeln des § 327p sind für dieses Digitalprodukt entsprechend anzuwenden."
      (r.digitalRulesApply product)
  ],some r.withdrawal.asOf,[],[]⟩

def package : Package := ⟨"consumer-withdrawal-restitution","Rückgewähr, Kostenerstattung und Abholung nach § 357 BGB",[
  demo "express-delivery" "Die Verbraucherin hat 15 Euro für Expressversand gezahlt. Die günstigste Standardlieferung kostete 6 Euro. Die Rückzahlung per ausdrücklich vereinbarter kostenloser Überweisung ist belegt.",
  demo "standard-delivery" "Die einzige bezahlte Lieferposition betrifft nachweislich die Standardlieferung. Die Rückzahlung erfolgt über die ursprüngliche Bankkarte."
    review (.noAdditionalCosts .yes) method,
  demo "equally-priced-delivery" "Die Verbraucherin wählte eine andere Lieferart. Sie kostete genauso viel wie die günstigste Standardlieferung."
    review (.separatelyKnown {upgrade with offeredStandardCents := .found 1500}) method,
  demo "delivery-choice-open" "Für die ursprüngliche Lieferung sind 15 Euro eingegangen. Ob die Verbraucherin eine teurere Alternative gewählt hat, bleibt offen."
    review .unknown method,
  demo "wrong-agreed-means" "Die Parteien haben kostenfreie Überweisung vereinbart. Der Händler hat einen Gutschein gutgeschrieben."
    review (.separatelyKnown upgrade) {changed with usedForRefund := .found "Gutschein"},
  demo "late-payment-agreement" "Erst drei Tage nach der Überweisung haben die Beteiligten dieses alternative Zahlungsmittel ausdrücklich vereinbart."
    review (.separatelyKnown upgrade) {changed with agreedAt := some (occurred "Vereinbarung erst nach Überweisung" 19)},
  demo "agreement-time-open" "Vereinbarung und tatsächliche Überweisung tragen dieselbe Zeitmarke. Die tatsächliche Reihenfolge ist noch offen."
    review (.separatelyKnown upgrade) {changed with agreedAt := some (occurred "Gleiche Zeitmarke zur Rückzahlung" 16)},
  demo "refund-before-payment" "Die als Rückzahlung bezeichnete Buchung liegt vor dem tatsächlichen Erhalt der zugeordneten Zahlung."
    review (.separatelyKnown upgrade) {method with refundAt := some (occurred "Buchung vor ursprünglicher Zahlung" 4)},
  demo "dispatch-proof" "Der Händler hat die Ware noch nicht zurückerhalten. Die Verbraucherin hat den zutreffenden Versandnachweis vorgelegt."
    review (.separatelyKnown upgrade) changed {noReturn with proofOfDispatch := ⟨some dispatch,.yes⟩},
  demo "received-back" "Der Unternehmer hat diese Ware zurückerhalten. Die Akte belegt den konkreten Empfangsvorgang."
    review (.separatelyKnown upgrade) method {noReturn with traderReceived := ⟨some traderReceipt,.yes⟩},
  demo "collection-and-cost-assumption" "Der Unternehmer hat die Abholung der bezeichneten Ware angeboten und außerdem die geprüften Rücksendekosten übernommen."
    review (.separatelyKnown upgrade) method {noReturn with goods := pickup}
    {fees with goods := pickup,traderAgreedToBearThisCost := .yes},
  demo "cost-disclosure-open" "Die unmittelbar für den Versand entstehenden Ausgaben sind belegt. Die Unterrichtung zur Kostentragung ist ungeklärt."
    review (.separatelyKnown upgrade) method noReturn {fees with informedAsIn246aOneTwoTwo := .unknown},
  demo "home-delivery-on-conclusion" "Der Unternehmer brachte die Ware beim Vertragsschluss in Ennas Wohnung. Sie ist wegen ihrer Beschaffenheit per Post nicht rücksendbar."
    direct (.separatelyKnown upgrade) method {noReturn with goods := atHome.goods} fees atHome,
  demo "later-home-delivery" "Die Ware wurde erst zwei Tage nach dem Vertragsschluss in Ennas Wohnung gebracht und ist nicht per Post rücksendbar."
    direct (.separatelyKnown upgrade) method noReturn fees
    {atHome with goods.original.arrival := occurred "Spätere Lieferung zur bezeichneten Wohnung" 7},
  demo "unrelated-digital-product" "Die geprüfte digitale Leistung gehört zu einem anderen Vertrag."
    review (.separatelyKnown upgrade) method noReturn fees atHome {digital with contract.id := "Unbeteiligtes Digitalgeschäft"}
]⟩

end GermanLegalLean.BGB.ConsumerWithdrawalRestitutionCases
