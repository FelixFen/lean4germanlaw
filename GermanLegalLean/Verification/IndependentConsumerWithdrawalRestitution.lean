import GermanLegalLean.Statutes.BGB.ConsumerWithdrawalRestitution
import GermanLegalLean.Statutes.BGB.InstalmentWithdrawalConsequences

namespace GermanLegalLean.Verification.IndependentConsumerWithdrawalRestitution

open BGB
open Std.Time
open AvoidanceGrounds (Moment)
open ConsumerWithdrawalBasics (Notice PerformanceReceipt)
open ConsumerWithdrawalRestitution
open PerformanceBreach (Occurrence)

def april (d : Day.Ordinal) : Moment := ⟨PlainDate.ofYearMonthDayClip 2032 4 d,0⟩
def tick (d : Day.Ordinal) : Tick := (april d).tick?.getD 0
def observed (name : String) (d : Day.Ordinal) : Occurrence := ⟨name,tick d,.yes⟩
def contractId := "Paketvertrag 57"
def paidItem := "Lieferposition L11"
def goodsItem := "Schrankbausatz S11"
def customer := "Ada"
def business := "Möbelmarkt B8"
def concluded := observed "Online-Bestellung zu P57" 2
def declared := observed "Widerrufserklärung zu P57" 7

def sales (asOf : Day.Ordinal := 30) : ConsumerContractScope.Facts := {
  contract := ⟨contractId,customer,business,tick 2,.yes,.yes,.given .yes,.given .yes,.yes⟩
  asOf := tick asOf
  financeKind := .outside
  sales := {
    faceAtConclusion := ⟨none,.yes⟩
    distanceAtConclusion := ⟨some ⟨concluded,.business,.email,.yes⟩,.yes⟩
    consumerOffer := ⟨none,.yes⟩
    precedingApproach := ⟨none,.yes⟩
    trip := ⟨none,.yes⟩
    negotiationsExhaustive := .yes
    organisedDistanceSalesOrService := .yes}}

def notice : Notice := {
  contract := contractId
  sourceDeclaration := concluded.name
  made := declared
  consumer := customer
  business
  clearlyWithdrawsThisDeclaration := .yes
  delivery := some (.assessed ⟨declared.name,business,⟨declared.atTime,tick 11,.yes,.yes⟩,.yes⟩)
  dispatch := some ⟨declared.name,customer,business,observed "Widerruf im Versand" 7⟩}

def reviewAt (asOf : Day.Ordinal := 30) : Review :=
  ⟨sales asOf,⟨(sales asOf).contract,tick asOf,concluded,.yes⟩,
    .separatelyAssessed ⟨contractId,customer,business,"§ 312g Abs. 1 BGB",tick asOf,.yes⟩,notice,
    ⟨contractId,.separatelyAssessed "§§ 355, 356 BGB" (tick 23) .yes⟩,.yes⟩

def complete := reviewAt 30
def paid : PerformanceReceipt :=
  ⟨contractId,paidItem,business,customer,observed "Lieferentgelt tatsächlich erhalten" 2,.yes,.no⟩
def goods : PerformanceReceipt :=
  ⟨contractId,goodsItem,customer,business,observed "Schrankbausatz beim Empfänger" 3,.yes,.yes⟩
def selectedExpress : DeliveryUpgrade :=
  ⟨paidItem,"Expressfracht","Standardangebot",.found 500,.yes,.yes⟩
def originalCosts : OriginalDeliveryCosts := ⟨paid,.yes,.found 1200⟩
def equalPricedAlternative : DeliveryUpgrade := {selectedExpress with offeredStandardCents := .found 1200}
def sameValueRefund : RefundMethod := {
  receivedPayment := paid
  usedInitially := .found "Zahlungskarte"
  usedForRefund := .found "Zahlungskarte"
  separateAgreement := .no
  refundAt := some (observed "Kaufpreis tatsächlich erstattet" 16)}
def differentTenderRefund : RefundMethod := {sameValueRefund with
  usedForRefund := .found "Banküberweisung"
  agreedForRefund := .found "Banküberweisung"
  separateAgreement := .yes
  noConsumerCostFromAgreedMethod := .yes
  agreedAt := some (observed "Ausdrückliche Zustimmung am Vortag" 15)}

def returnable : ReturnedGoods := ⟨goods,⟨none,.yes⟩⟩
def dispatch : DispatchProof := ⟨contractId,goodsItem,customer,business,
  observed "Ware wurde tatsächlich versandt" 14,observed "Versandbeleg beim Händler" 17,.yes⟩
def tracking : RefundHold := ⟨returnable,.yes,⟨none,.yes⟩,⟨some dispatch,.yes⟩⟩
def proposedPickup (offerer : String) : CollectionOffer :=
  ⟨contractId,goodsItem,offerer,observed "Konkrete Abholung vorgeschlagen" 13,.yes⟩
def genuinePickup : ReturnedGoods := {returnable with collection := ⟨some (proposedPickup business),.yes⟩}
def customerAskedPickup : ReturnedGoods := {returnable with collection := ⟨some (proposedPickup customer),.yes⟩}

def directCosts : ReturnCostReview := ⟨returnable,"Kosten für Rückporto",.yes,.no,.no⟩

def instalmentCase : InstalmentDeliveryContracts.DeliveryCase :=
  {InstalmentDeliveryContracts.Examples.together with
    asOf := april 30
    transaction.asOf := tick 30}
def instalmentWithdrawal : InstalmentWithdrawalConsequences.Returning :=
  ⟨instalmentCase,⟨instalmentCase.ref,instalmentCase.ref.lender,instalmentCase.ref.borrower,.occurred (april 7),.yes⟩⟩
def instalmentReturn : InstalmentWithdrawalConsequences.ReturnCosts :=
  ⟨⟨instalmentCase.ref,"Zweite Teillieferung",observed "Teillieferung empfangen" 3,.yes⟩,
    "Nur die unmittelbare Rückfracht",.yes,.no⟩

def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 10000
set_option maxHeartbeats 36000000

theorem calendar_limits_follow_distinct_origins_even_with_the_same_withdrawal :
    (ReturnClock.limit ⟨.consumer,april 7,.calendarEnd .yes⟩ complete goods).2 = some (april 21).day ∧
    (ReturnClock.limit ⟨.business,april 11,.calendarEnd .yes⟩ complete paid).2 = some (april 25).day ∧
    openIssue (ReturnClock.limit ⟨.consumer,april 11,.calendarEnd .yes⟩ complete goods).1 ∧
    (ReturnClock.limit ⟨.business,april 7,.calendarEnd .yes⟩ complete paid).2 = none := by decide

theorem documented_extra_shipping_but_no_unproved_benchmark :
    (originalCosts.refundAmount complete (.separatelyKnown selectedExpress)).2 = some 500 ∧
    (originalCosts.refundAmount complete (.noAdditionalCosts .yes)).2 = some 1200 ∧
    openIssue (originalCosts.refundAmount complete
      (.separatelyKnown {selectedExpress with offeredStandardCents := .unknown})).1 := by decide

theorem standard_price_equal_or_above_the_alternative_leaves_the_whole_amount_repayable :
    (originalCosts.repayable complete).established ∧
    (equalPricedAlternative.excess originalCosts complete).1.established false ∧
    (originalCosts.refundAmount complete (.separatelyKnown equalPricedAlternative)).1.established ∧
    (originalCosts.refundAmount complete (.separatelyKnown equalPricedAlternative)).2 = some 1200 ∧
    (originalCosts.refundAmount complete
      (.separatelyKnown {selectedExpress with offeredStandardCents := .found 1300})).2 = some 1200 := by decide

def subsequentAgreement : RefundMethod :=
  {differentTenderRefund with agreedAt := some (observed "Erst am 19. April ohne Rückwirkung vereinbart" 19)}
def equalMark : RefundMethod :=
  {differentTenderRefund with agreedAt := some (observed "Zustimmung mit gleicher Zeitmarke" 16)}

theorem timing_of_the_agreement_changes_the_result_for_an_alternate_payment_method :
    (differentTenderRefund.complies complete).established ∧
    (subsequentAgreement.complies complete).established false ∧
    (subsequentAgreement.sameRequired complete).established ∧
    openIssue (equalMark.complies complete) ∧
    ({equalMark with agreementAlreadyEffectiveAtSharedMark := .yes}.complies complete).established ∧
    ({equalMark with agreementAlreadyEffectiveAtSharedMark := .no}.complies complete).established false ∧
    ({differentTenderRefund with noConsumerCostFromAgreedMethod := .no}.complies complete).established false ∧
    (sameValueRefund.complies complete).established ∧
    openIssue ({sameValueRefund with refundAt := none}.complies complete) := by decide

def creditedBeforePayment : RefundMethod :=
  {sameValueRefund with refundAt := some (observed "Auszahlung vor Erhalt der ursprünglichen Zahlung" 1)}

def tieForOriginalAndRefund : RefundMethod := {sameValueRefund with
  receivedPayment.arrival := observed "Originalzahlung geht ein" 16
  refundAt := some (observed "Eigene Rückzahlung am selben Zeitpunkt" 16)}

theorem no_refund_before_receiving_the_original_payment_and_equal_time_requires_proof :
    tick 1 < paid.arrival.atTime ∧
    (creditedBeforePayment.complies complete).established false ∧
    openIssue (tieForOriginalAndRefund.complies complete) ∧
    ({tieForOriginalAndRefund with originalPaymentBeforeRefundAtSharedMark := .yes}.complies complete).established ∧
    ({tieForOriginalAndRefund with originalPaymentBeforeRefundAtSharedMark := .no}.complies complete).established false ∧
    openIssue ({sameValueRefund with refundAt := some (observed paid.arrival.name 17)}.complies complete) := by decide

theorem dispatch_alone_and_receipt_of_proof_have_different_effects :
    (tracking.canWithhold (reviewAt 15)).established ∧
    (tracking.canWithhold (reviewAt 16)).established ∧
    (tracking.availableProof (reviewAt 17)).established ∧
    (tracking.canWithhold (reviewAt 17)).established false ∧
    ({tracking with proofOfDispatch.selected := some {dispatch with item := "Unverwandte Lampe"}}.canWithhold
      (reviewAt 17)).established := by decide

theorem a_trader_offer_displaces_hold_without_a_pickup_event_but_a_consumer_request_does_not :
    (genuinePickup.dispatchNotRequired complete).established ∧
    ({tracking with goods := genuinePickup}.collectionDisplaces complete).established ∧
    ({tracking with goods := genuinePickup}.canWithhold (reviewAt 15)).established false ∧
    (customerAskedPickup.dispatchNotRequired complete).established false ∧
    ({tracking with goods := customerAskedPickup}.canWithhold (reviewAt 15)).established := by decide

theorem the_instalment_reference_does_not_import_the_information_condition_for_return_costs :
    (directCosts.consumerBears complete).established false ∧
    ({directCosts with informedAsIn246aOneTwoTwo := .yes}.consumerBears complete).established ∧
    (instalmentWithdrawal.section357Correspondence .offeredCollection).established ∧
    (instalmentWithdrawal.section357Correspondence .returnCosts).established false ∧
    (instalmentReturn.consumerBears instalmentWithdrawal).established ∧
    ({instalmentReturn with businessAgreedToPayForThisReturn := .yes}.consumerBears instalmentWithdrawal).established false := by decide

#print axioms calendar_limits_follow_distinct_origins_even_with_the_same_withdrawal
#print axioms documented_extra_shipping_but_no_unproved_benchmark
#print axioms standard_price_equal_or_above_the_alternative_leaves_the_whole_amount_repayable
#print axioms timing_of_the_agreement_changes_the_result_for_an_alternate_payment_method
#print axioms no_refund_before_receiving_the_original_payment_and_equal_time_requires_proof
#print axioms dispatch_alone_and_receipt_of_proof_have_different_effects
#print axioms a_trader_offer_displaces_hold_without_a_pickup_event_but_a_consumer_request_does_not
#print axioms the_instalment_reference_does_not_import_the_information_condition_for_return_costs

end GermanLegalLean.Verification.IndependentConsumerWithdrawalRestitution
