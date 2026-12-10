import GermanLegalLean.Statutes.BGB.InheritanceSaleCorrespondingEffects
import GermanLegalLean.Verification.IndependentInheritanceSaleCreditor
import GermanLegalLean.Verification.IndependentInheritanceSaleAnalogy

namespace GermanLegalLean.Verification.IndependentCorrespondingEstateEffects

open GermanLegalLean GermanLegalLean.BGB
open InheritanceSaleCorrespondingEffects
open InheritanceSaleInternalAccounts
open InheritanceSaleCreditorProtection
open InheritanceSaleDelivery (AssetKey Money)
open GermanLegalLean.Verification.IndependentInheritanceSale (event agreement assessed earlierPurchase estate)
open GermanLegalLean.Verification.IndependentInheritanceSaleInternalAccounts (normal oldPayment oldPaymentForeignClaim moneyAmount originalClaim creditor outlay)
open GermanLegalLean.Verification.IndependentInheritanceSaleCreditor (claim protection provenLimited shellInventory buyerNotice review noticeScope inspection unrestrictedAt)
open GermanLegalLean.Verification.IndependentInheritanceSaleAnalogy (resale informalResale healedGift incompletelyPerformed calendarGift calendarTick saleFromPreviousContract)

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

private def belongs (findings : List (Branch String)) (id : String) : Bool :=
  (findings.find? (·.id == id)).any (·.supported)

private def openWithConflict (findings : List (Branch String)) (id : String) : Bool :=
  (findings.find? (·.id == id)).any (fun row => row.guard.gaps.any (·.evidence == .disputed))

private def endAt (findings : List (Branch String)) (id : String) : Option Tick :=
  (findings.find? (·.id == id)).bind (·.eventAt)

private def realResale : InheritanceSaleCorrespondingEffects.Basis := ⟨resale,[]⟩
private def unsoundPrivate : InheritanceSaleCorrespondingEffects.Basis := ⟨informalResale,[]⟩

private def privateAsResale : InheritanceSaleCorrespondingEffects.Basis := ⟨{resale with transfer.contract := agreement},[]⟩

/-- Eine echte Weiterveräußerung, keine unterstellte Erbenstellung. -/
theorem corresponding_payment_and_creditor_claim_keep_the_same_parties_and_balance :
    realResale.context.valid.established = true ∧
    (resale.transfer.contract.vestedInheritance buyersDebtSource).established false = true ∧
    resale.transfer.valid.established false = true ∧
    (realResale.internalPerformance normal).established = true ∧
    (realResale.sellerReimbursement normal oldPayment).established = true ∧
    (realResale.sellerReimbursement normal oldPaymentForeignClaim).established false = true ∧
    (realResale.sellerReimbursement normal {oldPayment with payer := "Ursprünglicher Erbe E"}).established false = true ∧
    moneyAmount (realResale.creditorAmount protection) = some 70000 ∧
    belongs (realResale.creditorFindings protection) "2385-external-liability-despite-proved-nonassumption-internally" = true ∧
    belongs (realResale.creditorFindings protection) "2385-private-limitation-cannot-bind-this-estate-creditor" = true ∧
    moneyAmount (realResale.creditorAmount {protection with claim.claimant := "Andere Gläubigerin"}) = none ∧
    (unsoundPrivate.creditorLiability protection).established false = true ∧
    (privateAsResale.creditorLiability protection).established false = true := by decide +kernel

private def roleInventory : InventoryEffect := {
  shellInventory with
  scope.heir.calledAsHeir := .no
  completed := event "Inventar durch den vertraglichen Erwerber Sam" 275 }

private def scopeCheck : ExtentEvidence := ⟨realResale.key, claim.account.key, 900, .yes⟩

private def mismatchedTitle : ExtentReview := {provenLimited with purchaseClaim := provenLimited.purchaseClaim.map fun p =>
  {p with sale.deed := "Urkunde eines anderen Erwerbs"}}

private def laterUnlimited := unrestrictedAt 350
private def purchaserAlreadyUnlimited : InventoryEffect := {roleInventory with liabilityOfOtherSideUnrestrictedForThisAccount := .yes}

theorem exact_title_of_the_acquirer_and_inventory_capacity_remain_distinct :
    belongs (realResale.extentFindings provenLimited (some scopeCheck))
      "2385-recipients-purchase-derived-right-counts-in-the-limited-estate" = true ∧
    belongs (realResale.extentFindings mismatchedTitle (some scopeCheck))
      "2385-recipients-purchase-derived-right-counts-in-the-limited-estate" = false ∧
    belongs (realResale.extentFindings laterUnlimited (some scopeCheck))
      "2385-recipient-unrestricted-in-the-proved-transferor-extent" = false ∧
    (realResale.inventoryEffect roleInventory claim).established = true ∧
    (realResale.inventoryEffect purchaserAlreadyUnlimited claim).established false = true ∧
    (realResale.inventoryEffect {roleInventory with coverage.individualBook := "Anderes Inventar"} claim).established false = true := by decide +kernel

private def giftBase : InheritanceSaleCorrespondingEffects.Basis := ⟨healedGift,[]⟩
private def giftScoped : InheritanceSaleCorrespondingEffects.Basis := ⟨healedGift, [
  ⟨giftBase.key,.internalDebt,"Belegte sachliche Zuordnung für die formgeheilte Schenkung",.yes⟩,
  ⟨giftBase.key,.expenses,"Belegter Wertzeitbezug",.yes⟩,
  ⟨giftBase.key,.lossRisk,"Belegter Gefahrübergang erst bei formwirksamer Zuwendung",.yes⟩,
  ⟨giftBase.key,.useAndBurden,"Belegte wirtschaftliche Zuordnung beim rechtlichen Übergang",.yes⟩,
  ⟨giftBase.key,.externalDebt,"Belegter Außenstichtag",.yes⟩,
  ⟨giftBase.key,.notice,"Belegter Anzeigebezug auf die formwirksame Schenkung",.yes⟩,
  ⟨giftBase.key,.inspection,"Bezug zur rechtswirksam belegten gerichtlichen Anzeige",.yes⟩]⟩

private def giftKey : DebtKey := {normal.ledger.key with sale := calendarGift.key}
private def madeAtGiftTime : AppliedPayment := ⟨giftKey,"Sam",creditor,event "Vollzogene Teilzahlung vor dem formwirksamen Übergang" (calendarTick 440),⟨30000,"EUR"⟩,.yes⟩
private def giftLedger : DebtLedger :=
  let ledger := normal.ledger
  {ledger with
    key := giftKey
    establishedAt := calendarTick 110
    completeThrough := calendarTick 900
    payments := [madeAtGiftTime] }
private def giftDebt : InteriorDebt := {normal with ledger := giftLedger, allocationAppliesTo := giftKey,sellerAnswers := .unknown}
private def giftClaim : CreditorClaim := ⟨giftLedger,creditor,calendarTick 900,.yes⟩
private def earlierGiftOutlay : Outlay := {outlay with sale := calendarGift.key, made := event "Notwendige Aufwendung nach Zusage und vor Heilen" (calendarTick 450)}
private def measuredGiftOutlay (atTime : Tick) : Outlay := {earlierGiftOutlay with
  kind := .other ⟨earlierGiftOutlay.key,atTime,⟨4000,"EUR"⟩,.yes⟩}
private def objectLostOnGift (time : Tick) : RiskEvent := ⟨⟨calendarGift.key,"Veräußertes Gebäude G","Ganzen erfassten Gegenstand"⟩,
  event "Zufälliger Untergang genau dieser Sache" time,.destruction,.yes,.yes,.unknown⟩

private def testNoticeScope : NotificationScope := ⟨calendarGift.key,"Geprüftes Nachlassgericht",.yes⟩
private def giftNoticeAt (t : Tick) : Notice := ⟨calendarGift.key,.buyer,"Ari",testNoticeScope.probateCourt,"Ari",calendarGift.deed,
  event "Gerichtlich festgestellter Eingang der Erwerberanzeige" t,.yes,.yes⟩
private def giftNoticeReview (t : Tick) : NotificationReview := ⟨testNoticeScope,giftClaim,none,some (giftNoticeAt t)⟩

theorem form_healing_sets_the_clock_for_payments_risk_and_notice_under_each_proved_analogy :
    giftScoped.key.effectiveAt = calendarTick 520 ∧
    (giftBase.internalPerformance giftDebt).established = false ∧
    (giftScoped.internalPerformance giftDebt).established = true ∧
    (giftScoped.sellerReimbursement giftDebt madeAtGiftTime).established = true ∧
    moneyAmount (giftScoped.expenseAmount (measuredGiftOutlay (calendarTick 300))) = none ∧
    moneyAmount (giftScoped.expenseAmount (measuredGiftOutlay (calendarTick 520))) = some 4000 ∧
    (giftScoped.accidentalLoss (objectLostOnGift (calendarTick 501))).established false = true ∧
    (giftScoped.accidentalLoss (objectLostOnGift (calendarTick 600))).established = true ∧
    (giftScoped.noticeSubstitution (giftNoticeReview (calendarTick 480))).established false = true ∧
    (giftScoped.noticeSubstitution (giftNoticeReview (calendarTick 560))).established = true ∧
    (InheritanceSaleCorrespondingEffects.Basis.owesNotice {giftScoped with assessment := incompletelyPerformed} (giftNoticeReview (calendarTick 560))).established false = true := by decide +kernel

private def punctualReceipt : PromptReceipt := ⟨realResale.key,buyerNotice.court,buyerNotice.delivery.name,buyerNotice.delivery.atTime,.yes⟩
private def wrongBuyerWithinSameReceipt : NotificationReview :=
  let wrong := {buyerNotice with identifiedBuyer := "Fremde angeblich erwerbende Person"}
  {review with buyerNotice := some wrong}

/-- The two positively asserted versions of the same filed notice name different acquirers. -/
theorem punctuality_rejects_contradictory_contents_and_accepts_the_actual_canonical_receipt :
    (realResale.noticeSubstitution wrongBuyerWithinSameReceipt).established false = true ∧
    (realResale.promptNotice wrongBuyerWithinSameReceipt buyerNotice punctualReceipt).established = false ∧
    (realResale.promptNotice wrongBuyerWithinSameReceipt buyerNotice punctualReceipt).gaps.any (·.evidence == .disputed) = true ∧
    (realResale.promptNotice review buyerNotice punctualReceipt).established = true := by decide +kernel

private def beforeSamsOwnAcquisition : Flow := ⟨saleFromPreviousContract.key, "Mietnutzungen des Nachlasses zwischen dessen ursprünglichem Anfall und Sams Ersterwerb",
  165,195,.benefit,.yes,none⟩
private def afterSamsOwnAcquisition : Flow := {beforeSamsOwnAcquisition with
  position := "Genau bezeichnete Mietnutzungen nach Sams Ersterwerb",startAt := 240,firstExcluded := 290}
private def inventoryAlreadyBeforeSamsFirstAcquisition : InventoryEffect := {roleInventory with
  completed := event "Behauptet bereits als Nachlasserwerber errichtetes eigenes Inventar" 180}

private def linkedEarlierUse : IndependentPriorPeriod := ⟨realResale.key,beforeSamsOwnAcquisition.position,
  beforeSamsOwnAcquisition.startAt,beforeSamsOwnAcquisition.firstExcluded,none,"Sam",.sellerUse,
  "Ausdrücklich zugeordneter früherer Mietanspruch",.yes⟩

private def linkedEarlierInventory : EarlierInventoryCapacity := ⟨realResale.key,claim.account.key,
  inventoryAlreadyBeforeSamsFirstAcquisition.book.id,"Sam",180,"Genau dieses rechtlich geprüfte frühere Amt",.yes⟩

theorem preacquisition_period_and_inventory_need_independently_bound_authority :
    (saleFromPreviousContract.previouslyAcquired buyersDebtSource).established = true ∧
    belongs (realResale.periodicFindings beforeSamsOwnAcquisition) "2385-transferor-keeps-pre-effect-use" = false ∧
    belongs (realResale.periodicFindings beforeSamsOwnAcquisition (some linkedEarlierUse)) "2385-transferor-keeps-pre-effect-use" = true ∧
    belongs (realResale.periodicFindings beforeSamsOwnAcquisition (some {linkedEarlierUse with first := 170})) "2385-transferor-keeps-pre-effect-use" = false ∧
    belongs (realResale.periodicFindings afterSamsOwnAcquisition) "2385-transferor-keeps-pre-effect-use" = true ∧
    (realResale.inventoryEffect inventoryAlreadyBeforeSamsFirstAcquisition claim).established = false ∧
    (realResale.inventoryEffect inventoryAlreadyBeforeSamsFirstAcquisition claim (some linkedEarlierInventory)).established = true ∧
    (realResale.inventoryEffect inventoryAlreadyBeforeSamsFirstAcquisition claim (some {linkedEarlierInventory with preparer := "Fremde Person"})).established = false := by decide +kernel

private def earlyInterest : Flow := ⟨saleFromPreviousContract.key,"Zinsposition mit abgeschlossenem Zeitraum vor dem Erwerb",
  165,195,.interestOnEstateDebt originalClaim,.yes,some normal.ledger.key⟩
private def internallyLinked : InteriorDebt := {normal with affectedPosition := .periodicCharge earlyInterest}

private def provenEarlyInterest : IndependentPriorPeriod := ⟨realResale.key,earlyInterest.position,
  earlyInterest.startAt,earlyInterest.firstExcluded,earlyInterest.debtLink,"Sam",.sellerBurden,
  "Sams konkret zugeordnete frühere Zinsübernahme",.yes⟩

private def onlyContractInternal : InteriorDebt :=
  let independentlyAgreed : AgreedAllocation := .expresslySeller "Verkäufer übernahm die konkret bestimmte Zinsschuld eigenständig" .yes
  {internallyLinked with agreed := independentlyAgreed}

theorem correctly_requires_the_same_earlier_allocation_for_internal_and_external_findings :
    belongs (realResale.periodicFindings earlyInterest) "2385-transferor-bears-pre-effect-ordinary-burden" = false ∧
    (realResale.internalPerformance internallyLinked).established false = false ∧
    (realResale.internalPerformance internallyLinked).established = false ∧
    (realResale.internalPerformance internallyLinked (some provenEarlyInterest)).established false = true ∧
    belongs (realResale.creditorFindings {protection with internalDebt := some internallyLinked})
      "2385-external-liability-despite-proved-nonassumption-internally" = false ∧
    belongs (realResale.creditorFindings {protection with internalDebt := some internallyLinked} (some provenEarlyInterest))
      "2385-external-liability-despite-proved-nonassumption-internally" = true ∧
    belongs (realResale.creditorFindings {protection with internalDebt := some onlyContractInternal})
      "2385-external-liability-despite-proved-nonassumption-internally" = true ∧
    moneyAmount (realResale.creditorAmount {protection with internalDebt := some internallyLinked}) = some 70000 := by decide +kernel

theorem certified_earlier_inventory_is_supported_in_the_report :
    (realResale.inventoryEffect inventoryAlreadyBeforeSamsFirstAcquisition claim (some linkedEarlierInventory)).established = true ∧
    (realResale.inventoryFinding inventoryAlreadyBeforeSamsFirstAcquisition claim (some linkedEarlierInventory)).supported = true ∧
    (realResale.inventoryFinding inventoryAlreadyBeforeSamsFirstAcquisition claim (some linkedEarlierInventory)).eventAt = some 300 ∧
    (realResale.inventoryFinding inventoryAlreadyBeforeSamsFirstAcquisition claim).eventAt = none := by decide +kernel

#print axioms certified_earlier_inventory_is_supported_in_the_report
#print axioms correctly_requires_the_same_earlier_allocation_for_internal_and_external_findings
#print axioms corresponding_payment_and_creditor_claim_keep_the_same_parties_and_balance
#print axioms exact_title_of_the_acquirer_and_inventory_capacity_remain_distinct
#print axioms form_healing_sets_the_clock_for_payments_risk_and_notice_under_each_proved_analogy
#print axioms punctuality_rejects_contradictory_contents_and_accepts_the_actual_canonical_receipt
#print axioms preacquisition_period_and_inventory_need_independently_bound_authority

end GermanLegalLean.Verification.IndependentCorrespondingEstateEffects
