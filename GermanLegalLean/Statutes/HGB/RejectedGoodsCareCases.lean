import GermanLegalLean.Statutes.HGB.RejectedGoodsCare

namespace GermanLegalLean.HGB.RejectedGoodsCare
namespace Examples

def review : Review :=
  ⟨CommercialSale.baseline,"Kiste Äpfel",some "Halle",some "Berlin",.occurred ⟨date("2026-12-01"),0⟩,
    .occurred ⟨date("2026-12-02"),0⟩,.yes,.yes,.no,.yes,.no,.yes⟩

def samePlace : Review := {review with dispatchPlace := review.destinationPlace}
def unknownPlace : Review := {review with dispatchPlace := none}
def complaintPending : Review := {review with objectedAt := .occurred ⟨date("2026-12-11"),0⟩}
def wrongShipment : Review := {review with objectionCoversThisShipment := .no}
def sellerHadTime : Review := {review with sellerHadReasonableOpportunity := .yes}
def justifiedRefusal : Review := {review with buyerCustody := .no}
def unjustifiedRefusal : Review := {justifiedRefusal with refusalUnjustified := .yes}
def noFeasibleStorage : Review := {review with safekeepingPossibleAndReasonable := .no}
def custodyDisputed : Review := {review with buyerCustody := .disputed}
def noCare : Review := {review with goodsKeptSafe := .no}
def oneCommercialParty : Review :=
  {review with trade := {review.trade with buyerBusiness := ⟨.no,.no,.no⟩}}

def auction : SelfHelpSale.Procedure := {
  method := .publicAuction .yes
  saleAt := ⟨date("2026-12-03"),0⟩
  threatenedAt := .absent
  perishable := .yes
  dangerInDelay := .yes
  threatImpracticable := .no
  beforeAuction := ⟨.occurred ⟨date("2026-12-02"),3600⟩,.onsite "Markthalle" .yes .yes,.yes,.yes,.no,.no,.yes⟩
  afterSale := ⟨.occurred ⟨date("2026-12-03"),3600⟩,.yes,.no,.yes⟩
}

def emergency : EmergencySale := ⟨review.trade.id,review.item,review.trade.buyer,auction,.yes,.no,.no,.yes⟩
def completedNoticeMissing : EmergencySale :=
  {emergency with
    procedure := {auction with afterSale := {auction.afterSale with givenAt := .absent}}
    completionOmissionCausedDamage := .yes}
def completedNoticeExcused : EmergencySale :=
  {completedNoticeMissing with
    procedure := {auction with afterSale := {auction.afterSale with givenAt := .absent, impracticable := .yes}}}
def priorNoticeMissing : EmergencySale :=
  {emergency with
    procedure := {auction with beforeAuction := {auction.beforeAuction with givenAt := .absent}}
    priorOmissionCausedDamage := .yes}
def privateSale : EmergencySale :=
  {emergency with procedure := {auction with method := .privateSale .yes (.authorisedBroker .yes) .yes}}
def unqualifiedBroker : EmergencySale :=
  {emergency with procedure := {auction with method := .privateSale .yes (.authorisedBroker .no) .yes}}
def stableGoods : EmergencySale := {emergency with procedure := {auction with perishable := .no}}
def saleCanWait : EmergencySale := {emergency with procedure := {auction with dangerInDelay := .no}}
def urgencyUnknown : EmergencySale := {emergency with procedure := {auction with dangerInDelay := .unknown}}
def otherActor : EmergencySale := {emergency with disposingParty := review.trade.seller}
def otherItem : EmergencySale := {emergency with item := "Kiste Birnen"}
def notCompleted : EmergencySale := {emergency with completed := .no}

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem care_requires_bilateral_trade_and_an_objected_shipment_from_elsewhere :
    review.safekeepingDuty.established ∧ samePlace.safekeepingDuty.established false ∧
    complaintPending.safekeepingDuty.established false ∧ wrongShipment.safekeepingDuty.established false ∧
    oneCommercialParty.safekeepingDuty.established false ∧
    !(unknownPlace.safekeepingDuty.established || unknownPlace.safekeepingDuty.established false) := by decide

theorem custody_or_unjustified_refusal_triggers_only_reasonable_temporary_care :
    review.safekeepingFulfilled.established ∧ noCare.safekeepingDuty.established ∧
    noCare.safekeepingFulfilled.established false ∧ sellerHadTime.safekeepingDuty.established false ∧
    justifiedRefusal.safekeepingDuty.established false ∧ unjustifiedRefusal.safekeepingDuty.established ∧
    noFeasibleStorage.safekeepingDuty.established false ∧ !(custodyDisputed.safekeepingDuty.established || custodyDisputed.safekeepingDuty.established false) := by decide

theorem emergency_sale_requires_spoilage_urgency_and_the_correct_buyers_goods :
    (emergency.permitted review).established ∧ (stableGoods.permitted review).established false ∧
    (saleCanWait.permitted review).established false ∧ (emergency.permitted samePlace).established false ∧
    (otherActor.permitted review).established false ∧ (otherItem.permitted review).established false ∧
    !((urgencyUnknown.permitted review).established || (urgencyUnknown.permitted review).established false) := by decide

theorem auction_and_qualified_private_sale_share_the_seller_account_only_on_completion :
    (emergency.partiesMayBid review).established ∧ (privateSale.partiesMayBid review).established false ∧
    (emergency.sellersAccount review).established ∧ (privateSale.sellersAccount review).established ∧
    (unqualifiedBroker.permitted review).established false ∧ (notCompleted.permitted review).established ∧
    (notCompleted.sellersAccount review).established false := by decide

theorem causal_unexcused_notice_omission_is_distinct_from_the_sale_entitlement :
    (emergency.damagesFromNoticeOmission review).established false ∧
    (completedNoticeMissing.damagesFromNoticeOmission review).established ∧
    (completedNoticeMissing.permitted review).established ∧
    (completedNoticeExcused.damagesFromNoticeOmission review).established false ∧
    (priorNoticeMissing.damagesFromNoticeOmission review).established ∧
    (privateSale.auctionInformationRequired review).established false := by decide

private def row (id description : String) (r : Review := review) (s : EmergencySale := emergency) : BGB.PackageCase :=
  let check := r.trade.assessment
  ⟨"hgb-rejected-goods-care-" ++ id,description,[
    check.finding careSource [careSource] "Der Käufer muss die beanstandete Ware einstweilen sichern" r.safekeepingDuty,
    check.finding (careSource ++ ".fulfilled") [careSource] "Der Käufer hat seine vorläufige Sicherungspflicht erfüllt"
      r.safekeepingFulfilled,
    check.finding emergencySource [careSource,emergencySource,SelfHelpSale.auctionSource,SelfHelpSale.privateSource]
      "Der Käufer darf die beanstandete Ware nach dem Verfahren des § 373 HGB notverkaufen lassen" (s.permitted r),
    check.finding SelfHelpSale.accountSource [emergencySource,SelfHelpSale.accountSource]
      "Der vollzogene Notverkauf erfolgt auf Rechnung des Verkäufers" (s.sellersAccount r),
    check.finding SelfHelpSale.biddingSource [emergencySource,SelfHelpSale.biddingSource]
      "Käufer und Verkäufer dürfen bei der öffentlichen Versteigerung mitbieten" (s.partiesMayBid r),
    check.finding SelfHelpSale.priorNoticeSource [emergencySource,SelfHelpSale.priorNoticeSource]
      "Der Käufer muss den Verkäufer vorher über die öffentliche Versteigerung informieren" (s.auctionInformationRequired r),
    check.finding SelfHelpSale.completionNoticeSource [emergencySource,SelfHelpSale.completionNoticeSource]
      "Der Käufer muss den Verkäufer vom vollzogenen Notverkauf unverzüglich benachrichtigen" (s.completionInformationRequired r),
    check.finding SelfHelpSale.damageSource [emergencySource,SelfHelpSale.damageSource]
      "Der Käufer haftet für den durch die unentschuldigte Unterlassung einer Benachrichtigung entstandenen Schaden"
      (s.damagesFromNoticeOmission r)],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "spoiling-shipment" "Der Käufer sichert die beanstandete Sendung und lässt sie bei drohendem Verderb öffentlich versteigern.",
  row "same-place" "Die Lieferung kommt aus demselben Ort." samePlace,
  row "dispatch-location-open" "Der Herkunftsort der Lieferung bleibt offen." unknownPlace,
  row "later-complaint" "Die Beanstandung erfolgt erst nach dem Stichtag." complaintPending,
  row "different-shipment" "Die Beanstandung betrifft eine andere Sendung." wrongShipment,
  row "seller-had-time" "Der Verkäufer hatte genügend Gelegenheit zur eigenen Sicherung." sellerHadTime,
  row "justified-refusal" "Der Käufer verweigert die Entgegennahme berechtigt, bevor er Gewahrsam erlangt." justifiedRefusal,
  row "unjustified-refusal" "Der Käufer verweigert unberechtigt die Entgegennahme der Sendung." unjustifiedRefusal,
  row "storage-infeasible" "Eine sichere Aufbewahrung ist für den Käufer nicht möglich oder unzumutbar." noFeasibleStorage,
  row "custody-disputed" "Der Gewahrsam des Käufers ist streitig." custodyDisputed,
  row "care-omitted" "Der Käufer kommt der bestehenden Sicherungspflicht nicht nach." noCare,
  row "one-commercial-party" "Nur für den Verkäufer ist die Transaktion ein Handelsgeschäft." oneCommercialParty,
  row "no-spoilage" "Die Ware ist keinem Verderb ausgesetzt." (s := stableGoods),
  row "safe-delay" "Der Verkauf kann ohne Gefahr aufgeschoben werden." (s := saleCanWait),
  row "urgency-open" "Die Gefahr durch einen Aufschub bleibt ungeklärt." (s := urgencyUnknown),
  row "wrong-actor" "Die Verkaufsakte nennt den Verkäufer als Notverkäufer." (s := otherActor),
  row "wrong-goods" "Die Versteigerung betrifft andere Ware." (s := otherItem),
  row "private-market-sale" "Ein ermächtigter Handelsmakler veräußert die Ware zum laufenden Marktpreis." (s := privateSale),
  row "unauthorised-broker" "Der Handelsmakler ist nicht zu diesem Verkauf ermächtigt." (s := unqualifiedBroker),
  row "sale-planned" "Der erlaubte Verkauf ist noch nicht vollzogen." (s := notCompleted),
  row "late-notice-causes-loss" "Die versäumte Nachricht vom Verkauf verursacht dem Verkäufer einen Schaden."
    (s := completedNoticeMissing),
  row "notice-impracticable" "Die nachträgliche Benachrichtigung ist untunlich." (s := completedNoticeExcused),
  row "prior-notice-omitted" "Die fehlende vorherige Nachricht von der Versteigerung verursacht einen Schaden."
    (s := priorNoticeMissing)
]

end Examples

def package : BGB.Package := ⟨"rejected-goods-care","§ 379 HGB – Aufbewahrung und Notverkauf beanstandeter Ware",Examples.cases⟩

end GermanLegalLean.HGB.RejectedGoodsCare
