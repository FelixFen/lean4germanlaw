import GermanLegalLean.Statutes.HGB.Commission388
import GermanLegalLean.Statutes.HGB.Commission383Cases

namespace GermanLegalLean.HGB.Commission388
namespace Examples

def commission := Commission383.Examples.contract
def delivery : Delivery :=
  ⟨commission,commission.subjectId,.occurred ⟨date("2026-06-02"),600⟩,.yes,"Fracht KG",.yes,.yes,.yes,.yes,.no⟩
def visibleDamageOmitted : Delivery :=
  { delivery with
    rightsAgainstCarrierPreserved := .no
    conditionDocumented := .no
    principalInformedPromptly := .no
    lossFromOmission := .yes }
def hiddenDamage : Delivery := { visibleDamageOmitted with defectApparentAtDelivery := .no }
def noLoss : Delivery := { visibleDamageOmitted with lossFromOmission := .no }
def disputedCondition : Delivery := { delivery with defectApparentAtDelivery := .disputed }
def wrongGood : Delivery := { delivery with deliveredGood := "Andere Ware" }

def urgent : EmergencySale := ⟨delivery,.yes,.no,.yes,.no,.auction,.no,.yes,.no,.yes,.no,.yes,.yes,.no⟩
def depreciating : EmergencySale :=
  { urgent with
    atRiskOfSpoilage := .no
    laterChangeThreatensDepreciation := .yes
    noTimeToObtainInstruction := .no
    principalDelaysInstructions := .yes
    previousWarning := .yes
    spoilageWithDangerInDelay := .no
    auctionNoticeComplete := .yes
    auctionNoticeImpracticable := .no }
def canAsk : EmergencySale := { urgent with noTimeToObtainInstruction := .no }
def coldStorage : EmergencySale := { urgent with atRiskOfSpoilage := .no }
def authorisedPrivateSale : EmergencySale := { depreciating with method := .privateSale .yes .yes .yes }
def unauthorisedPrivateSale : EmergencySale := { authorisedPrivateSale with method := .privateSale .yes .no .yes }
def futureRiskOpen : EmergencySale := { urgent with noTimeToObtainInstruction := .unknown }
def noWarning : EmergencySale := { depreciating with previousWarning := .no }
def ownAccount : EmergencySale := { urgent with forPrincipalsAccount := .no }
def noSaleReport : EmergencySale := { urgent with promptSaleReport := .no }
def unknownSaleReport : EmergencySale := { urgent with promptSaleReport := .disputed }
def noAuctionInformation : EmergencySale := { depreciating with auctionNoticeComplete := .no }

theorem apparent_condition_triggers_three_separate_preservation_duties :
    delivery.preservedCarrierRights.established ∧ delivery.preservedProof.established ∧ delivery.gavePromptNotice.established ∧
    hiddenDamage.preservedCarrierRights.established false ∧ hiddenDamage.preservedProof.established false ∧
    hiddenDamage.gavePromptNotice.established false := by decide

theorem liability_requires_actual_omission_in_same_delivery_and_caused_loss :
    visibleDamageOmitted.liableForOmission.established ∧ noLoss.liableForOmission.established false ∧
    hiddenDamage.liableForOmission.established false ∧ wrongGood.liableForOmission.established false := by decide

theorem emergency_sale_needs_threat_and_inability_to_obtain_instructions :
    urgent.allowed.established ∧ depreciating.allowed.established ∧ canAsk.allowed.established false ∧
    coldStorage.allowed.established false ∧
    !(futureRiskOpen.allowed.established || futureRiskOpen.allowed.established false) := by decide

theorem sale_mechanism_separates_auction_private_sale_and_warning :
    authorisedPrivateSale.allowed.established ∧ unauthorisedPrivateSale.allowed.established false ∧
    noWarning.allowed.established false ∧ ownAccount.allowed.established false := by decide

theorem auction_information_and_result_notice_are_independent :
    urgent.noticeCompliant.established ∧ authorisedPrivateSale.noticeCompliant.established ∧
    noSaleReport.allowed.established ∧ noSaleReport.noticeCompliant.established false ∧
    noAuctionInformation.noticeCompliant.established false ∧
    !(unknownSaleReport.noticeCompliant.established || unknownSaleReport.noticeCompliant.established false) := by decide

private def row (id description : String) (d : Delivery) (s : EmergencySale) : BGB.PackageCase :=
  let a := d.commission.assessment
  let s := { s with delivery := d }
  ⟨"hgb-commission-388-" ++ id,description,[
    a.finding carrierSource [carrierSource] "Der Kommissionär hat die Rechte gegen den Beförderer gewahrt" (d.preservedCarrierRights),
    a.finding proofSource [proofSource] "Der Kommissionär hat den feststellbaren Ablieferungszustand gesichert" (d.preservedProof),
    a.finding noticeSource [noticeSource] "Der Kommittent wurde unverzüglich vom Ablieferungszustand benachrichtigt" (d.gavePromptNotice),
    a.finding damagesSource [damagesSource] "Eine Pflichtunterlassung hat einen ersatzfähigen Schaden verursacht" (d.liableForOmission),
    a.finding saleSource [saleSource] "Der Notverkauf ist nach §§ 388 Abs. 2 und 373 HGB zulässig" (s.allowed),
    a.finding saleNoticeSource [saleNoticeSource] "Der Kommissionär erfüllt die Informationspflichten zum Notverkauf" (s.noticeCompliant)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "obvious-damage-preserved" "Bei der Ablieferung werden erkennbare Schäden dokumentiert und dem Kommittenten mitgeteilt." delivery urgent,
  row "protection-omitted" "Bei erkennbarer Beschädigung bleiben alle drei gebotenen Schritte aus und ein Schaden entsteht." visibleDamageOmitted urgent,
  row "hidden-damage" "Der Schaden war bei der Ablieferung äußerlich nicht erkennbar." hiddenDamage urgent,
  row "no-causal-loss" "Die unterlassenen Maßnahmen bleiben nachweislich ohne Schaden." noLoss urgent,
  row "defect-disputed" "Ob der Mangel bereits bei Ablieferung äußerlich erkennbar war, ist streitig." disputedCondition urgent,
  row "different-good" "Das abgelieferte Gut gehört nicht zum konkreten Kommissionsauftrag." wrongGood urgent,
  row "await-instructions" "Der Kommittent kann trotz Verderbsgefahr rechtzeitig entscheiden." delivery canAsk,
  row "no-threat" "Das Gut bleibt im bestehenden Zustand haltbar und wertstabil." delivery coldStorage,
  row "later-depreciation" "Eine spätere Veränderung gefährdet den Wert und der Kommittent ist säumig." delivery depreciating,
  row "private-sale-at-market-price" "Eine öffentlich ermächtigte Person verkauft die börsenpreisfähige Ware zum laufenden Preis." delivery authorisedPrivateSale,
  row "seller-not-authorised" "Der freihändige Verkauf erfolgt ohne erforderliche öffentliche Ermächtigung." delivery unauthorisedPrivateSale,
  row "available-time-disputed" "Ob noch Zeit für eine Verfügung bestand, ist ungeklärt." delivery futureRiskOpen,
  row "warning-omitted" "Trotz möglicher und gebotener Androhung wird ohne Warnung versteigert." delivery noWarning,
  row "sale-for-own-account" "Der Kommissionär verkauft auf eigene Rechnung." delivery ownAccount,
  row "sale-report-missing" "Der Notverkauf war zulässig, sein Vollzug wurde gleichwohl nicht mitgeteilt." delivery noSaleReport,
  row "sale-report-disputed" "Ob der Kommittent unverzüglich vom vollzogenen Verkauf erfuhr, ist streitig." delivery unknownSaleReport,
  row "auction-details-missing" "Die Androhung erfolgt, aber die näheren gesetzlichen Angaben zur Versteigerung fehlen." delivery noAuctionInformation
]

end Examples

def package : BGB.Package := ⟨"commission-388","Transportschaden und Notverkauf nach § 388 HGB",Examples.cases⟩

end GermanLegalLean.HGB.Commission388
