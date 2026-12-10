import GermanLegalLean.Statutes.HGB.StorageGoodsReceipt
import GermanLegalLean.Statutes.HGB.StorageContractCases

namespace GermanLegalLean.HGB.StorageGoodsReceipt
namespace Examples

def regular : Receipt :=
  ⟨StorageContract.Examples.commercial,.yes,.occurred ⟨date("2026-03-10"),0⟩,.yes,.no,.yes⟩
def defective : Receipt := { regular with damagedAtReceipt := .no, defectiveAtReceipt := .yes }
def goodCondition : Receipt := { regular with damagedAtReceipt := .no }
def hiddenDamage : Receipt := { regular with externallyApparentAtReceipt := .no }
def apparentOpen : Receipt := { regular with externallyApparentAtReceipt := .disputed }
def notSent : Receipt := { regular with sentToWarehouse := .no }
def notReceived : Receipt := { regular with received := .absent }
def preservation : Safeguards := ⟨.occurred ⟨date("2026-03-10"),1000⟩,.yes,.yes⟩
def onlyRights : Safeguards := { preservation with evidencePreserved := .no }
def onlyEvidence : Safeguards := { preservation with rightsPreserved := .no }
def notice : Notice := ⟨regular.contract.depositor,.occurred ⟨date("2026-03-10"),2000⟩,.yes,.yes⟩
def lateNotice : Notice := { notice with sent := .occurred ⟨date("2026-04-10"),0⟩, withoutCulpableDelay := .no }
def thirdPartyNotice : Notice := { notice with recipient := "Frachtführer" }
def mistakenDate : Notice := { notice with sent := .occurred ⟨date("2026-03-09"),0⟩ }

theorem section_470_requires_sent_goods_apparent_at_receipt :
    (regular.dutiesTriggered rightsSource).established ∧ (defective.dutiesTriggered rightsSource).established ∧
    (goodCondition.dutiesTriggered rightsSource).established false ∧
    (hiddenDamage.dutiesTriggered rightsSource).established false ∧
    (notSent.dutiesTriggered rightsSource).established false ∧ (notReceived.dutiesTriggered rightsSource).established false ∧
    !((apparentOpen.dutiesTriggered rightsSource).established ||
      (apparentOpen.dutiesTriggered rightsSource).established false) := by decide

theorem rights_preservation_and_notice_are_distinct_and_cumulative :
    (preservation.complies regular).established ∧ (notice.complies regular).established ∧
    (onlyRights.complies regular).established false ∧ (onlyEvidence.complies regular).established false ∧
    (lateNotice.complies regular).established false ∧ (thirdPartyNotice.complies regular).established false ∧
    (mistakenDate.complies regular).established false := by decide

private def row (id details : String) (r : Receipt)
    (steps : Safeguards := preservation) (message : Notice := notice) : BGB.PackageCase :=
  let check := r.contract.assessment
  ⟨"hgb-storage-goods-receipt-" ++ id,details,[
    check.finding "apparent-receipt-defect" [rightsSource,noticeSource] "Die Empfangspflichten wurden ausgelöst"
      (r.dutiesTriggered rightsSource),
    check.finding rightsSource [rightsSource] "Der Lagerhalter hat die Schadensersatzansprüche des Einlagerers gesichert"
      (steps.complies r),
    check.finding noticeSource [noticeSource] "Der Lagerhalter hat den Einlagerer unverzüglich benachrichtigt"
      (message.complies r)],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "visible-damage" "Ein zugesandtes Paket weist beim Empfang erkennbare Schäden auf. Der Lagerhalter sichert Ansprüche und meldet den Zustand." regular,
  row "visible-defect" "Die Ware zeigt einen äußerlich erkennbaren Sachmangel ohne Beschädigung." defective,
  row "good-condition" "Die Ware zeigt bei Empfang weder Schaden noch Mangel." goodCondition,
  row "hidden-damage" "Ein bereits bestehender Schaden war von außen nicht erkennbar." hiddenDamage,
  row "visibility-disputed" "Die Erkennbarkeit der Beschädigung bei Empfang ist streitig." apparentOpen,
  row "not-dispatched" "Die Ware wurde dem Lagerhalter nicht zugesandt." notSent,
  row "not-received" "Der Lagerhalter hat die zugesandte Ware noch nicht erhalten." notReceived,
  row "evidence-not-preserved" "Der Lagerhalter meldet den Zustand, sichert aber keine Beweise." regular (steps := onlyRights),
  row "rights-not-preserved" "Der Lagerhalter dokumentiert den Schaden, unterlässt aber die erforderliche Rechtswahrung." regular (steps := onlyEvidence),
  row "late-notice" "Der Lagerhalter benachrichtigt den Einlagerer erst einen Monat später." regular (message := lateNotice),
  row "wrong-recipient" "Der Lagerhalter meldet den Empfangsschaden nur dem Frachtführer." regular (message := thirdPartyNotice),
  row "notice-before-receipt" "Die angeführte Nachricht datiert vor dem Empfang." regular (message := mistakenDate)
]

end Examples

def package : BGB.Package := ⟨"storage-goods-receipt","Anspruchssicherung und Benachrichtigung bei Empfang nach § 470 HGB",Examples.cases⟩

end GermanLegalLean.HGB.StorageGoodsReceipt
