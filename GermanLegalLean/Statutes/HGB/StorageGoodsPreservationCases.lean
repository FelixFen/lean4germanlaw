import GermanLegalLean.Statutes.HGB.StorageGoodsPreservation
import GermanLegalLean.Statutes.HGB.StorageContractCases

namespace GermanLegalLean.HGB.StorageGoodsPreservation
namespace Examples

open BGB.AvoidanceGrounds (Observation)


def contract := StorageContract.Examples.commercial
def inspection : Visit := ⟨contract,contract.depositor,.inspection,.yes,.no⟩
def sampling : Visit := { inspection with purpose := .takeSample }
def ownMaintenance : Visit := { inspection with purpose := .maintenance, worksNecessary := .yes }
def otherPurpose : Visit := { inspection with purpose := .other }
def afterHours : Visit := { inspection with businessHours := .no }
def hoursUnknown : Visit := { inspection with businessHours := .unknown }
def unnecessaryWork : Visit := { ownMaintenance with worksNecessary := .no }
def outsider : Visit := { inspection with visitor := "Unbeteiligte Person" }
def pooling : Maintenance := ⟨contract,.yes,.yes⟩
def keepingSeparate : Maintenance := { pooling with pooledStorage := .no }
def needless : Maintenance := { pooling with requiredToPreserve := .no }

def threatened : Deterioration :=
  ⟨contract,.occurred ⟨date("2026-03-01"),0⟩,.occurred ⟨date("2026-03-08"),0⟩,
    .no,.yes,.no,.yes,.no,.notIssued⟩
def completedChange : Deterioration := { threatened with changeOccurred := .yes, changeExpected := .no }
def fireRisk : Deterioration := { threatened with goodsDamageExpected := .no, warehouseDamageExpected := .yes }
def noChange : Deterioration := { threatened with changeExpected := .no }
def noExpectedHarm : Deterioration := { threatened with goodsDamageExpected := .no }
def beforeReceipt : Deterioration := { threatened with riskAssessedAt := .occurred ⟨date("2026-02-28"),0⟩ }
def withPaper : Deterioration := { threatened with receiptStatus := .issued "Jansen" .yes }
def legitimacyOpen : Deterioration := { threatened with receiptStatus := .issued "Jansen" .disputed }

def inquiry : Directions := ⟨contract.depositor,.occurred ⟨date("2026-03-08"),1000⟩,.yes,.yes,.yes,.yes⟩
def knownHolderInquiry : Directions := { inquiry with recipient := "Jansen" }
def plainNoticeOnly : Directions := { inquiry with instructionsRequested := .no }
def instructionsAvailable : Directions := { inquiry with unobtainableWithinAppropriateTime := .no }
def instructionsOpen : Directions := { inquiry with unobtainableWithinAppropriateTime := .unknown }

def saleAt : Observation := .occurred ⟨date("2026-03-12"),4500⟩
def warning : SaleMessage := ⟨"Jansen",.occurred ⟨date("2026-03-11"),0⟩,.yes⟩
def details : SaleMessage := ⟨"Jansen",.occurred ⟨date("2026-03-11"),500⟩,.yes⟩
def confirmation : SaleMessage := ⟨"Jansen",.occurred ⟨date("2026-03-12"),7000⟩,.yes⟩
def auction : Sale :=
  ⟨.publicAuction .yes,saleAt,.yes,warning,.no,.no,.no,details,.no,confirmation,.no,.yes⟩
def unauthorizedAuction : Sale := { auction with method := .publicAuction .no }
def wrongSaleRecipient : Sale := { auction with warning := { warning with recipient := contract.depositor } }
def wrongCompletionRecipient : Sale := { auction with completion := { confirmation with recipient := contract.depositor } }
def noWarning : Sale := { auction with warning := { warning with atTime := .absent } }
def perishableEmergency : Sale := { noWarning with perishable := .yes, dangerInDelay := .yes }
def perishableWithoutUrgency : Sale := { noWarning with perishable := .yes }
def missingAuctionDetails : Sale := { auction with auctionDetails := { details with atTime := .absent } }
def privateSale : Sale := { missingAuctionDetails with method := .privateSale .yes .yes .yes }
def unauthorizedPrivateSale : Sale := { privateSale with method := .privateSale .yes .no .yes }
def excessiveSale : Sale := { auction with objectivelyAppropriate := .no }
def lateConfirmation : Sale := { auction with completionPrompt := .no }

set_option maxHeartbeats 850000

theorem business_hours_and_purpose_bound_the_depositors_access :
    inspection.mustBeAllowed.established ∧ sampling.mustBeAllowed.established ∧
    ownMaintenance.mustBeAllowed.established ∧ afterHours.mustBeAllowed.established false ∧
    unnecessaryWork.mustBeAllowed.established false ∧ outsider.mustBeAllowed.established false ∧
    otherPurpose.mustBeAllowed.established false ∧
    !(hoursUnknown.mustBeAllowed.established || hoursUnknown.mustBeAllowed.established false) := by decide

theorem necessary_maintenance_is_permitted_and_required_for_pooled_goods :
    pooling.warehouseMayAct.established ∧ pooling.warehouseMustAct.established ∧
    keepingSeparate.warehouseMayAct.established ∧ keepingSeparate.warehouseMustAct.established false ∧
    needless.warehouseMayAct.established false := by decide

theorem post_receipt_changes_require_notice_to_the_proper_recipient_and_request_for_instructions :
    (inquiry.complies threatened).established ∧ (inquiry.complies completedChange).established ∧
    (inquiry.complies fireRisk).established ∧ (inquiry.complies noChange).established false ∧
    (inquiry.complies noExpectedHarm).established false ∧ (inquiry.complies beforeReceipt).established false ∧
    (knownHolderInquiry.complies withPaper).established ∧ (inquiry.complies withPaper).established false ∧
    (plainNoticeOnly.complies threatened).established false := by decide

theorem lack_of_timely_directions_requires_objectively_appropriate_measures :
    (inquiry.appropriateMeasuresTaken threatened saleAt .yes).established ∧
    (inquiry.appropriateMeasuresTaken threatened saleAt .no).established false ∧
    (instructionsAvailable.mustTakeMeasures threatened).established false ∧
    !((instructionsOpen.mustTakeMeasures threatened).established ||
      (instructionsOpen.mustTakeMeasures threatened).established false) := by decide

theorem sale_requires_justified_intervention_prescribed_method_and_notices :
    (auction.complies withPaper knownHolderInquiry).established ∧
    (unauthorizedAuction.complies withPaper knownHolderInquiry).established false ∧
    (wrongSaleRecipient.complies withPaper knownHolderInquiry).established false ∧
    (wrongCompletionRecipient.complies withPaper knownHolderInquiry).established false ∧
    (missingAuctionDetails.complies withPaper knownHolderInquiry).established false ∧
    (excessiveSale.complies withPaper knownHolderInquiry).established false ∧
    (lateConfirmation.complies withPaper knownHolderInquiry).established false := by decide

theorem urgency_and_private_sale_are_bounded_exceptions :
    (perishableEmergency.complies withPaper knownHolderInquiry).established ∧
    (perishableWithoutUrgency.complies withPaper knownHolderInquiry).established false ∧
    (privateSale.complies withPaper knownHolderInquiry).established ∧
    (unauthorizedPrivateSale.complies withPaper knownHolderInquiry).established false := by decide

private def row (id description : String) (v : Visit := inspection) (m : Maintenance := pooling)
    (r : Deterioration := withPaper) (d : Directions := knownHolderInquiry) (s : Sale := auction)
    (preservationAppropriate : Evidence := .yes) : BGB.PackageCase :=
  let check := r.contract.assessment
  ⟨"hgb-storage-goods-preservation-" ++ id,description,[
    check.finding accessSource [accessSource] "Der Lagerhalter muss die bezeichnete Handlung des Einlagerers gestatten" v.mustBeAllowed,
    check.finding "own-works-permission" [ownWorksSource] "Der Lagerhalter darf die notwendigen Arbeiten selbst vornehmen" m.warehouseMayAct,
    check.finding ownWorksSource [ownWorksSource] "Der Lagerhalter muss die notwendigen Arbeiten im Sammellager selbst vornehmen" m.warehouseMustAct,
    check.finding directionsSource [directionsSource] "Der Lagerhalter hat den richtigen Adressaten unverzüglich informiert und Weisungen eingeholt"
      (d.complies r),
    check.finding measuresSource [measuresSource] "Bei nicht zu erlangenden Weisungen trifft der Lagerhalter angemessene Maßnahmen"
      (d.appropriateMeasuresTaken r saleAt preservationAppropriate),
    check.finding saleSource [saleSource] "Selbsthilfeverkauf und Benachrichtigungen genügen den Anforderungen"
      (s.complies r d)],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "regular" "Der Einlagerer besichtigt das Gut während der Geschäftsstunden. Notwendige Maßnahmen und Verkauf im Sammellager erfüllen die Voraussetzungen.",
  row "sampling" "Der Einlagerer entnimmt während der Geschäftsstunden eine Probe." (v := sampling),
  row "after-hours" "Der Einlagerer erscheint außerhalb der Geschäftsstunden." (v := afterHours),
  row "hours-open" "Die Geschäftsstunden für den Besuch sind ungeklärt." (v := hoursUnknown),
  row "unnecessary-work" "Die beantragten Arbeiten sind für die Erhaltung nicht notwendig." (v := unnecessaryWork),
  row "separate-storage" "Bei Einzellagerung ist die Erhaltungsarbeit notwendig. Die besondere Selbstvornahmepflicht aus Sammellagerung greift nicht." (m := keepingSeparate),
  row "no-work-needed" "Die erwogene Arbeit trägt nicht zur Erhaltung des Gutes bei." (m := needless),
  row "forecast-damage" "Ein erwarteter Schaden am Gut löst die Unterrichtung des Einlagerers aus." (r := threatened) (d := inquiry),
  row "threat-to-warehouse" "Eine befürchtete Veränderung gefährdet den Lagerhalter, ohne das Gut zu beschädigen." (r := fireRisk) (d := inquiry),
  row "no-goods-change" "Das Risiko beruht auf einer bloßen Umlagerung ohne Veränderung am Gut." (r := noChange) (d := inquiry),
  row "before-receipt" "Der beschriebene Befund wurde vor Empfang der Ware festgestellt." (r := beforeReceipt) (d := inquiry),
  row "depositor-instead-of-holder" "Trotz Lagerscheins bittet der Lagerhalter nur den Einlagerer um Weisungen." (d := inquiry),
  row "legitimation-open" "Die Legitimationsstellung des zuletzt bekannten Besitzers des Lagerscheins ist streitig." (r := legitimacyOpen),
  row "notified-only" "Der Lagerhalter zeigt die Veränderung an, ohne Weisungen einzuholen." (r := threatened) (d := plainNoticeOnly),
  row "timely-instructions" "Weisungen sind innerhalb der angemessenen Zeit zu erhalten." (d := instructionsAvailable),
  row "instructions-open" "Ob Weisungen rechtzeitig zu erhalten sind, bleibt ungeklärt." (d := instructionsOpen),
  row "disproportionate-intervention" "Die ohne Weisung umgesetzte Maßnahme ist objektiv unangemessen." (preservationAppropriate := .no),
  row "warning-to-depositor" "Der Lagerhalter droht den Verkauf dem Einlagerer statt dem bekannten legitimierten Besitzer an." (s := wrongSaleRecipient),
  row "completion-to-depositor" "Der Lagerhalter meldet den vollzogenen Verkauf dem falschen Empfänger." (s := wrongCompletionRecipient),
  row "unauthorized-auction" "Die Person, die die Auktion durchführt, ist nicht zur öffentlichen Versteigerung befugt." (s := unauthorizedAuction),
  row "no-auction-details" "Die vorgeschriebenen Versteigerungsinformationen fehlen." (s := missingAuctionDetails),
  row "perishable-urgency" "Wegen drohenden Verderbs und Gefahr im Verzug unterbleibt die Androhung." (s := perishableEmergency),
  row "perishable-without-urgency" "Die Ware ist verderblich. Eine besondere Gefahr bei Abwarten besteht nicht." (s := perishableWithoutUrgency),
  row "private-sale" "Marktpreis, öffentlich befugte Person und laufender Preis tragen den freihändigen Verkauf." (s := privateSale),
  row "unauthorized-private-sale" "Die mit dem freihändigen Verkauf beauftragte Person ist nicht öffentlich dazu befugt." (s := unauthorizedPrivateSale),
  row "inappropriate-sale" "Eine Erhaltungsmaßnahme war nötig, der gewählte Verkauf war unangemessen." (s := excessiveSale),
  row "late-completion" "Der Lagerhalter gibt erst verspätet Nachricht vom vollzogenen Verkauf." (s := lateConfirmation)
]

end Examples

def package : BGB.Package :=
  ⟨"storage-goods-preservation","Erhaltung, Weisungen und Selbsthilfeverkauf nach § 471 HGB",Examples.cases⟩

end GermanLegalLean.HGB.StorageGoodsPreservation
