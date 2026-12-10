import GermanLegalLean.Statutes.HGB.CommercialRemuneration
import GermanLegalLean.Statutes.HGB.CommercialTransactionCases

namespace GermanLegalLean.HGB.CommercialRemuneration
namespace Examples

open CommercialTransaction.Examples (merchant customer assessment)

def base : Review := {
  assess := assessment, merchant := merchant, recipient := customer.id
  service := .occurred ⟨date("2026-04-04"),0⟩, businessServiceForRecipient := .yes,
  storage := .no, remunerationOtherwiseAgreed := .no, place := "Bremen",
  usualCommissionMinor := some 4500, usualStorageMinor := some 6800
  outlay := .occurred ⟨date("2026-04-10"),5230⟩, advanceKind := .advance
  outlayForRecipientInBusiness := .yes, interestOtherwiseAgreed := .no
}
def warehouse := { base with storage := .yes }
def storageDisputed := { warehouse with storage := .disputed }
def priceDisputed := { warehouse with usualStorageMinor := none }
def agreed := { warehouse with remunerationOtherwiseAgreed := .yes }
def unsolicited := { base with businessServiceForRecipient := .no }
def uncertainService := { base with businessServiceForRecipient := .unknown }
def nonMerchant := { base with merchant := customer, recipient := merchant.id }
def noOutlay := { base with outlay := .absent }
def laterOutlay := { base with outlay := .occurred ⟨date("2027-01-01"),0⟩ }
def unrelatedExpense := { base with advanceKind := .unrelated }
def uncertainExpense := { base with advanceKind := .unresolved }

set_option maxHeartbeats 600000

theorem customary_commission_and_storage_amount_follow_the_distinct_services :
    base.commission.established ∧ base.commissionMinor = some 4500 ∧ base.storageFee.established false ∧
    warehouse.storageFee.established ∧ warehouse.storageMinor = some 6800 ∧
    priceDisputed.storageFee.established ∧ priceDisputed.storageMinor = none ∧
    !(storageDisputed.storageFee.established || storageDisputed.storageFee.established false) := by decide

theorem a_qualifying_service_for_another_requires_merchant_performance :
    agreed.commission.established false ∧ unsolicited.commission.established false ∧
    nonMerchant.commission.established false ∧
    !(uncertainService.commission.established || uncertainService.commission.established false) := by decide

theorem interest_on_business_outlays_begins_on_performance :
    base.interestFromPerformance.established ∧ base.accrualStart.map (fun t => t.second.val) = some 0 ∧
    noOutlay.interestFromPerformance.established false ∧ laterOutlay.interestFromPerformance.established false ∧
    unrelatedExpense.interestFromPerformance.established false ∧
    !(uncertainExpense.interestFromPerformance.established || uncertainExpense.interestFromPerformance.established false) := by decide

private def row (id description : String) (r : Review) : BGB.PackageCase :=
  ⟨"hgb-commercial-remuneration-" ++ id,description,[
    r.assess.finding commissionSource [commissionSource] "Für die Leistung kann ortsübliche Provision gefordert werden" r.commission,
    r.assess.finding storageSource [storageSource] "Für die Aufbewahrung kann ortsübliches Lagergeld gefordert werden" r.storageFee,
    r.assess.finding performanceSource [performanceSource] "Die vermögenswerte Leistung ist ab dem Tag ihrer Erbringung zu verzinsen"
      r.interestFromPerformance
  ],r.assess.asOf.tick?,[],[]⟩

def cases := [
  row "business-service" "Eine Kauffrau leistet betrieblich Dienste ohne abweichende Vergütungsabrede und zahlt einen Vorschuss." base,
  row "storage" "Eine betriebliche Aufbewahrung ist erbracht und ihr ortsüblicher Satz ist festgestellt." warehouse,
  row "storage-disputed" "Die Parteien streiten darüber, ob die übernommene Tätigkeit eine Aufbewahrung ist." storageDisputed,
  row "price-open" "Der Anspruch auf Lagergeld steht fest, der ortsübliche Satz ist offen." priceDisputed,
  row "agreed-remuneration" "Die Parteien haben die Vergütung abschließend geregelt." agreed,
  row "unsolicited" "Für die gegen den Empfängerwillen erbrachte Tätigkeit gibt es keine tragfähige Grundlage." unsolicited,
  row "service-open" "Die Grundlage für eine vergütungspflichtige Tätigkeit bleibt offen." uncertainService,
  row "no-merchant" "Die Leistung erbringt eine nichtkaufmännische Person." nonMerchant,
  row "no-outlay" "Ein Vorschuss ist verabredet, wurde bis zum Prüfzeitpunkt jedoch nicht geleistet." noOutlay,
  row "later-outlay" "Eine Auslage wird erst nach dem Prüfzeitpunkt geleistet." laterOutlay,
  row "unrelated-outlay" "Die erfasste Überweisung ist keine vermögenswerte Leistung im Sinne des § 354 Abs. 2 HGB." unrelatedExpense,
  row "outlay-open" "Die Art der behaupteten vermögenswerten Leistung ist ungeklärt." uncertainExpense
]

end Examples

def package : BGB.Package :=
  ⟨"commercial-remuneration","Provision, Lagergeld und Leistungszinsen nach § 354 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialRemuneration
