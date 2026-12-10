import GermanLegalLean.Statutes.HGB.Commission393
import GermanLegalLean.Statutes.HGB.Commission383Cases

namespace GermanLegalLean.HGB.Commission393
namespace Examples

def commission := Commission383.Examples.contract
def deferral : Credit :=
  ⟨commission,"Becker Anlagen",.purchasePriceDeferral,.occurred ⟨date("2026-07-07"),0⟩,
    .no,.no,.no,.yes,12000,some 10000,.fixed 11000⟩
def customary : Credit := { deferral with localTradeCustomAtTransaction := .yes }
def prohibited : Credit := { customary with contraryPrincipalDirection := .yes }
def consent : Credit := { deferral with principalConsent := .yes }
def disputed : Credit := { deferral with principalConsent := .disputed }
def customUnknown : Credit := { deferral with localTradeCustomAtTransaction := .unknown }
def advance : Credit := { customary with kind := .advance }
def outsideSale : Credit := { deferral with commission := { commission with direction := .purchase } }
def notGranted : Credit := { deferral with granted := .absent }
def noLowerPrice : Credit := { deferral with hypotheticalCashPriceCents := some 12000 }
def cashUnknown : Credit := { deferral with hypotheticalCashPriceCents := none }
def noDifference : Credit := { deferral with effectiveMinimum := .fixed 9000 }
def noMinimum : Credit := { deferral with effectiveMinimum := .none }
def disputedMinimum : Credit := { deferral with effectiveMinimum := .unresolved }

theorem local_custom_controls_deferral_only_without_opposing_direction :
    customary.customPermits.established ∧ customary.agentBearsRisk.established false ∧
    prohibited.customPermits.established false ∧ prohibited.agentBearsRisk.established ∧
    advance.customPermits.established false ∧ advance.agentBearsRisk.established ∧ advance.immediatePayment.established false := by decide

theorem consent_and_actual_unauthorised_sale_govern_immediate_payment :
    deferral.immediatePayment.established ∧ consent.immediatePayment.established false ∧ notGranted.immediatePayment.established false ∧
    outsideSale.immediatePayment.established false ∧ !(disputed.immediatePayment.established || disputed.immediatePayment.established false) := by decide

theorem cash_price_and_minimum_price_have_separate_roles :
    deferral.lowerCashPrice.established ∧ deferral.additionalDifference.established ∧
    deferral.purchasePriceCents = some 10000 ∧ deferral.differenceCents = some 1000 ∧
    noLowerPrice.lowerCashPrice.established false ∧ noLowerPrice.purchasePriceCents = some 12000 ∧
    noDifference.additionalDifference.established false ∧ noMinimum.additionalDifference.established false ∧
    cashUnknown.purchasePriceCents = none ∧
    !(disputedMinimum.additionalDifference.established || disputedMinimum.additionalDifference.established false) := by decide

private def row (id description : String) (r : Credit) : BGB.PackageCase :=
  let a := r.commission.assessment
  let price := r.purchasePriceCents.map (fun v => s!" ({v} ct)") |>.getD ""
  let difference := r.differenceCents.map (fun v => s!" ({v} ct)") |>.getD ""
  ⟨"hgb-commission-393-" ++ id,description,[
    a.finding riskSource [riskSource] "Der Kommissionär trägt die Gefahr des unbefugten Vorschusses oder Kredits" r.agentBearsRisk,
    a.finding customSource [customSource] "Ortsüblicher Handelsgebrauch befugt zur Kaufpreisstundung" r.customPermits,
    a.finding paymentSource [paymentSource] ("Der Kommissionär schuldet dem Kommittenten sofort den maßgeblichen Kaufpreis" ++ price)
      r.immediatePayment,
    a.finding cashSource [cashSource] ("Der niedrigere Barverkaufspreis ist als Kaufpreis anzusetzen" ++ price) r.lowerCashPrice,
    a.finding differenceSource [differenceSource] ("Ein zusätzlicher Unterschied zum gesetzten Mindestpreis ist nach § 386 auszugleichen" ++ difference)
      r.additionalDifference],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "unauthorised-credit-sale" "Beim unbefugten Kreditverkauf beträgt der Barverkaufspreis 100 Euro und der gesetzte Mindestpreis 110 Euro." deferral,
  row "customary-accommodation" "Der ortsübliche Handelsgebrauch gestattet Stundung und es fehlt eine abweichende Bestimmung." customary,
  row "prohibited-despite-custom" "Eine klare Weisung des Kommittenten verbietet Stundung trotz des Handelsgebrauchs." prohibited,
  row "approved-credit" "Der Kommittent stimmt der konkreten Stundung zu." consent,
  row "consent-disputed" "Ob der Kommittent die Stundung gestattet hat, bleibt streitig." disputed,
  row "local-custom-unresolved" "Ein behaupteter Handelsgebrauch am Geschäftsabschlussort ist ungeklärt." customUnknown,
  row "separate-advance" "Der Kommissionär leistet dem Dritten einen Vorschuss. Ortsübliche Stundung betrifft nur den Kaufpreis." advance,
  row "purchase-instead-of-sale" "Der Kredit betrifft einen Einkauf statt eines Verkaufs durch den Kommissionär." outsideSale,
  row "not-granted" "Der Dritte hat bisher keinen Vorschuss und keinen Kredit erhalten." notGranted,
  row "same-cash-price" "Ein Barverkauf hätte den gleichen Preis erzielt." noLowerPrice,
  row "cash-price-unclear" "Der beim Barverkauf erzielbare Preis lässt sich noch nicht ermitteln." cashUnknown,
  row "above-minimum" "Der niedrigere Barverkaufspreis liegt noch über dem vereinbarten Mindestpreis." noDifference,
  row "no-minimum" "Ein niedrigerer Barverkaufspreis ist belegt, ein Mindestpreis wurde nicht gesetzt." noMinimum,
  row "minimum-disputed" "Die Geltung eines behaupteten Mindestpreises bleibt offen." disputedMinimum
]

end Examples

def package : BGB.Package :=
  ⟨"commission-393","Kommissionsvorschuss, Kreditverkauf und Preisausgleich nach § 393 HGB",Examples.cases⟩

end GermanLegalLean.HGB.Commission393
