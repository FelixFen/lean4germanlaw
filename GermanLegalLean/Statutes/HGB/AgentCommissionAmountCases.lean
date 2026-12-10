import GermanLegalLean.Statutes.HGB.AgentCommissionAmount

namespace GermanLegalLean.HGB.AgentCommissionAmount
namespace Examples

def price : Installment := ⟨9700,300,[⟨1000,.included⟩,⟨500,.chargedSeparatelyToCustomer⟩,⟨1900,.vatDisclosureOnly⟩]⟩
def sale : Review :=
  ⟨⟨"Geschäft B, Rechnung 3",⟨date("2026-03-19"),0⟩,.yes⟩,.yes,.yes,.customary (some ⟨1,20⟩),
    ⟨5,100⟩,.transaction price,0,12900⟩
def fixedRate := { sale with rate := .fixed ⟨1,25⟩ }
def wrongRate := { sale with proposedRate := ⟨7,100⟩ }
def rateOpen := { sale with rate := .customary none }
def deductCash := { sale with proposedBasisCents := 12600 }
def dropFreight := { sale with proposedBasisCents := 11900 }
def addInvoicedCost := { sale with proposedBasisCents := 13400 }
def subtractVat := { sale with proposedBasisCents := 11000 }
def otherPayer := { sale with payableByPrincipalOrCustomer := .no }
def unknownPayer := { sale with payableByPrincipalOrCustomer := .unknown }
def priceUnclear := { price with costs := price.costs ++ [Cost.mk 210 .unresolved] }
def costsOpen := { sale with contract := .transaction priceUnclear }
def rent (cents : Nat) : Installment := ⟨cents,0,[]⟩
def fixedTerm := { sale with contract := .fixedUse [rent 5000,rent 7000,rent 8000], proposedBasisCents := 20000 }
def firstRateOnly := { fixedTerm with proposedBasisCents := 5000 }
def unknownRent := { fixedTerm with payableByPrincipalOrCustomer := .unknown }
def lease := { sale with contract := .indefiniteUse [rent 6500,rent 7000] [⟨[rent 8000],.yes⟩,⟨[rent 8200],.no⟩], proposedBasisCents := 13500 }
def firstAndRenewal := { lease with proposedBasisCents := 21500 }
def extensionPeriod := { lease with period := 1, proposedBasisCents := 8000 }
def afterEnding := { lease with period := 2, proposedBasisCents := 8200 }
def continuationOpen := { extensionPeriod with contract := .indefiniteUse [rent 1000] [⟨[rent 8000],.unknown⟩] }
def unknownType := { sale with contract := .unresolved }

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem rate_cases :
    sale.customaryRate.established ∧
    fixedRate.customaryRate.established false ∧
    wrongRate.customaryRate.established false ∧
    !(rateOpen.customaryRate.established || rateOpen.customaryRate.established false) := by decide

theorem basis_cases :
    sale.proposedBasisCorrect.established ∧
    fixedTerm.proposedBasisCorrect.established ∧
    lease.proposedBasisCorrect.established ∧
    otherPayer.proposedBasisCorrect.established false ∧
    deductCash.proposedBasisCorrect.established false ∧
    !(unknownPayer.proposedBasisCorrect.established || unknownPayer.proposedBasisCorrect.established false) := by decide

theorem cash_cases :
    sale.correctCashTreatment.established ∧
    deductCash.correctCashTreatment.established false ∧
    !(costsOpen.correctCashTreatment.established || costsOpen.correctCashTreatment.established false) := by decide

theorem charges_cases :
    sale.correctCostTreatment.established ∧
    dropFreight.correctCostTreatment.established false ∧
    addInvoicedCost.correctCostTreatment.established false ∧
    !(costsOpen.correctCostTreatment.established || costsOpen.correctCostTreatment.established false) := by decide

theorem vat_cases :
    sale.correctVatTreatment.established ∧
    subtractVat.correctVatTreatment.established false ∧
    !(costsOpen.correctVatTreatment.established || costsOpen.correctVatTreatment.established false) := by decide

theorem duration_cases :
    fixedTerm.fixedPeriod.established ∧
    firstRateOnly.fixedPeriod.established false ∧
    lease.fixedPeriod.established false ∧
    !(unknownRent.fixedPeriod.established || unknownRent.fixedPeriod.established false) := by decide

theorem initial_cases :
    lease.initialIndefinitePeriod.established ∧
    firstAndRenewal.initialIndefinitePeriod.established false ∧
    fixedTerm.initialIndefinitePeriod.established false ∧
    !(unknownType.initialIndefinitePeriod.established || unknownType.initialIndefinitePeriod.established false) := by decide

theorem renewal_cases :
    extensionPeriod.continuedPeriod.established ∧
    afterEnding.continuedPeriod.established false ∧
    lease.continuedPeriod.established false ∧
    !(continuationOpen.continuedPeriod.established || continuationOpen.continuedPeriod.established false) := by decide

private def row (id description : String) (r : Review) : BGB.PackageCase :=
  let a := r.assessment
  ⟨"hgb-agent-commission-amount-" ++ id,description,[
    a.finding rateSource [rateSource] "Mangels festgelegter Höhe entspricht der maßgebliche Satz der üblichen Provision" r.customaryRate,
    a.finding basisSource [basisSource] "Die vorgeschlagene Grundlage entspricht der geschuldeten Gegenleistung" r.proposedBasisCorrect,
    a.finding cashSource [cashSource] "Der tatsächlich gewährte Barzahlungsnachlass ist in der Bemessungsgrundlage enthalten" r.correctCashTreatment,
    a.finding chargesSource [chargesSource] "Enthaltene Nebenkosten zählen mit, dem Dritten gesondert berechnete Nebenkosten bleiben außen vor" r.correctCostTreatment,
    a.finding vatSource [vatSource] "Der bloß steuerrechtliche Ausweis der Umsatzsteuer lässt diese in der Bemessungsgrundlage" r.correctVatTreatment,
    a.finding durationSource [durationSource] "Das gesamte Entgelt der festen Gebrauchsüberlassungs- oder Nutzungsdauer ist anzusetzen" r.fixedPeriod,
    a.finding initialSource [initialSource] "Der erste Berechnungsabschnitt endet beim frühestmöglichen Kündigungstermin des Dritten" r.initialIndefinitePeriod,
    a.finding renewalSource [renewalSource] "Weiteres Entgelt ist für einen tatsächlich fortgesetzten Kündigungsabschnitt provisionsfähig" r.continuedPeriod],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "invoice" "Ein Skonto, enthaltene Fracht, gesondert berechnete Verpackung und Pflichtausweis der Umsatzsteuer treffen zusammen." sale,
  row "agreed-rate" "Ein bestimmter Provisionssatz ist vereinbart." fixedRate,
  row "wrong-rate" "Der angesetzte Satz übersteigt den festgestellten üblichen Satz." wrongRate,
  row "rate-open" "Die Höhe ist nicht bestimmt und der übliche Satz ist ungeklärt." rateOpen,
  row "net-after-discount" "Die vorgeschlagene Basis zieht das Skonto ab." deductCash,
  row "deduct-freight" "Der Vorschlag zieht im Preis enthaltene Fracht ab." dropFreight,
  row "add-extra-charge" "Die zusätzlich und gesondert berechnete Verpackung wird zu Unrecht hinzugerechnet." addInvoicedCost,
  row "deduct-vat" "Bloß steuerrechtlich ausgewiesene Umsatzsteuer wird abgezogen." subtractVat,
  row "other-payer" "Das angegebene Entgelt ist weder vom Dritten noch vom Unternehmer zu leisten." otherPayer,
  row "payer-open" "Ob die angegebene Gegenleistung vom Dritten oder Unternehmer geschuldet wird, ist ungeklärt." unknownPayer,
  row "costs-open" "Die Rechnungsbehandlung eines weiteren Kostenbestandteils ist ungeklärt." costsOpen,
  row "fixed-term" "Alle drei ungleichen Raten der Festlaufzeit zählen zum Entgelt." fixedTerm,
  row "one-rate" "Für den Festvertrag wird bloß das Entgelt einer Rate angesetzt." firstRateOnly,
  row "rent-open" "Bei fester Vertragsdauer bleibt die Schuldnerschaft für die Entgelte offen." unknownRent,
  row "first-window" "Der unbefristete Nutzungsvertrag hat zwei Raten bis zum ersten Kündigungstermin des Dritten." lease,
  row "overlong-window" "Die erste Berechnung nimmt auch den folgenden Abschnitt vorweg." firstAndRenewal,
  row "extension" "Das Nutzungsverhältnis besteht im ersten Verlängerungsabschnitt zu neuem Entgelt fort." extensionPeriod,
  row "terminated" "Nach dem folgenden Termin wird der Vertrag nicht fortgeführt." afterEnding,
  row "continuation-open" "Ob der Vertrag über den Kündigungstermin hinaus fortbesteht, ist offen." continuationOpen,
  row "contract-open" "Die für den ersten Zeitraum maßgebliche Vertragsart ist ungeklärt." unknownType
]

end Examples

def package : BGB.Package :=
  ⟨"agent-commission-amount","Satz, Entgelt und Bemessungszeiträume der Provision nach § 87b HGB",Examples.cases⟩

end GermanLegalLean.HGB.AgentCommissionAmount
