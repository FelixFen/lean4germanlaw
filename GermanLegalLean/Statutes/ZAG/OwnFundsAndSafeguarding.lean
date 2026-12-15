import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.ZAG.OwnFundsAndSafeguarding

open BGB (Branch Package PackageCase)

abbrev ownFundsSource := "zag.15.1.1.own-funds-not-below-higher-of-initial-and-computed-amount"
abbrev reportingSource := "zag.15.2.1.quarterly-own-funds-reporting"
abbrev deviationSource := "zag.15.2.3.deviation-up-to-20-percent"
abbrev insuranceSource := "zag.16.1.1.payment-initiation-liability-insurance-required"
abbrev safeguardingSource := "zag.17.1.1.safeguard-received-funds-by-method-1-or-2"
abbrev emoneySource := "zag.18.0.1.emoney-funds-secured-within-five-business-days"

structure Facts where
  institution : String
  ownFundsEuros : Nat
  requiredOwnFundsEuros : Nat
  monthsSinceReport : Nat
  reportSubmitted : Evidence
  deviationPercent : Nat
  deviationPrescribed : Evidence
  providesPaymentInitiation : Evidence
  liabilityInsuranceConcluded : Evidence
  fundsReceivedForSafeguarding : Evidence
  safeguardingMethod : Nat
  paidViaPaymentInstrument : Evidence
  businessDaysToSecure : Nat
  deriving Repr

/-- Die Eigenmittel dürfen nicht unter dem jeweils höheren Betrag aus Anfangskapital und berechneter Eigenmittelanforderung liegen. -/
def Facts.ownFundsSufficient (f : Facts) : Bool :=
  f.requiredOwnFundsEuros ≤ f.ownFundsEuros

/-- Die Sicherung entgegengenommener Geldbeträge erfolgt nach Methode 1 oder 2. -/
def Facts.methodValid (f : Facts) : Bool :=
  f.safeguardingMethod == 1 || f.safeguardingMethod == 2

def Facts.ownFundsOk (f : Facts) : Guard := .all [
  .check "Die Eigenmittel des Instituts liegen nicht unter dem jeweils höheren Betrag aus Anfangskapital und berechneter Eigenmittelanforderung"
    f.ownFundsSufficient]

def Facts.quarterlyReporting (f : Facts) : Guard := .all [
  .fact "Die für die Überprüfung der angemessenen Eigenmittelausstattung erforderlichen Angaben wurden der Bundesanstalt und der Deutschen Bundesbank vierteljährlich eingereicht"
    f.reportSubmitted [reportingSource],
  .check "Seit der Meldung sind höchstens drei Monate vergangen" (f.monthsSinceReport ≤ 3)]

def Facts.deviationWithin20Percent (f : Facts) : Guard := .all [
  .check "Die Abweichung beträgt höchstens 20 Prozent von den Solvabilitätsgrundsätzen"
    (f.deviationPercent ≤ 20),
  .fact "Die Bundesanstalt hat vorgeschrieben, dass die Eigenmittelunterlegung einem Betrag entsprechen muss, der von den Solvabilitätsgrundsätzen abweicht"
    f.deviationPrescribed [deviationSource]]

def Facts.paymentInitiationInsurance (f : Facts) : Guard := .all [
  .fact "Das Institut erbringt Zahlungsauslösedienste"
    f.providesPaymentInitiation [insuranceSource],
  .fact "Eine Berufshaftpflichtversicherung oder eine andere gleichwertige Garantie ist abgeschlossen und wird während der Gültigkeitsdauer der Erlaubnis aufrechtzuerhalten sein"
    f.liabilityInsuranceConcluded [insuranceSource]]

def Facts.safeguarding (f : Facts) : Guard := .all [
  .fact "Geldbeträge wurden von Zahlungsdienstnutzern oder über einen anderen Zahlungsdienstleister für die Ausführung von Zahlungsvorgängen oder die Ausgabe von E-Geld entgegengenommen"
    f.fundsReceivedForSafeguarding [safeguardingSource],
  .check "Die entgegengenommenen Geldbeträge werden nach Methode 1 oder 2 gesichert" f.methodValid]

def Facts.emoneySecuringWithinFiveDays (f : Facts) : Guard := .all [
  .fact "Geldbeträge wurden zum Zweck der Ausgabe von E-Geld durch Zahlung mittels eines Zahlungsinstruments entgegengenommen"
    f.paidViaPaymentInstrument [emoneySource],
  .check "Die Geldbeträge werden spätestens fünf Geschäftstage nach Ausgabe des E-Geldes gesichert"
    (f.businessDaysToSecure ≤ 5)]

def Facts.findings (f : Facts) : List (Branch String) :=
  [⟨"zag-15-own-funds-sufficient", [ownFundsSource], f.institution,
     s!"Eigenmittel von {f.ownFundsEuros} Euro erreichen den maßgebenden höheren Betrag von {f.requiredOwnFundsEuros} Euro", f.ownFundsOk, none⟩,
   ⟨"zag-15-quarterly-reporting", [reportingSource], f.institution,
     s!"Vierteljährlich eingereichte Angaben zur Eigenmittelausstattung, vor {f.monthsSinceReport} Monaten gemeldet", f.quarterlyReporting, none⟩,
   ⟨"zag-15-deviation-20-percent", [deviationSource], f.institution,
     s!"Von der Bundesanstalt vorgeschriebene Abweichung von {f.deviationPercent} Prozent von den Solvabilitätsgrundsätzen", f.deviationWithin20Percent, none⟩,
   ⟨"zag-16-payment-initiation-insurance", [insuranceSource], f.institution,
     "Berufshaftpflichtversicherung oder andere gleichwertige Garantie ist abzuschließen und aufrechtzuerhalten", f.paymentInitiationInsurance, none⟩,
   ⟨"zag-17-safeguarding-method", [safeguardingSource], f.institution,
     s!"Entgegengenommene Geldbeträge sind nach Methode {f.safeguardingMethod} zu sichern", f.safeguarding, none⟩,
   ⟨"zag-18-emoney-five-business-days", [emoneySource], f.institution,
     s!"Für die Ausgabe von E-Geld entgegengenommene Geldbeträge sind innerhalb von {f.businessDaysToSecure} Geschäftstagen zu sichern", f.emoneySecuringWithinFiveDays, none⟩]

namespace Examples

def base : Facts := ⟨"Beispiel GmbH", 0, 0, 0, .unknown, 0, .unknown, .unknown, .unknown, .unknown, 0, .unknown, 0⟩

theorem own_funds_equal_to_higher_amount_is_sufficient :
    ({ base with ownFundsEuros := 125000, requiredOwnFundsEuros := 125000 } : Facts).ownFundsOk.established = true ∧
    ({ base with ownFundsEuros := 125001, requiredOwnFundsEuros := 125000 } : Facts).ownFundsOk.established = true ∧
    ({ base with ownFundsEuros := 124999, requiredOwnFundsEuros := 125000 } : Facts).ownFundsOk.established = false ∧
    ({ base with ownFundsEuros := 125000, requiredOwnFundsEuros := 125000 } : Facts).ownFundsSufficient = true ∧
    ({ base with ownFundsEuros := 124999, requiredOwnFundsEuros := 125000 } : Facts).ownFundsSufficient = false := by
  decide

theorem quarterly_reporting_within_three_months :
    ({ base with reportSubmitted := .yes, monthsSinceReport := 3 } : Facts).quarterlyReporting.established = true ∧
    ({ base with reportSubmitted := .yes, monthsSinceReport := 0 } : Facts).quarterlyReporting.established = true ∧
    ({ base with reportSubmitted := .yes, monthsSinceReport := 4 } : Facts).quarterlyReporting.established = false ∧
    ({ base with monthsSinceReport := 3 } : Facts).quarterlyReporting.established = false := by
  decide

theorem deviation_up_to_20_percent_if_prescribed :
    ({ base with deviationPercent := 20, deviationPrescribed := .yes } : Facts).deviationWithin20Percent.established = true ∧
    ({ base with deviationPercent := 21, deviationPrescribed := .yes } : Facts).deviationWithin20Percent.established = false ∧
    ({ base with deviationPercent := 20 } : Facts).deviationWithin20Percent.established = false ∧
    ({ base with deviationPercent := 20, deviationPrescribed := .no } : Facts).deviationWithin20Percent.established false = true := by
  decide

theorem payment_initiation_insurance_required_and_concluded :
    ({ base with providesPaymentInitiation := .yes, liabilityInsuranceConcluded := .yes } : Facts).paymentInitiationInsurance.established = true ∧
    ({ base with providesPaymentInitiation := .yes } : Facts).paymentInitiationInsurance.established = false ∧
    ({ base with liabilityInsuranceConcluded := .yes } : Facts).paymentInitiationInsurance.established = false ∧
    ({ base with providesPaymentInitiation := .yes, liabilityInsuranceConcluded := .no } : Facts).paymentInitiationInsurance.established = false ∧
    ({ base with providesPaymentInitiation := .yes, liabilityInsuranceConcluded := .no } : Facts).paymentInitiationInsurance.established false = true ∧
    base.paymentInitiationInsurance.established = false := by
  decide

theorem safeguarding_method_one_or_two :
    ({ base with fundsReceivedForSafeguarding := .yes, safeguardingMethod := 1 } : Facts).safeguarding.established = true ∧
    ({ base with fundsReceivedForSafeguarding := .yes, safeguardingMethod := 2 } : Facts).safeguarding.established = true ∧
    ({ base with fundsReceivedForSafeguarding := .yes, safeguardingMethod := 0 } : Facts).safeguarding.established = false ∧
    ({ base with fundsReceivedForSafeguarding := .yes, safeguardingMethod := 3 } : Facts).safeguarding.established = false ∧
    ({ base with safeguardingMethod := 1 } : Facts).safeguarding.established = false ∧
    ({ base with fundsReceivedForSafeguarding := .yes, safeguardingMethod := 1 } : Facts).methodValid = true ∧
    ({ base with fundsReceivedForSafeguarding := .yes, safeguardingMethod := 2 } : Facts).methodValid = true ∧
    ({ base with safeguardingMethod := 0 } : Facts).methodValid = false ∧
    ({ base with safeguardingMethod := 3 } : Facts).methodValid = false := by
  decide

theorem emoney_funds_secured_within_five_business_days :
    ({ base with paidViaPaymentInstrument := .yes, businessDaysToSecure := 5 } : Facts).emoneySecuringWithinFiveDays.established = true ∧
    ({ base with paidViaPaymentInstrument := .yes, businessDaysToSecure := 6 } : Facts).emoneySecuringWithinFiveDays.established = false ∧
    ({ base with paidViaPaymentInstrument := .yes, businessDaysToSecure := 0 } : Facts).emoneySecuringWithinFiveDays.established = true ∧
    ({ base with businessDaysToSecure := 5 } : Facts).emoneySecuringWithinFiveDays.established = false := by
  decide

private def demo (id description : String) (f : Facts) : PackageCase :=
  ⟨"zag-" ++ id, description, f.findings, none, [],
    ["Beträge, Meldezeit, vorgeschriebene Abweichung, Versicherung und Sicherungsmethode sind wie beschrieben festgestellt."]⟩

def cases : List PackageCase := [
  demo "15-own-funds-sufficient-ok" "Eigenmittel von 125000 Euro erreichen den maßgebenden höheren Betrag von 125000 Euro."
    { base with ownFundsEuros := 125000, requiredOwnFundsEuros := 125000 },
  demo "15-own-funds-below-required" "Eigenmittel von 124999 Euro liegen unter dem maßgebenden höheren Betrag von 125000 Euro."
    { base with ownFundsEuros := 124999, requiredOwnFundsEuros := 125000 },
  demo "15-quarterly-reporting-ok" "Die vierteljährlichen Angaben sind eingereicht; seit der Meldung sind drei Monate vergangen."
    { base with reportSubmitted := .yes, monthsSinceReport := 3 },
  demo "15-quarterly-reporting-too-old" "Die vierteljährlichen Angaben sind eingereicht; seit der Meldung sind vier Monate vergangen."
    { base with reportSubmitted := .yes, monthsSinceReport := 4 },
  demo "15-quarterly-reporting-not-established" "Ob die vierteljährlichen Angaben eingereicht wurden, ist nicht festgestellt."
    { base with monthsSinceReport := 3 },
  demo "15-deviation-20-percent-ok" "Die Bundesanstalt hat eine Abweichung von 20 Prozent von den Solvabilitätsgrundsätzen vorgeschrieben."
    { base with deviationPercent := 20, deviationPrescribed := .yes },
  demo "15-deviation-21-percent" "Die Bundesanstalt hat eine Abweichung von 21 Prozent von den Solvabilitätsgrundsätzen vorgeschrieben."
    { base with deviationPercent := 21, deviationPrescribed := .yes },
  demo "15-deviation-not-established" "Ob die Bundesanstalt eine Abweichung von den Solvabilitätsgrundsätzen vorgeschrieben hat, ist nicht festgestellt."
    { base with deviationPercent := 20 },
  demo "16-payment-initiation-insurance-ok" "Ein Zahlungsauslösedienst wird erbracht; eine Berufshaftpflichtversicherung oder gleichwertige Garantie ist abgeschlossen."
    { base with providesPaymentInitiation := .yes, liabilityInsuranceConcluded := .yes },
  demo "16-payment-initiation-insurance-not-established" "Ob ein Zahlungsauslösedienst erbracht wird und eine Versicherung oder Garantie abgeschlossen ist, ist nicht festgestellt."
    base,
  demo "16-payment-initiation-no-insurance" "Ein Zahlungsauslösedienst wird erbracht; eine Berufshaftpflichtversicherung oder gleichwertige Garantie ist nicht abgeschlossen."
    { base with providesPaymentInitiation := .yes, liabilityInsuranceConcluded := .no },
  demo "17-safeguarding-method-1" "Entgegengenommene Geldbeträge werden nach Methode 1 gesichert."
    { base with fundsReceivedForSafeguarding := .yes, safeguardingMethod := 1 },
  demo "17-safeguarding-method-2" "Entgegengenommene Geldbeträge werden nach Methode 2 gesichert."
    { base with fundsReceivedForSafeguarding := .yes, safeguardingMethod := 2 },
  demo "17-safeguarding-method-3" "Entgegengenommene Geldbeträge sollen nach Methode 3 gesichert werden."
    { base with fundsReceivedForSafeguarding := .yes, safeguardingMethod := 3 },
  demo "17-safeguarding-method-0" "Entgegengenommene Geldbeträge sollen nach Methode 0 gesichert werden."
    { base with fundsReceivedForSafeguarding := .yes, safeguardingMethod := 0 },
  demo "18-emoney-five-business-days-ok" "Geldbeträge für die Ausgabe von E-Geld über ein Zahlungsinstrument werden innerhalb von fünf Geschäftstagen gesichert."
    { base with paidViaPaymentInstrument := .yes, businessDaysToSecure := 5 },
  demo "18-emoney-six-business-days" "Geldbeträge für die Ausgabe von E-Geld über ein Zahlungsinstrument werden innerhalb von sechs Geschäftstagen gesichert."
    { base with paidViaPaymentInstrument := .yes, businessDaysToSecure := 6 },
  demo "18-emoney-not-established" "Ob Geldbeträge zum Zweck der Ausgabe von E-Geld durch Zahlung mittels eines Zahlungsinstruments entgegengenommen wurden, ist nicht festgestellt."
    { base with businessDaysToSecure := 5 }
]

end Examples

def package : Package := ⟨"own-funds-and-safeguarding","Eigenmittel, vierteljährliche Meldung, Absicherung für Zahlungsauslösedienste und Sicherungsanforderungen nach §§ 15 bis 18 ZAG",Examples.cases⟩

end GermanLegalLean.ZAG.OwnFundsAndSafeguarding
