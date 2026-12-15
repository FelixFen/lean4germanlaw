import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.ZAG.Licensing

open BGB (Branch Package PackageCase)

abbrev paymentLicenceSource := "zag.10.1.1.payment-services-licence-required"
abbrev businessPlanSource := "zag.10.2.2.business-plan-first-three-years"
abbrev emoneyLicenceSource := "zag.11.1.1.emoney-business-licence-required"
abbrev twoDirectorsSource := "zag.11.2.4.at-least-two-managing-directors"
abbrev smallOneDirectorSource := "zag.11.2.4.small-company-one-managing-director-suffices"

structure Facts where
  applicant : String
  wantsPaymentServicesInland : Evidence := .unknown
  wantsEmoneyInland : Evidence := .unknown
  businessPlanYears : Nat := 0
  managingDirectors : Nat := 0
  smallCompany : Bool := false
  deriving Repr

/-- Genügende Zahl von Geschäftsleitern: mindestens zwei, bei Unternehmen mit geringer Größe einer. -/
def Facts.managersOk (f : Facts) : Bool :=
  (2 ≤ f.managingDirectors) || (f.smallCompany && 1 ≤ f.managingDirectors)

def Facts.paymentLicenceRequired (f : Facts) : Guard := .all [
  .check "Der Antragsteller ist bezeichnet" !f.applicant.isEmpty,
  .fact "Der Antragsteller will im Inland gewerbsmäßig oder in einem Umfang, der einen in kaufmännischer Weise eingerichteten Geschäftsbetrieb erfordert, Zahlungsdienste erbringen"
    f.wantsPaymentServicesInland [paymentLicenceSource]]

def Facts.emoneyLicenceRequired (f : Facts) : Guard := .all [
  .check "Der Antragsteller ist bezeichnet" !f.applicant.isEmpty,
  .fact "Der Antragsteller will im Inland das E-Geld-Geschäft betreiben"
    f.wantsEmoneyInland [emoneyLicenceSource]]

def Facts.businessPlanCoversFirstThreeYears (f : Facts) : Guard := .all [
  .check "Der Geschäftsplan enthält eine Budgetplanung für die ersten drei Geschäftsjahre"
    (3 ≤ f.businessPlanYears)]

def Facts.managingDirectorsSufficient (f : Facts) : Guard := .all [
  .check "Mindestens zwei Geschäftsleiter sind bestellt, oder bei einem Unternehmen mit geringer Größe genügt ein Geschäftsleiter"
    f.managersOk]

def Facts.findings (f : Facts) : List (Branch String) :=
  [⟨"zag-10-payment-services-licence", [paymentLicenceSource], f.applicant,
     "Schriftliche oder elektronische Erlaubnis der Bundesanstalt für das Erbringen von Zahlungsdiensten erforderlich",
     f.paymentLicenceRequired, none⟩,
   ⟨"zag-11-emoney-licence", [emoneyLicenceSource], f.applicant,
     "Schriftliche oder elektronische Erlaubnis der Bundesanstalt für das Betreiben des E-Geld-Geschäfts erforderlich",
     f.emoneyLicenceRequired, none⟩,
   ⟨"zag-10-business-plan", [businessPlanSource], f.applicant,
     s!"Budgetplanung für {f.businessPlanYears} Geschäftsjahre; erforderlich ist ein Geschäftsplan mit einer Budgetplanung für die ersten drei Geschäftsjahre",
     f.businessPlanCoversFirstThreeYears, none⟩,
   ⟨"zag-11-managing-directors", [twoDirectorsSource, smallOneDirectorSource], f.applicant,
     s!"Es sind mindestens zwei Geschäftsleiter zu bestellen; bei Unternehmen mit geringer Größe genügt ein Geschäftsleiter ({f.managingDirectors} Geschäftsleiter bestellt)",
     f.managingDirectorsSufficient, none⟩]

namespace Examples

def base : Facts := ⟨"Beispiel GmbH", .unknown, .unknown, 0, 0, false⟩

theorem payment_services_licence_required_if_wants_inland_payment_services :
    ({ base with wantsPaymentServicesInland := .yes } : Facts).paymentLicenceRequired.established = true ∧
    base.paymentLicenceRequired.established = false ∧
    ({ base with applicant := "", wantsPaymentServicesInland := .yes } : Facts).paymentLicenceRequired.established = false ∧
    ({ base with wantsPaymentServicesInland := .no } : Facts).paymentLicenceRequired.established false = true := by
  decide

theorem emoney_business_licence_required_if_wants_inland_emoney_business :
    ({ base with wantsEmoneyInland := .yes } : Facts).emoneyLicenceRequired.established = true ∧
    base.emoneyLicenceRequired.established = false ∧
    ({ base with applicant := "", wantsEmoneyInland := .yes } : Facts).emoneyLicenceRequired.established = false ∧
    ({ base with wantsEmoneyInland := .no } : Facts).emoneyLicenceRequired.established false = true := by
  decide

theorem business_plan_covers_first_three_years :
    ({ base with businessPlanYears := 3 } : Facts).businessPlanCoversFirstThreeYears.established = true ∧
    ({ base with businessPlanYears := 4 } : Facts).businessPlanCoversFirstThreeYears.established = true ∧
    ({ base with businessPlanYears := 2 } : Facts).businessPlanCoversFirstThreeYears.established = false ∧
    base.businessPlanCoversFirstThreeYears.established = false := by
  decide

theorem managing_directors_at_least_two_or_one_for_small_company :
    ({ base with managingDirectors := 2 } : Facts).managingDirectorsSufficient.established = true ∧
    ({ base with managingDirectors := 3 } : Facts).managingDirectorsSufficient.established = true ∧
    ({ base with managingDirectors := 1 } : Facts).managingDirectorsSufficient.established = false ∧
    ({ base with managingDirectors := 1, smallCompany := true } : Facts).managingDirectorsSufficient.established = true ∧
    ({ base with managingDirectors := 2 } : Facts).managersOk = true ∧
    ({ base with managingDirectors := 1 } : Facts).managersOk = false ∧
    ({ base with managingDirectors := 1, smallCompany := true } : Facts).managersOk = true ∧
    base.managersOk = false ∧
    ({ base with smallCompany := true } : Facts).managersOk = false := by
  decide

private def demo (id description : String) (f : Facts) : PackageCase :=
  ⟨"zag-" ++ id, description, f.findings, none, [],
    ["Der Antragsteller, sein Inlandsziel, die Jahre der Budgetplanung und die Zahl der Geschäftsleiter sind wie beschrieben festgestellt."]⟩

def cases : List PackageCase := [
  demo "10-payment-services-licence-required" "Die Beispiel GmbH will im Inland gewerbsmäßig Zahlungsdienste erbringen."
    { base with wantsPaymentServicesInland := .yes },
  demo "10-payment-services-licence-not-established" "Ob die Beispiel GmbH im Inland Zahlungsdienste erbringen will, ist nicht festgestellt."
    base,
  demo "11-emoney-licence-required" "Die Beispiel GmbH will im Inland das E-Geld-Geschäft betreiben."
    { base with wantsEmoneyInland := .yes },
  demo "11-emoney-licence-not-established" "Ob die Beispiel GmbH im Inland das E-Geld-Geschäft betreiben will, ist nicht festgestellt."
    base,
  demo "10-business-plan-three-years" "Der Geschäftsplan enthält eine Budgetplanung für drei Geschäftsjahre."
    { base with businessPlanYears := 3 },
  demo "10-business-plan-two-years" "Der Geschäftsplan enthält eine Budgetplanung nur für zwei Geschäftsjahre."
    { base with businessPlanYears := 2 },
  demo "11-two-managing-directors" "Es sind zwei Geschäftsleiter bestellt."
    { base with managingDirectors := 2 },
  demo "11-one-managing-director" "Es ist nur ein Geschäftsleiter bestellt; eine geringe Größe ist nicht festgestellt."
    { base with managingDirectors := 1 },
  demo "11-small-company-one-managing-director" "Bei geringer Größe ist ein Geschäftsleiter bestellt."
    { base with managingDirectors := 1, smallCompany := true },
  demo "11-no-managing-director" "Es ist kein Geschäftsleiter bestellt."
    base
]

end Examples

def package : Package := ⟨"licensing", "Erlaubnis für Zahlungsdienste und E-Geld-Geschäfte, Geschäftsplan und Geschäftsleiter nach §§ 10, 11 ZAG", Examples.cases⟩

end GermanLegalLean.ZAG.Licensing
