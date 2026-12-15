import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.ZAG.RefusalAndExpiry

open BGB (Branch Package PackageCase)

abbrev legalFormSource := "zag.12.0.1.licence-refused-without-legal-form"
abbrev capitalMoneyTransferSource := "zag.12.0.3.initial-capital-money-transfer-20000"
abbrev capitalPaymentInitiationSource := "zag.12.0.3.initial-capital-payment-initiation-50000"
abbrev capitalPaymentServicesSource := "zag.12.0.3.initial-capital-payment-services-125000"
abbrev capitalEmoneySource := "zag.12.0.3.initial-capital-emoney-350000"
abbrev lapseSource := "zag.13.1.1.licence-lapses-if-unused-within-one-year"
abbrev revocationSource := "zag.13.2.1.revocation-if-inactive-over-six-months"

inductive Kind where
  | moneyTransfer
  | paymentInitiation
  | paymentServices
  | emoney
  deriving Repr

/-- Erforderliches Anfangskapital nach § 12 Nr. 3 Buchstabe a bis d in Euro. -/
def requiredInitialCapital : Kind → Nat
  | .moneyTransfer => 20000
  | .paymentInitiation => 50000
  | .paymentServices => 125000
  | .emoney => 350000

structure Facts where
  applicant : String
  kind : Kind
  initialCapitalEuros : Nat
  legalFormEstablished : Evidence := .unknown
  unusedWithinFirstYear : Evidence := .unknown
  monthsSinceGrant : Nat := 0
  monthsInactive : Nat := 0
  revocationGroundEstablished : Evidence := .unknown
  deriving Repr

/-- Das Anfangskapital erreicht mindestens den für die Institutsart erforderlichen Betrag. -/
def Facts.capitalSufficient (f : Facts) : Bool :=
  requiredInitialCapital f.kind ≤ f.initialCapitalEuros

def Facts.refuseForLegalForm (f : Facts) : Guard := .all [
  .check "Der Antragsteller ist bezeichnet" !f.applicant.isEmpty,
  .deny (.fact "Der Antragsteller ist eine juristische Person oder Personenhandelsgesellschaft"
    f.legalFormEstablished [legalFormSource])]

def Facts.initialCapitalSufficient (f : Facts) : Guard := .all [
  .check "Der Antragsteller ist bezeichnet" !f.applicant.isEmpty,
  .check s!"Das erforderliche Anfangskapital von mindestens {requiredInitialCapital f.kind} Euro steht im Inland zur Verfügung"
    f.capitalSufficient]

/-- Erlöschen der Erlaubnis: Nichtgebrauch innerhalb eines Jahres seit Erteilung. -/
def Facts.licenceLapses (f : Facts) : Guard := .all [
  .check "Der Antragsteller ist bezeichnet" !f.applicant.isEmpty,
  .fact "Das Institut macht von der Erlaubnis nicht innerhalb eines Jahres seit ihrer Erteilung Gebrauch"
    f.unusedWithinFirstYear [lapseSource],
  .check "Seit der Erteilung ist mehr als ein Jahr (12 Monate) vergangen" (12 < f.monthsSinceGrant)]

/-- Aufhebung möglich: Geschäftsbetrieb seit mehr als sechs Monaten nicht mehr ausgeübt;
    die Feststellung des Aufhebungsgrundes ist als Evidence Eingabe. -/
def Facts.revocationPossible (f : Facts) : Guard := .all [
  .check "Der Antragsteller ist bezeichnet" !f.applicant.isEmpty,
  .check "Der Geschäftsbetrieb wird seit mehr als sechs Monaten nicht mehr ausgeübt"
    (6 < f.monthsInactive),
  .fact "Die Bundesanstalt hebt die Erlaubnis auf"
    f.revocationGroundEstablished [revocationSource]]

def Facts.findings (f : Facts) : List (Branch String) :=
  [⟨"zag-12-refusal-legal-form", [legalFormSource], f.applicant,
     "Erlaubnis zu versagen: keine juristische Person oder Personenhandelsgesellschaft", f.refuseForLegalForm, none⟩,
   ⟨"zag-12-initial-capital-sufficient",
     [capitalMoneyTransferSource, capitalPaymentInitiationSource, capitalPaymentServicesSource, capitalEmoneySource],
     f.applicant,
     s!"Anfangskapital ausreichend: mindestens {requiredInitialCapital f.kind} Euro stehen zur Verfügung (vorhanden: {f.initialCapitalEuros} Euro)",
     f.initialCapitalSufficient, none⟩,
   ⟨"zag-13-licence-lapses", [lapseSource], f.applicant,
     "Erlaubnis erlischt", f.licenceLapses, none⟩,
   ⟨"zag-13-revocation-inactive", [revocationSource], f.applicant,
     "Bundesanstalt kann aufheben", f.revocationPossible, none⟩]

namespace Examples

def base : Facts := ⟨"Beispiel GmbH", .paymentServices, 125000, .yes, .no, 0, 0, .unknown⟩

theorem required_initial_capital_is_20000_50000_125000_350000_euros :
    requiredInitialCapital .moneyTransfer = 20000 ∧
    requiredInitialCapital .paymentInitiation = 50000 ∧
    requiredInitialCapital .paymentServices = 125000 ∧
    requiredInitialCapital .emoney = 350000 := by
  decide

theorem capital_sufficient_at_threshold_for_money_transfer_and_emoney :
    ({ base with kind := .moneyTransfer, initialCapitalEuros := 20000 } : Facts).capitalSufficient = true ∧
    ({ base with kind := .moneyTransfer, initialCapitalEuros := 19999 } : Facts).capitalSufficient = false ∧
    ({ base with kind := .emoney, initialCapitalEuros := 350000 } : Facts).capitalSufficient = true ∧
    ({ base with kind := .emoney, initialCapitalEuros := 349999 } : Facts).capitalSufficient = false ∧
    ({ base with kind := .moneyTransfer, initialCapitalEuros := 19999 } : Facts).initialCapitalSufficient.established = false := by
  decide

theorem capital_sufficient_at_threshold_for_initiation_and_payment_services :
    ({ base with kind := .paymentInitiation, initialCapitalEuros := 50000 } : Facts).capitalSufficient = true ∧
    ({ base with kind := .paymentInitiation, initialCapitalEuros := 49999 } : Facts).capitalSufficient = false ∧
    ({ base with kind := .paymentServices, initialCapitalEuros := 125000 } : Facts).capitalSufficient = true ∧
    ({ base with kind := .paymentServices, initialCapitalEuros := 124999 } : Facts).capitalSufficient = false ∧
    ({ base with kind := .paymentInitiation, initialCapitalEuros := 50000 } : Facts).initialCapitalSufficient.established = true ∧
    ({ base with kind := .paymentServices, initialCapitalEuros := 124999 } : Facts).initialCapitalSufficient.established = false := by
  decide

theorem refusal_if_applicant_is_no_legal_form_or_partnership :
    ({ base with legalFormEstablished := .no } : Facts).refuseForLegalForm.established = true ∧
    ({ base with legalFormEstablished := .yes } : Facts).refuseForLegalForm.established = false ∧
    ({ base with legalFormEstablished := .yes } : Facts).refuseForLegalForm.established false = true ∧
    ({ base with legalFormEstablished := .unknown } : Facts).refuseForLegalForm.established = false ∧
    ({ base with applicant := "", legalFormEstablished := .no } : Facts).refuseForLegalForm.established = false := by
  decide

theorem licence_lapses_if_unused_within_one_year_after_more_than_twelve_months :
    ({ base with unusedWithinFirstYear := .yes, monthsSinceGrant := 13 } : Facts).licenceLapses.established = true ∧
    ({ base with unusedWithinFirstYear := .yes, monthsSinceGrant := 12 } : Facts).licenceLapses.established = false ∧
    ({ base with unusedWithinFirstYear := .yes, monthsSinceGrant := 13 } : Facts).licenceLapses.established false = false ∧
    ({ base with unusedWithinFirstYear := .unknown, monthsSinceGrant := 13 } : Facts).licenceLapses.established = false ∧
    ({ base with unusedWithinFirstYear := .no, monthsSinceGrant := 13 } : Facts).licenceLapses.established = false ∧
    ({ base with unusedWithinFirstYear := .no, monthsSinceGrant := 13 } : Facts).licenceLapses.established false = true := by
  decide

theorem revocation_possible_only_if_inactive_over_six_months :
    ({ base with monthsInactive := 7, revocationGroundEstablished := .yes } : Facts).revocationPossible.established = true ∧
    ({ base with monthsInactive := 6, revocationGroundEstablished := .yes } : Facts).revocationPossible.established = false ∧
    ({ base with monthsInactive := 7, revocationGroundEstablished := .unknown } : Facts).revocationPossible.established = false ∧
    ({ base with monthsInactive := 7, revocationGroundEstablished := .no } : Facts).revocationPossible.established = false ∧
    ({ base with monthsInactive := 0 } : Facts).revocationPossible.established = false := by
  decide

private def demo (id description : String) (f : Facts) : PackageCase :=
  ⟨"zag-" ++ id, description, f.findings, none, [],
    ["Die Rechtsform des Antragstellers, die Art des Instituts, das Anfangskapital in Euro, die Dauer seit Erteilung der Erlaubnis, die Dauer der Nichtausübung des Geschäftsbetriebs und die Feststellungen zum Erlöschen und zur Aufhebung sind wie beschrieben festgestellt."]⟩

def cases : List PackageCase := [
  demo "12-legal-form-refusal" "Der Antragsteller ist weder juristische Person noch Personenhandelsgesellschaft."
    { base with legalFormEstablished := .no },
  demo "12-legal-form-established" "Der Antragsteller ist eine juristische Person."
    { base with legalFormEstablished := .yes },
  demo "12-initial-capital-money-transfer-sufficient" "Nur Finanztransfergeschäft: 20000 Euro Anfangskapital sind vorhanden."
    { base with kind := .moneyTransfer, initialCapitalEuros := 20000 },
  demo "12-initial-capital-money-transfer-too-low" "Nur Finanztransfergeschäft: nur 19999 Euro Anfangskapital sind vorhanden."
    { base with kind := .moneyTransfer, initialCapitalEuros := 19999 },
  demo "12-initial-capital-payment-initiation-sufficient" "Nur Zahlungsauslösedienste: 50000 Euro Anfangskapital sind vorhanden."
    { base with kind := .paymentInitiation, initialCapitalEuros := 50000 },
  demo "12-initial-capital-payment-initiation-too-low" "Nur Zahlungsauslösedienste: nur 49999 Euro Anfangskapital sind vorhanden."
    { base with kind := .paymentInitiation, initialCapitalEuros := 49999 },
  demo "12-initial-capital-payment-services-sufficient" "Zahlungsdienste nach § 1 Abs. 1 Satz 2 Nr. 1 bis 5: 125000 Euro Anfangskapital sind vorhanden."
    { base with kind := .paymentServices, initialCapitalEuros := 125000 },
  demo "12-initial-capital-payment-services-too-low" "Zahlungsdienste nach § 1 Abs. 1 Satz 2 Nr. 1 bis 5: nur 124999 Euro Anfangskapital sind vorhanden."
    { base with kind := .paymentServices, initialCapitalEuros := 124999 },
  demo "12-initial-capital-emoney-sufficient" "E-Geld-Geschäft: 350000 Euro Anfangskapital sind vorhanden."
    { base with kind := .emoney, initialCapitalEuros := 350000 },
  demo "12-initial-capital-emoney-too-low" "E-Geld-Geschäft: nur 349999 Euro Anfangskapital sind vorhanden."
    { base with kind := .emoney, initialCapitalEuros := 349999 },
  demo "13-licence-lapses" "Die Erlaubnis wird nicht innerhalb eines Jahres seit Erteilung genutzt; seit Erteilung sind 13 Monate vergangen."
    { base with unusedWithinFirstYear := .yes, monthsSinceGrant := 13 },
  demo "13-licence-lapses-twelve-months" "Seit Erteilung der Erlaubnis sind erst 12 Monate vergangen."
    { base with unusedWithinFirstYear := .yes, monthsSinceGrant := 12 },
  demo "13-licence-lapses-not-established" "Ob die Erlaubnis innerhalb eines Jahres seit Erteilung genutzt wurde, ist nicht festgestellt."
    { base with unusedWithinFirstYear := .unknown, monthsSinceGrant := 13 },
  demo "13-revocation-inactive-over-six-months" "Der Geschäftsbetrieb wird seit sieben Monaten nicht mehr ausgeübt."
    { base with monthsInactive := 7, revocationGroundEstablished := .yes },
  demo "13-revocation-inactive-six-months" "Der Geschäftsbetrieb wird seit sechs Monaten nicht mehr ausgeübt."
    { base with monthsInactive := 6, revocationGroundEstablished := .yes },
  demo "13-revocation-inactive-not-established" "Ob die Bundesanstalt die Erlaubnis wegen Nichtausübung aufhebt, ist nicht festgestellt."
    { base with monthsInactive := 7, revocationGroundEstablished := .unknown }
]

end Examples

def package : Package := ⟨"refusal-and-expiry", "Versagung der Erlaubnis, Erlöschen und Aufhebung der Erlaubnis nach §§ 12, 13 ZAG", Examples.cases⟩

end GermanLegalLean.ZAG.RefusalAndExpiry
