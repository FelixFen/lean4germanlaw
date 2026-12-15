import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.ZAG.DefinitionsAndScope

open BGB (Branch Package PackageCase)

abbrev instituteSource := "zag.1.3.1.institutes-are-payment-and-emoney-institutes"
abbrev strongAuthSource := "zag.1.24.1.strong-auth-at-least-two-independent-elements"
abbrev knowledgeSource := "zag.1.24.1.knowledge-category-only-user-knows"
abbrev hardCore75Source := "zag.1.29.1.at-least-75-percent-hard-core-capital"
abbrev supplementaryThirdSource := "zag.1.29.1.supplementary-capital-at-most-one-third-of-hard-core-capital"
abbrev cashDirectSource := "zag.2.1.1.cash-direct-not-a-payment-service"
abbrev cashExchangeSource := "zag.2.1.5.cash-money-exchange-not-a-payment-service"

structure Facts where
  operator : String
  commercialPaymentActivity : Evidence := .unknown
  authElementCount : Nat := 0
  knowledgeOnlyUserKnows : Evidence := .unknown
  coreCapitalEuros : Nat := 0
  hardCoreCapitalEuros : Nat := 0
  supplementaryCapitalEuros : Nat := 0
  cashDirectOnly : Evidence := .unknown
  cashMoneyExchange : Evidence := .unknown
  deriving Repr

/-- Starke Kundenauthentifizierung: mindestens zwei unabhängige Elemente. -/
def Facts.strongAuthAtLeastTwo (f : Facts) : Bool := 2 ≤ f.authElementCount

/-- Mindestens 75 Prozent des Kernkapitals als hartes Kernkapital. -/
def Facts.hardCore75Percent (f : Facts) : Bool :=
  75 * f.coreCapitalEuros ≤ 100 * f.hardCoreCapitalEuros

/-- Ergänzungskapital höchstens ein Drittel des harten Kernkapitals. -/
def Facts.supplementaryWithinThird (f : Facts) : Bool :=
  3 * f.supplementaryCapitalEuros ≤ f.hardCoreCapitalEuros

def Facts.isInstitute (f : Facts) : Guard := .all [
  .check "Der Betreiber ist bezeichnet" !f.operator.isEmpty,
  .fact "Die gewerbsmäßige oder kaufmännische Erbringung von Zahlungsdiensten ist festgestellt"
    f.commercialPaymentActivity [instituteSource]]

def Facts.knowledgeCategory (f : Facts) : Guard := .all [
  .fact "Ein Authentifizierungselement der Kategorie Wissen wird genutzt, also etwas, das nur der Nutzer weiß"
    f.knowledgeOnlyUserKnows [knowledgeSource]]

def Facts.strongAuth (f : Facts) : Guard := .all [
  .check "Mindestens zwei voneinander unabhängige Authentifizierungselemente werden herangezogen"
    f.strongAuthAtLeastTwo]

def Facts.ownFundsComposition (f : Facts) : Guard := .all [
  .check "Das Kernkapital ist positiv festgestellt" (0 < f.coreCapitalEuros),
  .check "Mindestens 75 Prozent des Kernkapitals werden als hartes Kernkapital gehalten"
    f.hardCore75Percent,
  .check "Das Ergänzungskapital beträgt höchstens ein Drittel des harten Kernkapitals"
    f.supplementaryWithinThird]

def Facts.notPaymentServiceCashDirect (f : Facts) : Guard := .all [
  .fact "Der Zahlungsvorgang erfolgt ohne zwischengeschaltete Stellen ausschließlich als unmittelbare Bargeldzahlung vom Zahler an den Zahlungsempfänger"
    f.cashDirectOnly [cashDirectSource]]

def Facts.notPaymentServiceCashExchange (f : Facts) : Guard := .all [
  .fact "Es liegt ein bar abgewickeltes Geldwechselgeschäft vor"
    f.cashMoneyExchange [cashExchangeSource]]

def Facts.findings (f : Facts) : List (Branch String) :=
  [⟨"zag-1-institute", [instituteSource], f.operator,
     "Institut im Sinne dieses Gesetzes: Zahlungsinstitut oder E-Geld-Institut", f.isInstitute, none⟩,
   ⟨"zag-1-knowledge-category", [knowledgeSource], f.operator,
     "Kategorie Wissen: etwas, das nur der Nutzer weiß", f.knowledgeCategory, none⟩,
   ⟨"zag-1-strong-authentication", [strongAuthSource], f.operator,
     s!"Starke Kundenauthentifizierung mit {f.authElementCount} voneinander unabhängigen Elementen", f.strongAuth, none⟩,
   ⟨"zag-1-own-funds-composition", [hardCore75Source, supplementaryThirdSource], f.operator,
     s!"Eigenmittel: {f.hardCoreCapitalEuros} Euro hartes Kernkapital von {f.coreCapitalEuros} Euro Kernkapital und {f.supplementaryCapitalEuros} Euro Ergänzungskapital", f.ownFundsComposition, none⟩,
   ⟨"zag-2-cash-direct", [cashDirectSource], f.operator,
     "Kein Zahlungsdienst: unmittelbare Bargeldzahlung ohne zwischengeschaltete Stellen", f.notPaymentServiceCashDirect, none⟩,
   ⟨"zag-2-cash-exchange", [cashExchangeSource], f.operator,
     "Kein Zahlungsdienst: bar abgewickeltes Geldwechselgeschäft", f.notPaymentServiceCashExchange, none⟩]

namespace Examples

def base : Facts := ⟨"Beispiel GmbH", .unknown, 0, .unknown, 0, 0, 0, .unknown, .unknown⟩

theorem institute_is_payment_or_emoney_institute_if_commercial :
    ({ base with commercialPaymentActivity := .yes } : Facts).isInstitute.established = true ∧
    base.isInstitute.established = false ∧
    ({ base with operator := "", commercialPaymentActivity := .yes } : Facts).isInstitute.established = false ∧
    ({ base with commercialPaymentActivity := .no } : Facts).isInstitute.established false = true := by
  decide

theorem knowledge_category_is_something_only_user_knows :
    ({ base with knowledgeOnlyUserKnows := .yes } : Facts).knowledgeCategory.established = true ∧
    base.knowledgeCategory.established = false ∧
    ({ base with knowledgeOnlyUserKnows := .no } : Facts).knowledgeCategory.established false = true := by
  decide

theorem strong_authentication_requires_at_least_two_independent_elements :
    ({ base with authElementCount := 2 } : Facts).strongAuth.established = true ∧
    ({ base with authElementCount := 3 } : Facts).strongAuth.established = true ∧
    ({ base with authElementCount := 1 } : Facts).strongAuth.established = false ∧
    base.strongAuth.established = false := by
  decide

theorem own_funds_75_percent_hard_core_capital :
    ({ base with coreCapitalEuros := 100000, hardCoreCapitalEuros := 80000, supplementaryCapitalEuros := 20000 } : Facts).ownFundsComposition.established = true ∧
    ({ base with coreCapitalEuros := 100000, hardCoreCapitalEuros := 75000, supplementaryCapitalEuros := 20000 } : Facts).ownFundsComposition.established = true ∧
    ({ base with coreCapitalEuros := 100000, hardCoreCapitalEuros := 70000, supplementaryCapitalEuros := 20000 } : Facts).ownFundsComposition.established = false ∧
    ({ base with coreCapitalEuros := 100000, hardCoreCapitalEuros := 70000 } : Facts).hardCore75Percent = false ∧
    base.ownFundsComposition.established = false := by
  decide

theorem supplementary_at_most_one_third_of_hard_core :
    ({ base with coreCapitalEuros := 100000, hardCoreCapitalEuros := 80000, supplementaryCapitalEuros := 20000 } : Facts).ownFundsComposition.established = true ∧
    ({ base with coreCapitalEuros := 80000, hardCoreCapitalEuros := 60000, supplementaryCapitalEuros := 20000 } : Facts).ownFundsComposition.established = true ∧
    ({ base with coreCapitalEuros := 100000, hardCoreCapitalEuros := 80000, supplementaryCapitalEuros := 30000 } : Facts).ownFundsComposition.established = false ∧
    ({ base with hardCoreCapitalEuros := 80000, supplementaryCapitalEuros := 30000 } : Facts).supplementaryWithinThird = false := by
  decide

theorem cash_direct_payment_is_not_a_payment_service :
    ({ base with cashDirectOnly := .yes } : Facts).notPaymentServiceCashDirect.established = true ∧
    base.notPaymentServiceCashDirect.established = false ∧
    ({ base with cashDirectOnly := .no } : Facts).notPaymentServiceCashDirect.established false = true := by
  decide

theorem cash_money_exchange_is_not_a_payment_service :
    ({ base with cashMoneyExchange := .yes } : Facts).notPaymentServiceCashExchange.established = true ∧
    base.notPaymentServiceCashExchange.established = false ∧
    ({ base with cashMoneyExchange := .no } : Facts).notPaymentServiceCashExchange.established false = true := by
  decide

private def demo (id description : String) (f : Facts) : PackageCase :=
  ⟨"zag-" ++ id, description, f.findings, none, [],
    ["Die Tätigkeit des Betreibers, die eingesetzten Authentifizierungselemente, die Kapitalbeträge und die Art der Bargeldvorgänge sind wie beschrieben festgestellt."]⟩

def cases : List PackageCase := [
  demo "1-institute-definition" "Die Beispiel GmbH erbringt gewerbsmäßig Zahlungsdienste."
    { base with commercialPaymentActivity := .yes },
  demo "1-institute-not-established" "Ob die Beispiel GmbH gewerbsmäßig Zahlungsdienste erbringt, ist nicht festgestellt."
    base,
  demo "1-knowledge-category" "Ein Element der Kategorie Wissen, das nur der Nutzer weiß, wird eingesetzt."
    { base with knowledgeOnlyUserKnows := .yes },
  demo "1-knowledge-category-not-established" "Ob ein Element der Kategorie Wissen eingesetzt wird, ist nicht festgestellt."
    base,
  demo "1-strong-authentication-two-elements" "Zwei voneinander unabhängige Authentifizierungselemente werden herangezogen."
    { base with authElementCount := 2 },
  demo "1-strong-authentication-one-element" "Nur ein Authentifizierungselement wird herangezogen."
    { base with authElementCount := 1 },
  demo "1-own-funds-composition-ok" "Kernkapital 100000 Euro, davon 80000 Euro hartes Kernkapital, und 20000 Euro Ergänzungskapital sind festgestellt."
    { base with coreCapitalEuros := 100000, hardCoreCapitalEuros := 80000, supplementaryCapitalEuros := 20000 },
  demo "1-own-funds-75-percent-too-low" "Von 100000 Euro Kernkapital sind nur 70000 Euro hartes Kernkapital; das Ergänzungskapital beträgt 20000 Euro."
    { base with coreCapitalEuros := 100000, hardCoreCapitalEuros := 70000, supplementaryCapitalEuros := 20000 },
  demo "1-own-funds-supplementary-too-high" "Von 100000 Euro Kernkapital sind 80000 Euro hartes Kernkapital; das Ergänzungskapital beträgt 30000 Euro."
    { base with coreCapitalEuros := 100000, hardCoreCapitalEuros := 80000, supplementaryCapitalEuros := 30000 },
  demo "2-cash-direct-not-a-payment-service" "Der Zahlungsvorgang erfolgt ohne zwischengeschaltete Stellen ausschließlich als unmittelbare Bargeldzahlung vom Zahler an den Zahlungsempfänger."
    { base with cashDirectOnly := .yes },
  demo "2-cash-direct-not-established" "Ob der Zahlungsvorgang ausschließlich als unmittelbare Bargeldzahlung ohne zwischengeschaltete Stellen erfolgt, ist nicht festgestellt."
    base,
  demo "2-cash-money-exchange-not-a-payment-service" "Ein Geldwechselgeschäft wird bar abgewickelt."
    { base with cashMoneyExchange := .yes },
  demo "2-cash-money-exchange-not-established" "Ob ein Geldwechselgeschäft bar abgewickelt wird, ist nicht festgestellt."
    base
]

end Examples

def package : Package := ⟨"definitions-and-scope","Begriffsbestimmungen und Ausnahmen vom Anwendungsbereich nach §§ 1, 2 ZAG",Examples.cases⟩

end GermanLegalLean.ZAG.DefinitionsAndScope
