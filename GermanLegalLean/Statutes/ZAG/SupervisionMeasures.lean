import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.ZAG.SupervisionMeasures

open BGB (Branch Package PackageCase)

abbrev supervisionSource := "zag.4.1.1.bafin-supervises-payment-providers"
abbrev ordersSource := "zag.4.2.1.bafin-orders-to-prevent-or-stop-violations"
abbrev shutdownSource := "zag.7.1.1.bafin-can-order-shutdown-of-unauthorised-business"
abbrev informationSource := "zag.19.1.1.duty-to-provide-information-on-request"
abbrev ownFundsMeasuresSource := "zag.21.1.1.measures-if-own-funds-deficient"
abbrev prohibitWithdrawalsSource := "zag.21.1.1.prohibit-withdrawals-and-profit-distribution"

structure Facts where
  institution : String
  isSupervisedProvider : Evidence := .unknown
  ordersNecessary : Evidence := .unknown
  unauthorisedActivity : Evidence := .unknown
  informationRequested : Evidence := .unknown
  ownFundsEuros : Nat := 0
  requiredOwnFundsEuros : Nat := 0
  measuresAppropriate : Evidence := .unknown
  deriving Repr

/-- Eigenmitteldefizit: Die Eigenmittel liegen unter den Anforderungen dieses Gesetzes. -/
def Facts.ownFundsDeficient (f : Facts) : Bool :=
  f.ownFundsEuros < f.requiredOwnFundsEuros

def Facts.bafinSupervises (f : Facts) : Guard := .all [
  .check "Das Institut ist bezeichnet" !f.institution.isEmpty,
  .fact "Die Einstufung als Zahlungsdienstleister oder E-Geld-Emittent ist festgestellt"
    f.isSupervisedProvider [supervisionSource]]

def Facts.preventiveOrders (f : Facts) : Guard := .all [
  .fact "Die Anordnungen sind geeignet und erforderlich, um Verstöße gegen aufsichtsrechtliche Bestimmungen zu verhindern oder zu unterbinden"
    f.ordersNecessary [ordersSource]]

def Facts.shutdownUnauthorised (f : Facts) : Guard := .all [
  .fact "Die Zahlungsdienste oder das E-Geld-Geschäft werden ohne die erforderliche Erlaubnis oder Registrierung erbracht oder betrieben"
    f.unauthorisedActivity [shutdownSource]]

def Facts.informationDuty (f : Facts) : Guard := .all [
  .fact "Die Bundesanstalt verlangt Auskünfte über alle Geschäftsangelegenheiten"
    f.informationRequested [informationSource]]

def Facts.ownFundsMeasures (f : Facts) : Guard := .all [
  .check "Die Eigenmittel entsprechen nicht den Anforderungen dieses Gesetzes"
    f.ownFundsDeficient,
  .fact "Die Bundesanstalt hält die Maßnahme nach ihrem Ermessen für geboten"
    f.measuresAppropriate [ownFundsMeasuresSource, prohibitWithdrawalsSource]]

def Facts.findings (f : Facts) : List (Branch String) :=
  [⟨"zag-4-bafin-supervision", [supervisionSource], f.institution,
     "Die Bundesanstalt übt die Aufsicht über das Institut aus", f.bafinSupervises, none⟩,
   ⟨"zag-4-preventive-orders", [ordersSource], f.institution,
      "Die Bundesanstalt trifft die geeigneten und erforderlichen Anordnungen, um Verstöße zu verhindern oder zu unterbinden", f.preventiveOrders, none⟩,
   ⟨"zag-7-shutdown-unauthorised", [shutdownSource], f.institution,
      "Die Bundesanstalt kann die sofortige Einstellung des Geschäftsbetriebs und die unverzügliche Abwicklung anordnen", f.shutdownUnauthorised, none⟩,
   ⟨"zag-19-information-duty", [informationSource], f.institution,
      "Das Institut hat auf Verlangen Auskünfte über alle Geschäftsangelegenheiten zu erteilen", f.informationDuty, none⟩,
   ⟨"zag-21-own-funds-measures", [ownFundsMeasuresSource, prohibitWithdrawalsSource], f.institution,
      s!"Bei Eigenmitteln von {f.ownFundsEuros} Euro gegenüber Anforderungen von {f.requiredOwnFundsEuros} Euro kann die Bundesanstalt Entnahmen und die Ausschüttung von Gewinnen untersagen oder beschränken", f.ownFundsMeasures, none⟩]

namespace Examples

def base : Facts := ⟨"Beispiel GmbH", .unknown, .unknown, .unknown, .unknown, 0, 0, .unknown⟩

theorem own_funds_deficient_only_below_required :
    ({ base with ownFundsEuros := 40000, requiredOwnFundsEuros := 50000 } : Facts).ownFundsDeficient = true ∧
    ({ base with ownFundsEuros := 50000, requiredOwnFundsEuros := 50000 } : Facts).ownFundsDeficient = false ∧
    ({ base with ownFundsEuros := 60000, requiredOwnFundsEuros := 50000 } : Facts).ownFundsDeficient = false := by
  decide

theorem bafin_supervises_payment_providers_and_emoney_issuers :
    ({ base with isSupervisedProvider := .yes } : Facts).bafinSupervises.established = true ∧
    base.bafinSupervises.established = false ∧
    ({ base with isSupervisedProvider := .no } : Facts).bafinSupervises.established false = true ∧
    ({ base with institution := "", isSupervisedProvider := .yes } : Facts).bafinSupervises.established = false := by
  decide

theorem preventive_orders_require_geeignet_und_erforderlich :
    ({ base with ordersNecessary := .yes } : Facts).preventiveOrders.established = true ∧
    base.preventiveOrders.established = false ∧
    ({ base with ordersNecessary := .no } : Facts).preventiveOrders.established false = true := by
  decide

theorem unauthorised_business_can_be_ordered_shutdown :
    ({ base with unauthorisedActivity := .yes } : Facts).shutdownUnauthorised.established = true ∧
    base.shutdownUnauthorised.established = false ∧
    ({ base with unauthorisedActivity := .no } : Facts).shutdownUnauthorised.established false = true := by
  decide

theorem information_duty_on_request :
    ({ base with informationRequested := .yes } : Facts).informationDuty.established = true ∧
    base.informationDuty.established = false ∧
    ({ base with informationRequested := .no } : Facts).informationDuty.established false = true := by
  decide

theorem own_funds_measures_only_if_deficient_and_appropriate :
    ({ base with ownFundsEuros := 40000, requiredOwnFundsEuros := 50000, measuresAppropriate := .yes } : Facts).ownFundsMeasures.established = true ∧
    ({ base with ownFundsEuros := 50000, requiredOwnFundsEuros := 50000, measuresAppropriate := .yes } : Facts).ownFundsMeasures.established = false ∧
    ({ base with ownFundsEuros := 60000, requiredOwnFundsEuros := 50000, measuresAppropriate := .yes } : Facts).ownFundsMeasures.established = false ∧
    ({ base with ownFundsEuros := 40000, requiredOwnFundsEuros := 50000 } : Facts).ownFundsMeasures.established = false := by
  decide

private def demo (id description : String) (f : Facts) : PackageCase :=
  ⟨"zag-" ++ id, description, f.findings, none, [],
    ["Die Einstufung des Instituts, die aufsichtsrechtlichen Feststellungen, das Verlangen der Bundesanstalt und die Eigenmittelbeträge in Euro sind wie beschrieben festgestellt."]⟩

def cases : List PackageCase := [
  demo "4-bafin-supervision" "Die Beispiel GmbH ist Zahlungsdienstleister und unterliegt der Aufsicht der Bundesanstalt."
    { base with isSupervisedProvider := .yes },
  demo "4-bafin-supervision-not-established" "Ob die Beispiel GmbH Zahlungsdienstleister oder E-Geld-Emittent ist, ist nicht festgestellt."
    base,
  demo "4-preventive-orders" "Die Anordnungen sind geeignet und erforderlich, um Verstöße zu verhindern oder zu unterbinden."
    { base with ordersNecessary := .yes },
  demo "4-preventive-orders-not-established" "Ob die Anordnungen geeignet und erforderlich sind, ist nicht festgestellt."
    base,
  demo "7-shutdown-unauthorised" "Zahlungsdienste werden ohne die erforderliche Erlaubnis erbracht."
    { base with unauthorisedActivity := .yes },
  demo "7-shutdown-not-established" "Ob Zahlungsdienste ohne die erforderliche Erlaubnis erbracht werden, ist nicht festgestellt."
    base,
  demo "19-information-duty" "Die Bundesanstalt verlangt Auskünfte über alle Geschäftsangelegenheiten."
    { base with informationRequested := .yes },
  demo "19-information-duty-not-established" "Ob Auskünfte auf Verlangen verlangt werden, ist nicht festgestellt."
    base,
  demo "21-own-funds-measures" "Eigenmittel von 40000 Euro stehen Anforderungen von 50000 Euro gegenüber und die Bundesanstalt hält die Maßnahme für geboten."
    { base with ownFundsEuros := 40000, requiredOwnFundsEuros := 50000, measuresAppropriate := .yes },
  demo "21-own-funds-equal-to-required" "Eigenmittel und Anforderungen betragen jeweils 50000 Euro."
    { base with ownFundsEuros := 50000, requiredOwnFundsEuros := 50000, measuresAppropriate := .yes },
  demo "21-own-funds-above-required" "Eigenmittel von 60000 Euro stehen Anforderungen von 50000 Euro gegenüber."
    { base with ownFundsEuros := 60000, requiredOwnFundsEuros := 50000, measuresAppropriate := .yes },
  demo "21-own-funds-measures-not-established" "Eigenmittel von 40000 Euro stehen Anforderungen von 50000 Euro gegenüber, aber ob die Maßnahme geboten ist, ist nicht festgestellt."
    { base with ownFundsEuros := 40000, requiredOwnFundsEuros := 50000 }
]

end Examples

def package : Package := ⟨"supervision-measures","Aufsicht und Maßnahmen der Bundesanstalt nach §§ 4, 7, 19, 21 ZAG",Examples.cases⟩

end GermanLegalLean.ZAG.SupervisionMeasures
