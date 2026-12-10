import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.HGB.CommercialBusiness

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)

abbrev merchantSource := "hgb.1.1.1.operator-of-commercial-business-is-merchant"
abbrev businessSource := "hgb.1.2.1.trade-except-where-commercial-organisation-is-unnecessary"

structure Business where
  id : String
  operator : String
  deriving BEq, Repr

structure Assessment where
  business : Business
  atTime : Moment
  operatesTrade : Evidence := .unknown
  ordinaryTradeRulesApply : Evidence := .unknown
  requiresCommercialOrganisation : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Assessment.identityScope (a : Assessment) (source : String) : Guard := .all [
  .check "Unternehmen und Unternehmensträger sind bezeichnet" (!a.business.id.isEmpty && !a.business.operator.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Assessment.scope (a : Assessment) (source : String) : Guard := .all [
  a.identityScope source,
  .fact "Der Betrieb fällt in den Anwendungsbereich der allgemeinen Gewerberegeln"
    a.ordinaryTradeRulesApply [source]]

def Assessment.trade (a : Assessment) (source : String) : Guard := .all [
  a.scope source, .fact "Die bezeichnete Person betreibt an diesem Stichtag den Gewerbebetrieb" a.operatesTrade [source]]

def Assessment.commercialOrganisation (a : Assessment) (source : String) : Guard :=
  .fact "Art oder Umfang des Betriebs erfordern eine kaufmännische Einrichtung"
    a.requiresCommercialOrganisation [source]

def Assessment.commercialBusiness (a : Assessment) : Guard :=
  .all [a.trade businessSource, a.commercialOrganisation businessSource]

def Assessment.merchant (a : Assessment) : Guard :=
  a.commercialBusiness

def Assessment.smallTrade (a : Assessment) (source : String) : Guard :=
  .all [a.trade source, .deny (a.commercialOrganisation source)]

def Assessment.findings (a : Assessment) : List (Branch String) :=
  let eventTime := a.atTime.tick?
  let subject := a.business.operator ++ " · " ++ a.business.id
  let business := a.commercialBusiness
  let merchant := a.merchant
  [⟨"commercial-business-by-operation", [businessSource], subject, "Der konkrete Gewerbebetrieb ist ein Handelsgewerbe",
     business, if business.established then eventTime else none⟩,
   ⟨"merchant-by-operation", [merchantSource], subject, "Der Betreiber ist Kaufmann nach § 1 HGB",
     merchant, if merchant.established then eventTime else none⟩]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-10"),0⟩

def establishedTrade : Assessment :=
  ⟨⟨"Betrieb H1","Elena Kern"⟩,evaluation,.yes,.yes,.yes,.yes⟩

theorem proved_trade_and_need_for_commercial_organisation_support_merchant_status :
    (establishedTrade.trade businessSource).established ∧ establishedTrade.merchant.established := by decide

theorem absence_and_uncertainty_of_need_have_distinct_results :
    establishedTrade.merchant.established ∧
    ({ establishedTrade with requiresCommercialOrganisation := .no } : Assessment).merchant.established false ∧
    (({ establishedTrade with requiresCommercialOrganisation := .no } : Assessment).smallTrade businessSource).established ∧
    !({ establishedTrade with requiresCommercialOrganisation := .unknown } : Assessment).merchant.established ∧
    !({ establishedTrade with requiresCommercialOrganisation := .unknown } : Assessment).merchant.established false := by decide

theorem commercial_organisation_alone_does_not_establish_status :
    ({ establishedTrade with operatesTrade := .no } : Assessment).merchant.established false ∧
    ({ establishedTrade with ordinaryTradeRulesApply := .no } : Assessment).merchant.established false ∧
    !({ establishedTrade with pinnedVersionApplies := .unknown } : Assessment).merchant.established := by decide

private def demo (id description : String) (a : Assessment) : PackageCase :=
  ⟨"hgb-merchant-" ++ id,description,a.findings,a.atTime.tick?,[],
    ["Geprüft sind die Voraussetzungen des § 1. Für andere Wege zur Kaufmannseigenschaft gilt ihre eigene Rechtsgrundlage."]⟩

def cases : List PackageCase := [
  demo "commercial-organisation-required" "Der Gewerbebetrieb erfordert zum Stichtag nach Art oder Umfang eine kaufmännische Einrichtung."
    establishedTrade,
  demo "small-trade" "Eine kaufmännische Einrichtung ist für diesen Gewerbebetrieb nachweislich entbehrlich."
    { establishedTrade with requiresCommercialOrganisation := .no },
  demo "organisation-open" "Art und Umfang des Gewerbebetriebs wurden für die Einordnung noch nicht hinreichend beurteilt."
    { establishedTrade with requiresCommercialOrganisation := .unknown },
  demo "no-operation" "Die bezeichnete Person hat den Gewerbebetrieb am Prüfungsstichtag nachweislich noch nicht aufgenommen."
    { establishedTrade with operatesTrade := .no },
  demo "agricultural-operation" "Für den geprüften Betrieb ist die Anwendung der allgemeinen Gewerberegeln nachweislich ausgeschlossen."
    { establishedTrade with ordinaryTradeRulesApply := .no }
]

end Examples

def package : Package := ⟨"commercial-business","Istkaufmann und Handelsgewerbe nach § 1 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialBusiness
