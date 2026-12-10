import GermanLegalLean.Statutes.HGB.Commission384

namespace GermanLegalLean.HGB.Commission387

abbrev benefitSource := "hgb.387.1.1.favourable-terms-for-principals-benefit"
abbrev priceSource := "hgb.387.2.1.favourable-purchase-or-sale-price"

structure Review where
  execution : Commission384.Execution
  governingTermsDetermined : Evidence
  otherTermsMoreFavourable : Evidence
  comparablePrices : Evidence
  limitCents : Option Nat
  actualCents : Option Nat
  deriving Repr

def Review.priceAdvantage (r : Review) : Option Nat :=
  match r.limitCents, r.actualCents, r.execution.commission.direction with
  | some limit, some actual, .sale => some (actual - limit)
  | some limit, some actual, .purchase => some (limit - actual)
  | _, _, _ => none

def Review.priceFavourable (r : Review) : Guard := .all [
  r.execution.scope priceSource,
  .fact "Die vom Kommittenten gesetzte Preisgrenze ist festgestellt" r.governingTermsDetermined [priceSource],
  .fact "Die Preise betreffen dieselbe Währung, Bezugsmenge und Berechnungsgrundlage"
    r.comparablePrices [priceSource],
  match r.priceAdvantage with
  | some cents => .check "Der Abschluss erreicht einen günstigeren Preis als vorgegeben" (cents > 0)
  | none => .fact "Der konkrete Preisvergleich ist ungeklärt" .unknown [priceSource]]

def Review.principalEntitledToBenefit (r : Review) : Guard := .all [
  r.execution.scope benefitSource,
  .fact "Der Vergleich beruht auf den im Geschäft wirksamen Vorgaben" r.governingTermsDetermined [benefitSource],
  .any [r.priceFavourable,
    .fact "Die sonstigen Abschlussbedingungen sind gegenüber den Vorgaben günstiger"
      r.otherTermsMoreFavourable [benefitSource]]]

end GermanLegalLean.HGB.Commission387
