import GermanLegalLean.Statutes.HGB.Commission401
import GermanLegalLean.Statutes.HGB.Commission383Cases

namespace GermanLegalLean.HGB.Commission401
namespace Examples

def contract := Commission383.Examples.contract
def baseline : Pricing :=
  ⟨contract,.yes,some 10000,some 11000,.yes,some 11000,.occurred ⟨date("2026-06-11"),1000⟩⟩
def saleShortfall : Pricing := { baseline with billedPrice := some 10500 }
def purchase : Pricing :=
  { baseline with
    contract := { contract with direction := .purchase }
    diligentAlternative := some 9000
    billedPrice := some 9000 }
def purchaseOvercharge : Pricing := { purchase with billedPrice := some 9500 }
def uncertainAlternative : Pricing := { baseline with diligentAlternativeAttainable := .disputed }
def noBetterPrice : Pricing := { baseline with diligentAlternative := some 10000 }
def unavailablePrice : Pricing := { baseline with diligentAlternativeAttainable := .no }
def unknownCharge : Pricing := { baseline with billedPrice := none }
def actualMarketTrade : MarketTrade :=
  ⟨"Geschäft 1",contract.id,contract.subjectId,"Muster GmbH",.sale,.yes,.yes,
    .occurred ⟨date("2026-06-11"),800⟩,some 11000⟩
def lateTrade : MarketTrade := { actualMarketTrade with concluded := .occurred ⟨date("2026-06-11"),1200⟩ }
def sameTimeTrade : MarketTrade := { actualMarketTrade with concluded := baseline.noticeDispatched }
def unrelatedTrade : MarketTrade := { actualMarketTrade with attributableToCommission := .no }
def openTrade : MarketTrade := { actualMarketTrade with concluded := .unknown }
def differentGoods : MarketTrade := { actualMarketTrade with tradedSubject := "Warenlos 2" }
def purchaseTrade : MarketTrade := { actualMarketTrade with direction := .purchase, agreedPrice := some 9000 }

theorem price_advantage_follows_purchase_or_sale_direction :
    baseline.passesOnBetterPrice.established ∧ saleShortfall.passesOnBetterPrice.established false ∧
    purchase.passesOnBetterPrice.established ∧ purchaseOvercharge.passesOnBetterPrice.established false := by decide

theorem diligence_and_better_offer_are_independent_requirements :
    noBetterPrice.betterDiligentPriceAvailable.established false ∧
    unavailablePrice.betterDiligentPriceAvailable.established false ∧
    !(uncertainAlternative.betterDiligentPriceAvailable.established ||
      uncertainAlternative.betterDiligentPriceAvailable.established false) := by decide

theorem actual_market_trade_has_its_own_price_limit :
    (baseline.respectsAgreedPrice actualMarketTrade).established ∧
    (saleShortfall.respectsAgreedPrice actualMarketTrade).established false ∧
    (purchase.respectsAgreedPrice purchaseTrade).established ∧
    (purchaseOvercharge.respectsAgreedPrice purchaseTrade).established false := by decide

theorem actual_market_trade_precedes_dispatch_and_matches_commission :
    (actualMarketTrade.qualifies baseline).established ∧
    (lateTrade.qualifies baseline).established false ∧ (sameTimeTrade.qualifies baseline).established false ∧
    (unrelatedTrade.qualifies baseline).established false ∧ (differentGoods.qualifies baseline).established false ∧
    !((openTrade.qualifies baseline).established || (openTrade.qualifies baseline).established false) := by decide

private def row (id description : String) (p : Pricing) (t : MarketTrade := actualMarketTrade) : BGB.PackageCase :=
  let a := p.contract.assessment
  ⟨"hgb-commission-401-" ++ id,description,[
    a.finding diligentPriceSource [diligentPriceSource]
      "Der sorgfaltsgemäß erreichbare günstigere Preis wurde dem Kommittenten gewahrt" p.passesOnBetterPrice,
    a.finding priorTradeSource [priorTradeSource]
      "Der berechnete Preis wahrt den Preis des einschlägigen früheren Drittgeschäfts" (p.respectsAgreedPrice t)],
    a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "sale-at-better-price" "Die Verkaufskommission rechnet den erzielbaren höheren Erlös ab." baseline,
  row "sale-shortfall" "Der Kommissionär schreibt dem Kommittenten weniger als den konkret erzielbaren oder bereits am Markt vereinbarten Erlös gut." saleShortfall,
  row "purchase-at-better-price" "Bei der Einkaufskommission kommt der niedrigere Preis dem Kommittenten zugute." purchase purchaseTrade,
  row "purchase-overcharge" "Der berechnete Einkaufspreis übersteigt den erreichbaren und vorher vereinbarten Marktpreis." purchaseOvercharge purchaseTrade,
  row "no-price-improvement" "Der alternative Preis entspricht dem Ausgangspreis nach § 400." noBetterPrice,
  row "offer-unavailable" "Das günstigere Angebot war für diesen Auftrag trotz pflichtmäßiger Sorgfalt nicht erreichbar." unavailablePrice,
  row "availability-disputed" "Die Erreichbarkeit des besseren Angebots ist streitig." uncertainAlternative,
  row "charge-unknown" "Die Abrechnung mit dem berechneten Preis liegt noch nicht vor." unknownCharge,
  row "trade-after-notice" "Das Drittgeschäft ist erst nach der Absendung der Ausführungsanzeige zustande gekommen." baseline lateTrade,
  row "trade-at-same-time" "Die nachgewiesenen Zeitpunkte von Abschluss und Absendung sind identisch." baseline sameTimeTrade,
  row "trade-unrelated" "Das Geschäft wurde im Rahmen eines anderen Auftrags abgeschlossen." baseline unrelatedTrade,
  row "different-goods" "Das Dritthandelsgeschäft betrifft ein anderes Warenlos." baseline differentGoods,
  row "trade-time-open" "Der Abschlusszeitpunkt des ansonsten passenden Drittgeschäfts ist unbekannt." baseline openTrade
]

end Examples

def package : BGB.Package :=
  ⟨"commission-401","Günstigerer Preis und vorheriges Marktgeschäft beim Selbsteintritt nach § 401 HGB",Examples.cases⟩

end GermanLegalLean.HGB.Commission401
