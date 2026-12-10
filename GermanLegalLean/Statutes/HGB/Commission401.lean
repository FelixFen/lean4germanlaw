import GermanLegalLean.Statutes.HGB.Commission383

namespace GermanLegalLean.HGB.Commission401

open BGB.AvoidanceGrounds (Observation)

abbrev diligentPriceSource := "hgb.401.1.1.pass-on-better-obtainable-price"
abbrev priorTradeSource := "hgb.401.2.1.prior-market-trade-price"

private def better (direction : Commission383.Direction) (offer baseline : Int) : Bool :=
  match direction with
  | .purchase => offer < baseline
  | .sale => offer > baseline
  | .other | .unresolved => false

structure Pricing where
  contract : Commission383.Contract
  selfEntry : Evidence
  section400Price : Option Int
  diligentAlternative : Option Int
  diligentAlternativeAttainable : Evidence
  billedPrice : Option Int
  noticeDispatched : Observation
  deriving Repr

structure MarketTrade where
  tradeId : String
  commissionId : String
  tradedSubject : String
  counterparty : String
  direction : Commission383.Direction
  attributableToCommission : Evidence
  onExchangeOrMarket : Evidence
  concluded : Observation
  agreedPrice : Option Int
  deriving Repr

def Pricing.scope (p : Pricing) (source : String) : Guard := .all [
  p.contract.qualifies,
  .fact "Die konkrete Kommission wurde durch Selbsteintritt ausgeführt" p.selfEntry [source]]

def Pricing.betterDiligentPriceAvailable (p : Pricing) : Guard := .all [
  p.scope diligentPriceSource,
  .fact "Der alternative Preis war bei Anwendung pflichtmäßiger Sorgfalt für das Geschäft erreichbar"
    p.diligentAlternativeAttainable [diligentPriceSource],
  match p.section400Price, p.diligentAlternative with
  | some statutory, some alternative => .check "Der erreichbare Preis ist für den Kommittenten günstiger"
      (better p.contract.direction alternative statutory)
  | _, _ => .fact "Der Ausgangspreis nach § 400 oder der sorgfaltsgemäß erreichbare Preis fehlt"
      .unknown [diligentPriceSource]]

def Pricing.passesOnBetterPrice (p : Pricing) : Guard := .all [
  p.betterDiligentPriceAvailable,
  match p.diligentAlternative, p.billedPrice with
  | some alternative, some bill => .check "Der berechnete Preis wahrt den erreichbaren günstigeren Preis"
      (!better p.contract.direction alternative bill)
  | _, _ => .fact "Der günstigere Preis oder der Preis in der Abrechnung fehlt"
      .unknown [diligentPriceSource]]

def MarketTrade.precedesNotice (t : MarketTrade) (p : Pricing) : Guard :=
  match t.concluded, p.noticeDispatched with
  | .occurred tradeAt, .occurred dispatchAt =>
    .check "Das Drittgeschäft wurde vor der Absendung der Ausführungsanzeige abgeschlossen"
      (tradeAt.noLaterThan dispatchAt && !(dispatchAt.noLaterThan tradeAt))
  | _, _ => .fact "Die Reihenfolge von Drittgeschäft und Absendung der Ausführungsanzeige ist offen"
      .unknown [priorTradeSource]

def MarketTrade.qualifies (t : MarketTrade) (p : Pricing) : Guard := .all [
  p.scope priorTradeSource,
  .check "Das bezeichnete Drittgeschäft betrifft dieselbe Kommission, dasselbe Gut und dieselbe Handelsrichtung"
    (!t.tradeId.isEmpty && t.commissionId == p.contract.id && t.tradedSubject == p.contract.subjectId &&
      t.direction == p.contract.direction && !t.counterparty.isEmpty && t.counterparty != p.contract.agent &&
      t.counterparty != p.contract.principal),
  .fact "Der Kommissionär hat das Geschäft aus Anlass der erteilten Kommission abgeschlossen"
    t.attributableToCommission [priorTradeSource],
  .fact "Das Drittgeschäft wurde an der Börse oder am Markt abgeschlossen"
    t.onExchangeOrMarket [priorTradeSource],
  t.concluded.seen p.contract.assessment.asOf "Abschluss des Drittgeschäfts" [priorTradeSource],
  p.noticeDispatched.seen p.contract.assessment.asOf
    "Absendung der Ausführungsanzeige" [priorTradeSource],
  t.precedesNotice p]

def Pricing.respectsAgreedPrice (p : Pricing) (t : MarketTrade) : Guard := .all [
  t.qualifies p,
  match t.agreedPrice, p.billedPrice with
  | some agreed, some bill => .check "Der berechnete Preis ist für den Kommittenten mindestens ebenso günstig"
      (!better p.contract.direction agreed bill)
  | _, _ => .fact "Der vereinbarte Drittpreis oder der berechnete Preis fehlt"
      .unknown [priorTradeSource]]

end GermanLegalLean.HGB.Commission401
