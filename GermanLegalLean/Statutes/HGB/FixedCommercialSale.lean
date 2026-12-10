import GermanLegalLean.Statutes.HGB.SelfHelpSale

namespace GermanLegalLean.HGB.FixedCommercialSale

open BGB.AvoidanceGrounds (Moment Observation)

abbrev withdrawalSource := "hgb.376.1.1.withdrawal-for-missed-fixed-term"
abbrev damagesSource := "hgb.376.1.1.damages-instead-of-performance-on-default"
abbrev performanceSource := "hgb.376.1.2.immediate-notice-to-maintain-performance"
abbrev abstractSource := "hgb.376.2.1.abstract-market-price-difference"
abbrev coverTimeSource := "hgb.376.3.1.immediate-cover-transaction"
abbrev coverMethodSource := "hgb.376.3.2.public-auction-or-qualified-intermediation"
abbrev auctionSource := "hgb.376.4.1.auction-sale-bidding"
abbrev noticeSource := "hgb.376.4.2.prompt-cover-notice-to-debtor"
abbrev noticeLossSource := "hgb.376.4.2.damages-for-notice-omission"

inductive Side where
  | seller | buyer
  deriving BEq, Repr

def Side.party (s : Side) (sale : CommercialSale.Review) : String :=
  match s with
  | .seller => sale.seller
  | .buyer => sale.buyer

def Side.other : Side → Side
  | .seller => .buyer
  | .buyer => .seller

def Side.priceDifference (creditor : Side) (contract benchmark : Nat) : Nat :=
  match creditor with
  | .seller => contract - benchmark
  | .buyer => benchmark - contract

private def strictlyBefore (a b : Moment) : Bool := a.noLaterThan b && !b.noLaterThan a

private def sameMoment (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

inductive FixedTerm where
  | instant (atTime : Moment)
  | period (fromTime untilTime : Moment)
  | unresolved
  deriving Repr

def FixedTerm.cutoff : FixedTerm → Option Moment
  | .instant atTime => some atTime
  | .period _ endTime => some endTime
  | .unresolved => none

def FixedTerm.valid (term : FixedTerm) (source : String) : Guard :=
  match term with
  | .instant atTime => .check "Der festvereinbarte Zeitpunkt ist kalendarisch bestimmt" atTime.tick?.isSome
  | .period start finish => .check "Die festvereinbarte Leistungsfrist hat einen Anfang vor ihrem Ende"
      (strictlyBefore start finish)
  | .unresolved => .fact "Leistungstermin oder Leistungsfrist sind nicht festgestellt" .unknown [source]

structure Communication where
  contract : String
  fromParty : String
  toParty : String
  received : Observation
  contentMatches : Evidence
  deriving Repr

structure Review where
  sale : CommercialSale.Review
  item : String
  debtor : Side
  term : FixedTerm
  fixedTermAgreement : Evidence
  laterPerformancePossible : Evidence
  performanceMissed : Evidence
  performancePlace : String
  contractAmount : Nat
  currency : String
  deriving Repr

def Review.creditor (r : Review) : Side := r.debtor.other

def Review.fixedSale (r : Review) (source : String) : Guard := .all [
  r.sale.handelskauf source,
  .check "Die für die Prüfung maßgebliche Leistung aus dem Kauf ist bezeichnet" !r.item.isEmpty,
  r.term.valid source,
  .fact "Die wirksame Abrede macht die genaue Einhaltung des Termins oder der Frist für das Geschäft wesentlich"
    r.fixedTermAgreement [source],
  .fact "Eine spätere Leistung ist bei diesem relativen Fixgeschäft möglich" r.laterPerformancePossible [source]]

private def Review.missedTerm (r : Review) (source : String) : Guard := .all [
  r.fixedSale source,
  match r.term.cutoff with
  | some cutoff => .check "Die vereinbarte Leistungszeit oder Leistungsfrist ist am Stichtag abgelaufen"
      (strictlyBefore cutoff r.sale.assessment.asOf)
  | none => .fact "Der Ablauf der Leistungszeit ist offen" .unknown [source],
  .fact "Der Schuldner hat bei diesem Kauf nicht zur vereinbarten Zeit oder innerhalb der festgelegten Frist geleistet"
    r.performanceMissed [source]]

private def Communication.valid (n : Communication) (r : Review) (sender : Side)
    (label source : String) : Guard := .all [
  .check "Erklärung, Absender und Empfänger gehören zum geprüften Fixkauf"
    (n.contract == r.sale.id && n.fromParty == sender.party r.sale && n.toParty == sender.other.party r.sale),
  n.received.seen r.sale.assessment.asOf label [source],
  .fact ("Die Erklärung enthält: " ++ label) n.contentMatches [source]]

private def Review.afterCutoff (r : Review) (event : Observation) (source : String) : Guard :=
  match r.term.cutoff, event.when? with
  | some cutoff, some time => .check "Dieses Ereignis fand erst nach Ablauf der Leistungszeit oder Frist statt"
      (strictlyBefore cutoff time)
  | _, _ => .fact "Der zeitliche Bezug zum Ablauf der Leistungszeit ist offen" .unknown [source]

inductive DefaultBasis where
  | reminder (notice : Communication)
  | reminderUnnecessary (grounds : Evidence)
  | unresolved
  deriving Repr

structure RemedyStatus where
  defaultBasis : DefaultBasis
  responsible : Evidence
  withdrawalAvailable : Evidence
  substituteDamagesAvailable : Evidence
  performanceAvailable : Evidence
  deriving Repr

private def DefaultBasis.establishedFor (basis : DefaultBasis) (r : Review) : Guard :=
  match basis with
  | .reminder n => .all [
    n.valid r r.creditor "Mahnung des Schuldners" damagesSource,
    r.afterCutoff n.received damagesSource]
  | .reminderUnnecessary grounds => .fact "Im konkreten Fall ist eine Mahnung für den Eintritt des Verzugs entbehrlich"
      grounds [damagesSource]
  | .unresolved => .fact "Mahnung oder deren Entbehrlichkeit für den Verzug ist ungeklärt" .unknown [damagesSource]

def Review.mayWithdraw (r : Review) (status : RemedyStatus) : Guard := .all [
  r.missedTerm withdrawalSource,
  .fact "Das Rücktrittsrecht ist im konkreten Fall verfügbar und kein Ausschluss greift"
    status.withdrawalAvailable [withdrawalSource]]

def Review.mayDemandDamages (r : Review) (status : RemedyStatus) : Guard := .all [
  r.missedTerm damagesSource,
  status.defaultBasis.establishedFor r,
  .fact "Der Schuldner hat die nicht fristgerechte Leistung zu vertreten" status.responsible [damagesSource],
  .fact "Der Gläubiger kann im konkreten Fall zum Schadensersatz statt der Leistung übergehen"
    status.substituteDamagesAvailable [damagesSource]]

def Review.maintainsPerformance (r : Review) (status : RemedyStatus) (notice : Communication)
    (immediately : Evidence) : Guard := .all [
  r.missedTerm performanceSource,
  notice.valid r r.creditor "Festhalten an der vertraglichen Erfüllung" performanceSource,
  r.afterCutoff notice.received performanceSource,
  .fact "Das Festhalten an der Erfüllung ist dem Schuldner sofort nach Ablauf angezeigt worden"
    immediately [performanceSource],
  .fact "Der Gläubiger kann den Erfüllungsanspruch noch ausüben" status.performanceAvailable [performanceSource]]

inductive PriceClass where
  | exchange | market | unavailable | unresolved
  deriving BEq, Repr

def PriceClass.listed (kind : PriceClass) (source : String) : Guard :=
  match kind with
  | .exchange | .market => .top
  | .unavailable => .bottom
  | .unresolved => .fact "Börsen- oder Marktpreis der Ware ist nicht festgestellt" .unknown [source]

structure MarketQuote where
  kind : PriceClass
  item : String
  atTime : Moment
  place : String
  currency : String
  amount : Nat
  comparableQuantityAndQuality : Evidence
  verifiedPrice : Evidence
  deriving Repr

private def Review.damagesDemanded (r : Review) (status : RemedyStatus) (demand : Communication)
    (source : String) : Guard := .all [
  r.mayDemandDamages status,
  demand.valid r r.creditor "Verlangen von Schadensersatz wegen Nichterfüllung" source,
  r.afterCutoff demand.received source,
  match status.defaultBasis with
  | .reminder warning =>
    match warning.received.when?, demand.received.when? with
    | some reminderAt, some demandAt =>
      .check "Die Mahnung ist dem Schuldner spätestens beim Schadensersatzverlangen zugegangen"
        (reminderAt.noLaterThan demandAt)
    | _, _ => .fact "Die zeitliche Reihenfolge von Mahnung und Schadensersatzverlangen ist offen" .unknown [source]
  | .reminderUnnecessary _ | .unresolved => .top]

def Review.abstractPriceBasis (r : Review) (status : RemedyStatus) (demand : Communication)
    (quote : MarketQuote) : Guard := .all [
  r.damagesDemanded status demand abstractSource,
  quote.kind.listed abstractSource,
  .check "Die Preisnotierung betrifft Ware, Ort der geschuldeten Leistung und Vertragswährung"
    (quote.item == r.item && !r.performancePlace.isEmpty && quote.place == r.performancePlace &&
      !r.currency.isEmpty && quote.currency == r.currency),
  match r.term.cutoff with
  | some deadline => .check "Die Notierung bezieht sich auf die geschuldete Leistungszeit" (sameMoment quote.atTime deadline)
  | none => .fact "Der Zeitpunkt für den Preisvergleich ist offen" .unknown [abstractSource],
  .fact "Die Notierung bezieht sich auf vergleichbare Menge und Qualität" quote.comparableQuantityAndQuality [abstractSource],
  .fact "Der Börsen- oder Marktpreis ist für diese Leistung belegt" quote.verifiedPrice [abstractSource]]

def Review.abstractPriceDifference (r : Review) (status : RemedyStatus) (demand : Communication)
    (quote : MarketQuote) : Option Nat :=
  if (r.abstractPriceBasis status demand quote).established then
    some (r.creditor.priceDifference r.contractAmount quote.amount)
  else none

inductive CoverMethod where
  | auction (publicity : Evidence)
  | intermediary (qualified : SelfHelpSale.Intermediary) (empoweredForThisTransaction : Evidence)
      (currentPrice : Evidence)
  | unresolved
  deriving Repr

def CoverMethod.proper : CoverMethod → Guard
  | .auction publicity => (SelfHelpSale.SaleMethod.publicAuction publicity).publicProcedure
  | .intermediary qualified authority current => .all [
    qualified.qualifies,
    .fact "Die öffentliche Ermächtigung oder Befugnis erfasst diesen Deckungsverkauf oder Deckungskauf"
      authority [coverMethodSource],
    .fact "Das Deckungsgeschäft wird zum laufenden Preis durchgeführt" current [coverMethodSource]]
  | .unresolved => .fact "Das Verfahren des Deckungsgeschäfts ist ungeklärt" .unknown [coverMethodSource]

structure CoverTransaction where
  contract : String
  actor : String
  saleOrPurchase : Side
  item : String
  equivalence : Evidence
  completed : Observation
  immediatelyAfterCutoff : Evidence
  method : CoverMethod
  amount : Nat
  currency : String
  deriving Repr

private def CoverTransaction.matches (c : CoverTransaction) (r : Review) (source : String) : Guard := .all [
  r.missedTerm source,
  .check "Der Gläubiger deckt genau die vom Fixkauf betroffene Kaufsache durch Verkauf oder Kauf"
    (c.contract == r.sale.id && c.actor == r.creditor.party r.sale && c.saleOrPurchase == r.creditor &&
      c.item == r.item),
  .fact "Das ausgeführte Deckungsgeschäft ersetzt die ausgebliebene Leistung" c.equivalence [source],
  c.completed.seen r.sale.assessment.asOf "Vollzug des Deckungsgeschäfts" [source],
  r.afterCutoff c.completed source]

def CoverTransaction.promptMarketCover (c : CoverTransaction) (r : Review) (kind : PriceClass) : Guard := .all [
  c.matches r coverTimeSource, kind.listed coverTimeSource,
  .fact "Das ausgeführte Deckungsgeschäft folgt sofort nach Ablauf der Leistungszeit"
    c.immediatelyAfterCutoff [coverTimeSource]]

def CoverTransaction.marketCoverBasis (c : CoverTransaction) (r : Review) (kind : PriceClass)
    (status : RemedyStatus) (demand : Communication) : Guard := .all [
  c.promptMarketCover r kind, c.method.proper,
  r.damagesDemanded status demand coverMethodSource,
  .check "Die Deckungssumme ist in derselben Währung wie der Kaufpreis angegeben"
    (!r.currency.isEmpty && r.currency == c.currency)]

def CoverTransaction.marketCoverDifference (c : CoverTransaction) (r : Review) (kind : PriceClass)
    (status : RemedyStatus) (demand : Communication) : Option Nat :=
  if (c.marketCoverBasis r kind status demand).established then
    some (r.creditor.priceDifference r.contractAmount c.amount)
  else none

def CoverTransaction.originalPartiesMayBid (c : CoverTransaction) (r : Review) : Guard := .all [
  c.matches r auctionSource,
  .check "§ 373 Abs. 4 HGB gilt hier für einen Deckungsverkauf" (c.saleOrPurchase == .seller),
  match c.method with
  | .auction publicity => (SelfHelpSale.SaleMethod.publicAuction publicity).mayBid
  | .intermediary .. => .bottom
  | .unresolved => .fact "Ob der Deckungsverkauf durch öffentliche Versteigerung erfolgte, ist ungeklärt"
      .unknown [auctionSource]]

def CoverTransaction.notificationDuty (c : CoverTransaction) (r : Review) : Guard :=
  c.matches r noticeSource

def CoverTransaction.notified (c : CoverTransaction) (r : Review) (notice : Communication)
    (withoutCulpableDelay : Evidence) : Guard := .all [
  c.notificationDuty r,
  notice.valid r r.creditor "Benachrichtigung über dieses vollzogene Deckungsgeschäft" noticeSource,
  match c.completed.when?, notice.received.when? with
  | some completion, some received => .check "Die Benachrichtigung folgt auf den Vollzug des Deckungsgeschäfts"
      (completion.noLaterThan received)
  | _, _ => .fact "Die Reihenfolge von Deckungsgeschäft und Benachrichtigung ist offen" .unknown [noticeSource],
  .fact "Der Schuldner wurde unverzüglich über den Vollzug des Deckungsgeschäfts benachrichtigt"
    withoutCulpableDelay [noticeSource]]

def CoverTransaction.noticeDamages (c : CoverTransaction) (r : Review) (notice : Communication)
    (withoutCulpableDelay omissionEstablished causalLoss : Evidence) : Guard := .all [
  c.notificationDuty r,
  .deny (c.notified r notice withoutCulpableDelay),
  .fact "Bei der Prüfung steht eine pflichtwidrige Unterlassung der unverzüglichen Nachricht fest"
    omissionEstablished [noticeLossSource],
  .fact "Die unterlassene Nachricht hat dem Schuldner einen Schaden verursacht" causalLoss [noticeLossSource]]

end GermanLegalLean.HGB.FixedCommercialSale
