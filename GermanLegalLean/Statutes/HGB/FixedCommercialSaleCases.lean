import GermanLegalLean.Statutes.HGB.FixedCommercialSale

namespace GermanLegalLean.HGB.FixedCommercialSale
namespace Examples

open BGB.AvoidanceGrounds (Moment Observation)

def sale := CommercialSale.baseline

def cutoff : Moment := ⟨date("2026-03-16"),720⟩
def atSecond (second : Fin 86400) : Observation := .occurred ⟨date("2026-03-16"), second⟩

def review : Review :=
  ⟨sale,"Partie A",.seller,.instant cutoff,.yes,.yes,.yes,"Hamburg",10000,"EUR"⟩

def defaultStatus : RemedyStatus := ⟨.reminderUnnecessary .yes,.yes,.yes,.yes,.yes⟩

def fromBuyer (atTime : Observation) : Communication :=
  ⟨sale.id,sale.buyer,sale.seller,atTime,.yes⟩

def fromSeller (atTime : Observation) : Communication :=
  ⟨sale.id,sale.seller,sale.buyer,atTime,.yes⟩

def periodReview : Review := {review with term := .period ⟨date("2026-03-06"),0⟩ cutoff}
def calendarOnly : Review := {review with fixedTermAgreement := .no}
def agreementOpen : Review := {review with fixedTermAgreement := .unknown}
def absoluteTerm : Review := {review with laterPerformancePossible := .no}
def timelyDelivery : Review := {review with performanceMissed := .no}
def futureTerm : Review := {review with term := .instant ⟨date("2027-01-01"),0⟩}
def buyerOwes : Review := {review with debtor := .buyer}
def singleCommercial : Review := {review with sale := {sale with buyerBusiness := ⟨.no,.no,.no⟩}}
def noCommercial : Review :=
  {review with sale := {sale with buyerBusiness := ⟨.no,.no,.no⟩, sellerBusiness := ⟨.no,.no,.no⟩}}

def noDefault : RemedyStatus := {defaultStatus with responsible := .no}
def defaultOpen : RemedyStatus := {defaultStatus with defaultBasis := .unresolved}
def remedyExcluded : RemedyStatus := {defaultStatus with withdrawalAvailable := .no}
def electionSpent : RemedyStatus := {defaultStatus with performanceAvailable := .no}

def insist := fromBuyer (atSecond 730)
def demand := fromBuyer (atSecond 800)
def sellerDemand := fromSeller (atSecond 800)
def notified := fromBuyer (atSecond 748)
def noticeMissing := fromBuyer .absent
def noticeOpen := fromBuyer .unknown
def wrongDebtor : Communication := {insist with toParty := "Dritte"}
def preMatureDemand := fromBuyer (atSecond 715)
def noDemand := fromBuyer .absent
def laterReminder : RemedyStatus := {defaultStatus with defaultBasis := .reminder (fromBuyer (atSecond 810))}

def quote : MarketQuote := ⟨.market,review.item,cutoff,"Hamburg","EUR",13500,.yes,.yes⟩
def exchangeQuote : MarketQuote := {quote with kind := .exchange}
def wrongPlace : MarketQuote := {quote with place := "Bremen"}
def wrongTime : MarketQuote := {quote with atTime := ⟨date("2026-03-16"),750⟩}
def wrongCurrency : MarketQuote := {quote with currency := "USD"}
def quoteOpen : MarketQuote := {quote with verifiedPrice := .unknown}
def lowerQuote : MarketQuote := {quote with amount := 8500}

def cover : CoverTransaction :=
  ⟨sale.id,sale.buyer,.buyer,review.item,.yes,atSecond 740,.yes,
    .intermediary (.authorisedBroker .yes) .yes .yes,12800,"EUR"⟩

def noAuthorisation : CoverTransaction := {cover with method := .intermediary .other .no .yes}
def wrongBrokerScope : CoverTransaction :=
  {cover with method := .intermediary (.authorisedBroker .yes) .no .yes}
def offMarket : CoverTransaction :=
  {cover with method := .intermediary (.auctioneer .yes) .yes .no}
def qualifiedAuctioneer : CoverTransaction :=
  {cover with method := .intermediary (.auctioneer .yes) .yes .yes}
def auctionBuy : CoverTransaction := {cover with method := .auction .yes}
def auctionSell : CoverTransaction :=
  {auctionBuy with actor := sale.seller, saleOrPurchase := .seller, amount := 8700}
def auctionOpen : CoverTransaction := {auctionSell with method := .auction .unknown}
def coverLate : CoverTransaction := {cover with immediatelyAfterCutoff := .no}
def coverTooEarly : CoverTransaction := {cover with completed := atSecond 719}
def coverTimeOpen : CoverTransaction := {cover with immediatelyAfterCutoff := .unknown}
def wrongCoverSide : CoverTransaction := {cover with saleOrPurchase := .seller}

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem relative_fix_and_missed_deadline_allow_withdrawal_without_debtor_default :
    (review.mayWithdraw noDefault).established ∧ (periodReview.mayWithdraw defaultStatus).established ∧
    (singleCommercial.mayWithdraw defaultStatus).established ∧
    (calendarOnly.mayWithdraw defaultStatus).established false ∧
    (absoluteTerm.mayWithdraw defaultStatus).established false ∧
    (futureTerm.mayWithdraw defaultStatus).established false ∧
    (timelyDelivery.mayWithdraw defaultStatus).established false ∧
    (noCommercial.mayWithdraw defaultStatus).established false ∧
    (review.mayWithdraw remedyExcluded).established false ∧
    !((agreementOpen.mayWithdraw defaultStatus).established ||
      (agreementOpen.mayWithdraw defaultStatus).established false) := by decide

theorem damages_instead_of_performance_require_default :
    (review.mayDemandDamages defaultStatus).established ∧
    (review.mayDemandDamages noDefault).established false ∧
    (review.mayDemandDamages {defaultStatus with defaultBasis := .reminder insist}).established ∧
    (review.mayDemandDamages {defaultStatus with defaultBasis := .reminder preMatureDemand}).established false ∧
    !((review.mayDemandDamages defaultOpen).established || (review.mayDemandDamages defaultOpen).established false) := by decide

theorem performance_requires_immediately_received_communication_to_debtor :
    (review.maintainsPerformance defaultStatus insist .yes).established ∧
    (review.maintainsPerformance defaultStatus preMatureDemand .yes).established false ∧
    (review.maintainsPerformance defaultStatus wrongDebtor .yes).established false ∧
    (review.maintainsPerformance defaultStatus insist .no).established false ∧
    (review.maintainsPerformance electionSpent insist .yes).established false ∧
    !((review.maintainsPerformance defaultStatus noticeOpen .unknown).established ||
      (review.maintainsPerformance defaultStatus noticeOpen .unknown).established false) := by decide

theorem abstract_valuation_uses_only_comparable_prices_at_term_and_place :
    review.abstractPriceDifference defaultStatus demand quote = some 3500 ∧
    review.abstractPriceDifference defaultStatus demand exchangeQuote = some 3500 ∧
    buyerOwes.abstractPriceDifference defaultStatus sellerDemand lowerQuote = some 1500 ∧
    review.abstractPriceDifference defaultStatus demand lowerQuote = some 0 ∧
    review.abstractPriceDifference defaultStatus demand wrongPlace = none ∧
    review.abstractPriceDifference defaultStatus demand wrongTime = none ∧
    review.abstractPriceDifference defaultStatus demand wrongCurrency = none ∧
    review.abstractPriceDifference defaultStatus noDemand quote = none ∧
    review.abstractPriceDifference laterReminder demand quote = none ∧
    !((review.abstractPriceBasis defaultStatus demand quoteOpen).established ||
      (review.abstractPriceBasis defaultStatus demand quoteOpen).established false) := by decide

theorem cover_for_market_price_requires_immediacy_and_qualified_procedure :
    (cover.promptMarketCover review .market).established ∧
    (cover.marketCoverBasis review .market defaultStatus demand).established ∧
    (qualifiedAuctioneer.marketCoverBasis review .exchange defaultStatus demand).established ∧
    (auctionBuy.marketCoverBasis review .market defaultStatus demand).established ∧
    cover.marketCoverDifference review .market defaultStatus demand = some 2800 ∧
    auctionSell.marketCoverDifference buyerOwes .market defaultStatus sellerDemand = some 1300 ∧
    (coverLate.promptMarketCover review .market).established false ∧
    (coverTooEarly.promptMarketCover review .market).established false ∧
    (cover.promptMarketCover review .unavailable).established false ∧
    (wrongBrokerScope.marketCoverBasis review .market defaultStatus demand).established false ∧
    (noAuthorisation.marketCoverBasis review .market defaultStatus demand).established false ∧
    (offMarket.marketCoverBasis review .market defaultStatus demand).established false ∧
    (wrongCoverSide.marketCoverBasis review .market defaultStatus demand).established false ∧
    !((coverTimeOpen.promptMarketCover review .market).established ||
      (coverTimeOpen.promptMarketCover review .market).established false) := by decide

theorem original_parties_may_bid_only_in_a_public_auction_sale :
    (auctionSell.originalPartiesMayBid buyerOwes).established ∧
    (auctionBuy.originalPartiesMayBid review).established false ∧
    (cover.originalPartiesMayBid review).established false ∧
    !((auctionOpen.originalPartiesMayBid buyerOwes).established ||
      (auctionOpen.originalPartiesMayBid buyerOwes).established false) := by decide

theorem cover_notice_is_independent_of_method_and_omission_must_cause_loss :
    (cover.notified review notified .yes).established ∧
    (offMarket.notificationDuty review).established ∧
    (coverLate.notificationDuty review).established ∧
    (auctionSell.notified buyerOwes (fromSeller (atSecond 750)) .yes).established ∧
    (cover.notified review wrongDebtor .yes).established false ∧
    (cover.noticeDamages review noticeMissing .no .yes .yes).established ∧
    (cover.noticeDamages review noticeMissing .no .yes .no).established false ∧
    (cover.noticeDamages review notified .yes .yes .yes).established false ∧
    !((cover.noticeDamages review noticeOpen .unknown .unknown .yes).established ||
      (cover.noticeDamages review noticeOpen .unknown .unknown .yes).established false) := by decide

structure Scenario where
  purchase : Review := review
  status : RemedyStatus := defaultStatus
  performanceNotice : Communication := insist
  insistedImmediately : Evidence := .yes
  claim : Communication := demand
  benchmark : MarketQuote := quote
  replacement : CoverTransaction := cover
  coverPriceClass : PriceClass := .market
  report : Communication := notified
  promptNotice : Evidence := .yes
  omission : Evidence := .no
  lossFromOmission : Evidence := .no

private def row (id description : String) (s : Scenario := {}) : BGB.PackageCase :=
  let r := s.purchase
  let c := s.replacement
  let a := r.sale.assessment
  ⟨"hgb-fixed-commercial-sale-" ++ id,description,[
    a.finding withdrawalSource [withdrawalSource] "Bei versäumter Leistungszeit kann der Gläubiger zurücktreten"
      (r.mayWithdraw s.status),
    a.finding damagesSource [damagesSource] "Bei Schuldnerverzug kann der Gläubiger Schadensersatz statt Erfüllung verlangen"
      (r.mayDemandDamages s.status),
    a.finding performanceSource [performanceSource] "Die sofortige Anzeige erhält dem Gläubiger den Erfüllungsanspruch"
      (r.maintainsPerformance s.status s.performanceNotice s.insistedImmediately),
    a.finding abstractSource [abstractSource] "Der Schadensersatz darf sich auf die abstrakte Börsen- oder Marktpreisdifferenz stützen"
      (r.abstractPriceBasis s.status s.claim s.benchmark),
    a.finding coverTimeSource [coverTimeSource] "Die Marktware wurde sofort nach Fristablauf durch ein Geschäft gedeckt"
      (c.promptMarketCover r s.coverPriceClass),
    a.finding coverMethodSource [coverTimeSource,coverMethodSource]
      "Die Voraussetzungen für die Anrechnung des konkreten Deckungsgeschäfts nach § 376 Abs. 3 HGB sind erfüllt"
      (c.marketCoverBasis r s.coverPriceClass s.status s.claim),
    a.finding auctionSource [auctionSource,SelfHelpSale.biddingSource]
      "Verkäufer und Käufer dürfen bei der öffentlichen Versteigerung des Deckungsverkaufs mitbieten"
      (c.originalPartiesMayBid r),
    a.finding noticeSource [noticeSource] "Der Gläubiger hat den Schuldner über den vollzogenen Deckungsvorgang unverzüglich informiert"
      (c.notified r s.report s.promptNotice),
    a.finding noticeLossSource [noticeSource,noticeLossSource]
      "Der Gläubiger muss dem Schuldner den durch unterlassene Nachricht verursachten Schaden ersetzen"
      (c.noticeDamages r s.report s.promptNotice s.omission s.lossFromOmission)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "fixed-instant" "Die Ware wird nicht genau zur vereinbarten Leistungszeit geliefert.",
  row "fixed-period" "Der Verkäufer lässt die für beide Seiten entscheidende Leistungsfrist verstreichen."
    {purchase := periodReview},
  row "calendar-date-only" "Der Vertrag nennt einen Termin ohne die für den Fixkauf erforderliche Abrede."
    {purchase := calendarOnly},
  row "fixity-unresolved" "Die Bindung des Geschäfts an die genaue Leistungszeit ist offen."
    {purchase := agreementOpen},
  row "absolute-fixed-term" "Nach dem Termin kann die vereinbarte Leistung nicht mehr nachgeholt werden."
    {purchase := absoluteTerm},
  row "timely-performance" "Der Verkäufer erfüllt rechtzeitig." {purchase := timelyDelivery},
  row "term-not-elapsed" "Die Leistungszeit ist noch nicht abgelaufen." {purchase := futureTerm},
  row "one-commercial-party" "Der Kauf gehört nur für den Verkäufer zu seinem Handelsgewerbe."
    {purchase := singleCommercial},
  row "private-deal" "Keine Partei handelt als Kaufmann für ihr Handelsgewerbe." {purchase := noCommercial},
  row "withdrawal-without-default" "Der Schuldner hat den Zeitverstoß nicht zu vertreten, der Rücktritt ist verfügbar."
    {status := noDefault},
  row "default-open" "Ob eine Mahnung notwendig war, ist ungeklärt." {status := defaultOpen},
  row "withdrawal-excluded" "Für den sonst gegebenen Rücktritt liegt ein Ausschlussgrund vor."
    {status := remedyExcluded},
  row "notice-too-early" "Die Anzeige der Erfüllungswahl geht vor dem vertraglichen Fristablauf zu."
    {performanceNotice := preMatureDemand},
  row "notice-late" "Das Erfüllungsverlangen geht verspätet zu." {insistedImmediately := .no},
  row "notice-misaddressed" "Das Erfüllungsverlangen geht nur einem Dritten zu."
    {performanceNotice := wrongDebtor},
  row "performance-notice-open" "Zugang und Pünktlichkeit der Anzeige sind ungeklärt."
    {performanceNotice := noticeOpen, insistedImmediately := .unknown},
  row "election-spent" "Die Ausübung eines anderen Rechts schließt das Festhalten an Erfüllung aus."
    {status := electionSpent},
  row "exchange-quote" "Die geschuldete Ware ist am Ort und zur Zeit der Leistung an einer Börse notiert."
    {benchmark := exchangeQuote},
  row "quote-other-place" "Die Kursangabe betrifft einen anderen Leistungsort." {benchmark := wrongPlace},
  row "quote-other-time" "Die Kursangabe betrifft einen späteren Zeitpunkt." {benchmark := wrongTime},
  row "quote-other-currency" "Der Vergleichsbetrag lautet ohne Umrechnung auf eine andere Währung."
    {benchmark := wrongCurrency},
  row "quote-not-verified" "Der Nachweis des Marktpreises ist ungeklärt." {benchmark := quoteOpen},
  row "damages-not-demanded" "Der Gläubiger hat Schadensersatz noch nicht verlangt." {claim := noDemand},
  row "damages-demand-before-reminder" "Die notwendige Mahnung geht dem Schuldner erst nach dem Schadensersatzverlangen zu."
    {status := laterReminder},
  row "late-cover" "Der Deckungskauf wird erst nach Ablauf der dafür maßgeblichen Zeit ausgeführt."
    {replacement := coverLate},
  row "premature-cover" "Der Deckungskauf erfolgt vor Ablauf der Leistungszeit."
    {replacement := coverTooEarly},
  row "cover-promptness-open" "Die sofortige Durchführung des Deckungskaufs ist ungeklärt."
    {replacement := coverTimeOpen},
  row "cover-no-market-price" "Die Ware ist ohne Börsen- oder Marktpreis." {coverPriceClass := .unavailable},
  row "cover-no-intermediary-authority" "Der Vermittler besitzt keine erforderliche öffentliche Ermächtigung."
    {replacement := noAuthorisation},
  row "cover-broker-wrong-authority" "Der Makler ist zu entsprechenden Verkäufen, aber nicht zu diesem Kauf ermächtigt."
    {replacement := wrongBrokerScope},
  row "cover-unqualified-price" "Der Mittler schließt das Deckungsgeschäft zu einem abweichenden Preis."
    {replacement := offMarket},
  row "cover-wrong-direction" "Der bezeichnete Deckungsverkauf ersetzt die dem Käufer geschuldete Lieferung nicht."
    {replacement := wrongCoverSide},
  row "cover-auction-buyer" "Der Käufer nimmt einen Deckungskauf in öffentlicher Versteigerung vor."
    {replacement := auctionBuy},
  row "cover-auction-seller" "Der Verkäufer nimmt bei ausgebliebener Käuferleistung einen Deckungsverkauf in öffentlicher Versteigerung vor."
    {purchase := buyerOwes, performanceNotice := fromSeller (atSecond 730), replacement := auctionSell,
      benchmark := lowerQuote, claim := sellerDemand, report := fromSeller (atSecond 748)},
  row "cover-auction-open" "Der Deckungsverkauf ist festgestellt, der öffentliche Charakter der Versteigerung ist offen."
    {purchase := buyerOwes, replacement := auctionOpen, claim := sellerDemand},
  row "cover-notice-misaddressed" "Der Gläubiger meldet das Deckungsgeschäft einem Dritten."
    {report := wrongDebtor},
  row "cover-notice-omission-loss" "Wegen der unterlassenen Anzeige des Kaufes entsteht dem Schuldner ein Schaden."
    {report := noticeMissing, promptNotice := .no, omission := .yes, lossFromOmission := .yes},
  row "cover-notice-omission-no-loss" "Die unterlassene Anzeige des Kaufes bleibt ohne Schaden."
    {report := noticeMissing, promptNotice := .no, omission := .yes},
  row "cover-notice-unknown" "Eine Pflichtverletzung bei der Nachricht ist ungeklärt."
    {report := noticeOpen, promptNotice := .unknown, omission := .unknown, lossFromOmission := .yes}
]

end Examples

def package : BGB.Package :=
  ⟨"fixed-commercial-sale","Fixhandelskauf, Schadensberechnung und Benachrichtigung nach § 376 HGB",Examples.cases⟩

end GermanLegalLean.HGB.FixedCommercialSale
