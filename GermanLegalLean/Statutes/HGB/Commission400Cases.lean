import GermanLegalLean.Statutes.HGB.Commission400
import GermanLegalLean.Statutes.HGB.Commission383Cases

namespace GermanLegalLean.HGB.Commission400
namespace Examples

open BGB.AvoidanceGrounds (Moment)

def contract := Commission383.Examples.contract
def market := "Warenbörse Nord"
def releaseTime : Moment := ⟨date("2026-07-01"),40000⟩
def closeTime : Moment := ⟨date("2026-07-01"),36000⟩
def receiptTime : Moment := ⟨date("2026-07-02"),40000⟩

def marketQuote : Quote := ⟨contract.subjectId,market,releaseTime,1000,.no⟩
def closingQuote : Quote := { marketQuote with atTime := closeTime, price := 1100 }
def officialQuote : Quote := { closingQuote with official := .yes }

def sale : Review :=
  ⟨contract,market,.yes,.yes,.no,.takesAsBuyer,.yes,.occurred releaseTime,1100,some marketQuote,
    .yes,.occurred closeTime,some closingQuote,.none,some officialQuote,.yes⟩

def purchase : Review :=
  { sale with contract := { contract with direction := .purchase }, act := .suppliesAsSeller, chargedPrice := 1000 }

def barred : Review := { sale with principalProhibited := .yes }
def barUnresolved : Review := { sale with principalProhibited := .unknown }
def noMarketPrice : Review := { sale with hasMarketPrice := .no, hasOfficialPrice := .no }
def securities : Review := { sale with contract := { contract with subjectKind := .securities } }
def nonOfficialSecurities : Review := { securities with hasOfficialPrice := .no }
def wrongRole : Review := { sale with act := .suppliesAsSeller }
def unrelatedGoods : Review := { sale with actConcernsSameGoods := .no }
def tooLowAtDispatch : Review := { sale with chargedPrice := 999 }
def tooHighForPurchase : Review := { purchase with chargedPrice := 1001 }
def quoteUnresolved : Review := { sale with priceAtDispatch := none }
def wrongMarket : Review := { sale with priceAtDispatch := some { marketQuote with marketId := "Warenbörse Süd" } }
def wrongQuoteTime : Review := { sale with priceAtDispatch := some { marketQuote with atTime := receiptTime } }
def dispatchUnknown : Review := { sale with dispatchRelease := .unknown }
def lowerThanClose : Review := { sale with chargedPrice := 1050 }
def releasedAtClose : Review := { sale with dispatchRelease := .occurred closeTime }
def noMarketHoursInstruction : Review := { sale with duringMarketHoursRequired := .no }
def specificCourse : Review := { sale with courseInstruction := .specified .closing (some closingQuote) .yes }
def wrongPriceForSpecificCourse : Review := { specificCourse with chargedPrice := 1150 }
def specificCourseUnresolved : Review := { sale with courseInstruction := .specified .middle none .unknown }
def lowerThanOfficial : Review := { sale with chargedPrice := 1099 }
def nonOfficialQuote : Review := { securities with officialPrice := some closingQuote }
def officialTimeDisputed : Review := { securities with officialBenchmarkRelevant := .disputed }

theorem only_eligible_market_goods_and_matching_self_performance :
    sale.entersThroughPerformance.established ∧ purchase.entersThroughPerformance.established ∧
    securities.entersThroughPerformance.established ∧ barred.entersThroughPerformance.established false ∧
    noMarketPrice.entersThroughPerformance.established false ∧ nonOfficialSecurities.entersThroughPerformance.established false ∧
    wrongRole.entersThroughPerformance.established false ∧ unrelatedGoods.entersThroughPerformance.established false ∧
    !(barUnresolved.mayEnter.established || barUnresolved.mayEnter.established false) := by decide

theorem accounting_uses_release_benchmark_and_direction :
    sale.provesMarketPrice.established ∧ purchase.provesMarketPrice.established ∧
    tooLowAtDispatch.provesMarketPrice.established false ∧ tooHighForPurchase.provesMarketPrice.established false ∧
    wrongMarket.provesMarketPrice.established false ∧ wrongQuoteTime.provesMarketPrice.established false ∧
    !(quoteUnresolved.provesMarketPrice.established || quoteUnresolved.provesMarketPrice.established false) := by decide

theorem timing_selects_dispatch_release_and_distinguishes_later_receipt :
    sale.executionTick? = releaseTime.tick? ∧ (sale.executionTimeMatches releaseTime).established ∧
    (sale.executionTimeMatches receiptTime).established false ∧ dispatchUnknown.executionTick? = none := by decide

theorem after_market_close_the_closing_price_protects_principal :
    sale.compliesWithClosingPrice.established ∧ lowerThanClose.provesMarketPrice.established ∧
    lowerThanClose.compliesWithClosingPrice.established false ∧ releasedAtClose.compliesWithClosingPrice.established false ∧
    noMarketHoursInstruction.compliesWithClosingPrice.established false := by decide

theorem prescribed_course_must_be_matched_exactly_without_reference_to_dispatch :
    specificCourse.compliesWithSpecifiedCourse.established ∧
    ({ specificCourse with dispatchRelease := .unknown } : Review).compliesWithSpecifiedCourse.established ∧
    wrongPriceForSpecificCourse.compliesWithSpecifiedCourse.established false ∧
    !(specificCourseUnresolved.compliesWithSpecifiedCourse.established ||
      specificCourseUnresolved.compliesWithSpecifiedCourse.established false) := by decide

theorem only_the_applicable_official_benchmark_supports_a_price :
    sale.compliesWithOfficialPrice.established ∧ lowerThanOfficial.compliesWithOfficialPrice.established false ∧
    nonOfficialQuote.compliesWithOfficialPrice.established false ∧
    !(officialTimeDisputed.compliesWithOfficialPrice.established ||
      officialTimeDisputed.compliesWithOfficialPrice.established false) := by decide

private def row (id description : String) (r : Review) (testedTime : Moment := releaseTime) : BGB.PackageCase :=
  let a := r.contract.assessment
  ⟨"hgb-commission-400-" ++ id,description,[
    a.finding entrySource [entrySource] "Der Kommissionär führt den Auftrag durch zulässige Eigenlieferung oder Eigenübernahme aus"
      r.entersThroughPerformance,
    a.finding accountsSource [accountsSource] "Der nachgewiesene Preis zur Zeit der Ausführung ist eingehalten"
      r.provesMarketPrice,
    a.finding timeSource [timeSource] "Der geprüfte Ausführungszeitpunkt entspricht der Abgabe der Anzeige zur Absendung"
      (r.executionTimeMatches testedTime),
    a.finding closingSource [closingSource] "Nach Börsen- oder Marktschluss wird der Schlussvergleichspreis eingehalten"
      r.compliesWithClosingPrice,
    a.finding courseSource [courseSource] "Der Kommissionär berechnet genau den vorgeschriebenen Kurs"
      r.compliesWithSpecifiedCourse,
    a.finding officialSource [officialSource] "Der Preis ist für den Kommittenten gegenüber der amtlichen Feststellung gleich oder günstiger"
      r.compliesWithOfficialPrice],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "sale-entry" "Der Verkaufskommissionär übernimmt die Ware selbst als Käufer zum Schlusskurs." sale,
  row "purchase-entry" "Der Einkaufskommissionär liefert selbst als Verkäufer zu einem für den Kommittenten günstigen Preis." purchase,
  row "entry-excluded" "Der Kommittent hat den Selbsteintritt für den Auftrag untersagt." barred,
  row "instruction-unresolved" "Ob der Kommittent einen Selbsteintritt ausgeschlossen hat, ist ungeklärt." barUnresolved,
  row "market-price-absent" "Die Ware hat keinen Markt- oder Börsenpreis." noMarketPrice,
  row "official-security-price" "Ein Wertpapier wird mit amtlich festgestelltem Börsenpreis gehandelt." securities,
  row "only-nonofficial-security-price" "Für das Wertpapier gibt es ausschließlich eine nichtamtliche Notierung." nonOfficialSecurities,
  row "wrong-role" "Bei einer Verkaufskommission soll der Kommissionär selbst als Verkäufer auftreten." wrongRole,
  row "wrong-subject" "Die Übernahme betrifft einen anderen Gegenstand als den des Auftrags." unrelatedGoods,
  row "sale-price-below-dispatch-benchmark" "Bei einem Verkauf ist der angesetzte Preis auch gegenüber der Notierung zur Ausführung zu niedrig." tooLowAtDispatch,
  row "purchase-price-above-dispatch-benchmark" "Beim Einkauf liegt der Preis über der Notierung bei Abgabe der Anzeige." tooHighForPurchase,
  row "unverified-market-price" "Der zum Zeitpunkt der Ausführung maßgebliche Preis ist noch ungeklärt." quoteUnresolved,
  row "price-from-different-market" "Der Preisbeleg betrifft einen anderen Markt." wrongMarket,
  row "price-observed-late" "Der Preisbeleg gehört zum Zeitpunkt des späteren Zugangs der Ausführungsanzeige." wrongQuoteTime,
  row "dispatch-time-open" "Der Zeitpunkt der Abgabe zur Absendung ist ungeklärt." dispatchUnknown,
  row "later-receipt" "Als Ausführungszeit wird der Eingang der Nachricht statt ihrer Abgabe zur Absendung behauptet." sale receiptTime,
  row "below-close-above-dispatch" "Die Anzeige wird nach Marktschluss abgegeben. Der Verkaufspreis genügt der späteren Notierung, unterschreitet aber den Schlusskurs." lowerThanClose,
  row "release-at-the-close" "Die Anzeige wird genau mit dem Marktschluss zur Absendung abgegeben." releasedAtClose closeTime,
  row "no-market-hour-condition" "Der Auftrag musste nicht während der Marktzeit ausgeführt werden." noMarketHoursInstruction,
  row "specified-closing-course" "Der verlangte Schlusskurs wurde genau berechnet." specificCourse,
  row "changed-prescribed-course" "Statt des verlangten Kurses wurde ein anderer Preis berechnet." wrongPriceForSpecificCourse,
  row "specified-course-unverified" "Ein Mittelkurs wurde vorgegeben. Sein Zahlenwert ist noch ungeklärt." specificCourseUnresolved,
  row "below-official-sale-price" "Der Verkaufspreis unterschreitet die amtliche Preisfeststellung." lowerThanOfficial,
  row "nonofficial-quote-as-proof" "Zur amtlichen Bewertung wird ein bloß nichtamtlicher Preisbeleg vorgelegt." nonOfficialQuote,
  row "official-correspondence-disputed" "Die Zuordnung der amtlichen Feststellung zum relevanten Kurszeitpunkt ist streitig." officialTimeDisputed
]

end Examples

def package : BGB.Package :=
  ⟨"commission-400","Selbsteintritt, Ausführungszeit und Preisgrenzen nach § 400 HGB",Examples.cases⟩

end GermanLegalLean.HGB.Commission400
