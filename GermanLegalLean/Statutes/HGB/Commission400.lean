import GermanLegalLean.Statutes.HGB.Commission383

namespace GermanLegalLean.HGB.Commission400

open BGB.AvoidanceGrounds (Moment Observation)

abbrev entrySource := "hgb.400.1.1.self-entry-for-eligible-market-goods"
abbrev accountsSource := "hgb.400.2.1.accounting-by-market-price-proof"
abbrev timeSource := "hgb.400.2.2.execution-time-is-dispatch-release"
abbrev closingSource := "hgb.400.3.1.closing-price-protection"
abbrev courseSource := "hgb.400.4.1.prescribed-course-controls-price"
abbrev officialSource := "hgb.400.5.1.official-price-protection"

inductive AgentAct where
  | suppliesAsSeller | takesAsBuyer | other | unresolved
  deriving Repr

structure Quote where
  subjectId : String
  marketId : String
  atTime : Moment
  price : Nat
  official : Evidence
  deriving Repr

inductive Course where
  | opening | middle | closing
  deriving Repr

inductive CourseInstruction where
  | none
  | specified (course : Course) (quote : Option Quote) (correspondsToCourse : Evidence)
  | unresolved
  deriving Repr

structure Review where
  contract : Commission383.Contract
  marketId : String
  hasMarketPrice : Evidence
  hasOfficialPrice : Evidence
  principalProhibited : Evidence
  act : AgentAct
  actConcernsSameGoods : Evidence
  dispatchRelease : Observation
  chargedPrice : Nat
  priceAtDispatch : Option Quote
  duringMarketHoursRequired : Evidence
  marketClose : Observation
  priceAtClose : Option Quote
  courseInstruction : CourseInstruction
  officialPrice : Option Quote
  officialBenchmarkRelevant : Evidence
  deriving Repr

def Review.mayEnter (r : Review) : Guard := .all [
  r.contract.qualifies,
  .check "Die maßgebliche Börse oder der maßgebliche Markt ist identifiziert" (!r.marketId.isEmpty),
  match r.contract.subjectKind with
  | .goods => .any [
    .fact "Die Ware hat einen Börsen- oder Marktpreis" r.hasMarketPrice [entrySource],
    .fact "Für die Ware wird ein Börsen- oder Marktpreis amtlich festgestellt" r.hasOfficialPrice [entrySource]]
  | .securities => .fact "Für das Wertpapier wird ein Börsen- oder Marktpreis amtlich festgestellt"
      r.hasOfficialPrice [entrySource]
  | .other => .bottom
  | .unresolved => .fact "Ware oder Wertpapier als Geschäftsgegenstand sind ungeklärt" .unknown [entrySource],
  .deny (.fact "Der Kommittent hat den Selbsteintritt für den Auftrag ausgeschlossen" r.principalProhibited [entrySource])]

def Review.entersThroughPerformance (r : Review) : Guard := .all [
  r.mayEnter,
  .fact "Lieferung oder Übernahme betrifft denselben Gegenstand" r.actConcernsSameGoods [entrySource],
  match r.contract.direction, r.act with
  | .purchase,.suppliesAsSeller | .sale,.takesAsBuyer => .top
  | .unresolved,_ | _,.unresolved => .fact "Die Richtung der konkreten Ausführung ist ungeklärt" .unknown [entrySource]
  | _,_ => .bottom]

def Review.dispatchEstablished (r : Review) : Guard := .all [
  r.dispatchRelease.seen r.contract.assessment.asOf
    "Die Ausführungsanzeige ist zur Absendung an den Kommittenten abgegeben" [timeSource],
  match r.contract.undertaking.when?, r.dispatchRelease.when? with
  | some accepted, some dispatch =>
    .check "Die Abgabe zur Absendung folgt auf die Auftragsübernahme" (accepted.noLaterThan dispatch)
  | _, _ => .fact "Die Reihenfolge von Auftragsübernahme und Abgabe ist ungeklärt" .unknown [timeSource]]

def Review.executionTick? (r : Review) : Option Nat :=
  if (Guard.all [r.entersThroughPerformance,r.dispatchEstablished]).established then
    r.dispatchRelease.when?.bind Moment.tick?
  else none

def Review.executionTimeMatches (r : Review) (time : Moment) : Guard := .all [
  r.entersThroughPerformance,r.dispatchEstablished,
  match r.dispatchRelease.when? with
  | some dispatch => .check "Der maßgebliche Ausführungszeitpunkt entspricht der Abgabe zur Absendung"
      (dispatch.tick? == time.tick?)
  | none => .fact "Der Zeitpunkt der Abgabe zur Absendung ist ungeklärt" .unknown [timeSource]]

def Review.quoteForGoods (r : Review) (q : Quote) : Bool :=
  q.marketId == r.marketId && q.subjectId == r.contract.subjectId && q.atTime.noLaterThan r.contract.assessment.asOf

def Review.noWorseThan (r : Review) (price : Nat) : Guard :=
  match r.contract.direction with
  | .purchase => .check "Der berechnete Einkaufspreis übersteigt den Vergleichspreis nicht" (r.chargedPrice ≤ price)
  | .sale => .check "Der berechnete Verkaufspreis unterschreitet den Vergleichspreis nicht" (price ≤ r.chargedPrice)
  | .other => .bottom
  | .unresolved => .fact "Die für den Preisvergleich maßgebliche Richtung ist ungeklärt" .unknown []

def Review.quoteAt (r : Review) (quote : Option Quote) (time : Observation)
    (source : String) : Guard :=
  match quote, time.when? with
  | some q, some t => .all [
    .check "Der belegte Preis betrifft dasselbe Gut, denselben Markt und den maßgeblichen Zeitpunkt"
      (r.quoteForGoods q && q.atTime.tick? == t.tick?),
    r.noWorseThan q.price]
  | _, _ => .fact "Ein zuordenbarer Vergleichspreis oder Zeitpunkt ist ungeklärt" .unknown [source]

def Review.provesMarketPrice (r : Review) : Guard := .all [
  r.entersThroughPerformance,r.dispatchEstablished,
  r.quoteAt r.priceAtDispatch r.dispatchRelease accountsSource]

def Review.releasedAfterClose (r : Review) : Guard := .all [
  r.dispatchEstablished,
  r.marketClose.seen r.contract.assessment.asOf "Der maßgebliche Börsen- oder Marktschluss ist festgestellt" [closingSource],
  match r.marketClose.when?, r.dispatchRelease.when? with
  | some close, some dispatch => .check "Die Ausführungsanzeige wurde nach Marktschluss zur Absendung abgegeben"
      (!(dispatch.noLaterThan close))
  | _, _ => .fact "Die Reihenfolge von Marktschluss und Abgabe zur Absendung ist ungeklärt" .unknown [closingSource]]

def Review.compliesWithClosingPrice (r : Review) : Guard := .all [
  r.entersThroughPerformance,
  .fact "Der Auftrag war während der Börsen- oder Marktzeit auszuführen" r.duringMarketHoursRequired [closingSource],
  r.releasedAfterClose,
  r.quoteAt r.priceAtClose r.marketClose closingSource]

def Review.compliesWithSpecifiedCourse (r : Review) : Guard := .all [
  r.entersThroughPerformance,
  match r.courseInstruction with
  | .none => .bottom
  | .unresolved => .fact "Die Anweisung zu einem bestimmten Kurs ist ungeklärt" .unknown [courseSource]
  | .specified _ none _ => .fact "Der Preis zum ausdrücklich bestimmten Kurs ist ungeklärt" .unknown [courseSource]
  | .specified _ (some q) matchesCourse => .all [
    .check "Der belegte Kurs gehört zu demselben Gut und Markt" (r.quoteForGoods q),
    .fact "Der belegte Kurs entspricht dem bestimmten ersten, mittleren oder letzten Kurs" matchesCourse [courseSource],
    .check "Genau der bestimmte Kurs wird in Rechnung gestellt" (r.chargedPrice == q.price)]]

def Review.compliesWithOfficialPrice (r : Review) : Guard := .all [
  r.entersThroughPerformance,
  .fact "Für den Gegenstand wird der Börsen- oder Marktpreis amtlich festgestellt" r.hasOfficialPrice [officialSource],
  match r.officialPrice with
  | none => .fact "Der maßgebliche amtlich festgestellte Börsen- oder Marktpreis ist ungeklärt" .unknown [officialSource]
  | some q => .all [
    .check "Der amtlich festgestellte Preis gehört zu demselben Gut und Markt" (r.quoteForGoods q),
    .fact "Die Preisfeststellung ist amtlich" q.official [officialSource],
    .fact "Die Preisfeststellung gehört zum rechtlich maßgeblichen Kurszeitpunkt" r.officialBenchmarkRelevant [officialSource],
    r.noWorseThan q.price]]

end GermanLegalLean.HGB.Commission400
