import GermanLegalLean.Statutes.BGB.Deadlines

namespace GermanLegalLean.BGB.Obligations

open Std.Time

def claimSource := "bgb.241.1.1.performance-claim"
def abstentionSource := "bgb.241.1.2.forbearance"
def regardSource := "bgb.241.2.1.consideration-duty"
def unsolicitedSource := "bgb.241a.1.1.unordered"
def misdirectedSource := "bgb.241a.2.1.misdirected"
def mistakenOrderSource := "bgb.241a.2.1.mistaken-order"
def recognitionSource := "bgb.241a.2.1.awareness"
def noDisadvantageSource := "bgb.241a.3.1.protective"
def circumventionSource := "bgb.241a.3.2.anti-avoidance"
def faithSource := "bgb.242.1.good-faith"
def averageSource := "bgb.243.1.1.medium-quality"
def specificationSource := "bgb.243.2.1.specification"
def euroSource := "bgb.244.1.1.euro-option"
def exchangeSource := "bgb.244.2.1.payment-rate"
def coinSource := "bgb.245.1.obsolete-coin"
def fourPercentSource := "bgb.246.1.four-percent"
def baseStartSource := "bgb.247.1.1.statutory-start"
def baseChangeSource := "bgb.247.1.2.semiannual-change"
def baseReferenceSource := "bgb.247.1.3.ecb-reference"
def publicationSource := "bgb.247.2.1.publication-duty"
def compoundSource := "bgb.248.1.1.compound-prohibition"
def depositSource := "bgb.248.2.1.new-interest-bearing-deposit"
def loanSource := "bgb.248.2.2.authorized-loan"
def restorationSource := "bgb.249.1.1.restitution"
def moneySource := "bgb.249.2.1.money-option"
def vatSource := "bgb.249.2.2.actual-vat"

private def finding (id : String) (sources : List String) (subject outcome : String)
    (guard : Guard) (eventAt : Option Tick := none) : Branch String :=
  ⟨id, sources, subject, outcome, guard, eventAt⟩

/-- Ein belegter Datenwert ist von einem offenen oder widersprüchlichen Wert getrennt. -/
inductive Datum (α : Type) where
  | found (value : α) | unknown | disputed
  deriving Repr

def Datum.value? : Datum α → Option α
  | .found data => some data
  | _ => none

def Datum.checked (datum : Datum α) (label : String) (sources : List String)
    (check : α → Guard) : Guard :=
  match datum with
  | .found data => check data
  | .unknown => .fact label .unknown sources
  | .disputed => .fact label .disputed sources

structure Parties where
  creditor : String := "G"
  debtor : String := "S"
  deriving Repr

def Parties.distinct (p : Parties) : Guard :=
  .check "Beide Personen sind bezeichnet und voneinander verschieden"
    (!p.creditor.isEmpty && !p.debtor.isEmpty && p.creditor != p.debtor)

structure Obligation where
  id : String := "Schuldverhältnis V"
  parties : Parties := {}
  existsInLaw : Evidence := .unknown
  deriving Repr

def Obligation.given (debt : Obligation) (sources : List String) : Guard := .all [
  debt.parties.distinct, .check "Schuldverhältnis ist konkret bezeichnet" !debt.id.isEmpty,
  .fact s!"{debt.id} besteht zwischen {debt.parties.creditor} und {debt.parties.debtor}"
    debt.existsInLaw sources]

inductive Performance where
  | act (description : String) | abstain (description : String)
  deriving Repr

def Performance.label : Performance → String
  | .act what => what
  | .abstain what => s!"Unterlassen von {what}"

inductive PartyDirection where
  | creditorToDebtor | debtorToCreditor
  deriving Repr

inductive ProtectedInterest where
  | right | protectedGood | interest
  deriving Repr

structure Regard where
  direction : PartyDirection
  category : ProtectedInterest
  subjectMatter : String
  dutyFollowsFromRelationship : Evidence := .unknown
  deriving Repr

structure PerformanceFacts where
  obligation : Obligation := {}
  performance : Performance
  performanceOwed : Evidence := .unknown
  regard : Option Regard := none
  deriving Repr

def performanceClaimRule (f : PerformanceFacts) : Branch String :=
  let sources := match f.performance with
    | .act _ => [claimSource]
    | .abstain _ => [claimSource, abstentionSource]
  let p := f.obligation.parties
  finding "obligation-performance-claim" sources f.obligation.id
    s!"{p.creditor} kann {f.performance.label} von {p.debtor} als geschuldete Leistung fordern."
    (.all [f.obligation.given sources,
      .check "Positive Leistung oder zu unterlassendes Verhalten ist bezeichnet"
        (match f.performance with | .act what | .abstain what => !what.isEmpty),
      .fact "Gerade diese Leistung ist Inhalt des Schuldverhältnisses" f.performanceOwed sources])

def regardDutyRule (debt : Obligation) (f : Regard) : Branch String :=
  let (obliged, protectedParty) := match f.direction with
    | .creditorToDebtor => (debt.parties.creditor, debt.parties.debtor)
    | .debtorToCreditor => (debt.parties.debtor, debt.parties.creditor)
  let category := match f.category with
    | .right => "das bezeichnete Recht"
    | .protectedGood => "das bezeichnete Rechtsgut"
    | .interest => "das bezeichnete Interesse"
  finding "obligation-regard-duty" [regardSource] debt.id
    s!"{obliged} muss auf {category} von {protectedParty} Rücksicht nehmen."
    (.all [debt.given [regardSource], .check "Geschützter Gegenstand ist konkret bezeichnet" !f.subjectMatter.isEmpty,
      .fact s!"Diese Rücksichtspflicht für {f.subjectMatter} folgt aus dem Inhalt des Schuldverhältnisses"
        f.dutyFollowsFromRelationship [regardSource]])

inductive ConsumerProvision where
  | goods (soldUnderJudicialMeasure : Evidence)
  | otherService
  deriving Repr

structure RecipientAwareness where
  recognized : Evidence := .unknown
  couldRecognizeWithDueCare : Evidence := .unknown
  deriving Repr

def RecipientAwareness.guard (facts : RecipientAwareness) (situation : String) : Guard := .any [
  .fact s!"Empfänger erkannte {situation}" facts.recognized [recognitionSource],
  .fact s!"Empfänger konnte {situation} mit der im Verkehr erforderlichen Sorgfalt erkennen"
    facts.couldRecognizeWithDueCare [recognitionSource]]

structure UnsolicitedFacts where
  supplier : String := "Unternehmer U"
  recipient : String := "Verbraucher C"
  performance : ConsumerProvision
  entrepreneur : Evidence := .unknown
  consumer : Evidence := .unknown
  provided : Evidence := .unknown
  orderedByRecipient : Evidence := .unknown
  intendedForOtherRecipient : Evidence := .unknown
  awarenessOfMisdirection : RecipientAwareness := {}
  supplierWronglyBelievedOrdered : Evidence := .unknown
  awarenessOfOrderMistake : RecipientAwareness := {}
  consumerDisadvantage : Evidence := .unknown
  circumventionByOtherDesign : Evidence := .unknown
  deriving Repr

def UnsolicitedFacts.parties (f : UnsolicitedFacts) : Guard := .all [
  .check "Unternehmer und Verbraucher sind konkret und verschieden bezeichnet"
    (!f.supplier.isEmpty && !f.recipient.isEmpty && f.supplier != f.recipient),
  .fact s!"{f.supplier} ist bei dieser Leistung Unternehmer" f.entrepreneur [unsolicitedSource],
  .fact s!"{f.recipient} ist bei dieser Leistung Verbraucher" f.consumer [unsolicitedSource]]

def UnsolicitedFacts.scope (f : UnsolicitedFacts) : Guard :=
  let covered := match f.performance with
    | .goods sold => .deny (.fact "Bewegliche Sachen aufgrund einer Vollstreckungsmaßnahme oder anderen gerichtlichen Maßnahme verkauft"
        sold [unsolicitedSource])
    | .otherService => .fact "Sonstige Leistung" .yes [unsolicitedSource]
  .all [f.parties, covered]

def UnsolicitedFacts.unordered (f : UnsolicitedFacts) : Guard := .all [f.scope,
  .fact "Die Waren wurden geliefert oder die sonstige Leistung wurde erbracht" f.provided [unsolicitedSource],
  .deny (.fact "Der Verbraucher hat gerade diese Waren oder Leistungen bestellt"
    f.orderedByRecipient [unsolicitedSource])]

def misdirectionException (f : UnsolicitedFacts) : Guard := .all [
  .fact "Die konkrete Leistung war nicht für diesen Empfänger bestimmt" f.intendedForOtherRecipient [misdirectedSource],
  f.awarenessOfMisdirection.guard "die Bestimmung für einen anderen Empfänger"]

def orderMistakeException (f : UnsolicitedFacts) : Guard := .all [
  .fact "Der Unternehmer leistete in der irrigen Vorstellung, diese Leistung sei bestellt"
    f.supplierWronglyBelievedOrdered [mistakenOrderSource],
  f.awarenessOfOrderMistake.guard "den Irrtum des Unternehmers über eine Bestellung"]

def noUnsolicitedClaimRule (f : UnsolicitedFacts) : Branch String :=
  finding "unsolicited-claim-excluded" [unsolicitedSource] f.recipient
    "Die unbestellte Leistung begründet nach § 241a keinen Anspruch gegen den Verbraucher."
    (.all [f.unordered, .deny (.any [misdirectionException f, orderMistakeException f])])

def misdirectedClaimRule (f : UnsolicitedFacts) : Branch String :=
  finding "unsolicited-misdirected" [misdirectedSource, recognitionSource] f.recipient
    "§ 241a schließt einen gesetzlichen Anspruch wegen der erkennbaren Fehlleitung der Leistung nicht aus."
    (.all [f.unordered, misdirectionException f])

def mistakenOrderClaimRule (f : UnsolicitedFacts) : Branch String :=
  finding "unsolicited-mistaken-order" [mistakenOrderSource, recognitionSource] f.recipient
    "§ 241a schließt einen gesetzlichen Anspruch wegen des erkennbaren Bestellirrtums nicht aus."
    (.all [f.unordered, orderMistakeException f])

def consumerDisadvantageRule (f : UnsolicitedFacts) : Branch String :=
  finding "unsolicited-no-disadvantage" [noDisadvantageSource] f.recipient
    "Die Abweichung von § 241a zum Nachteil des Verbrauchers ist unzulässig."
    (.all [f.scope, .fact "Die konkrete Vereinbarung weicht zum Nachteil des Verbrauchers von § 241a ab"
      f.consumerDisadvantage [noDisadvantageSource]])

def circumventionRule (f : UnsolicitedFacts) : Branch String :=
  finding "unsolicited-circumvention" [circumventionSource] f.recipient
    "Die Schutzvorschriften des § 241a bleiben für die bezeichnete Umgehungsgestaltung anwendbar."
    (.all [f.parties, .fact "Die andere Gestaltung umgeht den für diesen Fall einschlägigen Schutz des § 241a"
      f.circumventionByOtherDesign [circumventionSource]])

structure GoodFaithFacts where
  obligation : Obligation := {}
  methodOfPerformance : String
  relevantTradeUsage : String
  usageConsidered : Evidence := .unknown
  methodConforms : Evidence := .unknown
  deriving Repr

def goodFaithDutyRule (f : GoodFaithFacts) : Branch String :=
  finding "obligation-good-faith-duty" [faithSource] f.obligation.id
    "Der Schuldner muss die Leistung nach Treu und Glauben unter Rücksicht auf die Verkehrssitte bewirken."
    (f.obligation.given [faithSource])

def goodFaithAssessment (f : GoodFaithFacts) : Guard := .all [
  f.obligation.given [faithSource],
  .check "Untersuchte Leistungsweise ist bestimmt" !f.methodOfPerformance.isEmpty,
  .fact s!"Bei der rechtlichen Beurteilung wurde die maßgebliche Verkehrssitte berücksichtigt ({f.relevantTradeUsage})"
    f.usageConsidered [faithSource]]

def goodFaithComplianceRule (f : GoodFaithFacts) : Branch String :=
  finding "obligation-good-faith-compliance" [faithSource] f.obligation.id
    "Die bezeichnete Leistungsweise entspricht den Anforderungen von Treu und Glauben."
    (.all [goodFaithAssessment f,
      .fact s!"{f.methodOfPerformance} entspricht der konkreten rechtlichen Bewertung" f.methodConforms [faithSource]])

structure GenericPerformance where
  obligation : Obligation := {}
  kindOnly : Evidence := .unknown
  particularThing : String
  belongsToKind : Evidence := .unknown
  hasAverageType : Evidence := .unknown
  hasAverageQuality : Evidence := .unknown
  performedNecessarySteps : Evidence := .unknown
  deriving Repr

def genericScope (f : GenericPerformance) : Guard := .all [f.obligation.given [averageSource],
  .fact "Die geschuldete Sache ist nur der Gattung nach bestimmt" f.kindOnly [averageSource]]

def averageQualityRule (f : GenericPerformance) : Branch String :=
  finding "obligation-average-quality" [averageSource] f.obligation.id
    "Der Schuldner hat eine Sache mittlerer Art und Güte aus der geschuldeten Gattung zu leisten."
    (genericScope f)

def specificationRule (f : GenericPerformance) : Branch String :=
  finding "obligation-generic-specification" [averageSource, specificationSource] f.obligation.id
    s!"Das Schuldverhältnis beschränkt sich auf die konkrete Sache {f.particularThing}."
    (.all [genericScope f,
      .check "Konkrete Sache ist bezeichnet" !f.particularThing.isEmpty,
      .fact "Die bezeichnete Sache gehört zur geschuldeten Gattung" f.belongsToKind [averageSource],
      .fact "Sache entspricht mittlerer Art" f.hasAverageType [averageSource],
      .fact "Sache entspricht mittlerer Güte" f.hasAverageQuality [averageSource],
      .fact "Schuldner hat das seinerseits für diese Leistung konkret Erforderliche getan"
        f.performedNecessarySteps [specificationSource]])

inductive Currency where
  | euro | foreign (code : String) | unknown | disputed
  deriving BEq, Repr

inductive PaymentPlace where
  | domestic (name : String) | abroad (name : String) | unknown | disputed
  deriving Repr

def PaymentPlace.label : PaymentPlace → String
  | .domestic name | .abroad name => name
  | _ => "offen"

def PaymentPlace.known (place : PaymentPlace) (sources : List String) : Guard :=
  match place with
  | .domestic name | .abroad name => .check "Der maßgebliche Zahlungsort ist bezeichnet" !name.isEmpty
  | .unknown => .fact "Maßgeblicher Zahlungsort" .unknown sources
  | .disputed => .fact "Maßgeblicher Zahlungsort" .disputed sources

def PaymentPlace.domesticGuard (place : PaymentPlace) : Guard :=
  match place with
  | .domestic name => .all [.fact s!"{name} ist im Inland maßgeblicher Zahlungsort" .yes [euroSource],
      place.known [euroSource]]
  | .abroad name => .fact s!"{name} liegt für diese Schuld im Inland" .no [euroSource]
  | _ => place.known [euroSource]

structure PaymentEvent where
  time : Tick
  currency : Currency
  place : String
  deriving Repr

/-- Kursverhältnis Eurocent je kleinster Einheit der Fremdwährung. -/
structure Quotation where
  foreignCode : String
  time : Tick
  place : String
  numerator : Nat
  denominator : Nat
  legallyApplicable : Evidence := .unknown
  deriving Repr

structure MoneyDebt where
  obligation : Obligation := {}
  currency : Currency := .unknown
  currencyUnits : Datum Nat := .unknown
  place : PaymentPlace := .unknown
  explicitlyPayForeignCurrency : Evidence := .unknown
  paymentTime : Datum Tick := .unknown
  actualPayment : Datum PaymentEvent := .unknown
  quotation : Datum Quotation := .unknown
  asOf : Tick := 0
  deriving Repr

def foreignDenomination (currency : Currency) : Guard :=
  match currency with
  | .foreign code => .all [.check "Die Fremdwährung ist konkret als Nicht-Euro-Währung bezeichnet"
      (!code.isEmpty && code != "EUR"),
      .fact s!"Geldschuld ist in {code} ausgedrückt" .yes [euroSource]]
  | .euro => .fact "Geldschuld in einer anderen Währung als Euro ausgedrückt" .no [euroSource]
  | .unknown => .fact "Währung der Geldschuld" .unknown [euroSource]
  | .disputed => .fact "Währung der Geldschuld" .disputed [euroSource]

def euroOptionGuard (f : MoneyDebt) : Guard := .all [f.obligation.given [euroSource],
  foreignDenomination f.currency, f.place.domesticGuard,
  .deny (.fact "Zahlung gerade in der anderen Währung ausdrücklich vereinbart"
    f.explicitlyPayForeignCurrency [euroSource])]

def euroOptionRule (f : MoneyDebt) : Branch String :=
  finding "currency-euro-option" [euroSource] f.obligation.id
    "Die im Inland zahlbare Fremdwährungsschuld darf in Euro beglichen werden."
    (euroOptionGuard f)

def exchangeAnchorRule (f : MoneyDebt) : Branch String :=
  finding "currency-exchange-anchor" [exchangeSource] f.obligation.id
    "Für die Umrechnung ist der zur Zeit der Zahlung am Zahlungsort maßgebende Kurswert anzuwenden."
    (euroOptionGuard f)

def exchangeRateGuard (f : MoneyDebt) (event : PaymentEvent) (quote : Quotation) : Guard := .all [
  .check "Zahlung tatsächlich in Euro" (event.currency == .euro),
  .check "Zahlung ist bis zum Bewertungszeitpunkt erfasst" (event.time ≤ f.asOf),
  .check "Belegter Zahlungsort entspricht dem maßgeblichen Ort" (event.place == f.place.label),
  .check "Kursbeleg gehört zu diesem Zahlungszeitpunkt und diesem Zahlungsort"
    (quote.time == event.time && quote.place == event.place),
  .check "Kursbeleg gehört zur ausgewiesenen Fremdwährung und nennt ein positives Verhältnis"
    (f.currency == .foreign quote.foreignCode && quote.numerator > 0 && quote.denominator > 0),
  .fact "Belegter Kurs ist zur Zahlungszeit am Zahlungsort rechtlich maßgebend" quote.legallyApplicable [exchangeSource]]

def exchangeAmountRule (f : MoneyDebt) : Branch String :=
  let amount := match f.currencyUnits.value?, f.quotation.value? with
    | some units, some quote =>
      if quote.numerator > 0 && quote.denominator > 0 then
        s!"Umgerechneter Nominalbetrag {units * quote.numerator}/{quote.denominator} Eurocent, vor einer Rundungsprüfung."
      else "Umgerechneter Nominalbetrag anhand eines gültigen Kurses."
    | _, _ => "Umgerechneter Nominalbetrag anhand des für die Zahlung belegten Kurses."
  finding "currency-exchange-amount" [euroSource, exchangeSource] f.obligation.id amount (.all [
    euroOptionGuard f, f.currencyUnits.checked "Nominalbetrag in Einheiten der Fremdwährung" [exchangeSource]
      (fun units => .fact s!"Nominalbetrag {units} Einheiten der Fremdwährung" .yes [exchangeSource]),
    f.actualPayment.checked "Tatsächliche Zahlung mit Zeitpunkt und Ort" [exchangeSource] (fun paid =>
      .all [.fact s!"Erfasste Zahlung zum Zeitpunkt {paid.time} in {paid.place}" .yes [exchangeSource],
        f.quotation.checked "Maßgeblicher Kursbeleg für die Zahlung" [exchangeSource] (exchangeRateGuard f paid)])])
    (f.actualPayment.value?.map (·.time))

structure CoinDebt where
  debt : MoneyDebt
  coinKind : Datum String := .unknown
  coinInCirculationAtPayment : Evidence := .unknown
  deriving Repr

def obsoleteCoinRule (f : CoinDebt) : Branch String :=
  finding "currency-obsolete-coin" [coinSource] f.debt.obligation.id
    "Die Schuld ist so zu erfüllen, wie wenn die nicht mehr umlaufende Münzsorte unbestimmt wäre."
    (.all [f.debt.obligation.given [coinSource], f.debt.place.known [coinSource],
      f.coinKind.checked "Bestimmte geschuldete Münzsorte" [coinSource] (fun coin =>
        .check "Münzsorte ist konkret bezeichnet" !coin.isEmpty),
      f.debt.paymentTime.checked "Zeitbezug der zu prüfenden Zahlung" [coinSource]
        (fun time => .fact s!"Maßgeblicher Zahlungszeitpunkt {time}" .yes [coinSource]),
      .deny (.fact "Die Münzsorte ist zur Zahlungszeit im Umlauf"
        f.coinInCirculationAtPayment [coinSource])])

structure StatutoryInterest where
  obligation : Obligation := {}
  bearsInterestUnderLawOrTransaction : Evidence := .unknown
  differentRateIsDetermined : Evidence := .unknown
  deriving Repr

def defaultInterestRule (f : StatutoryInterest) : Branch String :=
  finding "interest-statutory-four-percent" [fourPercentSource] f.obligation.id
    "Der subsidiäre gesetzliche Zinssatz beträgt vier vom Hundert jährlich."
    (.all [f.obligation.given [fourPercentSource],
      .fact "Die Schuld ist bereits nach Gesetz oder Rechtsgeschäft zu verzinsen"
        f.bearsInterestUnderLawOrTransaction [fourPercentSource],
      .deny (.fact "Ein abweichender Zinssatz ist bestimmt" f.differentRateIsDetermined [fourPercentSource])])

inductive Semester where
  | first | second
  deriving Repr

structure HalfYear where
  year : Year.Offset
  term : Semester
  deriving Repr

def HalfYear.start (halfy : HalfYear) : Deadlines.Date :=
  PlainDate.ofYearMonthDayClip halfy.year (match halfy.term with | .first => 1 | .second => 7) 1

/-- Positive und negative Zinssätze in Basispunkten. Ein Basispunkt ist
    ein Hundertstel eines Prozentpunkts. -/
structure PriorRate where
  lastChange : Deadlines.Date
  basisPoints : Int
  referenceAtLastChange : Int
  signedValuesEstablished : Evidence := .unknown
  deriving Repr

structure BankReference where
  day : Deadlines.Date
  basisPoints : Int
  ecbMainRefinancing : Evidence := .unknown
  latestBeforeSemester : Evidence := .unknown
  deriving Repr

structure BasisPublication where
  day : Deadlines.Date
  basisPoints : Int
  genuineBundesbankPublication : Evidence := .unknown
  inBundesanzeiger : Evidence := .unknown
  appliesToThisHalfYear : Evidence := .unknown
  withoutCulpableDelay : Evidence := .unknown
  deriving Repr

structure BasisFacts where
  period : HalfYear
  asOf : Deadlines.Date
  previous : Datum PriorRate := .unknown
  reference : Datum BankReference := .unknown
  publication : Datum BasisPublication := .unknown
  deriving Repr

def statutoryBaseStartingPoint (f : BasisFacts) : Branch String :=
  finding "basis-statutory-start" [baseStartSource] (Deadlines.dateText f.period.start)
    "§ 247 Abs. 1 Satz 1 nennt 362 Basispunkte als gesetzlichen Ausgangswert der Fortschreibung." .top

def referenceGuard (f : BasisFacts) (r : BankReference) : Guard := .all [
  .fact "Beleg stammt aus einer Hauptrefinanzierungsoperation der Europäischen Zentralbank"
    r.ecbMainRefinancing [baseReferenceSource],
  .check "Operation liegt vor dem ersten Kalendertag des ausgewählten Halbjahrs"
    (compare r.day f.period.start == .lt),
  .check "Belegte Operation fand bis zum Bewertungszeitpunkt statt" ((compare r.day f.asOf).isLE),
  .fact s!"Zinssatz der jüngsten einschlägigen Operation vor dem Halbjahr ist {r.basisPoints} Basispunkte"
    r.latestBeforeSemester [baseReferenceSource]]

def basisReferenceRule (f : BasisFacts) : Branch String :=
  finding "basis-reference" [baseReferenceSource] (Deadlines.dateText f.period.start)
    "Der Zinssatz der jüngsten Hauptrefinanzierungsoperation vor Halbjahresbeginn ist die Bezugsgröße."
    (f.reference.checked "Hauptrefinanzierungsoperation vor dem Halbjahr" [baseReferenceSource] (referenceGuard f))

def adjustBasis (previous referenceAtLastChange newReference : Int) : Int :=
  previous + (newReference - referenceAtLastChange)

def basisChangeRule (f : BasisFacts) : Branch String :=
  let text := match f.previous.value?, f.reference.value? with
    | some prior, some current =>
      s!"Fortgeschriebener Basiszinssatz für dieses Halbjahr {adjustBasis prior.basisPoints prior.referenceAtLastChange current.basisPoints} Basispunkte."
    | _, _ => "Fortschreibung des Basiszinssatzes zum Beginn des ausgewählten Halbjahrs."
  finding "basis-semiannual-adjustment" [baseChangeSource, baseReferenceSource]
    (Deadlines.dateText f.period.start) text (.all [
      .check "Der gesetzliche Halbjahreswechsel liegt bis zum Bewertungszeitpunkt vor"
        ((compare f.period.start f.asOf).isLE),
      f.previous.checked "Bisheriger Basiszinssatz und Bezugsgröße bei letzter Veränderung"
        [baseChangeSource] (fun prior => .all [
          .check "Die belegte letzte Änderung liegt vor dem ausgewählten Halbjahr"
            (compare prior.lastChange f.period.start == .lt),
          .fact s!"Belegter bisheriger Basiszinssatz {prior.basisPoints} Basispunkte und Bezugsgröße bei letzter Veränderung {prior.referenceAtLastChange} Basispunkte"
            prior.signedValuesEstablished [baseChangeSource]]),
      (basisReferenceRule f).guard])

def publicationDutyRule (f : BasisFacts) : Branch String :=
  finding "basis-publication-duty" [publicationSource] (Deadlines.dateText f.period.start)
    "Die Deutsche Bundesbank hat den geltenden Basiszinssatz nach dem Halbjahreswechsel unverzüglich im Bundesanzeiger bekanntzugeben."
    (.check "Der ausgewählte Halbjahreswechsel liegt bis zum Bewertungszeitpunkt vor"
      ((compare f.period.start f.asOf).isLE))

def publicationEvidenceRule (f : BasisFacts) : Branch String :=
  let text := match f.publication.value? with
    | some notice => s!"Für dieses Halbjahr ist eine unverzügliche amtliche Bekanntmachung zu {notice.basisPoints} Basispunkten belegt."
    | none => "Unverzügliche amtliche Bekanntmachung für das bezeichnete Halbjahr."
  finding "basis-publication-observed" [publicationSource] (Deadlines.dateText f.period.start) text (.all [
    (publicationDutyRule f).guard,
    f.publication.checked "Amtliche Bekanntmachung des Satzes" [publicationSource] (fun notice => .all [
      .check s!"Veröffentlichungsdatum {Deadlines.dateText notice.day} liegt ab Halbjahreswechsel bis Bewertung"
        ((compare f.period.start notice.day).isLE && (compare notice.day f.asOf).isLE),
      .fact "Bekanntmachung stammt von der Deutschen Bundesbank" notice.genuineBundesbankPublication [publicationSource],
      .fact "Bekanntmachung im Bundesanzeiger" notice.inBundesanzeiger [publicationSource],
      .fact "Veröffentlichter Satz gehört zu diesem Halbjahr" notice.appliesToThisHalfYear [publicationSource],
      .fact "Bekanntmachung erfolgte unverzüglich nach dem Halbjahreswechsel"
        notice.withoutCulpableDelay [publicationSource]])])

structure InterestInstitution where
  savingsBank : Evidence := .unknown
  creditInstitution : Evidence := .unknown
  bankBusinessHolder : Evidence := .unknown
  deriving Repr

structure CompoundFacts where
  clause : String
  agreedInAdvance : Evidence := .unknown
  interestOnDueInterest : Evidence := .unknown
  institution : InterestInstitution := {}
  depositsUncollectedInterest : Evidence := .unknown
  agreedNewInterestBearingDeposit : Evidence := .unknown
  authorizedToIssueBearerDebtForLoanAmounts : Evidence := .unknown
  particularLoanCovered : Evidence := .unknown
  promisedInterestOnLoanArrears : Evidence := .unknown
  deriving Repr

def depositExceptionGuard (f : CompoundFacts) : Guard := .all [
  .any [.fact "Sparkasse" f.institution.savingsBank [depositSource],
    .fact "Kreditanstalt" f.institution.creditInstitution [depositSource],
    .fact "Inhaber eines Bankgeschäfts" f.institution.bankBusinessHolder [depositSource]],
  .fact "Nicht erhobene Zinsen von Einlagen" f.depositsUncollectedInterest [depositSource],
  .fact "Behandlung gerade dieser Zinsen als neue verzinsliche Einlagen vereinbart"
    f.agreedNewInterestBearingDeposit [depositSource]]

def loanExceptionGuard (f : CompoundFacts) : Guard := .all [
  .fact "Kreditgeber ist Kreditanstalt" f.institution.creditInstitution [loanSource],
  .fact "Kreditanstalt darf in Höhe gewährter Darlehen verzinsliche Inhaberschuldverschreibungen ausgeben"
    f.authorizedToIssueBearerDebtForLoanAmounts [loanSource],
  .fact "Diese Darlehensvereinbarung fällt unter die belegte Berechtigung"
    f.particularLoanCovered [loanSource],
  .fact "Bei gerade diesem Darlehen wurde Verzinsung rückständiger Zinsen versprochen"
    f.promisedInterestOnLoanArrears [loanSource]]

def advanceAgreement (f : CompoundFacts) : Guard := .all [
  .check "Geprüfte Vereinbarung ist bezeichnet" !f.clause.isEmpty,
  .fact "Vereinbarung wurde im Voraus getroffen" f.agreedInAdvance [compoundSource]]

def compoundVoidRule (f : CompoundFacts) : Branch String :=
  finding "interest-compound-prohibition" [compoundSource, depositSource, loanSource] f.clause
    "Die im Voraus vereinbarte Verzinsung fälliger Zinsen ist nach § 248 Abs. 1 nichtig."
    (.all [advanceAgreement f,
      .fact "Nach der Klausel sollen fällige Zinsen wieder Zinsen tragen" f.interestOnDueInterest [compoundSource],
      .deny (.any [depositExceptionGuard f, loanExceptionGuard f])])

def depositExceptionRule (f : CompoundFacts) : Branch String :=
  finding "interest-compound-deposit-exception" [depositSource] f.clause
    "Die Vorausvereinbarung über nicht erhobene Einlagenzinsen als neue verzinsliche Einlagen fällt unter § 248 Abs. 2 Satz 1."
    (.all [advanceAgreement f, depositExceptionGuard f])

def loanExceptionRule (f : CompoundFacts) : Branch String :=
  finding "interest-compound-loan-exception" [loanSource] f.clause
    "Das Vorausversprechen zur Verzinsung rückständiger Zinsen bei diesem Darlehen fällt unter § 248 Abs. 2 Satz 2."
    (.all [advanceAgreement f, loanExceptionGuard f])

inductive DamageKind where
  | personalInjury | propertyDamage | other | unknown | disputed
  deriving Repr

structure RestorationFacts where
  subject : String
  alreadyLiable : Evidence := .unknown
  counterfactualState : Datum String := .unknown
  kind : DamageKind := .unknown
  requiredNetCents : Datum Nat := .unknown
  requiredPersonalMoneyCents : Datum Nat := .unknown
  actuallyIncurredVatCents : Datum Nat := .unknown
  requiredVatCents : Datum Nat := .unknown
  deriving Repr

def restorationLiability (f : RestorationFacts) : Guard := .all [
  .check "Konkretes Schadensverhältnis ist bezeichnet" !f.subject.isEmpty,
  .fact "Schadensersatzpflicht besteht für dieses Schadensereignis" f.alreadyLiable [restorationSource]]

def restorationDutyRule (f : RestorationFacts) : Branch String :=
  finding "damage-restoration-principle" [restorationSource] f.subject
    "Ausgangspunkt des Ersatzes ist die Herstellung des Zustands ohne haftungsbegründendes Ereignis."
    (restorationLiability f)

def restorationRule (f : RestorationFacts) : Branch String :=
  let text := f.counterfactualState.value?.elim "Ohne das haftungsbegründende Ereignis bestehender Zustand"
    (fun state => state)
  finding "damage-restore-counterfactual" [restorationSource] f.subject
    s!"Herzustellen ist der Zustand, der ohne das haftungsbegründende Ereignis bestünde ({text})."
    (.all [restorationLiability f,
      f.counterfactualState.checked "Ohne haftungsbegründenden Umstand bestehender Zustand" [restorationSource]
        (fun state => .check "Vergleichszustand ist konkret bezeichnet" !state.isEmpty)])

def moneyOptionGuard (f : RestorationFacts) : Guard :=
  let eligible := match f.kind with
    | .personalInjury | .propertyDamage => .yes
    | .other => .no
    | .unknown => .unknown
    | .disputed => .disputed
  .all [restorationLiability f,
    .fact "Schadensersatz ist wegen Verletzung einer Person oder Beschädigung einer Sache geschuldet"
      eligible [moneySource]]

def moneyOptionRule (f : RestorationFacts) : Branch String :=
  finding "damage-restoration-money-option" [moneySource] f.subject
    "Gläubiger darf statt Herstellung den dafür erforderlichen Geldbetrag verlangen."
    (moneyOptionGuard f)

def capVat (actual necessary : Nat) : Nat := min actual necessary

def vatAmount (f : RestorationFacts) : Option Nat × Guard :=
  let actualEvidence := f.actuallyIncurredVatCents.checked "Tatsächlich angefallene Umsatzsteuer" [vatSource]
    (fun amount => .fact s!"Tatsächlich angefallene Umsatzsteuer beträgt {amount} Cent" .yes [vatSource])
  let requiredEvidence := f.requiredVatCents.checked "Zur Herstellung erforderlicher Steueranteil" [vatSource]
    (fun amount => .fact s!"Erforderlicher Steueranteil beträgt höchstens {amount} Cent" .yes [vatSource])
  match f.actuallyIncurredVatCents.value?, f.requiredVatCents.value? with
  | some 0, _ => (some 0, actualEvidence)
  | _, some 0 => (some 0, requiredEvidence)
  | some actual, some required => (some (capVat actual required), .all [actualEvidence, requiredEvidence])
  | _, _ => (none, .all [actualEvidence, requiredEvidence])

def vatRule (f : RestorationFacts) : Branch String :=
  let property : Evidence := match f.kind with
    | .propertyDamage => .yes
    | .personalInjury | .other => .no
    | .unknown => .unknown
    | .disputed => .disputed
  let (amount, evidence) := vatAmount f
  finding "damage-property-actual-vat" [vatSource] f.subject
    (amount.elim "Einbeziehbare Umsatzsteuer bei Sachbeschädigung" (fun cents =>
      s!"Einbeziehbare Umsatzsteuer bei Sachbeschädigung beträgt {cents} Cent."))
    (.all [moneyOptionGuard f, .fact "Ersatz betrifft die Beschädigung einer Sache" property [vatSource], evidence])

def necessaryMoneyRule (f : RestorationFacts) : Branch String :=
  let computation : Option Nat × Guard × List String := match f.kind with
    | .propertyDamage =>
      let net := f.requiredNetCents.checked "Zur Herstellung erforderlicher Nettobetrag" [moneySource]
        (fun value => .fact s!"Erforderlicher Nettobetrag der Herstellung {value} Cent" .yes [moneySource])
      let (vat, checkVat) := vatAmount f
      (f.requiredNetCents.value?.bind (fun required => vat.map (required + ·)), .all [net, checkVat],
        [moneySource, vatSource])
    | .personalInjury =>
      (f.requiredPersonalMoneyCents.value?, f.requiredPersonalMoneyCents.checked
        "Zur Herstellung im Personenschadensfall erforderlicher Betrag" [moneySource]
        (fun amount => .fact s!"Belegter erforderlicher Geldbetrag {amount} Cent" .yes [moneySource]), [moneySource])
    | _ => (none, .fact "Konkreter erforderlicher Geldbetrag" .unknown [moneySource], [moneySource])
  let (amount, evidence, sources) := computation
  finding "damage-money-amount" sources f.subject (amount.elim "Zur Herstellung erforderlicher Geldbetrag"
    (fun cents => s!"Erforderlicher Geldbetrag für die Wahl des Geldersatzes beträgt {cents} Cent."))
    (.all [moneyOptionGuard f, evidence])

theorem orderedPerformanceNotBarredByUnsolicitedRule (f : UnsolicitedFacts)
    (ordered : f.orderedByRecipient = .yes) : (noUnsolicitedClaimRule f).supported = false := by
  simp [noUnsolicitedClaimRule, finding, Branch.supported, UnsolicitedFacts.unordered, ordered,
    Guard.all, Guard.deny, Guard.fact, Guard.established]

private theorem guardExclusive (guard : Guard) (positive : Bool) :
    guard.Holds positive → ¬ guard.Holds (!positive) := by
  induction guard generalizing positive with
  | atom premise =>
    cases positive <;> cases evidence : premise.evidence <;> simp [Guard.Holds, evidence]
  | constant value => cases value <;> cases positive <;> simp [Guard.Holds]
  | neg child ih => exact ih (!positive)
  | conj left right ihL ihR =>
    cases positive
    · intro support opposed
      rcases support with evidence | evidence
      · exact ihL false evidence opposed.1
      · exact ihR false evidence opposed.2
    · intro support opposed
      rcases opposed with evidence | evidence
      · exact ihL true support.1 evidence
      · exact ihR true support.2 evidence
  | disj left right ihL ihR =>
    cases positive
    · intro support opposed
      rcases opposed with evidence | evidence
      · exact ihL false support.1 evidence
      · exact ihR false support.2 evidence
    · intro support opposed
      rcases support with evidence | evidence
      · exact ihL true evidence opposed.1
      · exact ihR true evidence opposed.2

private theorem exceptionRefutationExcluded (guard : Guard) (support : guard.established = true) :
    guard.established false = false := Bool.eq_false_iff.mpr fun refutation =>
  guardExclusive guard true ((Guard.established_iff guard true).mp support)
    ((Guard.established_iff guard false).mp refutation)

theorem misdirectionExceptionBlocksUnsolicitedClaimBar (f : UnsolicitedFacts)
    (exceptionSupported : (misdirectionException f).established = true) :
    (noUnsolicitedClaimRule f).supported = false := by
  simp [noUnsolicitedClaimRule, finding, Branch.supported, Guard.all, Guard.any, Guard.deny,
    Guard.established, exceptionRefutationExcluded _ exceptionSupported]

theorem badQualityBlocksSpecification (f : GenericPerformance)
    (belowQuality : f.hasAverageQuality = .no) : (specificationRule f).supported = false := by
  simp [specificationRule, finding, Branch.supported, Guard.all, Guard.fact, Guard.established, belowQuality]

theorem expresslyForeignPaymentBlocksEuroOption (f : MoneyDebt)
    (expressly : f.explicitlyPayForeignCurrency = .yes) : (euroOptionRule f).supported = false := by
  simp [euroOptionRule, finding, Branch.supported, euroOptionGuard, Guard.all, Guard.fact,
    Guard.deny, Guard.established, expressly]

theorem basisRateFallsByReferenceDifference (previous referenceAtLastChange newReference : Int)
    (decreased : newReference < referenceAtLastChange) :
    adjustBasis previous referenceAtLastChange newReference < previous := by
  unfold adjustBasis
  omega

theorem depositExceptionBlocksProhibition (f : CompoundFacts)
    (exceptionSupported : (depositExceptionGuard f).established = true) :
    (compoundVoidRule f).supported = false := by
  simp [compoundVoidRule, finding, Branch.supported, Guard.all, Guard.any, Guard.deny,
    Guard.established, exceptionRefutationExcluded _ exceptionSupported]

theorem loanExceptionBlocksProhibition (f : CompoundFacts)
    (exceptionSupported : (loanExceptionGuard f).established = true) :
    (compoundVoidRule f).supported = false := by
  simp [compoundVoidRule, finding, Branch.supported, Guard.all, Guard.any, Guard.deny,
    Guard.established, exceptionRefutationExcluded _ exceptionSupported]

theorem vatCannotExceedActualOrRequired (actual required : Nat) :
    capVat actual required ≤ actual ∧ capVat actual required ≤ required :=
  ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

theorem absentLiabilityBlocksMoneyOption (f : RestorationFacts) (notLiable : f.alreadyLiable = .no) :
    (moneyOptionRule f).supported = false := by
  simp [moneyOptionRule, finding, Branch.supported, moneyOptionGuard, restorationLiability,
    Guard.all, Guard.fact, Guard.established, notLiable]

private def unresolved (branch : Branch String) : Bool :=
  !branch.guard.established && !branch.guard.established false

private def obligation : Obligation := { existsInLaw := .yes }
private def performance : PerformanceFacts := {
  obligation
  performance := .act "Übergabe des bezeichneten Geräts"
  performanceOwed := .yes }
private def forbearance : PerformanceFacts := {
  performance with performance := .abstain "Verwendung der vertraulichen Konstruktionsunterlagen" }
private def regardByDebtor : Regard := ⟨.debtorToCreditor, .protectedGood, "körperliche Unversehrtheit", .yes⟩
private def regardByCreditor : Regard := ⟨.creditorToDebtor, .interest, "Vertraulichkeitsinteresse", .yes⟩

private def unsolicited : UnsolicitedFacts := {
  performance := .goods .no
  entrepreneur := .yes
  consumer := .yes
  provided := .yes
  orderedByRecipient := .no
  intendedForOtherRecipient := .no
  supplierWronglyBelievedOrdered := .no }
private def misdirected : UnsolicitedFacts := { unsolicited with
  intendedForOtherRecipient := .yes
  awarenessOfMisdirection := ⟨.yes, .no⟩ }
private def mistaken : UnsolicitedFacts := { unsolicited with
  supplierWronglyBelievedOrdered := .yes
  awarenessOfOrderMistake := ⟨.no, .yes⟩ }
private def misdirectedUnknown : UnsolicitedFacts := {
  misdirected with awarenessOfMisdirection := ⟨.no, .unknown⟩ }
private def misdirectedInnocent : UnsolicitedFacts := {
  misdirected with awarenessOfMisdirection := ⟨.no, .no⟩ }

private def faith : GoodFaithFacts := {
  obligation
  methodOfPerformance := "abgestimmte Anlieferung zum vereinbarten Zugang"
  relevantTradeUsage := "Abstimmung der Anlieferung auf die betriebliche Warenannahme"
  usageConsidered := .yes
  methodConforms := .yes }
private def properSelectedThing : GenericPerformance := {
  obligation
  kindOnly := .yes
  particularThing := "Gebinde G7"
  belongsToKind := .yes
  hasAverageType := .yes
  hasAverageQuality := .yes
  performedNecessarySteps := .yes }

private def foreignDebt : MoneyDebt := {
  obligation
  currency := .foreign "USD"
  currencyUnits := .found 10000
  place := .domestic "Ort A"
  explicitlyPayForeignCurrency := .no
  paymentTime := .found 10
  asOf := 12 }
private def syntheticQuotation : Quotation := ⟨"USD", 10, "Ort A", 9, 10, .yes⟩
private def observedExchange : MoneyDebt := { foreignDebt with
  actualPayment := .found ⟨10, .euro, "Ort A"⟩
  quotation := .found syntheticQuotation }
private def exchangeStale : MoneyDebt := {
  observedExchange with quotation := .found { syntheticQuotation with time := 9 } }
private def exchangeWrongPlace : MoneyDebt := {
  observedExchange with quotation := .found { syntheticQuotation with place := "Ort B" } }
private def coin : CoinDebt := {
  debt := foreignDebt
  coinKind := .found "Münzsorte M"
  coinInCirculationAtPayment := .no }

private def interest : StatutoryInterest := {
  obligation
  bearsInterestUnderLawOrTransaction := .yes
  differentRateIsDetermined := .no }
private def day (year : Year.Offset) (month : Month.Ordinal) (date : Day.Ordinal) : Deadlines.Date :=
  PlainDate.ofYearMonthDayClip year month date
private def mockReference : BankReference := ⟨day 2031 12 30, 190, .yes, .yes⟩
private def basis : BasisFacts := {
  period := ⟨2032, .first⟩
  asOf := day 2032 1 10
  previous := .found ⟨day 2031 7 1, 125, 250, .yes⟩
  reference := .found mockReference }
private def referenceTooNew : BasisFacts := {
  basis with reference := .found { mockReference with day := basis.period.start } }
private def referenceNotYetOccurred : BasisFacts := { basis with asOf := day 2031 12 29 }
private def mockPublication : BasisPublication := ⟨day 2032 1 3, 65, .yes, .yes, .yes, .yes⟩
private def published : BasisFacts := { basis with publication := .found mockPublication }

private def ordinaryCompound : CompoundFacts := {
  clause := "Vorausvereinbarung K"
  agreedInAdvance := .yes
  interestOnDueInterest := .yes
  institution := ⟨.no, .no, .no⟩
  depositsUncollectedInterest := .no
  agreedNewInterestBearingDeposit := .no
  authorizedToIssueBearerDebtForLoanAmounts := .no
  particularLoanCovered := .no
  promisedInterestOnLoanArrears := .no }
private def deposit : CompoundFacts := { ordinaryCompound with
  institution := ⟨.yes, .no, .no⟩
  depositsUncollectedInterest := .yes
  agreedNewInterestBearingDeposit := .yes }
private def loan : CompoundFacts := { ordinaryCompound with
  institution := ⟨.no, .yes, .no⟩
  authorizedToIssueBearerDebtForLoanAmounts := .yes
  particularLoanCovered := .yes
  promisedInterestOnLoanArrears := .yes }

private def propertyDamage : RestorationFacts := {
  subject := "Schadensfall X"
  alreadyLiable := .yes
  counterfactualState := .found "betriebsbereites Fahrzeug ohne die durch den Unfall entstandenen Schäden"
  kind := .propertyDamage
  requiredNetCents := .found 100000
  actuallyIncurredVatCents := .found 9000
  requiredVatCents := .found 19000 }
private def fictionalPropertyDamage : RestorationFacts := {
  propertyDamage with actuallyIncurredVatCents := .found 0 }
private def excessiveVat : RestorationFacts := { propertyDamage with actuallyIncurredVatCents := .found 25000 }
private def injury : RestorationFacts := { propertyDamage with
  kind := .personalInjury
  counterfactualState := .found "Gesundheitszustand ohne die Körperverletzung"
  requiredPersonalMoneyCents := .found 220000 }

theorem performanceAndRegardCases :
    (performanceClaimRule performance).supported = true ∧
    (performanceClaimRule forbearance).supported = true ∧
    (performanceClaimRule {performance with performanceOwed := .no}).guard.established false = true ∧
    (regardDutyRule obligation regardByDebtor).supported = true ∧
    (regardDutyRule obligation regardByCreditor).supported = true ∧
    unresolved (regardDutyRule obligation {regardByCreditor with dutyFollowsFromRelationship := .unknown}) = true := by decide

theorem unsolicitedCases :
    (noUnsolicitedClaimRule unsolicited).supported = true ∧
    (noUnsolicitedClaimRule {unsolicited with orderedByRecipient := .yes}).guard.established false = true ∧
    (noUnsolicitedClaimRule {unsolicited with performance := .goods .yes}).guard.established false = true ∧
    (noUnsolicitedClaimRule {unsolicited with performance := .otherService}).supported = true ∧
    (misdirectedClaimRule misdirected).supported = true ∧
    (noUnsolicitedClaimRule misdirected).supported = false ∧
    (mistakenOrderClaimRule mistaken).supported = true ∧
    (noUnsolicitedClaimRule mistaken).supported = false ∧
    (noUnsolicitedClaimRule misdirectedInnocent).supported = true ∧
    unresolved (noUnsolicitedClaimRule misdirectedUnknown) = true ∧
    (consumerDisadvantageRule {unsolicited with consumerDisadvantage := .yes}).supported = true ∧
    (circumventionRule {unsolicited with circumventionByOtherDesign := .yes}).supported = true := by decide

theorem performanceMeasureCases :
    (goodFaithDutyRule faith).supported = true ∧
    (goodFaithComplianceRule faith).supported = true ∧
    (goodFaithComplianceRule {faith with methodConforms := .no}).guard.established false = true ∧
    unresolved (goodFaithComplianceRule {faith with usageConsidered := .unknown}) = true ∧
    (averageQualityRule properSelectedThing).supported = true ∧
    (specificationRule properSelectedThing).supported = true ∧
    (specificationRule {properSelectedThing with hasAverageQuality := .no}).guard.established false = true ∧
    unresolved (specificationRule {properSelectedThing with performedNecessarySteps := .unknown}) = true := by decide

theorem paymentCurrencyCases :
    (euroOptionRule foreignDebt).supported = true ∧
    (euroOptionRule {foreignDebt with explicitlyPayForeignCurrency := .yes}).guard.established false = true ∧
    (euroOptionRule {foreignDebt with place := .abroad "Ort B"}).guard.established false = true ∧
    unresolved (euroOptionRule {foreignDebt with explicitlyPayForeignCurrency := .unknown}) = true ∧
    (exchangeAnchorRule foreignDebt).supported = true ∧
    unresolved (exchangeAmountRule foreignDebt) = true ∧
    (exchangeAmountRule observedExchange).supported = true ∧
    (exchangeAmountRule observedExchange).outcome =
      "Umgerechneter Nominalbetrag 90000/10 Eurocent, vor einer Rundungsprüfung." ∧
    (exchangeAmountRule exchangeStale).guard.established false = true ∧
    (exchangeAmountRule exchangeWrongPlace).guard.established false = true ∧
    (obsoleteCoinRule coin).supported = true ∧
    (obsoleteCoinRule {coin with coinInCirculationAtPayment := .yes}).guard.established false = true ∧
    unresolved (obsoleteCoinRule {coin with coinInCirculationAtPayment := .unknown}) = true := by decide

theorem interestCases :
    (defaultInterestRule interest).supported = true ∧
    (defaultInterestRule {interest with differentRateIsDetermined := .yes}).guard.established false = true ∧
    (defaultInterestRule {interest with bearsInterestUnderLawOrTransaction := .no}).guard.established false = true ∧
    (statutoryBaseStartingPoint basis).supported = true ∧
    (basisReferenceRule basis).supported = true ∧
    (basisChangeRule basis).supported = true ∧
    (basisChangeRule basis).outcome = "Fortgeschriebener Basiszinssatz für dieses Halbjahr 65 Basispunkte." ∧
    (basisChangeRule referenceTooNew).guard.established false = true ∧
    (basisReferenceRule referenceNotYetOccurred).guard.established false = true ∧
    unresolved (basisChangeRule {basis with previous := .unknown}) = true ∧
    (publicationDutyRule basis).supported = true ∧
    unresolved (publicationEvidenceRule basis) = true ∧
    (publicationEvidenceRule published).supported = true ∧
    (publicationEvidenceRule {published with publication := .found {mockPublication with inBundesanzeiger := .no}}).guard.established false = true := by decide

theorem compoundInterestCases :
    (compoundVoidRule ordinaryCompound).supported = true ∧
    (compoundVoidRule {ordinaryCompound with agreedInAdvance := .no}).guard.established false = true ∧
    (depositExceptionRule deposit).supported = true ∧
    (compoundVoidRule deposit).guard.established false = true ∧
    (loanExceptionRule loan).supported = true ∧
    (compoundVoidRule loan).guard.established false = true ∧
    (compoundVoidRule {loan with particularLoanCovered := .no}).supported = true ∧
    unresolved (compoundVoidRule {loan with authorizedToIssueBearerDebtForLoanAmounts := .unknown}) = true := by decide

theorem restorationCases :
    (restorationDutyRule propertyDamage).supported = true ∧
    (restorationRule propertyDamage).supported = true ∧
    (moneyOptionRule propertyDamage).supported = true ∧
    (necessaryMoneyRule propertyDamage).supported = true ∧
    (necessaryMoneyRule propertyDamage).outcome =
      "Erforderlicher Geldbetrag für die Wahl des Geldersatzes beträgt 109000 Cent." ∧
    (vatRule fictionalPropertyDamage).outcome = "Einbeziehbare Umsatzsteuer bei Sachbeschädigung beträgt 0 Cent." ∧
    (necessaryMoneyRule fictionalPropertyDamage).supported = true ∧
    (vatRule excessiveVat).outcome = "Einbeziehbare Umsatzsteuer bei Sachbeschädigung beträgt 19000 Cent." ∧
    (moneyOptionRule injury).supported = true ∧
    (moneyOptionRule {propertyDamage with kind := .other}).guard.established false = true ∧
    (restorationRule {propertyDamage with alreadyLiable := .unknown}).supported = false ∧
    (restorationDutyRule {propertyDamage with counterfactualState := .unknown}).supported = true ∧
    unresolved (restorationRule {propertyDamage with counterfactualState := .unknown}) = true ∧
    unresolved (necessaryMoneyRule {propertyDamage with actuallyIncurredVatCents := .unknown}) = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  { id, description, findings }

private def unsolicitedDemo (id description : String) (f : UnsolicitedFacts) : PackageCase :=
  demo id description [noUnsolicitedClaimRule f, misdirectedClaimRule f, mistakenOrderClaimRule f,
    consumerDisadvantageRule f, circumventionRule f]

private def paymentDemo (id description : String) (f : MoneyDebt) : PackageCase :=
  { (demo id description [euroOptionRule f, exchangeAnchorRule f, exchangeAmountRule f]) with asOf := some f.asOf }

private def basisDemo (id description : String) (f : BasisFacts) : PackageCase :=
  demo id description [statutoryBaseStartingPoint f, basisReferenceRule f, basisChangeRule f,
    publicationDutyRule f, publicationEvidenceRule f]

private def compoundDemo (id description : String) (f : CompoundFacts) : PackageCase :=
  demo id description [compoundVoidRule f, depositExceptionRule f, loanExceptionRule f]

private def damageDemo (id description : String) (f : RestorationFacts) : PackageCase :=
  demo id description [restorationDutyRule f, restorationRule f, moneyOptionRule f, vatRule f, necessaryMoneyRule f]

def package : Package := {
  id := "obligations"
  title := "Leistungspflichten, Zahlung, Zins und Schadensersatz (§§ 241–249 BGB)"
  cases := [
    demo "SV-LEISTUNG" "Aus einem belegten Schuldverhältnis schuldet S dem Gläubiger G die Übergabe des bezeichneten Geräts."
      [performanceClaimRule performance],
    demo "SV-UNTERLASSEN" "Leistungsinhalt ist das Unterlassen der Verwendung vertraulicher Konstruktionsunterlagen."
      [performanceClaimRule forbearance],
    demo "SV-LEISTUNG-FREMD" "Das Schuldverhältnis besteht, die verlangte Geräteübergabe ist aber ausdrücklich nicht geschuldet."
      [performanceClaimRule { performance with performanceOwed := .no }],
    demo "SV-RUECKSICHT-BEIDE" "Der Inhalt des Schuldverhältnisses begründet konkret bezeichnete Rücksichtspflichten für beide Seiten."
      [regardDutyRule obligation regardByDebtor, regardDutyRule obligation regardByCreditor],
    demo "SV-RUECKSICHT-OFFEN" "Das Vertraulichkeitsinteresse ist bezeichnet. Eine Rücksichtspflicht aus dem konkreten Schuldverhältnis ist offen."
      [regardDutyRule obligation { regardByCreditor with dutyFollowsFromRelationship := .unknown }],
    unsolicitedDemo "SV-UNBESTELLT" "Der Unternehmer liefert unbestellte Ware an einen Verbraucher. Es liegt weder eine Fehlleitung noch ein Bestellirrtum vor." unsolicited,
    unsolicitedDemo "SV-BESTELLT" "Der Verbraucher hat diese Ware bestellt." { unsolicited with orderedByRecipient := .yes },
    unsolicitedDemo "SV-VOLLSTRECKUNG" "Die bewegliche Sache wurde aufgrund einer Zwangsvollstreckungsmaßnahme verkauft." { unsolicited with performance := .goods .yes },
    unsolicitedDemo "SV-SONSTIGE-LEISTUNG" "Der Unternehmer erbringt eine nicht bestellte sonstige Leistung an den Verbraucher." { unsolicited with performance := .otherService },
    unsolicitedDemo "SV-FEHLLEITUNG" "Der Verbraucher erkennt, dass gerade diese Ware für einen anderen Empfänger bestimmt war." misdirected,
    unsolicitedDemo "SV-FEHLLEITUNG-OFFEN" "Der Verbraucher hat die Fehlleitung nicht erkannt. Ob er sie bei erforderlicher Sorgfalt hätte erkennen können, bleibt offen." misdirectedUnknown,
    unsolicitedDemo "SV-FEHLLEITUNG-NICHT-ERKENNBAR" "Der Verbraucher konnte die Fehlleitung auch bei erforderlicher Sorgfalt nicht erkennen." misdirectedInnocent,
    unsolicitedDemo "SV-BESTELLIRRTUM" "Der Unternehmer glaubt irrig an eine Bestellung. Der Empfänger hätte gerade diesen Irrtum bei erforderlicher Sorgfalt erkennen können." mistaken,
    unsolicitedDemo "SV-SCHUTZ-ABWEICHUNG" "Eine Vereinbarung soll die Schutzregeln für den zugrunde gelegten Fall zum Nachteil des Verbrauchers abändern." { unsolicited with consumerDisadvantage := .yes },
    unsolicitedDemo "SV-UMGEHUNG" "Eine anders bezeichnete Gestaltung umgeht nach der Fallfeststellung den einschlägigen Schutz vor unbestellten Leistungen." { unsolicited with circumventionByOtherDesign := .yes },
    demo "SV-TREU-GUTE-ART" "Die Anlieferung ist abgestimmt und entspricht nach Prüfung einschließlich Verkehrssitte den Anforderungen."
      [goodFaithDutyRule faith, goodFaithComplianceRule faith],
    demo "SV-TREU-ABWEICHEND" "Die untersuchte Anlieferung genügt nach konkreter Bewertung und Berücksichtigung der Verkehrssitte nicht."
      [goodFaithComplianceRule {faith with methodConforms := .no}],
    demo "SV-TREU-OFFEN" "Ob die maßgebliche Verkehrssitte berücksichtigt wurde, bleibt offen."
      [goodFaithComplianceRule {faith with usageConsidered := .unknown}],
    demo "SV-KONKRET" "Geschuldet ist ein Gebinde aus einer Gattung. G7 ist von mittlerer Art und Güte und der Schuldner hat alles Erforderliche getan."
      [averageQualityRule properSelectedThing, specificationRule properSelectedThing],
    demo "SV-KONKRET-UNTAUGLICH" "G7 ist zwar ausgesondert, hat aber keine mittlere Güte."
      [specificationRule {properSelectedThing with hasAverageQuality := .no}],
    demo "SV-KONKRET-OFFEN" "Die Sache ist geeignet. Ob der Schuldner das für seine Leistungsart Erforderliche getan hat, bleibt offen."
      [specificationRule {properSelectedThing with performedNecessarySteps := .unknown}],
    paymentDemo "SV-EURO-WAHL" "Eine Fremdwährungsschuld ist in Ort A im Inland zahlbar. Eurozahlung ist nicht ausgeschlossen; eine wirkliche Zahlung ist offen." foreignDebt,
    paymentDemo "SV-EURO-FREMD-ABREDE" "Die Zahlung wurde ausdrücklich in der Fremdwährung vereinbart." { foreignDebt with explicitlyPayForeignCurrency := .yes },
    paymentDemo "SV-EURO-AUSLAND" "Zahlungsort liegt im Ausland." { foreignDebt with place := .abroad "Ort B" },
    paymentDemo "SV-KURS-TREFFEND" "Im synthetischen Fall erfolgt die Eurozahlung am bezeichneten Ort. Kursbeleg, Zahlungszeit und Zahlungsort passen zusammen." observedExchange,
    paymentDemo "SV-KURS-ZEIT-FALSCH" "Der synthetische Kursbeleg betrifft einen anderen Zeitpunkt als die feststehende Zahlung." exchangeStale,
    paymentDemo "SV-KURS-ORT-FALSCH" "Der synthetische Kurs stammt vom anderen Zahlungsort." exchangeWrongPlace,
    demo "SV-MUENZE-AUSSER-UMLAUF" "Die Schuld ist in Münzsorte M zu zahlen. M ist am maßgeblichen Zeitpunkt nicht mehr im Umlauf."
      [obsoleteCoinRule coin],
    demo "SV-MUENZE-OFFEN" "Ob M zur Zeit der Zahlung im Umlauf ist, bleibt offen."
      [obsoleteCoinRule {coin with coinInCirculationAtPayment := .unknown}],
    demo "SV-ZINS-SUBSIDIAER" "Die Schuld ist rechtlich zu verzinsen. Ein anderer Zinssatz ist nicht bestimmt."
      [defaultInterestRule interest],
    demo "SV-ZINS-ANDERS" "Die Zinspflicht besteht und ein anderer Zinssatz ist bestimmt."
      [defaultInterestRule {interest with differentRateIsDetermined := .yes}],
    demo "SV-ZINS-KEINE-PFLICHT" "Die Schuld ist nach Gesetz oder Rechtsgeschäft nicht zu verzinsen."
      [defaultInterestRule {interest with bearsInterestUnderLawOrTransaction := .no}],
    basisDemo "SV-BASIS-RECHNUNG" "Simulierter Beginn 2032. Der frühere Basiszinssatz und die beiden Referenzwerte sind synthetische Fallprämissen." basis,
    basisDemo "SV-BASIS-OHNE-REFERENZ" "Simulierter Halbjahreswechsel. Die jüngste Hauptrefinanzierungsoperation ist nicht festgestellt." { basis with reference := .unknown },
    basisDemo "SV-BASIS-REFERENZ-ZU-SPAET" "Im synthetischen Fall stammt die belegte Operation vom ersten Kalendertag des Halbjahrs." referenceTooNew,
    basisDemo "SV-BASIS-EREIGNIS-SPAETER" "Bewertung am 29.12.2031. Die bezeichnete Operation liegt erst am Folgetag." referenceNotYetOccurred,
    basisDemo "SV-BASIS-BEKANNTMACHUNG" "Synthetischer Bekanntmachungsbeleg der Bundesbank im Bundesanzeiger für das Halbjahr 2032." published,
    compoundDemo "SV-ZINSESZINS-VERBOT" "Eine gewöhnliche Vorratsabrede soll fällige Zinsen wieder verzinsen. Keine bankbezogene Ausnahme ist einschlägig." ordinaryCompound,
    compoundDemo "SV-ZINSESZINS-EINLAGEN" "Eine Sparkasse vereinbart im Voraus, dass nicht erhobene Einlagenzinsen als neue verzinsliche Einlagen gelten." deposit,
    compoundDemo "SV-ZINSESZINS-DARLEHEN" "Die Kreditanstalt ist für gerade diese gedeckten Darlehen zur Ausgabe verzinslicher Inhaberschuldverschreibungen berechtigt und lässt sich rückständige Zinsen verzinslich versprechen." loan,
    compoundDemo "SV-ZINSESZINS-DARLEHEN-NICHT-ERFASST" "Die Kreditanstalt ist grundsätzlich berechtigt, die Berechtigung erfasst gerade dieses Darlehen jedoch nicht." { loan with particularLoanCovered := .no },
    compoundDemo "SV-ZINSESZINS-OFFEN" "Die hierfür maßgebliche Berechtigung zur Ausgabe von Inhaberschuldverschreibungen ist noch offen." { loan with authorizedToIssueBearerDebtForLoanAmounts := .unknown },
    damageDemo "SV-SCHADEN-SACHE" "Bei feststehender Sachschadenshaftung sind 1.000 Euro erforderlicher Nettobetrag und 90 Euro angefallene Umsatzsteuer festgestellt." propertyDamage,
    damageDemo "SV-SCHADEN-FIKTIV" "Die erforderlichen Nettokosten sind bekannt. Tatsächlich ist keine Umsatzsteuer angefallen." fictionalPropertyDamage,
    damageDemo "SV-SCHADEN-STEUER-KAPPUNG" "Tatsächlich 250 Euro Umsatzsteuer und höchstens 190 Euro erforderlich. Nettokosten sind festgestellt." excessiveVat,
    damageDemo "SV-SCHADEN-STEUER-OFFEN" "Der ersatzfähige Sachschaden und erforderliche Nettobetrag sind festgestellt. Ob Umsatzsteuer angefallen ist, bleibt offen." { propertyDamage with actuallyIncurredVatCents := .unknown },
    damageDemo "SV-SCHADEN-PERSON" "Feststehende Haftung wegen einer Körperverletzung. Der erforderliche Betrag statt Herstellung ist festgestellt." injury,
    damageDemo "SV-SCHADEN-VERMOEGEN" "Feststehend ist ein reiner Vermögensschaden. Der hypothetische Vermögenszustand ist bezeichnet." { propertyDamage with kind := .other, counterfactualState := .found "Vermögenslage ohne den haftungsbegründenden Verlust" },
    damageDemo "SV-SCHADEN-ZIEL-OFFEN" "Die Ersatzpflicht für den Sachschaden steht fest. Der genaue hypothetische Zustand bleibt offen." { propertyDamage with counterfactualState := .unknown },
    damageDemo "SV-SCHADEN-HAFTUNG-OFFEN" "Ein Sachschaden und sein Vergleichszustand sind beschrieben. Ob der Betroffene Schadensersatz schuldet, ist offen." { propertyDamage with alreadyLiable := .unknown } ] }

end GermanLegalLean.BGB.Obligations
