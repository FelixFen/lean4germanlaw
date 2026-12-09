import GermanLegalLean.Statutes.BGB.ConsumerLoanSubsequentInformation

namespace GermanLegalLean.BGB.ForeignCurrencyLoanConversion

open LoanObligations (LoanRef)
open AvoidanceGrounds (Moment Observation)
open ConsumerLoanScope (Assessment)
open ConsumerLoanSubsequentInformation (ExchangeMeasure ExchangeValuation)

abbrev scopeSource := "bgb.503.1.1.borrower-may-request-conversion-to-national-currency"
abbrev thresholdSource := "bgb.503.1.2.strict-twenty-percent-after-exchange-rate-change"
abbrev currencySource := "bgb.503.1.3.agreed-income-or-repayment-assets-currency"
abbrev pricingSource := "bgb.503.2.1.market-rate-on-request-day"
abbrev differentPricingSource := "bgb.503.2.2.valid-contractual-alternative-rate"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

def sameMoment (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

structure HomeCurrency where
  loan : LoanRef
  assessedAt : Moment
  memberState : String
  currency : String
  borrowerHadResidenceThere : Evidence := .unknown
  europeanUnionMemberAtConclusion : Evidence := .unknown
  currencyOfThatStateAtConclusion : Evidence := .unknown
  deriving Repr

def HomeCurrency.scope (h : HomeCurrency) (c : ConsumerLoanScope.Context)
    (target : String) : Guard :=
  c.sameLoan h.loan scopeSource "Wohnsitzbeleg zur Landeswährung" (
    if !sameMoment h.assessedAt c.atTime then
      fact scopeSource "Wohnsitzbeleg betrifft einen anderen Zeitpunkt als den relevanten Vertragsschluss" .unknown
    else .all [
      .check "Wohnsitzstaat und Währung sind bezeichnet" (!h.memberState.isEmpty && !h.currency.isEmpty),
      fact scopeSource "Darlehensnehmer hatte bei Vertragsschluss dort seinen Wohnsitz" h.borrowerHadResidenceThere,
      fact scopeSource "Dieser Staat war zum maßgeblichen Zeitpunkt Mitglied der Europäischen Union"
        h.europeanUnionMemberAtConclusion,
      fact scopeSource "Bezeichnete Währung ist die Währung gerade dieses Wohnsitzstaates"
        h.currencyOfThatStateAtConclusion,
      .check "Die verlangte Umwandlung lautet auf diese Landeswährung" (target == h.currency)])

inductive ResourceBasis where
  | mostlyIncome (confirmed : Evidence)
  | mostlyAssets (confirmed forRepayment : Evidence)
  | unknown | disputed
  deriving Repr

def ResourceBasis.guard : ResourceBasis → Guard
  | .mostlyIncome proved => fact currencySource "Zum maßgeblichen Zeitpunkt überwiegendes Einkommen wird in dieser Währung bezogen" proved
  | .mostlyAssets proved forRepayment => .all [
      fact currencySource "Zum maßgeblichen Zeitpunkt überwiegende Vermögenswerte werden in dieser Währung gehalten" proved,
      fact currencySource "Genau aus diesen Vermögenswerten soll das Darlehen zurückgezahlt werden" forRepayment]
  | .unknown => fact currencySource "Maßgebliche Einkünfte oder Rückzahlungsvermögen sind offen" .unknown
  | .disputed => fact currencySource "Maßgebliche Einkünfte oder Rückzahlungsvermögen sind widersprüchlich belegt" .disputed

structure ResourceCurrency where
  loan : LoanRef
  clause : String
  assessedAt : Observation
  currency : String
  basis : ResourceBasis
  actualClauseLegallyAgreed : Evidence := .unknown
  namedAssessmentWasRelevant : Evidence := .unknown
  deriving Repr

def ResourceCurrency.scope (r : ResourceCurrency) (c : ConsumerLoanScope.Context)
    (target : String) : Guard :=
  c.sameLoan r.loan currencySource "Abweichende Währungsvereinbarung" (.all [
    .check "Die gewählte Währung und konkrete Klausel sind bezeichnet"
      (!r.clause.isEmpty && !r.currency.isEmpty && r.currency == target),
    fact currencySource "Diese Währung wurde in diesem Vertrag wirksam bestimmt" r.actualClauseLegallyAgreed,
    r.assessedAt.seen c.asOf "Maßgebliche Kreditwürdigkeitsprüfung hat tatsächlich stattgefunden" [currencySource],
    (match r.assessedAt.when? with
     | some checkedAt =>
       if checkedAt.noLaterThan c.atTime then
         .check "Die Kreditwürdigkeitsprüfung betrifft den Zeitraum bis zum Vertragsschluss" true
       else fact currencySource "Die zugeordnete Kreditwürdigkeitsprüfung liegt laut Zeitbeleg erst nach Vertragsschluss"
         (if r.namedAssessmentWasRelevant == .yes then .disputed else .unknown)
     | none => fact currencySource "Zeitpunkt der zugeordneten Kreditwürdigkeitsprüfung ist offen" .unknown),
    fact currencySource "Genau diese Kreditwürdigkeitsprüfung ist für die Klausel rechtlich maßgeblich"
      r.namedAssessmentWasRelevant,
    r.basis.guard])

inductive CurrencyAgreement where
  | residenceOnly (noContraryClause : Evidence)
  | exclusive (chosen : ResourceCurrency)
  | supplemental (chosen : ResourceCurrency)
  | unknown | disputed
  deriving Repr

structure LoanContext where
  loan : ConsumerLoanScope.Facts
  contractualCurrency : String
  currencyAgreedForThisLoan : Evidence := .unknown
  home : Assessment HomeCurrency := .unknown
  agreement : CurrencyAgreement := .unknown
  deriving Repr

def LoanContext.eligibleCurrency (f : LoanContext) (target : String) : Guard :=
  let home := f.home.guard scopeSource "Gesetzliche Landeswährung beim Abschluss" (·.scope f.loan.context target)
  match f.agreement with
  | .residenceOnly noContraryClause =>
    .all [fact currencySource "Keine abweichende Vertragswährung wurde als Landeswährung vereinbart" noContraryClause, home]
  | .exclusive r =>
    let alternative := r.scope f.loan.context r.currency
    .any [.all [alternative, .check "Verlangte Währung ist die ausschließlich wirksam gewählte Landeswährung"
      (r.currency == target)], .all [.deny alternative, home]]
  | .supplemental r => .any [home, r.scope f.loan.context target]
  | .unknown => fact currencySource "Ausschließliche oder ergänzende Währungsvereinbarung ist offen" .unknown
  | .disputed => fact currencySource "Ausschließliche oder ergänzende Währungsvereinbarung ist widersprüchlich belegt" .disputed

def LoanContext.foreign (f : LoanContext) (target : String) : Guard := .all [
  f.loan.context.formed, f.loan.immovable, .deny f.loan.preferentialImmovable,
  .check "Vertragswährung und begehrte Landeswährung sind verschiedene bezeichnete Währungen"
    (!target.isEmpty && !f.contractualCurrency.isEmpty && target != f.contractualCurrency),
  fact scopeSource "Geprüfter Darlehensvertrag lautet tatsächlich auf die bezeichnete Währung" f.currencyAgreedForThisLoan,
  f.eligibleCurrency target]

structure Rate where
  loan : LoanRef
  base : String
  quote : String
  time : Moment
  numerator : Nat
  denominator : Nat
  legallyApplicable : Evidence := .unknown
  deriving Repr

def Rate.quantities (r : Rate) (f : LoanContext) (target : String) (source : String) : Guard :=
  f.loan.context.sameLoan r.loan source "Wechselkursbeleg" (.all [
    .check "Bezeichneter Kurs rechnet von Vertragswährung in die genaue Landeswährung um"
      (r.base == f.contractualCurrency && r.quote == target),
    .check "Beide Teile des Wechselkurses sind positiv" (0 < r.numerator && 0 < r.denominator),
    fact source "Wechselkurs ist für die bezeichnete Währungsumrechnung rechtlich festgestellt" r.legallyApplicable])

def Rate.forMoment (r : Rate) (f : LoanContext) (target : String) (atTime : Moment) : Guard :=
  if !sameMoment r.time atTime then fact thresholdSource "Zum genauen Vergleichszeitpunkt fehlt ein einschlägiger Wechselkurs" .unknown
  else r.quantities f target thresholdSource

def Rate.sameRatio (a b : Rate) : Bool :=
  a.numerator * b.denominator == b.numerator * a.denominator

structure Valuation where
  loan : LoanRef
  debtSlice : String
  measure : ExchangeMeasure
  valued : Moment
  outstandingOrInstalmentInContractCurrency : Nat
  properCurrentBalanceOrInstalment : Evidence := .unknown
  atConclusion : Rate
  currently : Rate
  deriving Repr

def Valuation.comparable (v : Valuation) (f : LoanContext) (target : String) (atTime : Moment)
    (measure : ExchangeMeasure) : Guard :=
  f.loan.context.sameLoan v.loan thresholdSource "Restschuld- oder Ratenvergleich" (
    if !sameMoment v.valued atTime then fact thresholdSource "Bewertung betrifft einen anderen Zeitpunkt als die geprüfte Rechtsfrage" .unknown
    else .all [
      .check "Verglichen wird derselbe bezeichnete Restbetrag oder dieselbe regelmäßige Rate"
        (v.measure == measure && !v.debtSlice.isEmpty && 0 < v.outstandingOrInstalmentInContractCurrency),
      .check "Vergleichszeitpunkt liegt vom Vertragsschluss bis zum Auswertungshorizont"
        (f.loan.context.atTime.noLaterThan atTime && atTime.noLaterThan f.loan.context.asOf),
      fact thresholdSource "Menge des aktuell ausstehenden Betrags ist in Vertragswährung bezeugt und für beide Kursbewertungen identisch"
        v.properCurrentBalanceOrInstalment,
      v.atConclusion.forMoment f target f.loan.context.atTime,
      v.currently.forMoment f target atTime])

/-- Gemeinsamer Nenner aus alten und neuen Kursnennern. Beide Zähler
    bewerten dieselbe offene Vertragsmenge. § 493 verwendet dieselbe Grenze. -/
def Valuation.comparison (v : Valuation) : ExchangeValuation :=
  let amount := v.outstandingOrInstalmentInContractCurrency
  ⟨v.loan, v.measure, v.currently.quote, .occurred v.valued,
    amount * v.atConclusion.numerator * v.currently.denominator,
    amount * v.currently.numerator * v.atConclusion.denominator,
    v.properCurrentBalanceOrInstalment, .unknown⟩

def Valuation.exceeds (v : Valuation) (f : LoanContext) (target : String) (atTime : Moment)
    (measure : ExchangeMeasure) : Guard :=
  let supported := v.comparable f target atTime measure
  if supported.established then .all [supported,
    .check "Dieselbe Schuldmenge ist wegen der Kursänderung um mehr als 20 Prozent höher zu bewerten"
      (v.comparison.compareTwenty true)]
  else if supported.established false then
    fact thresholdSource "Für die gesetzliche Schwelle liegt kein verwendbarer Wertvergleich derselben Schuld in den richtigen Währungen vor" .unknown
  else supported

structure Request where
  loan : LoanRef
  id : String
  targetCurrency : String
  applicant : String
  addressee : String
  submitted : Observation
  actualConversionApplication : Evidence := .unknown
  deriving Repr

def Request.scope (r : Request) (f : LoanContext) (target : String) : Guard :=
  f.loan.context.sameLoan r.loan pricingSource "Umstellungsantrag" (.all [
    .check "Genau der Darlehensnehmer begehrt bei dem Darlehensgeber für dieses Darlehen die bezeichnete Währung"
      (!r.id.isEmpty && r.applicant == r.loan.borrower && r.addressee == r.loan.lender && r.targetCurrency == target),
    r.submitted.seen f.loan.context.asOf "Rechtlich beachtlicher Umstellungsantrag ist tatsächlich gestellt" [pricingSource],
    fact pricingSource "Diese Erklärung ist rechtlich ein Antrag im Sinne von § 503 Abs. 2"
      r.actualConversionApplication])

structure MarketRate where
  rate : Rate
  thisDaysMarketExchangeRate : Evidence := .unknown
  deriving Repr

def MarketRate.scope (p : MarketRate) (f : LoanContext) (r : Request) : Guard :=
  match r.submitted.when? with
  | some submitted =>
    if compare p.rate.time.day submitted.day != .eq then
      fact pricingSource "Marktkursbeleg stammt nicht vom Kalendertag des konkreten Antrags" .unknown
    else if !p.rate.time.noLaterThan f.loan.context.asOf then
      fact pricingSource "Die Auswertung reicht nicht bis zum genauen Marktzeitpunkt" .unknown
    else .all [p.rate.quantities f r.targetCurrency pricingSource,
      fact pricingSource "Es handelt sich um den für den Antragstag rechtlich maßgeblichen Marktwechselkurs"
        p.thisDaysMarketExchangeRate]
  | none => fact pricingSource "Antragstag zur Festlegung des Marktwechselkurses ist offen" .unknown

structure ContractRate where
  loan : LoanRef
  request : String
  clause : String
  selected : Rate
  legallyAgreedDeviation : Evidence := .unknown
  calculatedInAccordanceWithClause : Evidence := .unknown
  deriving Repr

def ContractRate.scope (a : ContractRate) (f : LoanContext) (r : Request) : Guard :=
  f.loan.context.sameLoan a.loan differentPricingSource "Vertraglich abweichender Umstellungskurs" (
    if a.request != r.id then fact differentPricingSource "Kursvereinbarung ist nicht zu diesem Umstellungsantrag zugeordnet" .unknown
    else .all [
      fact differentPricingSource "Genau geprüfte Klausel ist bezeichnet" (if a.clause.isEmpty then .unknown else .yes),
      fact differentPricingSource "Für diesen Umstellungsantrag ist ein anderer Kurs oder eine andere Ermittlung wirksam vereinbart"
        a.legallyAgreedDeviation])

structure Facts where
  loan : LoanContext
  targetCurrency : String
  valuationTime : Moment
  balance : Assessment Valuation := .unknown
  instalments : Assessment Valuation := .unknown
  request : Assessment Request := .unknown
  market : Assessment MarketRate := .unknown
  contractRate : Assessment ContractRate := .unknown
  deriving Repr

def Facts.consistencyAt (f : Facts) (atTime : Moment) : Guard :=
  match f.balance, f.instalments with
  | .recorded balance, .recorded instalment =>
    let b := balance.comparable f.loan f.targetCurrency atTime .outstandingBalance
    let i := instalment.comparable f.loan f.targetCurrency atTime .periodicInstalments
    if b.established && i.established &&
      !(balance.atConclusion.sameRatio instalment.atConclusion && balance.currently.sameRatio instalment.currently) then
      fact thresholdSource "Restschuld und Raten verwenden widersprüchliche bezeugte Wechselkurse für dieselbe Währung und Zeit" .disputed
    else .top
  | _, _ => .top

def Facts.thresholdFor (f : Facts) (atTime : Moment) (measure : ExchangeMeasure) : Guard :=
  let record := match measure with | .outstandingBalance => f.balance | .periodicInstalments => f.instalments
  let rates := f.consistencyAt atTime
  if rates.established then record.guard thresholdSource "Rechtlich bezeugter Vergleich zum maßgeblichen Zeitpunkt"
    (·.exceeds f.loan f.targetCurrency atTime measure)
  else rates

def Facts.canRequestAt (f : Facts) (atTime : Moment) : Guard := .all [
  f.loan.foreign f.targetCurrency,
  .any [f.thresholdFor atTime .outstandingBalance, f.thresholdFor atTime .periodicInstalments]]

def Facts.requestable (f : Facts) : Guard := f.canRequestAt f.valuationTime

def Facts.particularRequest (f : Facts) (r : Request) : Guard := .all [
  r.scope f.loan f.targetCurrency,
  match r.submitted.when? with
  | some submitted => f.canRequestAt submitted
  | none => fact thresholdSource "Beurteilung des Umwandlungsrechts bei diesem konkreten Antrag bleibt offen" .unknown]

def Facts.defaultMarketRule (f : Facts) : Guard :=
  f.request.guard pricingSource "Rechtlich einschlägiger Antrag zur Marktregel" (fun r => .all [
    f.particularRequest r,
    .deny (f.contractRate.guard differentPricingSource "Wirksam abweichende Vertragsvereinbarung" (·.scope f.loan r))])

def Facts.marketRateEstablished (f : Facts) : Guard := .all [
  f.defaultMarketRule,
  f.request.guard pricingSource "Antrag, dessen Kalendertag den Marktkurs bestimmt" (fun r =>
    f.market.guard pricingSource "Marktwechselkurs des Antragstags" (·.scope f.loan r))]

def Facts.agreedRateEstablished (f : Facts) : Guard :=
  f.request.guard differentPricingSource "Rechtlich einschlägiger Antrag zur Vertragsregel" (fun r => .all [
    f.particularRequest r,
    f.contractRate.guard differentPricingSource "Wirksame andere Kursregel" (fun a => .all [
      a.scope f.loan r, a.selected.quantities f.loan r.targetCurrency differentPricingSource,
      fact differentPricingSource "Angewandter Kurs wurde nach dieser wirksamen Klausel bestimmt"
        a.calculatedInAccordanceWithClause])])

private def finding (f : Facts) (id text : String) (sources : List String) (guard : Guard)
    (atTime : Option Tick := none) : Branch String :=
  ⟨"foreign-loan-" ++ id, sources, f.loan.loan.context.subject, text, guard,
    if guard.established then atTime else none⟩

def Facts.rules (f : Facts) : List (Branch String) :=
  let t := f.valuationTime
  let marketText := match f.market with
    | .recorded m => s!"Der bezeugte Marktkurs des Antragstags rechnet mit dem Verhältnis {m.rate.numerator}/{m.rate.denominator} von {m.rate.base} in {m.rate.quote} um."
    | _ => "Die Umstellung folgt dem rechtlich maßgeblichen Marktwechselkurs des Antragstags."
  [finding f "conversion-right"
      s!"Der Darlehensnehmer kann die Umwandlung von {f.loan.contractualCurrency} in {f.targetCurrency} verlangen."
      [scopeSource, thresholdSource] f.requestable t.tick?,
   finding f "balance-threshold" "Der Gegenwert der unverändert verglichenen Restschuld liegt um mehr als 20 Prozent höher."
      [thresholdSource] (.all [f.loan.foreign f.targetCurrency, f.thresholdFor t .outstandingBalance]) t.tick?,
   finding f "instalment-threshold" "Der Gegenwert derselben regelmäßigen Rate liegt um mehr als 20 Prozent höher."
      [thresholdSource] (.all [f.loan.foreign f.targetCurrency, f.thresholdFor t .periodicInstalments]) t.tick?,
   finding f "agreed-target-currency" "Die Klausel bestimmt die begehrte Einkommens- oder Rückzahlungsvermögenswährung als Landeswährung."
      [currencySource] (.all [f.loan.foreign f.targetCurrency,
        match f.loan.agreement with
        | .exclusive chosen | .supplemental chosen => chosen.scope f.loan.loan.context f.targetCurrency
        | .residenceOnly _ => .bottom
        | .unknown => fact currencySource "Wirksame abweichende Bestimmung ist offen" .unknown
        | .disputed => fact currencySource "Wirksame abweichende Bestimmung ist widersprüchlich" .disputed]),
   finding f "market-rate-default" "Die gesetzliche Kursregel knüpft an den Tag des Umstellungsantrags an."
      [pricingSource, differentPricingSource] f.defaultMarketRule,
   finding f "market-rate-proved" marketText [pricingSource] f.marketRateEstablished,
   finding f "contractual-price-precedes" "Für genau diese Umstellung greift die nachgewiesene andere Kursregel des Vertrags."
      [differentPricingSource] f.agreedRateEstablished]

namespace Examples

def day (number : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 12 number, 0⟩

def ref : LoanRef := ⟨"Immobiliar-Verbraucherdarlehen F503", "Bank V", "Hanna"⟩

def ctx : ConsumerLoanScope.Context :=
  ⟨ref, day 2, day 27, .concluded, .given .yes, .given .yes, .yes, .yes, .yes⟩

def mortgage : ConsumerLoanScope.Facts :=
  ⟨ctx, .yes, .absent .yes, .absent .yes, .absent .yes, .recorded ⟨ref, "Grundstück G", .groundLien, .yes⟩,
    .absent .yes, .absent .yes, ⟨none, .yes⟩, .absent .yes⟩

def home : HomeCurrency := ⟨ref, day 2, "Deutschland", "EUR", .yes, .yes, .yes⟩

def loan : LoanContext := ⟨mortgage, "CHF", .yes, .recorded home, .residenceOnly .yes⟩

def oldRate : Rate := ⟨ref, "CHF", "EUR", day 2, 1, 1, .yes⟩
def spot : Rate := ⟨ref, "CHF", "EUR", day 22, 12001, 10000, .yes⟩
def exactTwenty : Rate := {spot with numerator := 6, denominator := 5}

def balance : Valuation := ⟨ref, "Restbetrag B", .outstandingBalance, day 22, 100000, .yes, oldRate, spot⟩

def instalment : Valuation :=
  {balance with
    debtSlice := "Regelmäßige Rate R"
    outstandingOrInstalmentInContractCurrency := 500
    measure := .periodicInstalments}

def request : Request := ⟨ref, "Umstellungsantrag U", "EUR", ref.borrower, ref.lender, .occurred (day 22), .yes⟩

def market : MarketRate := ⟨spot, .yes⟩

def clause : ContractRate := ⟨ref, request.id, "Kursklausel K", {spot with numerator := 12005}, .yes, .yes⟩

def preferredCurrency : ResourceCurrency :=
  ⟨ref, "Einkommensklausel", .occurred (day 1), "DKK", .mostlyIncome .yes, .yes, .yes⟩

def base : Facts :=
  ⟨loan, "EUR", day 22, .recorded balance, .absent .yes, .recorded request, .recorded market, .absent .yes⟩

def otherRate (r : Rate) : Rate := {r with quote := "DKK"}

def forDanishCurrency (agreement : CurrencyAgreement) : Facts :=
  let assessed := {balance with atConclusion := otherRate oldRate, currently := otherRate spot}
  {base with
    loan := {loan with agreement}
    targetCurrency := "DKK"
    balance := .recorded assessed
    request := .absent .yes}

def equalCase : Facts := {base with balance := .recorded {balance with currently := exactTwenty}}


def unresolved (g : Guard) : Bool := !g.established && !(g.established false)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem onlyStrictIncreaseSupportsConversionAndEitherMeasureSuffices :
  base.requestable.established ∧
  equalCase.requestable.established false ∧
  ({base with balance := .recorded {balance with currently := {spot with numerator := 11999}}}).requestable.established false ∧
  ({base with balance := .unknown, instalments := .recorded instalment}).requestable.established ∧
  (Guard.gaps ({equalCase with instalments := .recorded instalment}).requestable).any
    (fun (p : Premise) => p.evidence == Evidence.disputed) ∧
  unresolved ({equalCase with instalments := .unknown}).requestable ∧
  unresolved ({base with balance := .recorded {balance with properCurrentBalanceOrInstalment := .unknown}}).requestable ∧
  unresolved ({base with balance := .recorded {balance with properCurrentBalanceOrInstalment := .no}}).requestable ∧
  unresolved ({base with balance := .recorded {balance with currently := {spot with quote := "USD"}}}).requestable ∧
  unresolved ({base with balance := .recorded {balance with atConclusion := {oldRate with time := day 3}}}).requestable := by decide

theorem partiesAndOriginalCountryAndLegalMortgageScopeAreEssential :
  (loan.foreign "EUR").established ∧
  (loan.foreign "CHF").established false ∧
  (({loan with home := .recorded {home with europeanUnionMemberAtConclusion := .no}}).foreign "EUR").established false ∧
  unresolved (({loan with home := .recorded {home with assessedAt := day 3}}).foreign "EUR") ∧
  (({loan with loan := {mortgage with security := .absent .yes}}).foreign "EUR").established false := by decide

theorem exclusiveAndSupplementalClausesDifferForTheResidenceCurrency :
  ({base with loan := {loan with agreement := .exclusive preferredCurrency}}).requestable.established false ∧
  ({base with loan := {loan with agreement := .exclusive {preferredCurrency with actualClauseLegallyAgreed := .no}}}).requestable.established ∧
  ({base with loan := {loan with agreement := .supplemental preferredCurrency}}).requestable.established ∧
  (forDanishCurrency (.exclusive preferredCurrency)).requestable.established ∧
  (forDanishCurrency (.supplemental preferredCurrency)).requestable.established ∧
  (forDanishCurrency (.exclusive { preferredCurrency with basis := .mostlyAssets .yes .yes })).requestable.established ∧
  (forDanishCurrency (.exclusive { preferredCurrency with basis := .mostlyAssets .yes .no })).requestable.established false ∧
  unresolved (forDanishCurrency (.exclusive {preferredCurrency with namedAssessmentWasRelevant := .unknown})).requestable := by decide

theorem marketDayAndContractualAlternativeAreSeparateFromRight :
  base.defaultMarketRule.established ∧ base.marketRateEstablished.established ∧
  unresolved ({base with market := .recorded {market with rate := {spot with time := day 23}}}).marketRateEstablished ∧
  ({base with contractRate := .recorded clause}).defaultMarketRule.established false ∧
  ({base with contractRate := .recorded clause}).agreedRateEstablished.established ∧
  ({base with contractRate := .recorded {clause with selected := {spot with legallyApplicable := .unknown}}}).defaultMarketRule.established false ∧
  unresolved ({base with contractRate := .recorded {clause with request := "Fremder Antrag"}}).defaultMarketRule ∧
  ({base with request := .absent .yes}).requestable.established ∧
  ({base with request := .absent .yes}).marketRateEstablished.established false ∧
  unresolved ({base with request := .recorded {request with submitted := .occurred (day 23)}}).marketRateEstablished := by decide

private def demo (id text : String) (f : Facts) : PackageCase :=
  ⟨"fconv-" ++ id, text, f.rules, f.loan.loan.context.evaluationMark, [], []⟩

def cases : List PackageCase := [
  demo "balance-above" "Der synthetische Kurs steigt von eins zu eins auf 1,2001. Derselbe ausstehende Restbetrag wird in die gesetzliche Wohnsitzwährung umgerechnet. Ein zugeordneter Umstellungsantrag und sein Marktkurs liegen vor." base,
  demo "exact-twenty" "Der belegte Gesamtgegenwert derselben Restschuld beträgt genau 120 Prozent des Ausgangswerts." equalCase,
  demo "below-twenty" "Der Gegenwert derselben Restschuld liegt weniger als 20 Prozent höher."
    {base with balance := .recorded {balance with currently := {spot with numerator := 11999}}},
  demo "instalment-alternative" "Der Restschuldvergleich fehlt. Der getrennt belegte Kursvergleich der regelmäßigen Rate liegt über der Grenze."
    {base with balance := .unknown, instalments := .recorded instalment},
  demo "exchange-records-inconsistent" "Die zwei bezeugten Kursakten für dieselbe Währung und Zeit weisen unterschiedliche Kurse aus."
    {equalCase with instalments := .recorded instalment},
  demo "comparison-debt-open" "Die beiden Kurse sind bezeugt. Für die verglichene aktuelle Vertragsmenge fehlt der Feststellungsbeleg."
    {base with balance := .recorded {balance with properCurrentBalanceOrInstalment := .unknown}},
  demo "comparison-different-currencies" "Der aktuelle Wechselkurs betrifft USD. Für den Vergleich des Gegenwerts in EUR liegt damit kein passender aktueller Kurs vor."
    {base with balance := .recorded {balance with currently := {spot with quote := "USD"}}},
  demo "other-date-original-rate" "Der vorgelegte Ausgangskurs wurde an einem anderen Tag als der Darlehensabschluss festgestellt."
    {base with balance := .recorded {balance with atConclusion := {oldRate with time := day 3}}},
  demo "non-eu-home" "Das bezeugte Wohnsitzland gehört nach der Fallakte bei Abschluss nicht zur Europäischen Union."
    {base with loan := {loan with home := .recorded {home with europeanUnionMemberAtConclusion := .no}}},
  demo "exclusive-income-currency" "Der Vertrag bestimmt die zum maßgeblichen Zeitpunkt überwiegende Einkommenswährung DKK ausschließlich als Landeswährung. Ein passender Kursvergleich liegt vor."
    (forDanishCurrency (.exclusive preferredCurrency)),
  demo "exclusive-no-residence-route" "Dieselbe ausschließliche Klausel bestimmt DKK. Die begehrte Umwandlung betrifft EUR und damit allein die Wohnsitzwährung."
    {base with loan := {loan with agreement := .exclusive preferredCurrency}},
  demo "supplemental-residence-route" "Die Klausel ergänzt die Wohnsitzwährung lediglich um die Einkommenswährung DKK. Für die gesetzliche Wohnsitzwährung liegen passende Kurse vor."
    {base with loan := {loan with agreement := .supplemental preferredCurrency}},
  demo "assets-for-repayment" "Die Klausel bestimmt die nachweislich überwiegend in DKK gehaltenen und für die Rückzahlung vorgesehenen Vermögenswerte als Bezug."
    (forDanishCurrency (.exclusive {preferredCurrency with basis := .mostlyAssets .yes .yes})),
  demo "assets-not-for-repayment" "Die Fallakte schließt aus, dass die in DKK gehaltenen Vermögenswerte für die Rückzahlung vorgesehen sind."
    (forDanishCurrency (.exclusive {preferredCurrency with basis := .mostlyAssets .yes .no})),
  demo "before-request" "Der starke Anstieg und die richtige Zielfremdwährung sind belegt. Der konkrete Antrag ist noch nicht gestellt."
    {base with request := .absent .yes},
  demo "market-rate-future-day" "Ein Marktwechselkurs ist zum Folgetag des Umstellungsantrags belegt. Die gesetzlichen Kursdaten zum Antragstag fehlen."
    {base with market := .recorded {market with rate := {spot with time := day 23}}},
  demo "valid-alternative-pricing" "Dieselbe Umstellung fällt unter eine wirksam vereinbarte Kursregel. Der danach ermittelte konkrete Wechselkurs ist bezeugt."
    {base with contractRate := .recorded clause},
  demo "wrong-application-pricing" "Die vorgelegte Kursvereinbarung ist einem anderen Antrag zugeordnet. Für den Ausgangsfall bleibt eine wirksame Abweichung mit unvollständiger Akte offen."
    {base with contractRate := .recorded {clause with request := "Fremder Antrag"}}]

end Examples

def package : Package :=
  ⟨"foreign-currency-loan-conversion", "Währungsumwandlung bei Immobiliar-Verbraucherdarlehen (§ 503 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.ForeignCurrencyLoanConversion
