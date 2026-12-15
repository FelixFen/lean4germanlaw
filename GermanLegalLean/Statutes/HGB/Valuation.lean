import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.HGB.Valuation

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)

abbrev Day := BGB.Deadlines.Date

/-! ### Quellen -/

abbrev prov1Source := "hgb.249.1.1.provisions-for-uncertain-liabilities-and-pending-losses"
abbrev provMaintSource := "hgb.249.1.2.1.provision-for-deferred-maintenance-and-overburden"
abbrev provWarrantySource := "hgb.249.1.2.2.provision-for-voluntary-warranty"
abbrev provOtherSource := "hgb.249.2.1.no-provisions-for-other-purposes"
abbrev provReleaseSource := "hgb.249.2.2.release-only-when-reason-ceases"
abbrev activeDeferralSource := "hgb.250.1.1.prepaid-expenses-as-asset-deferral"
abbrev passiveDeferralSource := "hgb.250.2.1.advance-income-as-liability-deferral"
abbrev disagioSource := "hgb.250.3.1.difference-may-be-deferred"
abbrev disagioWriteoffSource := "hgb.250.3.2.difference-written-off-annually"
abbrev contingentNoteSource := "hgb.251.1.1.contingent-liabilities-noted-below-balance-sheet"
abbrev contingentOneAmountSource := "hgb.251.1.2.may-be-stated-in-one-amount"
abbrev contingentRecourseSource := "hgb.251.2.1.stated-despite-equivalent-recourse"
abbrev identitySource := "hgb.252.1.1.opening-values-equal-prior-closing"
abbrev goingConcernSource := "hgb.252.1.2.going-concern-assumed"
abbrev singleSource := "hgb.252.1.3.individual-valuation-at-balance-date"
abbrev prudenceSource := "hgb.252.1.4.1.prudence-foreseeable-risks"
abbrev realisationSource := "hgb.252.1.4.2.gains-only-when-realised"
abbrev periodSource := "hgb.252.1.5.accrual-regardless-of-payment"
abbrev methodsSource := "hgb.252.1.6.valuation-methods-kept"
abbrev deviationSource := "hgb.252.2.1.deviation-only-in-justified-exceptions"
abbrev costCeilingSource := "hgb.253.1.1.assets-at-most-at-cost-less-depreciation"
abbrev settlementSource := "hgb.253.1.2.liabilities-at-settlement-amount"
abbrev securitiesProvisionSource := "hgb.253.1.3.securities-linked-pension-at-fair-value"
abbrev offsetFairValueSource := "hgb.253.1.4.offset-assets-at-fair-value"
abbrev microSource := "hgb.253.1.5.micro-entities-fair-value-only-without-reliefs"
abbrev microReliefSource := "hgb.253.1.6.micro-entities-with-reliefs-at-cost"
abbrev discountSource := "hgb.253.2.1.provisions-over-one-year-discounted"
abbrev discountBasisSource := "hgb.253.2.1.2.average-rate-over-ten-or-seven-years"
abbrev flatRateSource := "hgb.253.2.2.flat-rate-fifteen-years-for-pensions"
abbrev annuitySource := "hgb.253.2.3.annuity-liabilities-discounted-likewise"
abbrev bundesbankRateSource := "hgb.253.2.4.rate-published-monthly-by-bundesbank"
abbrev plannedSource := "hgb.253.3.1.planned-depreciation-for-limited-use"
abbrev planSource := "hgb.253.3.2.plan-spreads-cost-over-useful-life"
abbrev tenYearSelfSource := "hgb.253.3.3.self-created-intangibles-ten-years"
abbrev tenYearGoodwillSource := "hgb.253.3.4.acquired-goodwill-ten-years"
abbrev permanentSource := "hgb.253.3.5.unscheduled-write-down-for-permanent-impairment"
abbrev financialSource := "hgb.253.3.6.financial-assets-write-down-without-permanence"
abbrev marketPriceSource := "hgb.253.4.1.current-assets-to-market-price"
abbrev attributableSource := "hgb.253.4.2.current-assets-to-attributable-value"
abbrev writeUpSource := "hgb.253.5.1.lower-value-not-kept-when-reasons-cease"
abbrev goodwillUpSource := "hgb.253.5.2.goodwill-write-down-kept"
abbrev pensionGapSource := "hgb.253.6.1.difference-between-ten-and-seven-year-rate"
abbrev distributionSource := "hgb.253.6.2.distribution-only-with-reserves-covering-difference"
abbrev gapDisclosureSource := "hgb.253.6.3.difference-shown-in-notes-or-below-balance-sheet"
abbrev hedgeSource := "hgb.254.1.1.valuation-unit-suspends-valuation-rules"
abbrev hedgeForwardSource := "hgb.254.1.2.commodity-forwards-are-financial-instruments"
abbrev acquisitionSource := "hgb.255.1.1.acquisition-cost-purchase-and-readiness"
abbrev acquisitionAncillarySource := "hgb.255.1.2.ancillary-and-subsequent-costs-included"
abbrev acquisitionReductionSource := "hgb.255.1.3.price-reductions-deducted"
abbrev productionSource := "hgb.255.2.1.production-cost-consumption-of-goods-and-services"
abbrev productionMandatorySource := "hgb.255.2.2.material-labour-special-and-overheads"
abbrev productionOptionalSource := "hgb.255.2.3.administration-and-social-costs-optional"
abbrev productionExcludedSource := "hgb.255.2.4.research-and-distribution-excluded"
abbrev developmentCostSource := "hgb.255.2a.1.development-costs-of-self-created-intangibles"
abbrev developmentSource := "hgb.255.2a.2.development-defined"
abbrev researchSource := "hgb.255.2a.3.research-defined"
abbrev inseparableSource := "hgb.255.2a.4.no-capitalisation-if-research-and-development-inseparable"
abbrev interestSource := "hgb.255.3.1.borrowing-interest-not-production-cost"
abbrev interestOptionSource := "hgb.255.3.2.interest-during-production-may-be-included"
abbrev fairMarketSource := "hgb.255.4.1.fair-value-is-market-price"
abbrev fairMethodSource := "hgb.255.4.2.fair-value-by-recognised-methods"
abbrev fairFallbackSource := "hgb.255.4.3.continue-cost-if-no-fair-value"
abbrev fairDeemedSource := "hgb.255.4.4.last-fair-value-deemed-cost"
abbrev fifoLifoSource := "hgb.256.1.1.first-in-first-out-or-last-in-first-out"
abbrev fixedValueSource := "hgb.256.2.1.fixed-value-applies-to-annual-accounts"
abbrev groupValueSource := "hgb.256.2.2.group-valuation-applies-to-annual-accounts"
abbrev rateSource := "hgb.256a.1.1.foreign-currency-at-mid-spot-rate"
abbrev shortTermSource := "hgb.256a.1.2.up-to-one-year-without-cost-ceiling"
abbrev retainBooksSource := "hgb.257.1.1.retain-books-inventories-accounts"
abbrev retainReceivedSource := "hgb.257.1.2.retain-received-commercial-letters"
abbrev retainSentSource := "hgb.257.1.3.retain-copies-of-sent-letters"
abbrev retainVouchersSource := "hgb.257.1.4.retain-vouchers"
abbrev commercialLetterSource := "hgb.257.2.1.commercial-letters-concern-a-commercial-transaction"
abbrev reproductionStatementsSource := "hgb.257.3.1.1.statements-not-only-as-reproduction"
abbrev reproductionGobSource := "hgb.257.3.1.2.reproduction-follows-principles"
abbrev reproductionMatchSource := "hgb.257.3.1.3.reproduction-matches-original"
abbrev reproductionAvailableSource := "hgb.257.3.1.4.reproduction-available-and-legible"
abbrev printoutSource := "hgb.257.3.2.1.printout-instead-of-data-carrier"
abbrev tenYearsSource := "hgb.257.4.1.1.ten-years-for-books-and-accounts"
abbrev eightYearsSource := "hgb.257.4.1.2.eight-years-for-vouchers"
abbrev sixYearsSource := "hgb.257.4.1.3.six-years-for-other-documents"
abbrev creditInstitutionSource := "hgb.257.4.2.1.vouchers-ten-years-credit-institutions"
abbrev insurerSource := "hgb.257.4.2.2.vouchers-ten-years-insurers"
abbrev securitiesFirmSource := "hgb.257.4.2.3.vouchers-ten-years-securities-firms"
abbrev startBooksSource := "hgb.257.5.1.1.period-starts-after-last-entry"
abbrev startInventorySource := "hgb.257.5.1.2.period-starts-after-inventory-prepared"
abbrev startAdoptedSource := "hgb.257.5.1.3.period-starts-after-accounts-adopted"
abbrev startPreparedSource := "hgb.257.5.1.4.period-starts-after-individual-or-group-accounts-prepared"
abbrev startLetterSource := "hgb.257.5.1.5.period-starts-after-letter-sent-or-received"
abbrev startVoucherSource := "hgb.257.5.1.6.period-starts-after-voucher-arose"
abbrev courtOrderSource := "hgb.258.1.1.court-may-order-production-of-books"
abbrev zpoSource := "hgb.258.2.1.civil-procedure-duties-unaffected"
abbrev inspectionSource := "hgb.259.1.1.inspect-disputed-contents-with-parties"
abbrev excerptSource := "hgb.259.1.2.excerpt-where-suitable"
abbrev disclosureSource := "hgb.259.2.1.rest-disclosed-only-as-needed-for-proper-keeping"
abbrev divisionSource := "hgb.260.1.1.production-of-whole-books-in-asset-divisions"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

/-- Gemeinsame Eingaben jeder Prüfung. -/
structure Ctx where
  name : String
  atTime : Moment
  merchant : Evidence := .unknown
  /-- Einzelkaufmann, der nach § 242 Absatz 4 keinen Jahresabschluss aufstellt. -/
  relieved : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Ctx.base (c : Ctx) (source : String) : Guard := .all [
  .check "Der Gegenstand der Prüfung ist bezeichnet" (!c.name.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" c.pinnedVersionApplies [source],
  .fact "Es handelt sich um einen Kaufmann" c.merchant [source]]

def Ctx.scope (c : Ctx) (source : String) : Guard := .all [
  c.base source,
  .deny (.fact "Der Einzelkaufmann ist nach § 242 Absatz 4 von Bilanz und Gewinn- und Verlustrechnung befreit" c.relieved [source])]

private def before (a b : Day) : Bool := compare a b == .lt
private def sameDay (a b : Day) : Bool := compare a b == .eq
private def notAfter (a b : Day) : Bool := compare a b != .gt

/-- Die Restlaufzeit ab dem Stichtag beträgt mehr als ein Jahr. -/
def moreThanOneYear (balanceDate due : Day) : Bool := compare due (balanceDate.addMonthsClip (.ofNat 12)) == .gt

/-! ### § 249: Rückstellungen -/

inductive ProvKind where
  | uncertainLiability | pendingLoss | maintenance | overburden | voluntaryWarranty | other
  deriving BEq, DecidableEq, Repr

structure Provision extends Ctx where
  kind : ProvKind
  /-- Der Tatbestand der Rückstellung liegt vor (ungewisse Verbindlichkeit, drohender Verlust, unterlassene Aufwendung, Kulanz). -/
  groundExists : Evidence := .unknown
  formed : Bool := false
  balanceDate : Day
  makeupDate : Option Day := none
  releasedAmount : Nat := 0
  ceasedAmount : Nat := 0
  reasonCeased : Evidence := .unknown
  deriving Repr

def Provision.core (a : Provision) : Bool := a.kind == .uncertainLiability || a.kind == .pendingLoss

/-- Instandhaltung innerhalb von drei Monaten, Abraum im folgenden Geschäftsjahr nachgeholt. -/
def Provision.makeupInTime (a : Provision) : Bool :=
  match a.makeupDate with
  | none => false
  | some d => compare d a.balanceDate == .gt &&
      (if a.kind == .maintenance then before d ((a.balanceDate.addDays 1).addMonthsClip (.ofNat 3))
       else notAfter d (a.balanceDate.addMonthsClip (.ofNat 12)))

def Provision.listedPurpose (a : Provision) : Bool :=
  match a.kind with
  | .uncertainLiability | .pendingLoss | .voluntaryWarranty => true
  | .maintenance | .overburden => a.makeupInTime
  | .other => false

def Provision.duty (a : Provision) : Guard := .all [
  a.scope prov1Source,
  .any [.check "Es geht weder um eine ungewisse Verbindlichkeit noch um einen drohenden Verlust" (!a.core),
        .deny (.fact "Die Verbindlichkeit ist ungewiss oder der Verlust aus dem schwebenden Geschäft droht" a.groundExists [prov1Source]),
        .check "Die Rückstellung ist gebildet" a.formed]]

def Provision.maintenance (a : Provision) : Guard := .all [
  a.scope provMaintSource,
  .any [.check "Es geht weder um Instandhaltung noch um Abraumbeseitigung" (a.kind != .maintenance && a.kind != .overburden),
        .deny (.fact "Die Aufwendungen sind im Geschäftsjahr unterlassen" a.groundExists [provMaintSource]),
        .check "Die Nachholung liegt nicht in der gesetzlichen Frist" (!a.makeupInTime),
        .check "Die Rückstellung ist gebildet" a.formed]]

def Provision.warranty (a : Provision) : Guard := .all [
  a.scope provWarrantySource,
  .any [.check "Es geht nicht um Gewährleistung ohne rechtliche Verpflichtung" (a.kind != .voluntaryWarranty),
        .deny (.fact "Die Gewährleistung wird ohne rechtliche Verpflichtung erbracht" a.groundExists [provWarrantySource]),
        .check "Die Rückstellung ist gebildet" a.formed]]

def Provision.otherPurposes (a : Provision) : Guard := .all [
  a.scope provOtherSource,
  .any [.check "Es ist keine Rückstellung gebildet" (!a.formed),
        .check "Der Zweck ist in Absatz 1 bezeichnet" a.listedPurpose]]

def Provision.release (a : Provision) : Guard := .all [
  a.scope provReleaseSource,
  .any [.check "Es wird nichts aufgelöst" (a.releasedAmount == 0),
        .all [.fact "Der Grund für die Rückstellung ist entfallen" a.reasonCeased [provReleaseSource],
              .check "Aufgelöst wird nicht mehr als der Teil, dessen Grund entfallen ist" (a.releasedAmount ≤ a.ceasedAmount)]]]

def Provision.findings (a : Provision) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "duty" [prov1Source] "Für ungewisse Verbindlichkeiten und drohende Verluste ist eine Rückstellung gebildet" a.duty,
   b "maintenance" [provMaintSource] "Für nachgeholte Instandhaltung und Abraumbeseitigung ist eine Rückstellung gebildet" a.maintenance,
   b "warranty" [provWarrantySource] "Für Kulanzgewährleistungen ist eine Rückstellung gebildet" a.warranty,
   b "other" [provOtherSource] "Die Rückstellung dient einem in Absatz 1 bezeichneten Zweck" a.otherPurposes,
   b "release" [provReleaseSource] "Die Rückstellung wird nur aufgelöst, soweit der Grund entfallen ist" a.release]

/-! ### § 250: Rechnungsabgrenzung -/

structure Deferral extends Ctx where
  balanceDate : Day
  /-- Tag der Ausgabe (aktiv) beziehungsweise der Einnahme (passiv). -/
  cashDate : Day
  periodStart : Day
  periodDefinite : Evidence := .unknown
  deferrable : Nat := 0
  shownActive : Nat := 0
  shownPassive : Nat := 0
  deriving Repr

def Deferral.straddles (a : Deferral) : Bool := notAfter a.cashDate a.balanceDate && compare a.periodStart a.balanceDate == .gt

def Deferral.active (a : Deferral) : Guard := .all [
  a.scope activeDeferralSource,
  .any [.check "Die Ausgabe liegt nicht vor dem Stichtag oder betrifft keine Zeit danach" (!a.straddles),
        .deny (.fact "Der Aufwand betrifft eine bestimmte Zeit nach dem Stichtag" a.periodDefinite [activeDeferralSource]),
        .check "Der aktive Rechnungsabgrenzungsposten entspricht dem Aufwand für die Zeit nach dem Stichtag" (a.shownActive == a.deferrable)]]

def Deferral.passive (a : Deferral) : Guard := .all [
  a.scope passiveDeferralSource,
  .any [.check "Die Einnahme liegt nicht vor dem Stichtag oder betrifft keine Zeit danach" (!a.straddles),
        .deny (.fact "Der Ertrag betrifft eine bestimmte Zeit nach dem Stichtag" a.periodDefinite [passiveDeferralSource]),
        .check "Der passive Rechnungsabgrenzungsposten entspricht dem Ertrag für die Zeit nach dem Stichtag" (a.shownPassive == a.deferrable)]]

structure Disagio extends Ctx where
  issueAmount : Nat
  settlementAmount : Nat
  shown : Nat := 0
  termYears : Nat := 1
  elapsedYears : Nat := 0
  deriving Repr

def Disagio.difference (a : Disagio) : Nat := a.settlementAmount - a.issueAmount

def Disagio.allowed (a : Disagio) : Guard := .all [
  a.scope disagioSource,
  .any [.check "Es wird kein Unterschiedsbetrag aktiviert" (a.shown == 0),
        .all [.check "Der Erfüllungsbetrag ist höher als der Ausgabebetrag" (a.issueAmount < a.settlementAmount),
              .check "Aktiviert wird höchstens der Unterschiedsbetrag" (a.shown ≤ a.difference)]]]

/-- Der Restbetrag fällt nicht langsamer als bei gleichmäßiger Verteilung auf die gesamte Laufzeit. -/
def Disagio.writtenOff (a : Disagio) : Guard := .all [
  a.scope disagioWriteoffSource,
  .any [.check "Es wird kein Unterschiedsbetrag aktiviert" (a.shown == 0),
        .all [.check "Die Laufzeit ist bestimmt und nicht überschritten" (0 < a.termYears && a.elapsedYears ≤ a.termYears),
              .check "Der Restbetrag ist planmäßig jährlich getilgt" (a.shown * a.termYears ≤ a.difference * (a.termYears - a.elapsedYears))]]]

def Deferral.findings (a : Deferral) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "active" [activeDeferralSource] "Die Ausgabe vor dem Stichtag ist als aktiver Rechnungsabgrenzungsposten ausgewiesen" a.active,
   b "passive" [passiveDeferralSource] "Die Einnahme vor dem Stichtag ist als passiver Rechnungsabgrenzungsposten ausgewiesen" a.passive]

def Disagio.findings (a : Disagio) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "disagio" [disagioSource] "Der Unterschiedsbetrag darf als Rechnungsabgrenzungsposten aktiviert sein" a.allowed,
   b "writeoff" [disagioWriteoffSource] "Der Unterschiedsbetrag wird planmäßig jährlich getilgt" a.writtenOff]

/-! ### § 251: Haftungsverhältnisse -/

inductive Contingency where
  | billIssued | guarantee | billChequeGuarantee | warrantyContract | securityForOthers | other
  deriving BEq, DecidableEq, Repr

structure Contingent extends Ctx where
  kind : Contingency
  onLiabilitySide : Evidence := .unknown
  notedBelow : Bool := false
  inOneAmount : Bool := false
  singleAmounts : List Nat := []
  notedAmount : Nat := 0
  amount : Nat := 0
  recourse : Nat := 0
  deriving Repr

def Contingent.relevant (a : Contingent) : Bool := a.kind != .other

def Contingent.noted (a : Contingent) : Guard := .all [
  a.scope contingentNoteSource,
  .any [.check "Es liegt kein Haftungsverhältnis dieser Art vor" (!a.relevant),
        .fact "Der Posten steht auf der Passivseite" a.onLiabilitySide [contingentNoteSource],
        .check "Das Haftungsverhältnis ist unter der Bilanz vermerkt" a.notedBelow]]

def Contingent.oneAmount (a : Contingent) : Guard := .all [
  a.scope contingentOneAmountSource,
  .any [.check "Die Haftungsverhältnisse sind nicht in einem Betrag angegeben" (!a.inOneAmount),
        .check "Der eine Betrag entspricht der Summe der Einzelbeträge" (a.notedAmount == a.singleAmounts.sum)]]

def Contingent.recoursed (a : Contingent) : Guard := .all [
  a.scope contingentRecourseSource,
  .any [.check "Es liegt kein Haftungsverhältnis dieser Art vor" (!a.relevant),
        .fact "Der Posten steht auf der Passivseite" a.onLiabilitySide [contingentRecourseSource],
        .check "Keine gleichwertige Rückgriffsforderung steht dem Haftungsverhältnis gegenüber" (a.recourse < a.amount),
        .check "Das Haftungsverhältnis ist trotz gleichwertiger Rückgriffsforderung vermerkt" a.notedBelow]]

def Contingent.findings (a : Contingent) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "noted" [contingentNoteSource] "Das Haftungsverhältnis ist unter der Bilanz vermerkt oder passiviert" a.noted,
   b "one-amount" [contingentOneAmountSource] "Die Angabe in einem Betrag entspricht der Summe der Haftungsverhältnisse" a.oneAmount,
   b "recourse" [contingentRecourseSource] "Das Haftungsverhältnis ist auch bei gleichwertiger Rückgriffsforderung angegeben" a.recoursed]

/-! ### § 252: Allgemeine Bewertungsgrundsätze -/

structure Principles extends Ctx where
  openingValue : Nat := 0
  priorClosingValue : Nat := 0
  goingConcernAssumed : Bool := true
  obstacles : Evidence := .unknown
  individuallyValued : Evidence := .unknown
  valuationDate : Day
  balanceDate : Day
  preparedOn : Day
  prudent : Evidence := .unknown
  riskArose : Day
  riskKnownOn : Day
  riskConsidered : Bool := false
  gainRecognised : Bool := false
  gainRealisedOn : Option Day := none
  economicYear : Nat := 2026
  paymentYear : Nat := 2026
  recognisedYear : Nat := 2026
  sameMethods : Evidence := .unknown
  deviates : Bool := false
  exceptionGround : Evidence := .unknown
  deriving Repr

def Principles.identity (a : Principles) : Guard := .all [
  a.scope identitySource,
  .check "Die Wertansätze der Eröffnungsbilanz stimmen mit der Schlussbilanz des Vorjahrs überein" (a.openingValue == a.priorClosingValue)]

def Principles.goingConcern (a : Principles) : Guard := .all [
  a.scope goingConcernSource,
  .any [.all [.deny (.fact "Tatsächliche oder rechtliche Gegebenheiten stehen der Fortführung entgegen" a.obstacles [goingConcernSource]),
              .check "Es wird von der Fortführung ausgegangen" a.goingConcernAssumed],
        .all [.fact "Tatsächliche oder rechtliche Gegebenheiten stehen der Fortführung entgegen" a.obstacles [goingConcernSource],
              .check "Es wird nicht von der Fortführung ausgegangen" (!a.goingConcernAssumed)]]]

def Principles.single (a : Principles) : Guard := .all [
  a.scope singleSource,
  .fact "Die Vermögensgegenstände und Schulden sind einzeln bewertet" a.individuallyValued [singleSource],
  .check "Bewertet wird zum Abschlussstichtag" (sameDay a.valuationDate a.balanceDate)]

/-- Ein am Stichtag entstandenes Risiko, das bis zur Aufstellung bekannt wird. -/
def Principles.riskMustCount (a : Principles) : Bool := notAfter a.riskArose a.balanceDate && notAfter a.riskKnownOn a.preparedOn

def Principles.prudence (a : Principles) : Guard := .all [
  a.scope prudenceSource,
  .fact "Es ist vorsichtig bewertet" a.prudent [prudenceSource],
  .any [.check "Das Risiko ist weder am Stichtag entstanden noch bis zur Aufstellung bekannt" (!a.riskMustCount),
        .check "Das vorhersehbare Risiko ist berücksichtigt" a.riskConsidered]]

def Principles.realisation (a : Principles) : Guard := .all [
  a.scope realisationSource,
  .any [.check "Es ist kein Gewinn berücksichtigt" (!a.gainRecognised),
        .check "Der Gewinn ist am Abschlussstichtag realisiert" (match a.gainRealisedOn with
          | none => false
          | some d => notAfter d a.balanceDate)]]

def Principles.periodAccrual (a : Principles) : Guard := .all [
  a.scope periodSource,
  .check "Aufwand und Ertrag sind dem Geschäftsjahr ihrer wirtschaftlichen Verursachung zugeordnet, nicht dem Zahlungsjahr"
    (a.recognisedYear == a.economicYear)]

def Principles.methods (a : Principles) : Guard := .all [
  a.scope methodsSource,
  .fact "Die Bewertungsmethoden des Vorjahrs sind beibehalten" a.sameMethods [methodsSource]]

def Principles.exception (a : Principles) : Guard := .all [
  a.scope deviationSource,
  .any [.check "Von keinem Grundsatz wird abgewichen" (!a.deviates),
        .fact "Es liegt ein begründeter Ausnahmefall vor" a.exceptionGround [deviationSource]]]

def Principles.findings (a : Principles) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "identity" [identitySource] "Eröffnungsbilanz und Vorjahres-Schlussbilanz stimmen überein" a.identity,
   b "going-concern" [goingConcernSource] "Die Bewertung geht zutreffend von der Fortführung aus oder nicht" a.goingConcern,
   b "single" [singleSource] "Die Bewertung erfolgt einzeln zum Abschlussstichtag" a.single,
   b "prudence" [prudenceSource] "Vorhersehbare Risiken und Verluste sind vorsichtig berücksichtigt" a.prudence,
   b "realisation" [realisationSource] "Gewinne sind nur berücksichtigt, wenn sie am Stichtag realisiert sind" a.realisation,
   b "period" [periodSource] "Aufwendungen und Erträge sind zeitraumgerecht berücksichtigt" a.periodAccrual,
   b "methods" [methodsSource] "Die Bewertungsmethoden sind beibehalten" a.methods,
   b "exception" [deviationSource] "Eine Abweichung von den Grundsätzen ist ein begründeter Ausnahmefall" a.exception]

/-! ### § 253 Absätze 1, 2 und 6: Wertmaßstab, Abzinsung, Unterschiedsbetrag -/

inductive ItemKind where
  | asset | liability | provision | securitiesLinkedPension | offsetAsset
  deriving BEq, DecidableEq, Repr

structure Measurement extends Ctx where
  item : ItemKind
  cost : Nat := 0
  depreciation : Nat := 0
  carrying : Nat := 0
  settlementAmount : Nat := 0
  necessaryAmount : Nat := 0
  fairValue : Nat := 0
  guaranteedMinimum : Nat := 0
  microEntity : Bool := false
  reliefUsed : Bool := false
  fairValueUsed : Bool := false
  deriving Repr

def Measurement.ceiling (a : Measurement) : Int := (a.cost : Int) - a.depreciation

def Measurement.costCeiling (a : Measurement) : Guard := .all [
  a.scope costCeilingSource,
  .any [.check "Es geht nicht um einen Vermögensgegenstand" (a.item != .asset),
        .check "Der Vermögensgegenstand steht höchstens mit den fortgeführten Anschaffungs- oder Herstellungskosten an" ((a.carrying : Int) ≤ a.ceiling)]]

def Measurement.settlement (a : Measurement) : Guard := .all [
  a.scope settlementSource,
  .any [.check "Es geht weder um eine Verbindlichkeit noch um eine Rückstellung" (a.item != .liability && a.item != .provision),
        .check "Die Verbindlichkeit steht zum Erfüllungsbetrag, die Rückstellung zum notwendigen Erfüllungsbetrag"
          (a.carrying == (if a.item == .liability then a.settlementAmount else a.necessaryAmount))]]

def Measurement.securitiesPension (a : Measurement) : Guard := .all [
  a.scope securitiesProvisionSource,
  .any [.check "Es geht nicht um eine wertpapiergebundene Altersversorgungsverpflichtung" (a.item != .securitiesLinkedPension),
        .check "Die Rückstellung steht zum Zeitwert der Wertpapiere, mindestens zum garantierten Betrag"
          (a.carrying == max a.fairValue a.guaranteedMinimum)]]

def Measurement.offsetAsset (a : Measurement) : Guard := .all [
  a.scope offsetFairValueSource,
  .any [.check "Es geht nicht um zu verrechnendes Altersversorgungsvermögen" (a.item != .offsetAsset),
        .check "Das Vermögen steht zum beizulegenden Zeitwert" (a.carrying == a.fairValue),
        .check "Eine Kleinstkapitalgesellschaft hat Erleichterungen in Anspruch genommen" (a.microEntity && a.reliefUsed)]]

def Measurement.micro (a : Measurement) : Guard := .all [
  a.scope microSource,
  .any [.check "Es handelt sich nicht um eine Kleinstkapitalgesellschaft" (!a.microEntity),
        .check "Es wird nicht zum beizulegenden Zeitwert bewertet" (!a.fairValueUsed),
        .check "Es wird keine Erleichterung in Anspruch genommen" (!a.reliefUsed)]]

def Measurement.microRelief (a : Measurement) : Guard := .all [
  a.scope microReliefSource,
  .any [.check "Es geht nicht um verrechnetes Vermögen einer Kleinstkapitalgesellschaft mit Erleichterung"
          (!(a.microEntity && a.reliefUsed && a.item == .offsetAsset)),
        .all [.check "Es wird nicht zum beizulegenden Zeitwert bewertet" (!a.fairValueUsed),
              .check "Das Vermögen steht höchstens mit den fortgeführten Anschaffungs- oder Herstellungskosten an" ((a.carrying : Int) ≤ a.ceiling)]]]

def Measurement.findings (a : Measurement) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "ceiling" [costCeilingSource] "Der Vermögensgegenstand steht höchstens mit den fortgeführten Kosten an" a.costCeiling,
   b "settlement" [settlementSource] "Verbindlichkeiten und Rückstellungen stehen zum Erfüllungsbetrag" a.settlement,
   b "securities" [securitiesProvisionSource] "Die wertpapiergebundene Rückstellung steht zum Zeitwert" a.securitiesPension,
   b "offset-asset" [offsetFairValueSource] "Das zu verrechnende Vermögen steht zum Zeitwert" a.offsetAsset,
   b "micro" [microSource] "Die Kleinstkapitalgesellschaft bewertet nur ohne Erleichterungen zum Zeitwert" a.micro,
   b "micro-relief" [microReliefSource] "Mit Erleichterung gilt Bewertung nach Satz 1" a.microRelief]

inductive DiscountItem where
  | pensionProvision | otherProvision | annuityLiability
  deriving BEq, DecidableEq, Repr

structure Discounting extends Ctx where
  item : DiscountItem
  balanceDate : Day
  dueDate : Day
  discounted : Bool := false
  basisYears : Nat := 7
  flatRate : Bool := false
  assumedTerm : Nat := 15
  comparableLongTerm : Evidence := .unknown
  noCounterPerformance : Evidence := .unknown
  rateApplied : Nat := 0
  publishedRate : Nat := 0
  /-- Ein Tag im Monat, für den die Deutsche Bundesbank den Zinssatz bekannt gibt. -/
  publishedFor : Day
  deriving Repr

def Discounting.longTerm (a : Discounting) : Bool := moreThanOneYear a.balanceDate a.dueDate

def Discounting.mustDiscount (a : Discounting) : Guard := .all [
  a.scope discountSource,
  .any [.check "Es geht um eine Verbindlichkeit aus Rente" (a.item == .annuityLiability),
        .check "Die Restlaufzeit beträgt höchstens ein Jahr" (!a.longTerm),
        .check "Die Rückstellung ist abgezinst" a.discounted]]

def Discounting.basis (a : Discounting) : Guard := .all [
  a.scope discountBasisSource,
  .any [.check "Es wird nicht nach Satz 1 abgezinst" (!a.discounted || a.flatRate || a.item == .annuityLiability),
        .check "Der Durchschnitt umfasst zehn Jahre bei Altersversorgung und sieben Jahre bei sonstigen Rückstellungen"
          (a.basisYears == (if a.item == .pensionProvision then 10 else 7))]]

def Discounting.flat (a : Discounting) : Guard := .all [
  a.scope flatRateSource,
  .any [.check "Es wird nicht pauschal abgezinst" (!a.flatRate),
        .all [.any [.check "Es geht um eine Altersversorgungsverpflichtung" (a.item == .pensionProvision),
                    .fact "Es geht um eine vergleichbare langfristig fällige Verpflichtung" a.comparableLongTerm [flatRateSource]],
              .check "Es wird eine Restlaufzeit von 15 Jahren angenommen" (a.assumedTerm == 15)]]]

def Discounting.annuity (a : Discounting) : Guard := .all [
  a.scope annuitySource,
  .any [.check "Es geht nicht um eine Verbindlichkeit aus einer Rentenverpflichtung" (a.item != .annuityLiability),
        .deny (.fact "Eine Gegenleistung ist nicht mehr zu erwarten" a.noCounterPerformance [annuitySource]),
        .check "Die Restlaufzeit beträgt höchstens ein Jahr" (!a.longTerm),
        .check "Die Verbindlichkeit ist abgezinst" a.discounted]]

def Discounting.rate (a : Discounting) : Guard := .all [
  a.scope bundesbankRateSource,
  .any [.check "Es wird nicht abgezinst" (!a.discounted),
        .all [.check "Angewandt wird der von der Deutschen Bundesbank bekannt gegebene Zinssatz" (a.rateApplied == a.publishedRate),
              .check "Der Zinssatz ist der des Monats des Abschlussstichtags"
                (a.publishedFor.year == a.balanceDate.year && a.publishedFor.month.val == a.balanceDate.month.val)]]]

def Discounting.findings (a : Discounting) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "discount" [discountSource] "Die Rückstellung mit Restlaufzeit über einem Jahr ist abgezinst" a.mustDiscount,
   b "basis" [discountBasisSource] "Der Zinssatz ist der Durchschnitt der vergangenen zehn beziehungsweise sieben Geschäftsjahre" a.basis,
   b "flat" [flatRateSource] "Die pauschale Abzinsung mit 15 Jahren ist zulässig" a.flat,
   b "annuity" [annuitySource] "Die Rentenverbindlichkeit ist entsprechend abgezinst" a.annuity,
   b "rate" [bundesbankRateSource] "Der angewandte Zinssatz ist der monatlich bekannt gegebene der Bundesbank" a.rate]

inductive Place where
  | notes | belowBalance | omitted
  deriving BEq, DecidableEq, Repr

structure PensionGap extends Ctx where
  /-- Rückstellung bei zehnjährigem und bei siebenjährigem Durchschnittszinssatz. -/
  provisionTenYear : Int := 0
  provisionSevenYear : Int := 0
  shownGap : Nat := 0
  distribution : Nat := 0
  freeReservesAfter : Nat := 0
  profitCarryAfter : Nat := 0
  lossCarryAfter : Nat := 0
  shownIn : Place := .omitted
  deriving Repr

def PensionGap.gap (a : PensionGap) : Nat := (a.provisionTenYear - a.provisionSevenYear).natAbs

def PensionGap.determined (a : PensionGap) : Guard := .all [
  a.scope pensionGapSource,
  .check "Der Unterschiedsbetrag ist ermittelt" (a.shownGap == a.gap)]

def PensionGap.payout (a : PensionGap) : Guard := .all [
  a.scope distributionSource,
  .any [.check "Es wird kein Gewinn ausgeschüttet" (a.distribution == 0),
        .check "Rücklagen und Gewinnvortrag abzüglich Verlustvortrag decken nach der Ausschüttung den Unterschiedsbetrag"
          ((a.freeReservesAfter : Int) + a.profitCarryAfter - a.lossCarryAfter ≥ a.gap)]]

def PensionGap.disclosed (a : PensionGap) : Guard := .all [
  a.scope gapDisclosureSource,
  .check "Der Unterschiedsbetrag ist im Anhang oder unter der Bilanz dargestellt" (a.shownIn != .omitted)]

def PensionGap.findings (a : PensionGap) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "gap" [pensionGapSource] "Der Unterschiedsbetrag der Zinssätze ist jedes Jahr ermittelt" a.determined,
   b "payout" [distributionSource] "Die Ausschüttung ist durch Rücklagen in Höhe des Unterschiedsbetrags gedeckt" a.payout,
   b "disclosure" [gapDisclosureSource] "Der Unterschiedsbetrag ist im Anhang oder unter der Bilanz dargestellt" a.disclosed]

/-! ### § 253 Absätze 3 bis 5: Abschreibungen -/

inductive AssetClass where
  | tangibleFixed | selfCreatedIntangible | acquiredGoodwill | financialFixed | current
  deriving BEq, DecidableEq, Repr

structure Writedown extends Ctx where
  assetClass : AssetClass
  limitedUse : Bool := true
  cost : Nat := 0
  plan : List Nat := []
  usefulLife : Nat := 0
  lifeReliable : Evidence := .unknown
  planned : Bool := false
  permanentImpairment : Evidence := .unknown
  carrying : Nat := 0
  attributableValue : Nat := 0
  nonPermanentWritedown : Bool := false
  marketPrice : Option Nat := none
  previouslyWrittenDown : Bool := false
  continuedCost : Nat := 0
  reasonsPersist : Evidence := .unknown
  lowerValue : Nat := 0
  deriving Repr

def Writedown.fixed (a : Writedown) : Bool := a.assetClass != .current

def Writedown.scheduled (a : Writedown) : Guard := .all [
  a.scope plannedSource,
  .any [.check "Es geht nicht um Anlagevermögen mit zeitlich begrenzter Nutzung" (!(a.fixed && a.limitedUse)),
        .check "Es wird planmäßig abgeschrieben" a.planned]]

def Writedown.planSpread (a : Writedown) : Guard := .all [
  a.scope planSource,
  .any [.check "Es wird nicht planmäßig abgeschrieben" (!a.planned),
        .all [.check "Der Plan verteilt auf die Geschäftsjahre der voraussichtlichen Nutzung" (a.plan.length == a.usefulLife),
              .check "Der Plan verteilt die gesamten Kosten" (a.plan.sum == a.cost)]]]

def Writedown.tenYears (a : Writedown) (cls : AssetClass) (source : String) : Guard := .all [
  a.scope source,
  .any [.check "Es geht um einen anderen Vermögensgegenstand" (a.assetClass != cls),
        .fact "Die Nutzungsdauer ist verlässlich schätzbar" a.lifeReliable [source],
        .all [.check "Es wird über zehn Jahre abgeschrieben" (a.plan.length == 10),
              .check "Der Plan verteilt die gesamten Herstellungs- beziehungsweise Anschaffungskosten" (a.plan.sum == a.cost)]]]

def Writedown.tenSelf (a : Writedown) : Guard := a.tenYears .selfCreatedIntangible tenYearSelfSource
def Writedown.tenGoodwill (a : Writedown) : Guard := a.tenYears .acquiredGoodwill tenYearGoodwillSource

def Writedown.permanent (a : Writedown) : Guard := .all [
  a.scope permanentSource,
  .any [.check "Es geht nicht um Anlagevermögen" (!a.fixed),
        .deny (.fact "Die Wertminderung ist voraussichtlich dauernd" a.permanentImpairment [permanentSource]),
        .check "Der Gegenstand steht höchstens mit dem beizulegenden Wert an" (a.carrying ≤ a.attributableValue)]]

def Writedown.financialPermitted (a : Writedown) : Guard := .all [
  a.scope financialSource,
  .any [.check "Es wird nicht wegen nicht dauernder Wertminderung abgeschrieben" (!a.nonPermanentWritedown),
        .check "Es handelt sich um Finanzanlagen" (a.assetClass == .financialFixed)]]

def Writedown.market (a : Writedown) : Guard := .all [
  a.scope marketPriceSource,
  .any [.check "Es geht nicht um Umlaufvermögen mit Börsen- oder Marktpreis" (a.assetClass != .current || a.marketPrice.isNone),
        .check "Der Gegenstand steht höchstens mit dem niedrigeren von Kosten und Marktpreis an"
          (match a.marketPrice with
           | none => true
           | some m => a.carrying ≤ min a.cost m)]]

def Writedown.attributable (a : Writedown) : Guard := .all [
  a.scope attributableSource,
  .any [.check "Es geht nicht um Umlaufvermögen ohne Börsen- oder Marktpreis" (a.assetClass != .current || a.marketPrice.isSome),
        .check "Der Gegenstand steht höchstens mit dem niedrigeren von Kosten und beizulegendem Wert an"
          (a.carrying ≤ min a.cost a.attributableValue)]]

def Writedown.writeUp (a : Writedown) : Guard := .all [
  a.scope writeUpSource,
  .any [.check "Es liegt keine frühere außerplanmäßige Abschreibung vor" (!a.previouslyWrittenDown),
        .check "Es geht um einen entgeltlich erworbenen Geschäfts- oder Firmenwert" (a.assetClass == .acquiredGoodwill),
        .fact "Die Gründe für den niedrigeren Wertansatz bestehen fort" a.reasonsPersist [writeUpSource],
        .check "Der Gegenstand ist auf den höheren zulässigen Wert zugeschrieben" (a.carrying == min a.continuedCost a.attributableValue)]]

def Writedown.goodwillUp (a : Writedown) : Guard := .all [
  a.scope goodwillUpSource,
  .any [.check "Es geht nicht um einen Geschäfts- oder Firmenwert" (a.assetClass != .acquiredGoodwill),
        .check "Der niedrigere Wertansatz ist beibehalten" (a.carrying ≤ a.lowerValue)]]

def Writedown.findings (a : Writedown) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "planned" [plannedSource] "Bei begrenzter Nutzung wird planmäßig abgeschrieben" a.scheduled,
   b "plan" [planSource] "Der Plan verteilt die Kosten auf die Nutzungsjahre" a.planSpread,
   b "ten-self" [tenYearSelfSource] "Selbst geschaffene immaterielle Gegenstände mit nicht schätzbarer Nutzungsdauer werden über zehn Jahre abgeschrieben" a.tenSelf,
   b "ten-goodwill" [tenYearGoodwillSource] "Der erworbene Geschäftswert mit nicht schätzbarer Nutzungsdauer wird über zehn Jahre abgeschrieben" a.tenGoodwill,
   b "permanent" [permanentSource] "Bei dauernder Wertminderung ist außerplanmäßig abgeschrieben" a.permanent,
   b "financial" [financialSource] "Abschreibung ohne dauernde Wertminderung nur bei Finanzanlagen" a.financialPermitted,
   b "market" [marketPriceSource] "Das Umlaufvermögen steht höchstens zum Markt- oder Börsenpreis an" a.market,
   b "attributable" [attributableSource] "Das Umlaufvermögen steht höchstens zum beizulegenden Wert an" a.attributable,
   b "write-up" [writeUpSource] "Ein niedrigerer Wertansatz ist nach Wegfall der Gründe nicht beibehalten" a.writeUp,
   b "goodwill-up" [goodwillUpSource] "Der niedrigere Wertansatz des Geschäftswerts bleibt bestehen" a.goodwillUp]

/-! ### § 254: Bewertungseinheiten -/

inductive Instrument where
  | financialInstrument | commodityForward | plainGoods
  deriving BEq, DecidableEq, Repr

def Instrument.qualifies : Instrument → Bool
  | .financialInstrument => true
  | .commodityForward => true
  | .plainGoods => false

structure Hedge extends Ctx where
  formed : Bool := false
  instrument : Instrument := .financialInstrument
  comparableRisk : Evidence := .unknown
  offsetting : Evidence := .unknown
  itemChange : Int := 0
  instrumentChange : Int := 0
  recognisedLoss : Nat := 0
  exemptionUntil : Day
  offsetUntil : Day
  deriving Repr

/-- Nur der sich nicht ausgleichende Verlust bleibt zu berücksichtigen. -/
def Hedge.openLoss (a : Hedge) : Int := max 0 (-(a.itemChange + a.instrumentChange))

def Hedge.effect (a : Hedge) (source : String) : Guard := .all [
  a.scope source,
  .any [.check "Es besteht keine Bewertungseinheit" (!a.formed),
        .all [.check "Das Sicherungsmittel ist ein Finanzinstrument oder Warentermingeschäft" a.instrument.qualifies,
              .fact "Die Risiken sind vergleichbar" a.comparableRisk [source],
              .fact "Die gegenläufigen Wertänderungen gleichen sich aus" a.offsetting [source],
              .check "Zu berücksichtigen ist nur der sich nicht ausgleichende Verlust" ((a.recognisedLoss : Int) == a.openLoss),
              .check "Die Ausnahme gilt nur für den Zeitraum des Ausgleichs" (notAfter a.exemptionUntil a.offsetUntil)]]]

def Hedge.valuationUnit (a : Hedge) : Guard := a.effect hedgeSource

def Hedge.forward (a : Hedge) : Guard := .all [
  a.scope hedgeForwardSource,
  .any [.check "Es geht nicht um ein Termingeschäft über Waren" (a.instrument != .commodityForward),
        .all [.check "Das Termingeschäft gilt als Finanzinstrument" a.instrument.qualifies,
              a.effect hedgeForwardSource]]]

def Hedge.findings (a : Hedge) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "unit" [hedgeSource] "Die Bewertungseinheit setzt die Bewertungsregeln im Umfang des Ausgleichs außer Kraft" a.valuationUnit,
   b "forward" [hedgeForwardSource] "Ein Warentermingeschäft ist ein Finanzinstrument der Bewertungseinheit" a.forward]

/-! ### § 255: Bewertungsmaßstäbe -/

structure Acquisition extends Ctx where
  purchase : Nat := 0
  readiness : Nat := 0
  ancillary : Nat := 0
  subsequent : Nat := 0
  reductions : Nat := 0
  recorded : Nat := 0
  attributable : Evidence := .unknown
  reductionsAttributable : Evidence := .unknown
  deriving Repr

def Acquisition.gross (a : Acquisition) : Nat := a.purchase + a.readiness + a.ancillary + a.subsequent

def Acquisition.cost (a : Acquisition) : Guard := .all [
  a.scope acquisitionSource,
  .fact "Die Aufwendungen sind dem Vermögensgegenstand einzeln zuzuordnen" a.attributable [acquisitionSource],
  .check "Kaufpreis und Aufwendungen für die Betriebsbereitschaft sind enthalten" (a.recorded + a.reductions ≥ a.purchase + a.readiness)]

def Acquisition.ancillaryCosts (a : Acquisition) : Guard := .all [
  a.scope acquisitionAncillarySource,
  .check "Nebenkosten und nachträgliche Anschaffungskosten sind enthalten" (a.recorded + a.reductions ≥ a.gross)]

def Acquisition.reduced (a : Acquisition) : Guard := .all [
  a.scope acquisitionReductionSource,
  .any [.check "Es gibt keine Anschaffungspreisminderung" (a.reductions == 0),
        .all [.fact "Die Minderung ist dem Vermögensgegenstand einzeln zuzuordnen" a.reductionsAttributable [acquisitionReductionSource],
              .check "Die Anschaffungskosten sind um die Minderung gekürzt" ((a.recorded : Int) == (a.gross : Int) - a.reductions)]]]

def Acquisition.findings (a : Acquisition) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "cost" [acquisitionSource] "Die Anschaffungskosten umfassen den Erwerb und die Betriebsbereitschaft" a.cost,
   b "ancillary" [acquisitionAncillarySource] "Nebenkosten und nachträgliche Anschaffungskosten gehören dazu" a.ancillaryCosts,
   b "reduction" [acquisitionReductionSource] "Anschaffungspreisminderungen sind abgesetzt" a.reduced]

structure Production extends Ctx where
  consumption : Evidence := .unknown
  material : Nat := 0
  labour : Nat := 0
  special : Nat := 0
  materialOverhead : Nat := 0
  productionOverhead : Nat := 0
  assetConsumption : Nat := 0
  administration : Nat := 0
  social : Nat := 0
  voluntary : Nat := 0
  pension : Nat := 0
  included : Nat := 0
  researchIncluded : Nat := 0
  distributionIncluded : Nat := 0
  interestIncluded : Nat := 0
  interestOption : Bool := false
  interestInProduction : Nat := 0
  financedProduction : Evidence := .unknown
  selfCreatedIntangible : Bool := false
  developmentCosts : Nat := 0
  recordedIntangible : Nat := 0
  classifiedDevelopment : Bool := false
  applicationOfKnowledge : Evidence := .unknown
  classifiedResearch : Bool := false
  independentSearch : Evidence := .unknown
  inseparable : Evidence := .unknown
  capitalised : Bool := false
  deriving Repr

def Production.required (a : Production) : Nat :=
  a.material + a.labour + a.special + a.materialOverhead + a.productionOverhead + a.assetConsumption

def Production.optional (a : Production) : Nat := a.administration + a.social + a.voluntary + a.pension

/-- Die Herstellungskosten ohne Fremdkapitalzinsen. -/
def Production.withoutInterest (a : Production) : Int := (a.included : Int) - a.interestIncluded

def Production.basic (a : Production) : Guard := .all [
  a.scope productionSource,
  .fact "Die Aufwendungen entstehen durch Verbrauch von Gütern und Inanspruchnahme von Diensten für Herstellung, Erweiterung oder wesentliche Verbesserung"
    a.consumption [productionSource]]

def Production.mandatory (a : Production) : Guard := .all [
  a.scope productionMandatorySource,
  .check "Material-, Fertigungs- und Sonderkosten sowie angemessene Gemeinkosten und Werteverzehr sind enthalten"
    (a.withoutInterest ≥ a.required)]

def Production.optionalCosts (a : Production) : Guard := .all [
  a.scope productionOptionalSource,
  .check "Über die Pflichtbestandteile hinaus sind höchstens Verwaltungs-, Sozial- und Altersversorgungskosten einbezogen"
    (a.withoutInterest ≤ (a.required : Int) + a.optional)]

def Production.excluded (a : Production) : Guard := .all [
  a.scope productionExcludedSource,
  .check "Forschungskosten sind nicht einbezogen" (a.researchIncluded == 0),
  .check "Vertriebskosten sind nicht einbezogen" (a.distributionIncluded == 0)]

def Production.interestBan (a : Production) : Guard := .all [
  a.scope interestSource,
  .any [.check "Es sind keine Fremdkapitalzinsen einbezogen" (a.interestIncluded == 0),
        .check "Das Wahlrecht für Zinsen während der Herstellung ist ausgeübt" a.interestOption]]

def Production.interestPermitted (a : Production) : Guard := .all [
  a.scope interestOptionSource,
  .any [.check "Das Wahlrecht für Zinsen ist nicht ausgeübt" (!a.interestOption),
        .all [.fact "Das Fremdkapital dient der Finanzierung der Herstellung" a.financedProduction [interestOptionSource],
              .check "Einbezogen sind nur Zinsen auf den Zeitraum der Herstellung" (a.interestIncluded ≤ a.interestInProduction)]]]

def Production.developmentCost (a : Production) : Guard := .all [
  a.scope developmentCostSource,
  .any [.check "Es geht nicht um einen selbst geschaffenen immateriellen Vermögensgegenstand" (!a.selfCreatedIntangible),
        .check "Die Herstellungskosten sind die Entwicklungsaufwendungen" (a.recordedIntangible == a.developmentCosts)]]

def Production.development (a : Production) : Guard := .all [
  a.scope developmentSource,
  .any [.check "Der Aufwand ist nicht als Entwicklung behandelt" (!a.classifiedDevelopment),
        .fact "Forschungsergebnisse oder anderes Wissen werden für Neu- oder Weiterentwicklung angewendet" a.applicationOfKnowledge [developmentSource]]]

def Production.research (a : Production) : Guard := .all [
  a.scope researchSource,
  .any [.check "Der Aufwand ist nicht als Forschung behandelt" (!a.classifiedResearch),
        .fact "Es handelt sich um eigenständige und planmäßige Suche nach neuen Erkenntnissen" a.independentSearch [researchSource]]]

def Production.separable (a : Production) : Guard := .all [
  a.scope inseparableSource,
  .any [.deny (.fact "Forschung und Entwicklung lassen sich nicht verlässlich unterscheiden" a.inseparable [inseparableSource]),
        .check "Der Aufwand ist nicht aktiviert" (!a.capitalised)]]

def Production.findings (a : Production) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "basic" [productionSource] "Herstellungskosten sind Aufwendungen aus Verbrauch von Gütern und Diensten" a.basic,
   b "mandatory" [productionMandatorySource] "Material-, Fertigungs-, Sonderkosten und angemessene Gemeinkosten sind einbezogen" a.mandatory,
   b "optional" [productionOptionalSource] "Verwaltungs- und Sozialkosten sind höchstens als Wahlbestandteil einbezogen" a.optionalCosts,
   b "excluded" [productionExcludedSource] "Forschungs- und Vertriebskosten sind nicht einbezogen" a.excluded,
   b "development-cost" [developmentCostSource] "Die Herstellungskosten sind die Entwicklungsaufwendungen" a.developmentCost,
   b "development" [developmentSource] "Der Entwicklungsaufwand ist Anwendung von Wissen für Neu- oder Weiterentwicklung" a.development,
   b "research" [researchSource] "Der Forschungsaufwand ist eigenständige planmäßige Suche" a.research,
   b "inseparable" [inseparableSource] "Bei nicht verlässlicher Unterscheidung ist nichts aktiviert" a.separable,
   b "interest-ban" [interestSource] "Fremdkapitalzinsen gehören grundsätzlich nicht zu den Herstellungskosten" a.interestBan,
   b "interest-option" [interestOptionSource] "Zinsen auf den Herstellungszeitraum dürfen einbezogen sein" a.interestPermitted]

structure FairValue extends Ctx where
  activeMarket : Evidence := .unknown
  marketPrice : Nat := 0
  methodValue : Option Nat := none
  fairValue : Nat := 0
  determinable : Evidence := .unknown
  lastFairValue : Option Nat := none
  continuedCost : Nat := 0
  costBasis : Nat := 0
  deriving Repr

def FairValue.market (a : FairValue) : Guard := .all [
  a.scope fairMarketSource,
  .any [.deny (.fact "Es besteht ein aktiver Markt" a.activeMarket [fairMarketSource]),
        .check "Der beizulegende Zeitwert entspricht dem Marktpreis" (a.fairValue == a.marketPrice)]]

def FairValue.method (a : FairValue) : Guard := .all [
  a.scope fairMethodSource,
  .any [.fact "Es besteht ein aktiver Markt" a.activeMarket [fairMethodSource],
        .check "Der Zeitwert ist mit einer allgemein anerkannten Bewertungsmethode bestimmt" (a.methodValue == some a.fairValue)]]

def FairValue.fallback (a : FairValue) : Guard := .all [
  a.scope fairFallbackSource,
  .any [.fact "Ein beizulegender Zeitwert ist ermittelbar" a.determinable [fairFallbackSource],
        .check "Ein zuletzt ermittelter Zeitwert ist vorhanden" a.lastFairValue.isSome,
        .check "Die Anschaffungs- oder Herstellungskosten sind fortgeführt" (a.costBasis == a.continuedCost)]]

def FairValue.deemed (a : FairValue) : Guard := .all [
  a.scope fairDeemedSource,
  .any [.fact "Ein beizulegender Zeitwert ist ermittelbar" a.determinable [fairDeemedSource],
        .check "Es ist kein Zeitwert zuletzt ermittelt" a.lastFairValue.isNone,
        .check "Der zuletzt ermittelte Zeitwert gilt als Anschaffungs- oder Herstellungskosten" (a.lastFairValue == some a.costBasis)]]

def FairValue.findings (a : FairValue) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "market" [fairMarketSource] "Der beizulegende Zeitwert entspricht dem Marktpreis" a.market,
   b "method" [fairMethodSource] "Ohne aktiven Markt gilt eine allgemein anerkannte Bewertungsmethode" a.method,
   b "fallback" [fairFallbackSource] "Ohne Zeitwert sind die Kosten fortgeführt" a.fallback,
   b "deemed" [fairDeemedSource] "Der zuletzt ermittelte Zeitwert gilt als Anschaffungs- oder Herstellungskosten" a.deemed]

/-! ### §§ 256, 256a: Verbrauchsfolge, Festwert, Gruppenbewertung, Währung -/

inductive Flow where
  | fifo | lifo | weightedAverage
  deriving BEq, DecidableEq, Repr

/-- Die Reste der Zugänge (Menge, Einzelpreis) nach Verbrauch der vordersten Menge. -/
def consume : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (q, p) :: rest, n => if q ≤ n then consume rest (n - q) else (q - n, p) :: rest

def stockValue (layers : List (Nat × Nat)) : Nat := layers.foldl (fun s l => s + l.1 * l.2) 0

/-- Bestandswert nach Verbrauchsfolge: zuerst Angeschaffte zuerst oder zuletzt Angeschaffte zuerst verbraucht. -/
def valueByFlow (flow : Flow) (purchases : List (Nat × Nat)) (used : Nat) : Nat :=
  match flow with
  | .fifo => stockValue (consume purchases used)
  | .lifo => stockValue (consume purchases.reverse used)
  | .weightedAverage => 0

inductive FixedKind where
  | tangibleFixed | supplies | other
  deriving BEq, DecidableEq, Repr

structure Simplification extends Ctx where
  flow : Flow := .weightedAverage
  purchases : List (Nat × Nat) := []
  used : Nat := 0
  recordedStock : Nat := 0
  inventoryStock : Bool := true
  gob : Evidence := .unknown
  similar : Evidence := .unknown
  fixedValueUsed : Bool := false
  fixedKind : FixedKind := .other
  regularlyReplaced : Evidence := .unknown
  minorImportance : Evidence := .unknown
  stableStock : Evidence := .unknown
  grouped : Bool := false
  groupQuantity : Nat := 0
  groupCost : Nat := 0
  unitValue : Nat := 0
  deriving Repr

def Simplification.fifoLifo (a : Simplification) : Guard := .all [
  a.scope fifoLifoSource,
  .any [.check "Es wird weder die Fifo- noch die Lifo-Folge unterstellt" (a.flow == .weightedAverage),
        .all [.fact "Die Verbrauchsfolge entspricht den Grundsätzen ordnungsmäßiger Buchführung" a.gob [fifoLifoSource],
              .fact "Die Vermögensgegenstände sind gleichartig" a.similar [fifoLifoSource],
              .check "Es geht um Vorratsvermögen" a.inventoryStock,
              .check "Der Wertansatz entspricht der unterstellten Verbrauchsfolge" (a.recordedStock == valueByFlow a.flow a.purchases a.used)]]]

def Simplification.fixedValue (a : Simplification) : Guard := .all [
  a.scope fixedValueSource,
  .any [.check "Es wird kein Festwert angesetzt" (!a.fixedValueUsed),
        .all [.check "Sachanlagevermögen oder Roh-, Hilfs- und Betriebsstoffe" (a.fixedKind != .other),
              .fact "Die Gegenstände werden regelmäßig ersetzt" a.regularlyReplaced [fixedValueSource],
              .fact "Ihr Gesamtwert ist von nachrangiger Bedeutung" a.minorImportance [fixedValueSource],
              .fact "Der Bestand verändert sich nur gering" a.stableStock [fixedValueSource]]]]

def Simplification.groupValue (a : Simplification) : Guard := .all [
  a.scope groupValueSource,
  .any [.check "Es wird keine Gruppenbewertung angewendet" (!a.grouped),
        .all [.fact "Die Gegenstände sind gleichartig oder annähernd gleichwertig" a.similar [groupValueSource],
              .check "Die Gruppe hat einen Bestand" (0 < a.groupQuantity),
              .check "Angesetzt ist der gewogene Durchschnittswert" (a.unitValue == a.groupCost / a.groupQuantity)]]]

def Simplification.findings (a : Simplification) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "flow" [fifoLifoSource] "Die Verbrauchsfolge ist nach Fifo oder Lifo zulässig bewertet" a.fifoLifo,
   b "fixed" [fixedValueSource] "Der Festwert ist im Jahresabschluss zulässig" a.fixedValue,
   b "group" [groupValueSource] "Die Gruppenbewertung ist im Jahresabschluss zulässig" a.groupValue]

inductive RateKind where
  | midSpot | other
  deriving BEq, DecidableEq, Repr

structure Currency extends Ctx where
  asset : Bool := true
  foreignAmount : Nat := 0
  /-- Euro je Fremdwährungseinheit mal 1 000 000. -/
  rateMicro : Nat := 0
  rateKind : RateKind := .midSpot
  rateDate : Day
  balanceDate : Day
  dueDate : Day
  historicCost : Nat := 0
  recorded : Nat := 0
  deriving Repr

def Currency.converted (a : Currency) : Nat := a.foreignAmount * a.rateMicro / 1000000

def Currency.translation (a : Currency) : Guard := .all [
  a.scope rateSource,
  .check "Umgerechnet wird zum Devisenkassamittelkurs" (a.rateKind == .midSpot),
  .check "Der Kurs ist der des Abschlussstichtags" (sameDay a.rateDate a.balanceDate),
  .check "Der Euro-Wert entspricht dem umgerechneten Betrag" (a.recorded == a.converted)]

def Currency.shortTerm (a : Currency) : Guard := .all [
  a.scope shortTermSource,
  .any [.check "Der Euro-Wert überschreitet die Anschaffungskosten nicht, beziehungsweise unterschreitet den Erfüllungsbetrag nicht"
          (if a.asset then a.recorded ≤ a.historicCost else a.historicCost ≤ a.recorded),
        .check "Die Restlaufzeit beträgt höchstens ein Jahr" (!moreThanOneYear a.balanceDate a.dueDate)]]

def Currency.findings (a : Currency) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "rate" [rateSource] "Fremdwährungsposten sind zum Devisenkassamittelkurs am Stichtag umgerechnet" a.translation,
   b "short" [shortTermSource] "Über die Anschaffungskosten hinaus wird nur bei Restlaufzeit bis zu einem Jahr umgerechnet" a.shortTerm]

/-! ### § 257: Aufbewahrung -/

inductive DocKind where
  | books | inventory | openingBalance | annualAccounts | individualAccounts | managementReport
  | groupAccounts | groupReport | organisational | receivedLetter | sentLetterCopy | voucher | other
  deriving BEq, DecidableEq, Repr

inductive Institution where
  | none | creditInstitution | insurer | securitiesFirm
  deriving BEq, DecidableEq, Repr

/-- Der Schluss des Kalenderjahrs, in dem das Ereignis eintritt. -/
def yearEnd (d : Day) : Day := Std.Time.PlainDate.ofYearMonthDayClip d.year 12 31

/-- Ende der Aufbewahrungsfrist: Schluss des Kalenderjahrs des Ereignisses zuzüglich der Jahre. -/
def retentionEnd (d : Day) (years : Nat) : Day := (yearEnd d).addYearsClip (.ofNat years)

def DocKind.nr1 (k : DocKind) : Bool :=
  k == .books || k == .inventory || k == .openingBalance || k == .annualAccounts || k == .individualAccounts ||
  k == .managementReport || k == .groupAccounts || k == .groupReport || k == .organisational

def DocKind.letter (k : DocKind) : Bool := k == .receivedLetter || k == .sentLetterCopy

def DocKind.statement (k : DocKind) : Bool :=
  k == .openingBalance || k == .annualAccounts || k == .individualAccounts || k == .groupAccounts

structure Retention extends Ctx where
  kind : DocKind
  institution : Institution := .none
  orderly : Evidence := .unknown
  concernsTransaction : Evidence := .unknown
  reproductionOnly : Bool := false
  gob : Evidence := .unknown
  visualMatch : Evidence := .unknown
  contentMatch : Evidence := .unknown
  availableReadable : Evidence := .unknown
  printedInsteadOfCarrier : Bool := false
  madeOnCarrier : Evidence := .unknown
  trigger : Day
  countedFrom : Day
  keptUntil : Day
  deriving Repr

def Retention.years (a : Retention) : Nat :=
  if a.kind.nr1 then 10
  else if a.kind == .voucher then (if a.institution == .none then 8 else 10)
  else 6

def Retention.enough (a : Retention) : Bool := notAfter (retentionEnd a.trigger a.years) a.keptUntil

def Retention.keep (a : Retention) (source : String) (applies relief : Bool) : Guard := .all [
  a.base source,
  .any ([.check "Die Unterlage gehört nicht zu dieser Gruppe" (!applies)] ++
        (if relief then [.fact "Der Einzelkaufmann ist nach § 241a von den Büchern befreit" a.relieved [source]] else []) ++
        [.fact "Die Unterlage ist geordnet aufbewahrt" a.orderly [source]])]

def Retention.books (a : Retention) : Guard := a.keep retainBooksSource a.kind.nr1 true
def Retention.vouchers (a : Retention) : Guard := a.keep retainVouchersSource (a.kind == .voucher) true

def Retention.letters (a : Retention) (source : String) (k : DocKind) : Guard := .all [
  a.base source,
  .any [.check "Die Unterlage ist kein Brief dieser Art" (a.kind != k),
        .deny (.fact "Das Schriftstück betrifft ein Handelsgeschäft" a.concernsTransaction [source]),
        .fact "Die Unterlage ist geordnet aufbewahrt" a.orderly [source]]]

def Retention.commercialLetter (a : Retention) : Guard := .all [
  a.base commercialLetterSource,
  .check "Es geht um ein Schriftstück im Geschäftsverkehr" a.kind.letter,
  .fact "Das Schriftstück betrifft ein Handelsgeschäft" a.concernsTransaction [commercialLetterSource]]

def Retention.received (a : Retention) : Guard := a.letters retainReceivedSource .receivedLetter
def Retention.sent (a : Retention) : Guard := a.letters retainSentSource .sentLetterCopy

def Retention.statementsNotOnlyReproduced (a : Retention) : Guard := .all [
  a.base reproductionStatementsSource,
  .any [.check "Die Unterlage wird im Original aufbewahrt" (!a.reproductionOnly),
        .check "Es geht nicht um Eröffnungsbilanzen oder Abschlüsse" (!a.kind.statement)]]

def Retention.reproductionGob (a : Retention) : Guard := .all [
  a.base reproductionGobSource,
  .any [.check "Die Unterlage wird im Original aufbewahrt" (!a.reproductionOnly),
        .fact "Die Wiedergabe entspricht den Grundsätzen ordnungsmäßiger Buchführung" a.gob [reproductionGobSource]]]

def Retention.reproductionMatches (a : Retention) : Guard := .all [
  a.base reproductionMatchSource,
  .any [.check "Die Unterlage wird im Original aufbewahrt" (!a.reproductionOnly),
        .fact "Die Wiedergabe stimmt mit dem Original überein (bildlich bei Briefen und Belegen, sonst inhaltlich)"
          (if a.kind == .receivedLetter || a.kind == .voucher then a.visualMatch else a.contentMatch) [reproductionMatchSource]]]

def Retention.reproductionAvailable (a : Retention) : Guard := .all [
  a.base reproductionAvailableSource,
  .any [.check "Die Unterlage wird im Original aufbewahrt" (!a.reproductionOnly),
        .fact "Die Wiedergabe ist während der Frist verfügbar und lesbar zu machen" a.availableReadable [reproductionAvailableSource]]]

def Retention.printout (a : Retention) : Guard := .all [
  a.base printoutSource,
  .any [.check "Es wird nicht ausgedruckt statt der Datenträger aufbewahrt" (!a.printedInsteadOfCarrier),
        .fact "Die Unterlagen sind auf Grund des § 239 Absatz 4 Satz 1 auf Datenträgern hergestellt" a.madeOnCarrier [printoutSource]]]

def Retention.period (a : Retention) (source : String) (applies : Bool) (n : Nat) : Guard := .all [
  a.base source,
  .any [.check "Die Unterlage gehört nicht zu dieser Gruppe" (!applies),
        .check "Die Unterlage wird bis zum Ende der Frist aufbewahrt" (notAfter (retentionEnd a.trigger n) a.keptUntil)]]

def Retention.tenYears (a : Retention) : Guard := a.period tenYearsSource a.kind.nr1 10
def Retention.eightYears (a : Retention) : Guard := a.period eightYearsSource (a.kind == .voucher && a.institution == .none) 8
def Retention.sixYears (a : Retention) : Guard := a.period sixYearsSource a.kind.letter 6
def Retention.institutionVouchers (a : Retention) (source : String) (i : Institution) : Guard :=
  a.period source (a.kind == .voucher && a.institution == i) 10

def Retention.credit (a : Retention) : Guard := a.institutionVouchers creditInstitutionSource .creditInstitution
def Retention.insured (a : Retention) : Guard := a.institutionVouchers insurerSource .insurer
def Retention.securities (a : Retention) : Guard := a.institutionVouchers securitiesFirmSource .securitiesFirm

def Retention.start (a : Retention) (source : String) (applies : Bool) : Guard := .all [
  a.base source,
  .any [.check "Die Unterlage gehört nicht zu dieser Gruppe" (!applies),
        .check "Die Frist beginnt mit dem Schluss des Kalenderjahrs des Ereignisses" (sameDay a.countedFrom (yearEnd a.trigger))]]

def Retention.startAdopted (a : Retention) : Guard := a.start startAdoptedSource (a.kind == .openingBalance || a.kind == .annualAccounts)

def Retention.findings (a : Retention) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "books" [retainBooksSource] "Bücher, Inventare, Abschlüsse und Berichte sind geordnet aufbewahrt" a.books,
   b "received" [retainReceivedSource] "Empfangene Handelsbriefe sind geordnet aufbewahrt" a.received,
   b "sent" [retainSentSource] "Wiedergaben abgesandter Handelsbriefe sind geordnet aufbewahrt" a.sent,
   b "vouchers" [retainVouchersSource] "Buchungsbelege sind geordnet aufbewahrt" a.vouchers,
   b "letter" [commercialLetterSource] "Das Schriftstück ist ein Handelsbrief" a.commercialLetter,
   b "statements" [reproductionStatementsSource] "Eröffnungsbilanzen und Abschlüsse sind nicht nur als Wiedergabe aufbewahrt" a.statementsNotOnlyReproduced,
   b "repro-gob" [reproductionGobSource] "Die Wiedergabe entspricht den Grundsätzen ordnungsmäßiger Buchführung" a.reproductionGob,
   b "repro-match" [reproductionMatchSource] "Die Wiedergabe stimmt mit dem Original überein" a.reproductionMatches,
   b "repro-available" [reproductionAvailableSource] "Die Wiedergabe ist verfügbar und lesbar" a.reproductionAvailable,
   b "printout" [printoutSource] "Ausdrucke ersetzen nur auf Datenträgern hergestellte Unterlagen" a.printout,
   b "ten" [tenYearsSource] "Bücher und Abschlüsse sind zehn Jahre aufbewahrt" a.tenYears,
   b "eight" [eightYearsSource] "Buchungsbelege sind acht Jahre aufbewahrt" a.eightYears,
   b "six" [sixYearsSource] "Handelsbriefe sind sechs Jahre aufbewahrt" a.sixYears,
   b "credit" [creditInstitutionSource] "Buchungsbelege eines Kreditinstituts sind zehn Jahre aufbewahrt"
     a.credit,
   b "insurer" [insurerSource] "Buchungsbelege eines Versicherers sind zehn Jahre aufbewahrt" a.insured,
   b "securities" [securitiesFirmSource] "Buchungsbelege eines Wertpapierinstituts sind zehn Jahre aufbewahrt"
     a.securities,
   b "start-books" [startBooksSource] "Die Frist beginnt nach der letzten Eintragung mit Schluss des Kalenderjahrs"
     (a.start startBooksSource (a.kind == .books)),
   b "start-inventory" [startInventorySource] "Die Frist beginnt nach Aufstellung des Inventars mit Schluss des Kalenderjahrs"
     (a.start startInventorySource (a.kind == .inventory)),
   b "start-adopted" [startAdoptedSource] "Die Frist beginnt nach Feststellung mit Schluss des Kalenderjahrs"
     a.startAdopted,
   b "start-prepared" [startPreparedSource] "Die Frist beginnt nach Aufstellung des Einzel- oder Konzernabschlusses mit Schluss des Kalenderjahrs"
     (a.start startPreparedSource (a.kind == .individualAccounts || a.kind == .groupAccounts)),
   b "start-letter" [startLetterSource] "Die Frist beginnt nach Empfang oder Absendung mit Schluss des Kalenderjahrs"
     (a.start startLetterSource a.kind.letter),
   b "start-voucher" [startVoucherSource] "Die Frist beginnt nach Entstehen des Belegs mit Schluss des Kalenderjahrs"
     (a.start startVoucherSource (a.kind == .voucher))]

/-! ### §§ 258 bis 260: Vorlegung im Rechtsstreit und bei Auseinandersetzungen -/

inductive Initiative where
  | onApplication | exOfficio | other
  deriving BEq, DecidableEq, Repr

inductive Inspection where
  | disputedPointsOnly | wholeContent
  deriving BEq, DecidableEq, Repr

structure Court extends Ctx where
  lawsuitPending : Evidence := .unknown
  orderByCourt : Evidence := .unknown
  booksOfParty : Evidence := .unknown
  initiative : Initiative := .onApplication
  zpoDutyExists : Evidence := .unknown
  zpoDutyDisplaced : Bool := false
  partiesPresent : Evidence := .unknown
  inspected : Inspection := .disputedPointsOnly
  excerptSuitable : Evidence := .unknown
  excerptMade : Bool := false
  neededForProperKeeping : Evidence := .unknown
  restDisclosed : Bool := false
  assetDivision : Evidence := .unknown
  deriving Repr

def Court.order (a : Court) : Guard := .all [
  a.base courtOrderSource,
  .fact "Ein Rechtsstreit ist anhängig" a.lawsuitPending [courtOrderSource],
  .fact "Das Gericht hat die Vorlegung angeordnet" a.orderByCourt [courtOrderSource],
  .fact "Die Handelsbücher gehören einer Partei" a.booksOfParty [courtOrderSource],
  .check "Die Anordnung ergeht auf Antrag oder von Amts wegen" (a.initiative != .other)]

def Court.zpo (a : Court) : Guard := .all [
  a.base zpoSource,
  .any [.deny (.fact "Der Prozessgegner ist nach der Zivilprozessordnung zur Vorlegung verpflichtet" a.zpoDutyExists [zpoSource]),
        .check "Die Vorlegungspflicht nach der Zivilprozessordnung bleibt bestehen" (!a.zpoDutyDisplaced)]]

def Court.inspection (a : Court) : Guard := .all [
  a.base inspectionSource,
  .fact "Handelsbücher sind in einem Rechtsstreit vorgelegt" a.lawsuitPending [inspectionSource],
  .check "Eingesehen wird der Inhalt nur, soweit er den Streitpunkt betrifft" (a.inspected == .disputedPointsOnly),
  .fact "Die Parteien sind zugezogen" a.partiesPresent [inspectionSource]]

def Court.excerpt (a : Court) : Guard := .all [
  a.base excerptSource,
  .any [.deny (.fact "Ein Auszug ist geeignet" a.excerptSuitable [excerptSource]),
        .check "Ein Auszug ist gefertigt" a.excerptMade]]

def Court.disclosure (a : Court) : Guard := .all [
  a.base disclosureSource,
  .any [.deny (.fact "Die Offenlegung ist zur Prüfung der ordnungsmäßigen Führung notwendig" a.neededForProperKeeping [disclosureSource]),
        .check "Der übrige Inhalt ist dem Gericht offengelegt" a.restDisclosed],
  .any [.fact "Die Offenlegung ist zur Prüfung der ordnungsmäßigen Führung notwendig" a.neededForProperKeeping [disclosureSource],
        .check "Es wird nur offengelegt, was zur Prüfung notwendig ist" (!a.restDisclosed)]]

def Court.division (a : Court) : Guard := .all [
  a.base divisionSource,
  .fact "Es handelt sich um eine Vermögensauseinandersetzung" a.assetDivision [divisionSource],
  .fact "Das Gericht hat die Vorlegung angeordnet" a.orderByCourt [divisionSource],
  .check "Die Vorlegung betrifft den ganzen Inhalt" (a.inspected == .wholeContent)]

def Court.findings (a : Court) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "order" [courtOrderSource] "Das Gericht darf die Vorlegung der Handelsbücher einer Partei anordnen" a.order,
   b "zpo" [zpoSource] "Die Vorlegungspflicht nach der Zivilprozessordnung bleibt unberührt" a.zpo,
   b "inspection" [inspectionSource] "Einsicht in den Streitpunkt betreffenden Inhalt unter Zuziehung der Parteien" a.inspection,
   b "excerpt" [excerptSource] "Ein Auszug ist gefertigt, wo er geeignet ist" a.excerpt,
   b "disclosure" [disclosureSource] "Der übrige Inhalt ist nur soweit notwendig offengelegt" a.disclosure,
   b "division" [divisionSource] "Bei Vermögensauseinandersetzungen darf die Vorlegung des ganzen Inhalts angeordnet werden" a.division]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-11"), 0⟩
def balance : Day := date("2025-12-31")
def ctx : Ctx := { name := "Jahresabschluss 2025", atTime := evaluation, merchant := .yes, relieved := .no, pinnedVersionApplies := .yes }

/-! #### § 249 -/

def provision : Provision :=
  { ctx with
    kind := .uncertainLiability, groundExists := .yes, formed := true, balanceDate := balance,
    releasedAmount := 4000, ceasedAmount := 5000, reasonCeased := .yes }

def maintenanceProvision : Provision :=
  { provision with kind := .maintenance, makeupDate := some (date("2026-02-28")) }

theorem provisions_follow_duty_purpose_and_release_limits :
    provision.duty.established ∧ maintenanceProvision.maintenance.established ∧
    ({ provision with kind := .voluntaryWarranty } : Provision).warranty.established ∧
    provision.otherPurposes.established ∧ provision.release.established ∧
    ({ provision with formed := false } : Provision).duty.established false ∧
    !({ provision with groundExists := .unknown, formed := false } : Provision).duty.established ∧
    ({ provision with groundExists := .no, formed := false } : Provision).duty.established ∧
    ({ maintenanceProvision with formed := false } : Provision).maintenance.established false ∧
    ({ maintenanceProvision with formed := false, makeupDate := some (date("2026-04-01")) } : Provision).maintenance.established ∧
    ({ maintenanceProvision with formed := false, makeupDate := some (date("2026-03-31")) } : Provision).maintenance.established false ∧
    ({ maintenanceProvision with kind := .overburden, formed := false, makeupDate := some (date("2026-12-31")) } : Provision).maintenance.established false ∧
    ({ maintenanceProvision with kind := .overburden, formed := false, makeupDate := some (date("2027-01-01")) } : Provision).maintenance.established ∧
    ({ provision with kind := .voluntaryWarranty, formed := false } : Provision).warranty.established false ∧
    ({ provision with kind := .other } : Provision).otherPurposes.established false ∧
    ({ maintenanceProvision with makeupDate := some (date("2026-06-30")) } : Provision).otherPurposes.established false ∧
    ({ provision with releasedAmount := 5001 } : Provision).release.established false ∧
    ({ provision with reasonCeased := .no } : Provision).release.established false ∧
    ({ provision with releasedAmount := 0, reasonCeased := .no } : Provision).release.established := by
  decide +kernel

/-! #### §§ 250, 251 -/

def deferral : Deferral :=
  { ctx with
    balanceDate := balance, cashDate := date("2025-12-15"), periodStart := date("2026-01-01"),
    periodDefinite := .yes, deferrable := 12000, shownActive := 12000, shownPassive := 12000 }

def disagio : Disagio :=
  { ctx with issueAmount := 97000, settlementAmount := 100000, shown := 1800, termYears := 10, elapsedYears := 4 }

def contingent : Contingent :=
  { ctx with
    kind := .guarantee, onLiabilitySide := .no, notedBelow := true, inOneAmount := true, singleAmounts := [50000, 70000],
    notedAmount := 120000, amount := 50000, recourse := 50000 }

theorem deferrals_disagio_and_contingent_liabilities_follow_the_dates_and_amounts :
    deferral.active.established ∧ deferral.passive.established ∧
    ({ deferral with shownActive := 0 } : Deferral).active.established false ∧
    ({ deferral with shownPassive := 11999 } : Deferral).passive.established false ∧
    ({ deferral with periodStart := date("2025-12-31") } : Deferral).active.established ∧
    ({ deferral with cashDate := date("2026-01-01"), shownActive := 0 } : Deferral).active.established ∧
    ({ deferral with periodDefinite := .no, shownActive := 0 } : Deferral).active.established ∧
    disagio.allowed.established ∧ disagio.writtenOff.established ∧
    ({ disagio with shown := 3001 } : Disagio).allowed.established false ∧
    ({ disagio with settlementAmount := 97000 } : Disagio).allowed.established false ∧
    ({ disagio with shown := 1801 } : Disagio).writtenOff.established false ∧
    ({ disagio with elapsedYears := 11 } : Disagio).writtenOff.established false ∧
    contingent.noted.established ∧ contingent.oneAmount.established ∧ contingent.recoursed.established ∧
    ({ contingent with notedBelow := false } : Contingent).noted.established false ∧
    ({ contingent with notedBelow := false, onLiabilitySide := .yes } : Contingent).noted.established ∧
    ({ contingent with notedBelow := false, kind := .other } : Contingent).noted.established ∧
    ({ contingent with notedAmount := 119999 } : Contingent).oneAmount.established false ∧
    ({ contingent with notedBelow := false } : Contingent).recoursed.established false ∧
    ({ contingent with notedBelow := false, recourse := 49999 } : Contingent).recoursed.established := by
  decide +kernel

/-! #### § 252 -/

def principles : Principles :=
  { ctx with
    openingValue := 810000, priorClosingValue := 810000, goingConcernAssumed := true, obstacles := .no,
    individuallyValued := .yes, valuationDate := balance, balanceDate := balance, preparedOn := date("2026-03-20"),
    prudent := .yes, riskArose := date("2025-12-20"), riskKnownOn := date("2026-02-10"), riskConsidered := true,
    gainRecognised := true, gainRealisedOn := some (date("2025-12-31")), economicYear := 2025, paymentYear := 2026,
    recognisedYear := 2025, sameMethods := .yes, deviates := false, exceptionGround := .no }

theorem general_principles_check_identity_going_concern_prudence_and_period :
    principles.identity.established ∧ principles.goingConcern.established ∧ principles.single.established ∧
    principles.prudence.established ∧ principles.realisation.established ∧ principles.periodAccrual.established ∧
    principles.methods.established ∧ principles.exception.established ∧
    ({ principles with openingValue := 810001 } : Principles).identity.established false ∧
    ({ principles with goingConcernAssumed := false } : Principles).goingConcern.established false ∧
    ({ principles with obstacles := .yes, goingConcernAssumed := false } : Principles).goingConcern.established ∧
    ({ principles with obstacles := .yes } : Principles).goingConcern.established false ∧
    ({ principles with valuationDate := date("2026-03-20") } : Principles).single.established false ∧
    ({ principles with individuallyValued := .no } : Principles).single.established false ∧
    ({ principles with riskConsidered := false } : Principles).prudence.established false ∧
    ({ principles with riskConsidered := false, riskKnownOn := date("2026-03-21") } : Principles).prudence.established ∧
    ({ principles with riskConsidered := false, riskArose := date("2026-01-02") } : Principles).prudence.established ∧
    ({ principles with gainRealisedOn := some (date("2026-01-02")) } : Principles).realisation.established false ∧
    ({ principles with gainRealisedOn := none } : Principles).realisation.established false ∧
    ({ principles with recognisedYear := 2026 } : Principles).periodAccrual.established false ∧
    ({ principles with sameMethods := .no } : Principles).methods.established false ∧
    ({ principles with deviates := true } : Principles).exception.established false ∧
    ({ principles with deviates := true, exceptionGround := .yes } : Principles).exception.established := by
  decide +kernel

/-! #### § 253 Absätze 1, 2, 6 -/

def asset : Measurement :=
  { ctx with
    item := .asset, cost := 100000, depreciation := 30000, carrying := 70000, fairValue := 90000,
    settlementAmount := 55000, necessaryAmount := 52000, guaranteedMinimum := 40000 }

def discounting : Discounting :=
  { ctx with
    item := .otherProvision, balanceDate := balance, dueDate := date("2027-12-31"), discounted := true,
    basisYears := 7, comparableLongTerm := .no, rateApplied := 140, publishedRate := 140, publishedFor := date("2025-12-01") }

def gap : PensionGap :=
  { ctx with
    provisionTenYear := 910000, provisionSevenYear := 962000, shownGap := 52000, distribution := 10000,
    freeReservesAfter := 40000, profitCarryAfter := 20000, lossCarryAfter := 0, shownIn := .notes }

theorem measurement_discounting_and_pension_gap_are_computed_from_the_inputs :
    asset.costCeiling.established ∧
    ({ asset with item := .liability, carrying := 55000 } : Measurement).settlement.established ∧
    ({ asset with item := .provision, carrying := 52000 } : Measurement).settlement.established ∧
    ({ asset with item := .securitiesLinkedPension, carrying := 90000 } : Measurement).securitiesPension.established ∧
    ({ asset with item := .securitiesLinkedPension, fairValue := 30000, carrying := 40000 } : Measurement).securitiesPension.established ∧
    ({ asset with item := .offsetAsset, carrying := 90000 } : Measurement).offsetAsset.established ∧
    ({ asset with carrying := 70001 } : Measurement).costCeiling.established false ∧
    ({ asset with item := .liability, carrying := 54999 } : Measurement).settlement.established false ∧
    ({ asset with item := .provision, carrying := 55000 } : Measurement).settlement.established false ∧
    ({ asset with item := .securitiesLinkedPension, fairValue := 30000, carrying := 30000 } : Measurement).securitiesPension.established false ∧
    ({ asset with item := .offsetAsset, carrying := 70000 } : Measurement).offsetAsset.established false ∧
    ({ asset with item := .offsetAsset, carrying := 70000, microEntity := true, reliefUsed := true } : Measurement).offsetAsset.established ∧
    ({ asset with microEntity := true, fairValueUsed := true, reliefUsed := true } : Measurement).micro.established false ∧
    ({ asset with microEntity := true, fairValueUsed := true, reliefUsed := false } : Measurement).micro.established ∧
    ({ asset with item := .offsetAsset, microEntity := true, reliefUsed := true, fairValueUsed := true, carrying := 90000 } : Measurement).microRelief.established false ∧
    ({ asset with item := .offsetAsset, microEntity := true, reliefUsed := true, carrying := 70000 } : Measurement).microRelief.established ∧
    discounting.mustDiscount.established ∧ discounting.basis.established ∧ discounting.rate.established ∧
    ({ discounting with discounted := false } : Discounting).mustDiscount.established false ∧
    ({ discounting with discounted := false, dueDate := date("2026-12-31") } : Discounting).mustDiscount.established ∧
    ({ discounting with discounted := false, dueDate := date("2027-01-01") } : Discounting).mustDiscount.established false ∧
    ({ discounting with basisYears := 10 } : Discounting).basis.established false ∧
    ({ discounting with item := .pensionProvision, basisYears := 10 } : Discounting).basis.established ∧
    ({ discounting with flatRate := true } : Discounting).flat.established false ∧
    ({ discounting with item := .pensionProvision, flatRate := true } : Discounting).flat.established ∧
    ({ discounting with item := .pensionProvision, flatRate := true, assumedTerm := 12 } : Discounting).flat.established false ∧
    ({ discounting with rateApplied := 150 } : Discounting).rate.established false ∧
    ({ discounting with publishedFor := date("2025-11-30") } : Discounting).rate.established false ∧
    ({ discounting with item := .annuityLiability, noCounterPerformance := .yes, discounted := false } : Discounting).annuity.established false ∧
    ({ discounting with item := .annuityLiability, noCounterPerformance := .yes } : Discounting).annuity.established ∧
    gap.determined.established ∧ gap.payout.established ∧ gap.disclosed.established ∧
    ({ gap with shownGap := 52001 } : PensionGap).determined.established false ∧
    ({ gap with freeReservesAfter := 30000 } : PensionGap).payout.established false ∧
    ({ gap with freeReservesAfter := 0, profitCarryAfter := 0, distribution := 0 } : PensionGap).payout.established ∧
    ({ gap with lossCarryAfter := 10000 } : PensionGap).payout.established false ∧
    ({ gap with shownIn := .omitted } : PensionGap).disclosed.established false := by
  decide +kernel

/-! #### § 253 Absätze 3 bis 5 -/

def writedown : Writedown :=
  { ctx with
    assetClass := .tangibleFixed, limitedUse := true, cost := 60000, plan := [20000, 20000, 20000],
    usefulLife := 3, lifeReliable := .yes, planned := true, permanentImpairment := .yes, carrying := 40000,
    attributableValue := 45000, continuedCost := 40000, reasonsPersist := .yes, lowerValue := 40000 }

def current : Writedown :=
  { writedown with
    assetClass := .current, limitedUse := false, planned := false, cost := 8000, plan := [], usefulLife := 0,
    carrying := 7000, attributableValue := 7500, marketPrice := some 7000 }

theorem write_downs_follow_cost_market_permanence_and_the_ban_on_goodwill_write_ups :
    writedown.scheduled.established ∧ writedown.planSpread.established ∧ writedown.permanent.established ∧
    ({ writedown with planned := false } : Writedown).scheduled.established false ∧
    ({ writedown with planned := false, limitedUse := false } : Writedown).scheduled.established ∧
    ({ writedown with plan := [20000, 20000, 19999] } : Writedown).planSpread.established false ∧
    ({ writedown with plan := [30000, 30000], usefulLife := 3 } : Writedown).planSpread.established false ∧
    ({ writedown with assetClass := .selfCreatedIntangible, lifeReliable := .no, plan := [6000, 6000, 6000, 6000, 6000, 6000, 6000, 6000, 6000, 6000] } : Writedown).tenSelf.established ∧
    ({ writedown with assetClass := .selfCreatedIntangible, lifeReliable := .no } : Writedown).tenSelf.established false ∧
    ({ writedown with assetClass := .acquiredGoodwill, lifeReliable := .yes } : Writedown).tenGoodwill.established ∧
    ({ writedown with assetClass := .acquiredGoodwill, lifeReliable := .no, plan := [20000, 20000, 20000] } : Writedown).tenGoodwill.established false ∧
    ({ writedown with carrying := 45001 } : Writedown).permanent.established false ∧
    ({ writedown with carrying := 45001, permanentImpairment := .no } : Writedown).permanent.established ∧
    ({ writedown with nonPermanentWritedown := true } : Writedown).financialPermitted.established false ∧
    ({ writedown with nonPermanentWritedown := true, assetClass := .financialFixed } : Writedown).financialPermitted.established ∧
    current.market.established ∧ current.attributable.established ∧
    ({ current with carrying := 7001 } : Writedown).market.established false ∧
    ({ current with carrying := 8000 } : Writedown).market.established false ∧
    ({ current with marketPrice := none, carrying := 7500 } : Writedown).attributable.established ∧
    ({ current with marketPrice := none, carrying := 7501 } : Writedown).attributable.established false ∧
    ({ writedown with previouslyWrittenDown := true, reasonsPersist := .no, carrying := 38000 } : Writedown).writeUp.established false ∧
    ({ writedown with previouslyWrittenDown := true, carrying := 38000 } : Writedown).writeUp.established ∧
    ({ writedown with previouslyWrittenDown := true, reasonsPersist := .no, carrying := 45000, continuedCost := 50000 } : Writedown).writeUp.established ∧
    ({ writedown with previouslyWrittenDown := true, assetClass := .acquiredGoodwill, carrying := 40000 } : Writedown).writeUp.established ∧
    ({ writedown with assetClass := .acquiredGoodwill, carrying := 40000 } : Writedown).goodwillUp.established ∧
    ({ writedown with assetClass := .acquiredGoodwill, carrying := 40001 } : Writedown).goodwillUp.established false ∧
    ({ writedown with carrying := 40001 } : Writedown).goodwillUp.established := by
  decide +kernel

/-! #### § 254 -/

def hedge : Hedge :=
  { ctx with
    formed := true, instrument := .financialInstrument, comparableRisk := .yes, offsetting := .yes,
    itemChange := -100, instrumentChange := 90, recognisedLoss := 10,
    exemptionUntil := date("2025-12-31"), offsetUntil := date("2026-06-30") }

theorem valuation_unit_leaves_only_the_open_loss_and_accepts_commodity_forwards :
    hedge.valuationUnit.established ∧ hedge.forward.established ∧
    ({ hedge with instrument := .commodityForward } : Hedge).forward.established ∧
    ({ hedge with recognisedLoss := 100 } : Hedge).valuationUnit.established false ∧
    ({ hedge with itemChange := 100, instrumentChange := -90, recognisedLoss := 0 } : Hedge).valuationUnit.established ∧
    ({ hedge with itemChange := -100, instrumentChange := -90, recognisedLoss := 190 } : Hedge).valuationUnit.established ∧
    ({ hedge with instrument := .plainGoods } : Hedge).valuationUnit.established false ∧
    ({ hedge with comparableRisk := .no } : Hedge).valuationUnit.established false ∧
    ({ hedge with exemptionUntil := date("2026-07-01") } : Hedge).valuationUnit.established false ∧
    ({ hedge with instrument := .commodityForward, recognisedLoss := 0 } : Hedge).forward.established false := by
  decide +kernel

/-! #### § 255 -/

def acquisition : Acquisition :=
  { ctx with
    purchase := 10000, readiness := 600, ancillary := 400, subsequent := 200, reductions := 300,
    recorded := 10900, attributable := .yes, reductionsAttributable := .yes }

def production : Production :=
  { ctx with
    consumption := .yes, material := 5000, labour := 4000, special := 500, materialOverhead := 300,
    productionOverhead := 700, assetConsumption := 200, administration := 400, social := 100, included := 11200,
    interestOption := false, selfCreatedIntangible := true, developmentCosts := 11200, recordedIntangible := 11200,
    classifiedDevelopment := true, applicationOfKnowledge := .yes, classifiedResearch := true, independentSearch := .yes,
    inseparable := .no, capitalised := true, financedProduction := .yes }

def fairValue : FairValue :=
  { ctx with
    activeMarket := .yes, marketPrice := 5000, fairValue := 5000, determinable := .yes,
    continuedCost := 4000, costBasis := 4000 }

theorem acquisition_and_production_cost_are_summed_and_fair_value_follows_its_fallbacks :
    acquisition.cost.established ∧ acquisition.ancillaryCosts.established ∧ acquisition.reduced.established ∧
    ({ acquisition with recorded := 10299 } : Acquisition).cost.established false ∧
    ({ acquisition with recorded := 10899 } : Acquisition).ancillaryCosts.established false ∧
    ({ acquisition with recorded := 11200 } : Acquisition).reduced.established false ∧
    ({ acquisition with reductionsAttributable := .no } : Acquisition).reduced.established false ∧
    ({ acquisition with attributable := .no } : Acquisition).cost.established false ∧
    production.basic.established ∧ production.mandatory.established ∧ production.optionalCosts.established ∧
    production.excluded.established ∧ production.developmentCost.established ∧ production.interestBan.established ∧
    ({ production with included := 10699 } : Production).mandatory.established false ∧
    ({ production with included := 11201 } : Production).optionalCosts.established false ∧
    ({ production with researchIncluded := 1 } : Production).excluded.established false ∧
    ({ production with distributionIncluded := 1 } : Production).excluded.established false ∧
    ({ production with interestIncluded := 300, included := 11500, interestOption := false } : Production).interestBan.established false ∧
    ({ production with interestIncluded := 300, included := 11500, interestOption := true, interestInProduction := 300 } : Production).interestPermitted.established ∧
    ({ production with interestIncluded := 301, included := 11501, interestOption := true, interestInProduction := 300 } : Production).interestPermitted.established false ∧
    ({ production with recordedIntangible := 12000 } : Production).developmentCost.established false ∧
    ({ production with applicationOfKnowledge := .no } : Production).development.established false ∧
    ({ production with independentSearch := .no } : Production).research.established false ∧
    ({ production with inseparable := .yes } : Production).separable.established false ∧
    ({ production with inseparable := .yes, capitalised := false } : Production).separable.established ∧
    fairValue.market.established ∧ fairValue.method.established ∧ fairValue.fallback.established ∧ fairValue.deemed.established ∧
    ({ fairValue with fairValue := 4999 } : FairValue).market.established false ∧
    ({ fairValue with activeMarket := .no, determinable := .yes, fairValue := 4800, methodValue := some 4800 } : FairValue).method.established ∧
    ({ fairValue with activeMarket := .no, methodValue := some 4700, fairValue := 4800 } : FairValue).method.established false ∧
    ({ fairValue with determinable := .no } : FairValue).fallback.established ∧
    ({ fairValue with determinable := .no, costBasis := 4100 } : FairValue).fallback.established false ∧
    ({ fairValue with determinable := .no, lastFairValue := some 4600, costBasis := 4600 } : FairValue).deemed.established ∧
    ({ fairValue with determinable := .no, lastFairValue := some 4600, costBasis := 4000 } : FairValue).deemed.established false := by
  decide +kernel

/-! #### §§ 256, 256a -/

/-- Zugänge 100 × 10, 100 × 12, 100 × 15; 150 Stück verbraucht. -/
def purchasesList : List (Nat × Nat) := [(100, 10), (100, 12), (100, 15)]

def simplification : Simplification :=
  { ctx with
    flow := .fifo, purchases := purchasesList, used := 150, recordedStock := 2100, gob := .yes, similar := .yes,
    fixedValueUsed := true, fixedKind := .supplies, regularlyReplaced := .yes, minorImportance := .yes, stableStock := .yes,
    grouped := true, groupQuantity := 300, groupCost := 3700, unitValue := 12 }

def currency : Currency :=
  { ctx with
    asset := true, foreignAmount := 10000, rateMicro := 920000, rateDate := balance, balanceDate := balance,
    dueDate := date("2026-06-30"), historicCost := 9000, recorded := 9200 }

theorem flow_assumptions_and_currency_translation_are_computed :
    valueByFlow .fifo purchasesList 150 = 2100 ∧ valueByFlow .lifo purchasesList 150 = 1600 ∧
    valueByFlow .fifo purchasesList 300 = 0 ∧ valueByFlow .fifo purchasesList 0 = 3700 ∧
    simplification.fifoLifo.established ∧ simplification.fixedValue.established ∧ simplification.groupValue.established ∧
    ({ simplification with flow := .lifo, recordedStock := 1600 } : Simplification).fifoLifo.established ∧
    ({ simplification with recordedStock := 1600 } : Simplification).fifoLifo.established false ∧
    ({ simplification with gob := .no } : Simplification).fifoLifo.established false ∧
    ({ simplification with inventoryStock := false } : Simplification).fifoLifo.established false ∧
    ({ simplification with flow := .weightedAverage, recordedStock := 5 } : Simplification).fifoLifo.established ∧
    ({ simplification with regularlyReplaced := .no } : Simplification).fixedValue.established false ∧
    ({ simplification with fixedKind := .other } : Simplification).fixedValue.established false ∧
    ({ simplification with unitValue := 13 } : Simplification).groupValue.established false ∧
    ({ simplification with similar := .no } : Simplification).groupValue.established false ∧
    currency.converted = 9200 ∧ currency.translation.established ∧ currency.shortTerm.established ∧
    ({ currency with recorded := 9201 } : Currency).translation.established false ∧
    ({ currency with rateKind := .other } : Currency).translation.established false ∧
    ({ currency with rateDate := date("2025-12-30") } : Currency).translation.established false ∧
    ({ currency with recorded := 9200, historicCost := 9000, dueDate := date("2026-12-31") } : Currency).shortTerm.established ∧
    ({ currency with dueDate := date("2027-01-01") } : Currency).shortTerm.established false ∧
    ({ currency with asset := false, dueDate := date("2027-01-01"), historicCost := 9500, recorded := 9200 } : Currency).shortTerm.established false := by
  decide +kernel

/-! #### § 257 -/

def retention : Retention :=
  { ctx with
    kind := .annualAccounts, orderly := .yes, concernsTransaction := .yes, gob := .yes, visualMatch := .yes,
    contentMatch := .yes, availableReadable := .yes, madeOnCarrier := .yes, reproductionOnly := false,
    trigger := date("2026-03-20"), countedFrom := date("2026-12-31"), keptUntil := date("2036-12-31") }

def letter : Retention := { retention with kind := .receivedLetter, trigger := date("2026-05-12"), keptUntil := date("2032-12-31") }
def voucher : Retention := { retention with kind := .voucher, trigger := date("2026-05-12"), keptUntil := date("2034-12-31") }

theorem retention_periods_end_with_the_calendar_year_plus_ten_eight_or_six_years :
    sameDay (yearEnd (date("2026-03-20"))) (date("2026-12-31")) ∧ sameDay (retentionEnd (date("2026-03-20")) 10) (date("2036-12-31")) ∧
    sameDay (retentionEnd (date("2026-12-31")) 6) (date("2032-12-31")) ∧ sameDay (retentionEnd (date("2026-01-01")) 6) (date("2032-12-31")) ∧
    retention.years = 10 ∧ voucher.years = 8 ∧ letter.years = 6 ∧
    ({ voucher with institution := .insurer } : Retention).years = 10 ∧
    retention.books.established ∧ letter.received.established ∧
    voucher.vouchers.established ∧ letter.commercialLetter.established ∧
    retention.tenYears.established ∧ voucher.eightYears.established ∧ letter.sixYears.established ∧
    retention.startAdopted.established ∧
    ({ retention with keptUntil := date("2036-12-30") } : Retention).tenYears.established false ∧
    ({ voucher with keptUntil := date("2033-12-31") } : Retention).eightYears.established false ∧
    ({ letter with keptUntil := date("2031-12-31") } : Retention).sixYears.established false ∧
    ({ voucher with institution := .creditInstitution } : Retention).eightYears.established ∧
    ({ voucher with institution := .creditInstitution } : Retention).credit.established false ∧
    ({ voucher with institution := .securitiesFirm, keptUntil := date("2036-12-31") } : Retention).securities.established ∧
    ({ retention with countedFrom := date("2026-03-20") } : Retention).startAdopted.established false ∧
    ({ retention with orderly := .no, kind := .books } : Retention).books.established false ∧
    ({ retention with kind := .books, orderly := .no, relieved := .yes } : Retention).books.established ∧
    ({ letter with orderly := .no } : Retention).received.established false ∧
    ({ letter with orderly := .no, concernsTransaction := .no } : Retention).received.established ∧
    ({ letter with concernsTransaction := .no } : Retention).commercialLetter.established false ∧
    ({ retention with reproductionOnly := true } : Retention).statementsNotOnlyReproduced.established false ∧
    ({ letter with reproductionOnly := true } : Retention).statementsNotOnlyReproduced.established ∧
    ({ letter with reproductionOnly := true, gob := .no } : Retention).reproductionGob.established false ∧
    ({ letter with reproductionOnly := true, visualMatch := .no, contentMatch := .yes } : Retention).reproductionMatches.established false ∧
    ({ retention with kind := .books, reproductionOnly := true, visualMatch := .no, contentMatch := .yes } : Retention).reproductionMatches.established ∧
    ({ letter with reproductionOnly := true, availableReadable := .no } : Retention).reproductionAvailable.established false ∧
    ({ retention with printedInsteadOfCarrier := true, madeOnCarrier := .no } : Retention).printout.established false := by
  decide +kernel

/-! #### §§ 258 bis 260 -/

def court : Court :=
  { ctx with
    lawsuitPending := .yes, orderByCourt := .yes, booksOfParty := .yes, initiative := .exOfficio,
    zpoDutyExists := .yes, zpoDutyDisplaced := false, partiesPresent := .yes, inspected := .disputedPointsOnly,
    excerptSuitable := .yes, excerptMade := true, neededForProperKeeping := .yes, restDisclosed := true,
    assetDivision := .no }

def division : Court := { court with lawsuitPending := .no, assetDivision := .yes, inspected := .wholeContent }

theorem books_are_produced_in_lawsuits_only_as_far_as_the_dispute_and_wholly_in_asset_divisions :
    court.order.established ∧ court.zpo.established ∧ court.inspection.established ∧
    court.excerpt.established ∧ court.disclosure.established ∧ division.division.established ∧
    ({ court with orderByCourt := .no } : Court).order.established false ∧
    ({ court with initiative := .other } : Court).order.established false ∧
    ({ court with zpoDutyDisplaced := true } : Court).zpo.established false ∧
    ({ court with zpoDutyDisplaced := true, zpoDutyExists := .no } : Court).zpo.established ∧
    ({ court with inspected := .wholeContent } : Court).inspection.established false ∧
    ({ court with partiesPresent := .no } : Court).inspection.established false ∧
    ({ court with excerptMade := false } : Court).excerpt.established false ∧
    ({ court with excerptSuitable := .no, excerptMade := false } : Court).excerpt.established ∧
    ({ court with restDisclosed := false } : Court).disclosure.established false ∧
    ({ court with neededForProperKeeping := .no } : Court).disclosure.established false ∧
    ({ court with neededForProperKeeping := .no, restDisclosed := false } : Court).disclosure.established ∧
    ({ division with inspected := .disputedPointsOnly } : Court).division.established false ∧
    ({ division with assetDivision := .no } : Court).division.established false := by
  decide +kernel

/-! #### Fälle -/

private def provisionCase (id description : String) (a : Provision) : PackageCase :=
  ⟨"hgb-valuation-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind Pflicht, Zweck und Auflösung von Rückstellungen nach § 249; das Bestehen einer Verbindlichkeit wird als Beleg eingegeben."]⟩

private def deferralCase (id description : String) (a : Deferral) : PackageCase :=
  ⟨"hgb-valuation-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind aktive und passive Rechnungsabgrenzung nach § 250 Absätze 1 und 2; Beträge und Tage sind Eingaben."]⟩

private def disagioCase (id description : String) (a : Disagio) : PackageCase :=
  ⟨"hgb-valuation-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind das Wahlrecht und die Tilgung des Unterschiedsbetrags nach § 250 Absatz 3."]⟩

private def contingentCase (id description : String) (a : Contingent) : PackageCase :=
  ⟨"hgb-valuation-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind Vermerk, Gesamtbetrag und gleichwertige Rückgriffsforderung nach § 251."]⟩

private def principlesCase (id description : String) (a : Principles) : PackageCase :=
  ⟨"hgb-valuation-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind die allgemeinen Bewertungsgrundsätze des § 252; Wertansätze und Tage sind Eingaben, Gegebenheiten sind Belege."]⟩

private def measurementCase (id description : String) (a : Measurement) : PackageCase :=
  ⟨"hgb-valuation-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft ist der Wertmaßstab des § 253 Absatz 1; Kosten, Zeitwerte und Buchwerte sind Eingaben."]⟩

private def discountingCase (id description : String) (a : Discounting) : PackageCase :=
  ⟨"hgb-valuation-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind Abzinsungspflicht und Zinssatzvorgaben nach § 253 Absatz 2; der Zinssatz der Bundesbank ist Eingabe, die Abzinsung selbst wird nicht gerechnet."]⟩

private def gapCase (id description : String) (a : PensionGap) : PackageCase :=
  ⟨"hgb-valuation-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind Unterschiedsbetrag, Ausschüttungssperre und Darstellung nach § 253 Absatz 6."]⟩

private def writedownCase (id description : String) (a : Writedown) : PackageCase :=
  ⟨"hgb-valuation-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind planmäßige und außerplanmäßige Abschreibungen, Niederstwertprinzip und Wertaufholung nach § 253 Absätze 3 bis 5."]⟩

private def hedgeCase (id description : String) (a : Hedge) : PackageCase :=
  ⟨"hgb-valuation-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft ist die Bewertungseinheit nach § 254; Wertänderungen sind Eingaben, der Ausgleich wird als Beleg eingegeben."]⟩

private def acquisitionCase (id description : String) (a : Acquisition) : PackageCase :=
  ⟨"hgb-valuation-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind die Anschaffungskosten nach § 255 Absatz 1."]⟩

private def productionCase (id description : String) (a : Production) : PackageCase :=
  ⟨"hgb-valuation-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind Herstellungskosten, Entwicklungskosten und Fremdkapitalzinsen nach § 255 Absätze 2 bis 3."]⟩

private def fairValueCase (id description : String) (a : FairValue) : PackageCase :=
  ⟨"hgb-valuation-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft ist der beizulegende Zeitwert nach § 255 Absatz 4."]⟩

private def simplificationCase (id description : String) (a : Simplification) : PackageCase :=
  ⟨"hgb-valuation-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind Verbrauchsfolge, Festwert und Gruppenbewertung nach § 256; der Bestandswert wird aus den Zugängen gerechnet."]⟩

private def currencyCase (id description : String) (a : Currency) : PackageCase :=
  ⟨"hgb-valuation-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft ist die Währungsumrechnung nach § 256a; der Euro-Betrag wird aus Betrag und Kurs gerechnet."]⟩

private def retentionCase (id description : String) (a : Retention) : PackageCase :=
  ⟨"hgb-valuation-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind Aufbewahrungspflicht, Wiedergabe, Fristlänge und Fristende nach § 257; das Fristende wird aus dem Ereignistag gerechnet."]⟩

private def productionOrderCase (id description : String) (a : Court) : PackageCase :=
  ⟨"hgb-valuation-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind Vorlegung, Einsichtnahme und Offenlegung der Handelsbücher nach §§ 258 bis 260."]⟩

def cases : List PackageCase := [
  provisionCase "provision-regular" "Für eine ungewisse Verbindlichkeit ist eine Rückstellung gebildet und teilweise aufgelöst." provision,
  provisionCase "provision-missing" "Für eine ungewisse Verbindlichkeit fehlt die Rückstellung."
    { provision with formed := false },
  provisionCase "provision-maintenance" "Instandhaltung wird innerhalb von drei Monaten nachgeholt; die Rückstellung ist gebildet."
    maintenanceProvision,
  provisionCase "provision-maintenance-missing" "Instandhaltung wird nachgeholt, die Rückstellung fehlt."
    { maintenanceProvision with formed := false },
  provisionCase "provision-maintenance-too-late" "Die Instandhaltung wird nach drei Monaten nachgeholt und trotzdem zurückgestellt."
    { maintenanceProvision with makeupDate := some (date("2026-06-30")) },
  provisionCase "provision-goodwill-warranty" "Für eine Kulanzgewährleistung ist eine Rückstellung gebildet."
    { provision with kind := .voluntaryWarranty },
  provisionCase "provision-warranty-missing" "Für eine Kulanzgewährleistung fehlt die Rückstellung."
    { provision with kind := .voluntaryWarranty, formed := false },
  provisionCase "provision-other-purpose" "Eine Rückstellung für allgemeine Unternehmerrisiken ist gebildet."
    { provision with kind := .other },
  provisionCase "provision-over-released" "Es wird mehr aufgelöst, als nicht mehr gebraucht wird."
    { provision with releasedAmount := 6000 },
  deferralCase "deferral-regular" "Miete für Januar 2026 wurde im Dezember 2025 gezahlt und als Posten abgegrenzt." deferral,
  deferralCase "deferral-missing" "Die im Dezember gezahlte Miete für 2026 ist nicht abgegrenzt."
    { deferral with shownActive := 0, shownPassive := 0 },
  deferralCase "deferral-no-straddle" "Die Zahlung betrifft ausschließlich die Zeit vor dem Stichtag."
    { deferral with periodStart := date("2025-11-01"), shownActive := 0, shownPassive := 0 },
  disagioCase "disagio-regular" "Ein Disagio von 1 800 Euro nach vier von zehn Jahren ist planmäßig getilgt." disagio,
  disagioCase "disagio-too-high" "Aktiviert ist mehr als der Unterschiedsbetrag." { disagio with shown := 3500 },
  disagioCase "disagio-no-difference" "Der Erfüllungsbetrag ist nicht höher als der Ausgabebetrag."
    { disagio with settlementAmount := 97000, issueAmount := 97000 },
  disagioCase "disagio-slow-writeoff" "Der Restbetrag ist langsamer getilgt als gleichmäßig verteilt." { disagio with shown := 2500 },
  contingentCase "contingent-regular" "Eine Bürgschaft ist unter der Bilanz in einem Betrag vermerkt." contingent,
  contingentCase "contingent-not-noted" "Eine Bürgschaft ist nicht vermerkt." { contingent with notedBelow := false },
  contingentCase "contingent-liability-side" "Die Verbindlichkeit steht auf der Passivseite und braucht keinen Vermerk."
    { contingent with notedBelow := false, onLiabilitySide := .yes },
  contingentCase "contingent-wrong-sum" "Der Gesamtbetrag stimmt nicht mit der Summe der Einzelbeträge überein."
    { contingent with notedAmount := 100000 },
  principlesCase "principles-regular" "Alle Bewertungsgrundsätze sind eingehalten." principles,
  principlesCase "principles-identity-broken" "Die Eröffnungsbilanz weicht von der Vorjahres-Schlussbilanz ab."
    { principles with openingValue := 800000 },
  principlesCase "principles-going-concern-ignored" "Trotz bevorstehender Insolvenz wird von der Fortführung ausgegangen."
    { principles with obstacles := .yes },
  principlesCase "principles-late-valuation" "Bewertet ist zum Aufstellungstag statt zum Stichtag."
    { principles with valuationDate := date("2026-03-20") },
  principlesCase "principles-risk-ignored" "Ein am Stichtag entstandenes und vor Aufstellung bekanntes Risiko ist nicht berücksichtigt."
    { principles with riskConsidered := false },
  principlesCase "principles-unrealised-gain" "Ein erst im Folgejahr realisierter Gewinn ist ausgewiesen."
    { principles with gainRealisedOn := some (date("2026-01-15")) },
  principlesCase "principles-payment-year" "Aufwand ist nach dem Zahlungsjahr statt nach der Verursachung erfasst."
    { principles with recognisedYear := 2026 },
  principlesCase "principles-methods-changed" "Die Bewertungsmethode wird ohne Ausnahmegrund gewechselt."
    { principles with sameMethods := .no, deviates := true },
  principlesCase "principles-methods-changed-justified" "Der Methodenwechsel ist ein begründeter Ausnahmefall."
    { principles with sameMethods := .no, deviates := true, exceptionGround := .yes },
  measurementCase "measurement-regular" "Der Vermögensgegenstand steht mit 70 000 Euro unter den fortgeführten Kosten von 70 000 Euro." asset,
  measurementCase "measurement-above-cost" "Der Buchwert übersteigt die fortgeführten Kosten." { asset with carrying := 75000 },
  measurementCase "measurement-liability" "Die Verbindlichkeit steht zum Erfüllungsbetrag."
    { asset with item := .liability, carrying := 55000 },
  measurementCase "measurement-provision-wrong" "Die Rückstellung steht nicht zum notwendigen Erfüllungsbetrag."
    { asset with item := .provision, carrying := 55000 },
  measurementCase "measurement-securities-pension" "Die wertpapiergebundene Altersversorgung steht zum Zeitwert über dem Mindestbetrag."
    { asset with item := .securitiesLinkedPension, carrying := 90000 },
  measurementCase "measurement-offset-asset" "Das Deckungsvermögen steht zum Zeitwert."
    { asset with item := .offsetAsset, carrying := 90000 },
  measurementCase "measurement-micro-fair-value" "Eine Kleinstkapitalgesellschaft nutzt Zeitwert und Erleichterung zugleich."
    { asset with item := .offsetAsset, microEntity := true, reliefUsed := true, fairValueUsed := true, carrying := 90000 },
  discountingCase "discounting-regular" "Die Rückstellung mit Restlaufzeit von zwei Jahren ist mit dem Siebenjahresdurchschnitt abgezinst." discounting,
  discountingCase "discounting-missing" "Die Rückstellung mit Restlaufzeit von zwei Jahren ist nicht abgezinst."
    { discounting with discounted := false },
  discountingCase "discounting-short" "Die Rückstellung mit Restlaufzeit von höchstens einem Jahr braucht keine Abzinsung."
    { discounting with discounted := false, dueDate := date("2026-12-31") },
  discountingCase "discounting-wrong-years" "Eine sonstige Rückstellung ist mit dem Zehnjahresdurchschnitt abgezinst."
    { discounting with basisYears := 10 },
  discountingCase "discounting-pension-flat" "Eine Pensionsrückstellung ist pauschal mit 15 Jahren abgezinst."
    { discounting with item := .pensionProvision, flatRate := true, basisYears := 10 },
  discountingCase "discounting-flat-for-other" "Eine sonstige Rückstellung ist pauschal abgezinst."
    { discounting with flatRate := true },
  discountingCase "discounting-annuity" "Eine Rentenverbindlichkeit ohne Gegenleistung ist abgezinst."
    { discounting with item := .annuityLiability, noCounterPerformance := .yes },
  discountingCase "discounting-annuity-missing" "Eine Rentenverbindlichkeit ohne Gegenleistung ist nicht abgezinst."
    { discounting with item := .annuityLiability, noCounterPerformance := .yes, discounted := false },
  discountingCase "discounting-wrong-rate" "Es wird ein anderer als der von der Bundesbank bekannt gegebene Zinssatz angewandt."
    { discounting with rateApplied := 150 },
  gapCase "gap-regular" "Der Unterschiedsbetrag ist ermittelt, durch Rücklagen gedeckt und im Anhang dargestellt." gap,
  gapCase "gap-wrong-amount" "Der Unterschiedsbetrag ist falsch ermittelt." { gap with shownGap := 40000 },
  gapCase "gap-reserves-too-low" "Nach der Ausschüttung decken die Rücklagen den Unterschiedsbetrag nicht."
    { gap with freeReservesAfter := 10000, profitCarryAfter := 0 },
  gapCase "gap-undisclosed" "Der Unterschiedsbetrag ist nicht dargestellt." { gap with shownIn := .omitted },
  writedownCase "writedown-regular" "Die Maschine wird planmäßig über drei Jahre abgeschrieben, die dauernde Wertminderung ist berücksichtigt." writedown,
  writedownCase "writedown-no-plan" "Bei begrenzter Nutzung fehlt die planmäßige Abschreibung."
    { writedown with planned := false },
  writedownCase "writedown-plan-short" "Der Plan verteilt nicht die gesamten Kosten."
    { writedown with plan := [20000, 20000, 19999] },
  writedownCase "writedown-ten-years-self" "Ein selbst geschaffener immaterieller Gegenstand mit nicht schätzbarer Nutzungsdauer wird über zehn Jahre abgeschrieben."
    { writedown with
      assetClass := .selfCreatedIntangible, lifeReliable := .no, usefulLife := 10, cost := 60000,
      plan := [6000, 6000, 6000, 6000, 6000, 6000, 6000, 6000, 6000, 6000] },
  writedownCase "writedown-goodwill-too-fast" "Ein erworbener Geschäftswert mit nicht schätzbarer Nutzungsdauer wird über drei Jahre abgeschrieben."
    { writedown with assetClass := .acquiredGoodwill, lifeReliable := .no },
  writedownCase "writedown-permanent-missing" "Trotz dauernder Wertminderung steht der Gegenstand über dem beizulegenden Wert."
    { writedown with carrying := 50000 },
  writedownCase "writedown-nonpermanent-tangible" "Eine Sachanlage wird bei nicht dauernder Wertminderung abgeschrieben."
    { writedown with nonPermanentWritedown := true, permanentImpairment := .no },
  writedownCase "writedown-nonpermanent-financial" "Eine Finanzanlage wird bei nicht dauernder Wertminderung abgeschrieben."
    { writedown with assetClass := .financialFixed, nonPermanentWritedown := true, permanentImpairment := .no },
  writedownCase "writedown-current-market" "Das Umlaufvermögen steht zum niedrigeren Marktpreis." current,
  writedownCase "writedown-current-above-market" "Das Umlaufvermögen steht über dem Marktpreis." { current with carrying := 8000 },
  writedownCase "writedown-current-no-market" "Ohne Marktpreis steht das Umlaufvermögen zum niedrigeren beizulegenden Wert."
    { current with marketPrice := none, carrying := 7500 },
  writedownCase "writedown-write-up-missing" "Nach Wegfall der Gründe ist nicht zugeschrieben."
    { writedown with previouslyWrittenDown := true, reasonsPersist := .no, carrying := 40000, continuedCost := 50000, attributableValue := 48000 },
  writedownCase "writedown-write-up-done" "Nach Wegfall der Gründe ist auf den niedrigeren Betrag von fortgeführten Kosten und Wert zugeschrieben."
    { writedown with previouslyWrittenDown := true, reasonsPersist := .no, carrying := 48000, continuedCost := 50000, attributableValue := 48000 },
  writedownCase "writedown-goodwill-up" "Ein Geschäftswert ist nach früherer Abschreibung wieder zugeschrieben."
    { writedown with assetClass := .acquiredGoodwill, previouslyWrittenDown := true, carrying := 45000, lowerValue := 40000 },
  hedgeCase "hedge-regular" "Wertänderungen von 100 und 90 gleichen sich bis auf 10 aus; nur 10 sind als Verlust berücksichtigt." hedge,
  hedgeCase "hedge-full-loss" "Der gesamte Verlust von 100 ist trotz Ausgleichs berücksichtigt." { hedge with recognisedLoss := 100 },
  hedgeCase "hedge-commodity-forward" "Ein Warentermingeschäft sichert den Posten ab."
    { hedge with instrument := .commodityForward },
  hedgeCase "hedge-plain-goods" "Das Sicherungsmittel ist kein Finanzinstrument." { hedge with instrument := .plainGoods },
  hedgeCase "hedge-too-long" "Die Ausnahme gilt über den Zeitraum des Ausgleichs hinaus."
    { hedge with exemptionUntil := date("2026-09-30") },
  acquisitionCase "acquisition-regular" "Kaufpreis, Nebenkosten und nachträgliche Kosten sind abzüglich Preisminderung angesetzt." acquisition,
  acquisitionCase "acquisition-no-reduction" "Die Preisminderung ist nicht abgesetzt." { acquisition with recorded := 11200 },
  acquisitionCase "acquisition-without-ancillary" "Nebenkosten sind nicht angesetzt." { acquisition with recorded := 10300 },
  productionCase "production-regular" "Herstellungskosten mit Pflichtbestandteilen und Verwaltungskosten; Entwicklungsaufwand ist aktiviert." production,
  productionCase "production-too-low" "Pflichtbestandteile sind nicht vollständig einbezogen." { production with included := 10000 },
  productionCase "production-too-high" "Über die Wahlbestandteile hinaus sind Kosten einbezogen." { production with included := 12000 },
  productionCase "production-research-included" "Forschungskosten sind einbezogen." { production with researchIncluded := 200 },
  productionCase "production-interest-included" "Fremdkapitalzinsen während der Herstellung sind einbezogen."
    { production with interestOption := true, interestIncluded := 300, included := 11500, interestInProduction := 300 },
  productionCase "production-interest-excess" "Es sind mehr Zinsen einbezogen als auf die Herstellung entfallen."
    { production with interestOption := true, interestIncluded := 400, included := 11600, interestInProduction := 300 },
  productionCase "production-inseparable" "Forschung und Entwicklung sind nicht unterscheidbar, der Aufwand ist aktiviert."
    { production with inseparable := .yes },
  productionCase "production-no-development" "Der als Entwicklung bezeichnete Aufwand wendet kein Wissen an."
    { production with applicationOfKnowledge := .no },
  fairValueCase "fair-value-regular" "Der Zeitwert entspricht dem Marktpreis." fairValue,
  fairValueCase "fair-value-by-method" "Ohne aktiven Markt gilt der nach anerkannter Methode ermittelte Zeitwert."
    { fairValue with activeMarket := .no, fairValue := 4800, methodValue := some 4800 },
  fairValueCase "fair-value-undeterminable" "Ein Zeitwert ist nicht ermittelbar, die Kosten werden fortgeführt."
    { fairValue with determinable := .no, activeMarket := .no, methodValue := none, fairValue := 0 },
  fairValueCase "fair-value-last-known" "Ein Zeitwert ist nicht ermittelbar; der zuletzt ermittelte gilt als Kosten."
    { fairValue with determinable := .no, activeMarket := .no, methodValue := none, lastFairValue := some 4600, costBasis := 4600 },
  fairValueCase "fair-value-wrong" "Der angesetzte Zeitwert weicht vom Marktpreis ab." { fairValue with fairValue := 4900 },
  simplificationCase "simplification-regular" "Nach Fifo verbleiben 150 Stück im Wert von 2 100 Euro; Festwert und Gruppenbewertung sind zulässig." simplification,
  simplificationCase "simplification-lifo" "Nach Lifo verbleiben 150 Stück im Wert von 1 650 Euro."
    { simplification with flow := .lifo, recordedStock := 1600 },
  simplificationCase "simplification-wrong-flow" "Der Bestand ist nach Lifo bewertet, obwohl Fifo unterstellt wird."
    { simplification with recordedStock := 1600 },
  simplificationCase "simplification-not-gob" "Die Verbrauchsfolge entspricht nicht den Grundsätzen ordnungsmäßiger Buchführung."
    { simplification with gob := .no },
  simplificationCase "simplification-fixed-unstable" "Der Festwert wird bei sich stark ändernden Beständen angesetzt."
    { simplification with stableStock := .no },
  simplificationCase "simplification-group-wrong-average" "Der Gruppenwert weicht vom gewogenen Durchschnitt ab."
    { simplification with unitValue := 13 },
  currencyCase "currency-regular" "10 000 Fremdwährungseinheiten sind zu 0,92 Euro mit 9 200 Euro umgerechnet; Restlaufzeit unter einem Jahr." currency,
  currencyCase "currency-wrong-amount" "Der Euro-Betrag weicht vom umgerechneten Betrag ab." { currency with recorded := 9300 },
  currencyCase "currency-wrong-kind" "Es wird mit einem Durchschnittskurs statt dem Kassamittelkurs umgerechnet."
    { currency with rateKind := .other },
  currencyCase "currency-long-gain" "Ein unrealisierter Gewinn wird bei Restlaufzeit über einem Jahr ausgewiesen."
    { currency with dueDate := date("2028-12-31") },
  currencyCase "currency-long-no-gain" "Bei Restlaufzeit über einem Jahr bleibt es bei den Anschaffungskosten."
    { currency with dueDate := date("2028-12-31"), recorded := 9000, rateMicro := 900000 },
  retentionCase "retention-accounts" "Der Jahresabschluss wird zehn Jahre bis zum 31.12.2036 aufbewahrt." retention,
  retentionCase "retention-accounts-short" "Der Jahresabschluss wird nur bis zum 30.12.2036 aufbewahrt."
    { retention with keptUntil := date("2036-12-30") },
  retentionCase "retention-accounts-start-wrong" "Die Frist wird ab dem Aufstellungstag statt ab Jahresschluss gezählt."
    { retention with countedFrom := date("2026-03-20") },
  retentionCase "retention-letter" "Ein empfangener Handelsbrief wird sechs Jahre aufbewahrt." letter,
  retentionCase "retention-letter-short" "Ein empfangener Handelsbrief wird nur bis 2031 aufbewahrt." { letter with keptUntil := date("2031-12-31") },
  retentionCase "retention-letter-private" "Ein Schreiben ohne Bezug zu einem Handelsgeschäft ist nicht aufbewahrt."
    { letter with concernsTransaction := .no, orderly := .no },
  retentionCase "retention-voucher" "Ein Buchungsbeleg wird acht Jahre bis zum 31.12.2034 aufbewahrt." voucher,
  retentionCase "retention-voucher-short" "Ein Buchungsbeleg wird nur sieben Jahre aufbewahrt." { voucher with keptUntil := date("2033-12-31") },
  retentionCase "retention-voucher-bank" "Ein Kreditinstitut hebt Buchungsbelege nur acht Jahre auf."
    { voucher with institution := .creditInstitution },
  retentionCase "retention-voucher-securities" "Ein Wertpapierinstitut hebt Buchungsbelege zehn Jahre auf."
    { voucher with institution := .securitiesFirm, keptUntil := date("2036-12-31") },
  retentionCase "retention-voucher-insurer" "Ein Versicherer hebt Buchungsbelege zehn Jahre auf."
    { voucher with institution := .insurer, keptUntil := date("2036-12-31") },
  retentionCase "retention-books" "Die Handelsbücher werden geordnet aufbewahrt; Frist ab letzter Eintragung."
    { retention with kind := .books, trigger := date("2026-12-30"), countedFrom := date("2026-12-31") },
  retentionCase "retention-books-unordered" "Die Handelsbücher sind nicht geordnet aufbewahrt."
    { retention with kind := .books, orderly := .no },
  retentionCase "retention-inventory" "Das Inventar wird zehn Jahre aufbewahrt." { retention with kind := .inventory },
  retentionCase "retention-individual-accounts" "Der Einzelabschluss nach § 325 Absatz 2a wird zehn Jahre aufbewahrt."
    { retention with kind := .individualAccounts },
  retentionCase "retention-letter-start-wrong" "Die Frist für einen Handelsbrief wird ab Empfangstag gezählt."
    { letter with countedFrom := date("2026-05-12") },
  retentionCase "retention-voucher-start-wrong" "Die Frist für einen Beleg wird ab Entstehungstag gezählt."
    { voucher with countedFrom := date("2026-05-12") },
  retentionCase "retention-accounts-reproduction" "Der Jahresabschluss wird nur als Bildträgerwiedergabe aufbewahrt."
    { retention with reproductionOnly := true },
  retentionCase "retention-letter-reproduction" "Ein empfangener Handelsbrief wird als lesbare Bildwiedergabe aufbewahrt."
    { letter with reproductionOnly := true },
  retentionCase "retention-letter-reproduction-bad" "Die Wiedergabe des Briefs entspricht nicht den Grundsätzen, stimmt nicht überein und ist nicht lesbar."
    { letter with reproductionOnly := true, gob := .no, visualMatch := .no, availableReadable := .no },
  retentionCase "retention-printout" "Daten werden als Ausdruck aufbewahrt, die auf Datenträgern hergestellt wurden."
    { retention with printedInsteadOfCarrier := true },
  retentionCase "retention-printout-not-made-on-carrier" "Ein Ausdruck ersetzt Unterlagen, die nicht auf Datenträgern hergestellt wurden."
    { retention with printedInsteadOfCarrier := true, madeOnCarrier := .no },
  productionOrderCase "production-order-regular" "Das Gericht ordnet im Rechtsstreit von Amts wegen die Vorlegung an." court,
  productionOrderCase "production-order-no-order" "Es liegt keine Anordnung des Gerichts vor." { court with orderByCourt := .no },
  productionOrderCase "production-order-zpo-displaced" "Die Pflicht nach der Zivilprozessordnung wird durch § 258 verdrängt."
    { court with zpoDutyDisplaced := true },
  productionOrderCase "production-order-whole-book" "Im Rechtsstreit wird der ganze Inhalt eingesehen."
    { court with inspected := .wholeContent },
  productionOrderCase "production-order-no-excerpt" "Ein geeigneter Auszug wird nicht gefertigt." { court with excerptMade := false },
  productionOrderCase "production-order-overdisclosure" "Der übrige Inhalt wird offengelegt, obwohl dies nicht nötig ist."
    { court with neededForProperKeeping := .no },
  productionOrderCase "production-order-division" "Bei einer Erbauseinandersetzung ordnet das Gericht die Vorlegung des ganzen Inhalts an." division,
  productionOrderCase "production-order-division-ordinary" "In einem gewöhnlichen Rechtsstreit wird die Vorlegung des ganzen Inhalts angeordnet."
    { division with assetDivision := .no }
]

end Examples

def package : Package := ⟨"valuation", "Rückstellungen, Bewertung, Aufbewahrung und Vorlegung nach §§ 249–260 HGB", Examples.cases⟩

end GermanLegalLean.HGB.Valuation
