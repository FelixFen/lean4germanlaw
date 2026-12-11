import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.HGB.CorporateAccountsScope

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)

abbrev Day := BGB.Deadlines.Date

/-! ### Quellen -/

abbrev annexSource := "hgb.264.1.1.annex-and-management-report"
abbrev cashFlowSource := "hgb.264.1.2.cash-flow-and-equity-statement-for-capital-market-companies"
abbrev deadlineSource := "hgb.264.1.3.prepare-within-three-months"
abbrev smallReportSource := "hgb.264.1.4.1.small-companies-need-no-management-report"
abbrev smallDeadlineSource := "hgb.264.1.4.2.small-companies-up-to-six-months"
abbrev microAnnexSource := "hgb.264.1.5.micro-entities-need-no-annex-with-details-below-balance-sheet"
abbrev identSource := "hgb.264.1a.1.firm-seat-court-and-number"
abbrev liquidationSource := "hgb.264.1a.2.liquidation-stated"
abbrev trueFairSource := "hgb.264.2.1.true-and-fair-view"
abbrev extraSource := "hgb.264.2.2.additional-notes-in-special-circumstances"
abbrev oathSource := "hgb.264.2.3.issuers-declaration-of-true-and-fair-view"
abbrev microExtraSource := "hgb.264.2.4.micro-entities-additional-notes-below-balance-sheet"
abbrev presumptionSource := "hgb.264.2.5.presumption-for-micro-entities"
abbrev subsidiarySource := "hgb.264.3.1.subsidiary-need-not-apply-the-rules"
abbrev consentSource := "hgb.264.3.1.1.all-partners-consent"
abbrev guaranteeSource := "hgb.264.3.1.2.parent-guarantees-obligations"
abbrev directivesSource := "hgb.264.3.1.3.group-accounts-under-directives"
abbrev notesSource := "hgb.264.3.1.4.exemption-stated-in-group-notes"
abbrev disclosureSource := "hgb.264.3.1.5.documents-disclosed"
abbrev parentRouteSource := "hgb.264.3.2.parent-disclosure-suffices-if-findable"
abbrev languageSource := "hgb.264.3.3.parent-disclosure-in-german-or-english-or-translated"
abbrev publgSource := "hgb.264.4.1.no-exemption-under-publg-option"
abbrev partnershipSource := "hgb.264a.1.1.partnerships-without-natural-person-apply-the-rules"
abbrev naturalSource := "hgb.264a.1.1.1.no-liable-partner-is-natural-person"
abbrev behindSource := "hgb.264a.1.1.2.no-liable-partner-is-partnership-with-natural-person"
abbrev chainSource := "hgb.264a.1.1.chain-of-companies-continues"
abbrev organSource := "hgb.264a.2.1.organ-members-are-legal-representatives"
abbrev partnershipReliefSource := "hgb.264b.1.1.partnership-exempt-from-accounts-audit-and-disclosure"
abbrev reliefGroupSource := "hgb.264b.1.1.1.included-in-group-accounts-of-partner-or-parent"
abbrev reliefDirectivesSource := "hgb.264b.1.1.2.group-accounts-under-directives"
abbrev reliefNotesSource := "hgb.264b.1.1.3.exemption-stated-in-group-notes"
abbrev reliefDisclosureSource := "hgb.264b.1.1.4.1.group-documents-disclosed"
abbrev reliefRouteSource := "hgb.264b.1.1.4.2.parent-route-and-language-apply-accordingly"
abbrev marketSource := "hgb.264d.1.1.capital-market-oriented-if-organised-market-or-admission"
abbrev marketUseSource := "hgb.264d.1.1.1.uses-an-organised-market"
abbrev marketAdmissionSource := "hgb.264d.1.1.2.admission-to-organised-market-applied-for"
abbrev smallSource := "hgb.267.1.1.small-two-of-three-not-exceeded"
abbrev smallBalanceSource := "hgb.267.1.1.1.balance-sheet-total-7500000"
abbrev smallRevenueSource := "hgb.267.1.1.2.revenue-15000000"
abbrev smallStaffSource := "hgb.267.1.1.3.fifty-employees"
abbrev mediumSource := "hgb.267.2.1.medium-exceeds-small-and-stays-below-large"
abbrev mediumBalanceSource := "hgb.267.2.1.1.balance-sheet-total-25000000"
abbrev mediumRevenueSource := "hgb.267.2.1.2.revenue-50000000"
abbrev mediumStaffSource := "hgb.267.2.1.3.two-hundred-fifty-employees"
abbrev largeSource := "hgb.267.3.1.large-exceeds-two-medium-limits"
abbrev alwaysLargeSource := "hgb.267.3.2.capital-market-companies-always-large"
abbrev twoYearsSource := "hgb.267.4.1.two-consecutive-year-ends"
abbrev formationSource := "hgb.267.4.2.formation-or-conversion-first-year-end"
abbrev changeOfFormSource := "hgb.267.4.3.change-of-legal-form-keeps-two-year-rule"
abbrev balanceSumSource := "hgb.267.4a.1.balance-sheet-total-items-a-to-e"
abbrev deficitSource := "hgb.267.4a.2.asset-side-deficit-excluded"
abbrev employeesSource := "hgb.267.5.1.average-employees-from-four-quarter-dates"
abbrev microSource := "hgb.267a.1.1.micro-two-of-three-not-exceeded"
abbrev microBalanceSource := "hgb.267a.1.1.1.balance-sheet-total-450000"
abbrev microRevenueSource := "hgb.267a.1.1.2.revenue-900000"
abbrev microStaffSource := "hgb.267a.1.1.3.ten-employees"
abbrev microYearsSource := "hgb.267a.1.2.paragraph-267-4-to-6-apply-accordingly"
abbrev microReliefsSource := "hgb.267a.2.1.small-company-rules-apply-accordingly"
abbrev excludedSource := "hgb.267a.3.1.excluded-entities"
abbrev investmentSource := "hgb.267a.3.1.1.investment-companies"
abbrev participationSource := "hgb.267a.3.1.2.participation-companies"
abbrev holdingSource := "hgb.267a.3.1.3.pure-holding-companies"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

/-- Gemeinsame Eingaben jeder Prüfung. -/
structure Ctx where
  name : String
  atTime : Moment
  pinnedVersionApplies : Evidence := .unknown
  /-- Die Gesellschaft ist eine Kapitalgesellschaft. -/
  capitalCompany : Evidence := .unknown
  deriving Repr

def Ctx.base (c : Ctx) (source : String) : Guard := .all [
  .check "Der Gegenstand der Prüfung ist bezeichnet" (!c.name.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" c.pinnedVersionApplies [source]]

def Ctx.scope (c : Ctx) (source : String) : Guard := .all [
  c.base source,
  .fact "Es handelt sich um eine Kapitalgesellschaft" c.capitalCompany [source]]

/-- Die Tatsache ist festgestellt, gleich in welcher Richtung. -/
private def decided (label : String) (e : Evidence) (sources : List String) : Guard :=
  .any [.fact label e sources, .deny (.fact label e sources)]

private def before (a b : Day) : Bool := compare a b == .lt
private def notAfter (a b : Day) : Bool := compare a b != .gt
private def sameDay (a b : Day) : Bool := compare a b == .eq

/-! ### § 264d: Kapitalmarktorientierung -/

structure Market where
  /-- Die Gesellschaft nimmt durch ausgegebene Wertpapiere einen organisierten Markt in Anspruch. -/
  organisedMarketUsed : Evidence := .unknown
  /-- Die Zulassung solcher Wertpapiere zum Handel ist beantragt. -/
  admissionApplied : Evidence := .unknown
  deriving Repr

def Market.oriented (m : Market) : Bool := m.organisedMarketUsed == .yes || m.admissionApplied == .yes

def Market.guard (m : Market) (source : String) : Guard := .any [
  .fact "Die Gesellschaft nimmt durch ausgegebene Wertpapiere einen organisierten Markt in Anspruch" m.organisedMarketUsed [source],
  .fact "Die Zulassung ausgegebener Wertpapiere zum Handel an einem organisierten Markt ist beantragt" m.admissionApplied [source]]

structure MarketCheck extends Ctx where
  market : Market := {}
  deriving Repr

def MarketCheck.findings (a : MarketCheck) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "market" [marketSource] "Die Kapitalgesellschaft ist kapitalmarktorientiert"
     (.all [a.scope marketSource, a.market.guard marketSource]),
   b "market-use" [marketUseSource] "Die Kapitalgesellschaft nimmt einen organisierten Markt in Anspruch"
     (.all [a.scope marketUseSource,
            .fact "Die Gesellschaft nimmt durch ausgegebene Wertpapiere einen organisierten Markt in Anspruch" a.market.organisedMarketUsed [marketUseSource]]),
   b "market-admission" [marketAdmissionSource] "Die Kapitalgesellschaft hat die Zulassung ihrer Wertpapiere zum organisierten Markt beantragt"
     (.all [a.scope marketAdmissionSource,
            .fact "Die Zulassung ausgegebener Wertpapiere zum Handel an einem organisierten Markt ist beantragt" a.market.admissionApplied [marketAdmissionSource]])]

/-! ### §§ 267, 267a: Größenklassen -/

inductive Base where
  | small | medium | large
  deriving BEq, DecidableEq, Repr

inductive SizeClass where
  | micro | small | medium | large
  deriving BEq, DecidableEq, Repr

/-- Beschäftigte an einem der vier Zählstichtage. -/
structure Quarter where
  day : Day
  domestic : Nat
  abroad : Nat
  /-- Zu ihrer Berufsausbildung Beschäftigte (in den beiden Zahlen enthalten). -/
  apprentices : Nat
  deriving Repr

/-- Zahlen zu einem Abschlussstichtag; Beträge in Euro. -/
structure Figures where
  fixedAssets : Nat := 0
  currentAssets : Nat := 0
  prepaidExpenses : Nat := 0
  deferredTaxAssets : Nat := 0
  pensionSurplus : Nat := 0
  /-- Auf der Aktivseite ausgewiesener Fehlbetrag (§ 268 Absatz 3), nicht Teil der Posten A bis E. -/
  deficit : Nat := 0
  /-- Von der Gesellschaft für die Prüfung der Größenmerkmale angesetzte Bilanzsumme. -/
  claimedBalanceSum : Nat := 0
  revenue : Nat := 0
  /-- Zahl der Monate, auf die sich die angesetzten Umsatzerlöse beziehen. -/
  revenueMonths : Nat := 12
  quarters : List Quarter := []
  /-- Von der Gesellschaft angesetzte Summe der Beschäftigtenzahlen der vier Zählstichtage. -/
  claimedEmployeeSum : Nat := 0
  deriving Repr

/-- Bilanzsumme: die Posten A bis E des § 266 Absatz 2, ohne Fehlbetrag. -/
def Figures.balanceSum (f : Figures) : Nat :=
  f.fixedAssets + f.currentAssets + f.prepaidExpenses + f.deferredTaxAssets + f.pensionSurplus

def Quarter.counted (q : Quarter) : Nat := q.domestic + q.abroad - q.apprentices

/-- Summe der vier Beschäftigtenzahlen; ihr vierter Teil ist die durchschnittliche Zahl der Arbeitnehmer. -/
def Figures.headcountSum (f : Figures) : Nat := (f.quarters.map Quarter.counted).sum

/-- Zählstichtage sind der 31. März, 30. Juni, 30. September und 31. Dezember. -/
def Figures.quarterDatesOk (f : Figures) : Bool :=
  match f.quarters with
  | [a, b, c, d] =>
    sameDay a.day (Std.Time.PlainDate.ofYearMonthDayClip a.day.year 3 31) &&
    sameDay b.day (Std.Time.PlainDate.ofYearMonthDayClip b.day.year 6 30) &&
    sameDay c.day (Std.Time.PlainDate.ofYearMonthDayClip c.day.year 9 30) &&
    sameDay d.day (Std.Time.PlainDate.ofYearMonthDayClip d.day.year 12 31)
  | _ => false

/-- Zahl der überschrittenen Merkmale; der Durchschnitt über der Grenze entspricht der Summe über dem Vierfachen. -/
def Figures.over (f : Figures) (balance revenue staff : Nat) : Nat :=
  (if balance < f.balanceSum then 1 else 0) + (if revenue < f.revenue then 1 else 0) + (if 4 * staff < f.headcountSum then 1 else 0)

def Figures.overSmall (f : Figures) : Nat := f.over 7500000 15000000 50
def Figures.overMedium (f : Figures) : Nat := f.over 25000000 50000000 250
def Figures.overMicro (f : Figures) : Nat := f.over 450000 900000 10

/-- Die Größenklasse allein nach den Merkmalen eines Stichtags. -/
def Figures.baseAt (f : Figures) : Base :=
  if 2 ≤ f.overMedium then .large else if 2 ≤ f.overSmall then .medium else .small

def Figures.microAt (f : Figures) : Bool := f.overSmall ≤ 1 && f.overMicro ≤ 1

structure Sizing extends Ctx where
  market : Market := {}
  current : Figures
  /-- Zahlen des vorhergehenden Abschlussstichtags. -/
  prior : Option Figures := none
  previousBase : Base := .small
  previousMicro : Bool := false
  /-- Umwandlung oder Neugründung vor diesem Stichtag. -/
  formation : Evidence := .unknown
  formwechsel : Evidence := .unknown
  /-- Der formwechselnde Rechtsträger war eine Kapitalgesellschaft oder eine Personenhandelsgesellschaft nach § 264a Absatz 1. -/
  formerLegalFormExempt : Evidence := .unknown
  investment : Evidence := .unknown
  participation : Evidence := .unknown
  holding : Evidence := .unknown
  otherRegulation : Evidence := .unknown
  deriving Repr

def Sizing.formwechselKept (a : Sizing) : Bool := a.formwechsel == .yes && a.formerLegalFormExempt == .yes

/-- Der erste Abschlussstichtag nach Umwandlung oder Neugründung ist maßgeblich. -/
def Sizing.firstYear (a : Sizing) : Bool := a.formation == .yes && !a.formwechselKept

def Sizing.twoYearBase (a : Sizing) : Base :=
  match a.prior with
  | some p => if p.baseAt == a.current.baseAt then a.current.baseAt else a.previousBase
  | none => a.previousBase

def Sizing.sameBaseTwice (a : Sizing) : Bool :=
  match a.prior with
  | some p => p.baseAt == a.current.baseAt
  | none => false

def Sizing.baseEff (a : Sizing) : Base :=
  if a.market.oriented then .large else if a.firstYear then a.current.baseAt else a.twoYearBase

def Sizing.excluded (a : Sizing) : Bool := a.investment == .yes || a.participation == .yes || a.holding == .yes

def Sizing.microTwice (a : Sizing) : Bool :=
  match a.prior with
  | some p => p.microAt == a.current.microAt
  | none => false

def Sizing.microRaw (a : Sizing) : Bool :=
  if a.firstYear then a.current.microAt else if a.microTwice then a.current.microAt else a.previousMicro

def Sizing.microEff (a : Sizing) : Bool :=
  !a.market.oriented && !a.excluded && a.baseEff == .small && a.microRaw

def Sizing.sizeClass (a : Sizing) : SizeClass :=
  match a.baseEff with
  | .large => .large
  | .medium => .medium
  | .small => if a.microEff then .micro else .small

def Sizing.isSmall (a : Sizing) : Bool := a.sizeClass == .small || a.sizeClass == .micro

def Sizing.fourDates (a : Sizing) (source : String) : Guard :=
  .check "Die Zahl der Arbeitnehmer ist aus den vier Zählstichtagen ermittelt" (a.current.quarters.length == 4)

def Sizing.small1 (a : Sizing) : Guard := .all [
  a.scope smallSource, a.fourDates smallSource,
  .check "Mindestens zwei der drei Merkmale des Absatzes 1 werden nicht überschritten" (a.current.overSmall ≤ 1)]

def Sizing.smallBalance (a : Sizing) : Guard := .all [
  a.scope smallBalanceSource,
  .check "Die Bilanzsumme überschreitet 7 500 000 Euro nicht" (a.current.balanceSum ≤ 7500000)]

def Sizing.smallRevenue (a : Sizing) : Guard := .all [
  a.scope smallRevenueSource,
  .check "Die Umsatzerlöse beziehen sich auf die zwölf Monate vor dem Abschlussstichtag" (a.current.revenueMonths == 12),
  .check "Die Umsatzerlöse überschreiten 15 000 000 Euro nicht" (a.current.revenue ≤ 15000000)]

def Sizing.smallStaff (a : Sizing) : Guard := .all [
  a.scope smallStaffSource, a.fourDates smallStaffSource,
  .check "Im Jahresdurchschnitt sind höchstens fünfzig Arbeitnehmer beschäftigt" (a.current.headcountSum ≤ 4 * 50)]

def Sizing.medium (a : Sizing) : Guard := .all [
  a.scope mediumSource, a.fourDates mediumSource,
  .check "Mindestens zwei der drei Merkmale des Absatzes 1 werden überschritten" (2 ≤ a.current.overSmall),
  .check "Mindestens zwei der drei Merkmale des Absatzes 2 werden nicht überschritten" (a.current.overMedium ≤ 1)]

def Sizing.mediumBalance (a : Sizing) : Guard := .all [
  a.scope mediumBalanceSource,
  .check "Die Bilanzsumme überschreitet 25 000 000 Euro nicht" (a.current.balanceSum ≤ 25000000)]

def Sizing.mediumRevenue (a : Sizing) : Guard := .all [
  a.scope mediumRevenueSource,
  .check "Die Umsatzerlöse beziehen sich auf die zwölf Monate vor dem Abschlussstichtag" (a.current.revenueMonths == 12),
  .check "Die Umsatzerlöse überschreiten 50 000 000 Euro nicht" (a.current.revenue ≤ 50000000)]

def Sizing.mediumStaff (a : Sizing) : Guard := .all [
  a.scope mediumStaffSource, a.fourDates mediumStaffSource,
  .check "Im Jahresdurchschnitt sind höchstens zweihundertfünfzig Arbeitnehmer beschäftigt" (a.current.headcountSum ≤ 4 * 250)]

def Sizing.large (a : Sizing) : Guard := .all [
  a.scope largeSource, a.fourDates largeSource,
  .check "Mindestens zwei der drei Merkmale des Absatzes 2 werden überschritten" (2 ≤ a.current.overMedium)]

def Sizing.alwaysLarge (a : Sizing) : Guard := .all [
  a.scope alwaysLargeSource,
  a.market.guard alwaysLargeSource,
  .check "Die Gesellschaft ist als große Kapitalgesellschaft eingestuft" (a.sizeClass == .large)]

def Sizing.twoYears (a : Sizing) : Guard := .all [
  a.scope twoYearsSource,
  decided "Es liegt eine Umwandlung oder Neugründung vor" a.formation [twoYearsSource],
  .check "Der erste Stichtag nach Umwandlung oder Neugründung ist nicht maßgeblich" (!a.firstYear),
  .check "Zahlen des vorhergehenden Abschlussstichtags liegen vor" a.prior.isSome,
  .check "Die Klasse ergibt sich an beiden aufeinanderfolgenden Stichtagen" a.sameBaseTwice,
  .check "Die angewandte Klasse ist die der beiden Stichtage" (a.baseEff == a.current.baseAt)]

def Sizing.formationRule (a : Sizing) : Guard := .all [
  a.scope formationSource,
  .fact "Es liegt eine Umwandlung oder Neugründung vor" a.formation [formationSource],
  .deny (.all [.fact "Es liegt ein Formwechsel vor" a.formwechsel [formationSource],
               .fact "Der formwechselnde Rechtsträger war eine Kapitalgesellschaft oder Personenhandelsgesellschaft nach § 264a Absatz 1" a.formerLegalFormExempt [formationSource]]),
  .check "Die angewandte Klasse ergibt sich schon am ersten Stichtag" (a.baseEff == a.current.baseAt)]

def Sizing.changeOfForm (a : Sizing) : Guard := .all [
  a.scope changeOfFormSource,
  .fact "Es liegt ein Formwechsel vor" a.formwechsel [changeOfFormSource],
  .fact "Der formwechselnde Rechtsträger war eine Kapitalgesellschaft oder Personenhandelsgesellschaft nach § 264a Absatz 1" a.formerLegalFormExempt [changeOfFormSource],
  .check "Die Klasse folgt der Regel der zwei aufeinanderfolgenden Stichtage" (a.baseEff == a.twoYearBase)]

def Sizing.balanceItems (a : Sizing) : Guard := .all [
  a.base balanceSumSource,
  .check "Die angesetzte Bilanzsumme besteht aus den Posten A bis E des § 266 Absatz 2" (a.current.claimedBalanceSum == a.current.balanceSum)]

def Sizing.deficitExcluded (a : Sizing) : Guard := .all [
  a.base deficitSource,
  .check "Ein auf der Aktivseite ausgewiesener Fehlbetrag ist nicht in die Bilanzsumme einbezogen"
    (a.current.deficit == 0 || a.current.claimedBalanceSum != a.current.balanceSum + a.current.deficit)]

def Sizing.employees (a : Sizing) : Guard := .all [
  a.base employeesSource,
  .check "Es sind genau die vier Zählstichtage angegeben" (a.current.quarters.length == 4),
  .check "Die Zählstichtage sind der 31. März, 30. Juni, 30. September und 31. Dezember" a.current.quarterDatesOk,
  .check "Angesetzt ist die Summe der Beschäftigten mit Ausland und ohne Auszubildende" (a.current.claimedEmployeeSum == a.current.headcountSum)]

def Sizing.micro (a : Sizing) : Guard := .all [
  a.scope microSource, a.fourDates microSource,
  .check "Die Gesellschaft ist eine kleine Kapitalgesellschaft" (a.current.overSmall ≤ 1),
  .check "Mindestens zwei der drei Merkmale des § 267a Absatz 1 werden nicht überschritten" (a.current.overMicro ≤ 1)]

def Sizing.microBalance (a : Sizing) : Guard := .all [
  a.scope microBalanceSource,
  .check "Die Bilanzsumme überschreitet 450 000 Euro nicht" (a.current.balanceSum ≤ 450000)]

def Sizing.microRevenue (a : Sizing) : Guard := .all [
  a.scope microRevenueSource,
  .check "Die Umsatzerlöse beziehen sich auf die zwölf Monate vor dem Abschlussstichtag" (a.current.revenueMonths == 12),
  .check "Die Umsatzerlöse überschreiten 900 000 Euro nicht" (a.current.revenue ≤ 900000)]

def Sizing.microStaff (a : Sizing) : Guard := .all [
  a.scope microStaffSource, a.fourDates microStaffSource,
  .check "Im Jahresdurchschnitt sind höchstens zehn Arbeitnehmer beschäftigt" (a.current.headcountSum ≤ 4 * 10)]

def Sizing.microYears (a : Sizing) : Guard := .all [
  a.scope microYearsSource,
  .check "Die Gesellschaft ist als Kleinstkapitalgesellschaft eingestuft" (a.sizeClass == .micro),
  .check "Die Merkmale sind am ersten Stichtag oder an zwei aufeinanderfolgenden Stichtagen unterschritten"
    (a.current.microAt && (a.firstYear || (match a.prior with | some p => p.microAt | none => false)))]

def Sizing.microReliefs (a : Sizing) : Guard := .all [
  a.scope microReliefsSource,
  .check "Die Gesellschaft ist eine Kleinstkapitalgesellschaft" (a.sizeClass == .micro),
  .deny (.fact "Das Gesetz regelt für die Kleinstkapitalgesellschaft etwas anderes" a.otherRegulation [microReliefsSource])]

def Sizing.notExcluded (a : Sizing) : Guard := .all [
  a.scope excludedSource,
  .deny (.fact "Die Gesellschaft ist eine Investmentgesellschaft" a.investment [excludedSource]),
  .deny (.fact "Die Gesellschaft ist eine Unternehmensbeteiligungsgesellschaft" a.participation [excludedSource]),
  .deny (.fact "Die Gesellschaft hat nur den Zweck, Beteiligungen zu erwerben und zu verwalten" a.holding [excludedSource])]

def Sizing.findings (a : Sizing) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "small" [smallSource] "Die Kapitalgesellschaft überschreitet höchstens eines der drei Merkmale einer kleinen Kapitalgesellschaft" a.small1,
   b "small-balance" [smallBalanceSource] "Die Bilanzsumme liegt bei höchstens 7 500 000 Euro" a.smallBalance,
   b "small-revenue" [smallRevenueSource] "Die Umsatzerlöse liegen bei höchstens 15 000 000 Euro" a.smallRevenue,
   b "small-staff" [smallStaffSource] "Im Jahresdurchschnitt sind höchstens fünfzig Arbeitnehmer beschäftigt" a.smallStaff,
   b "medium" [mediumSource] "Die Kapitalgesellschaft überschreitet die kleinen und unterschreitet die großen Merkmale" a.medium,
   b "medium-balance" [mediumBalanceSource] "Die Bilanzsumme liegt bei höchstens 25 000 000 Euro" a.mediumBalance,
   b "medium-revenue" [mediumRevenueSource] "Die Umsatzerlöse liegen bei höchstens 50 000 000 Euro" a.mediumRevenue,
   b "medium-staff" [mediumStaffSource] "Im Jahresdurchschnitt sind höchstens zweihundertfünfzig Arbeitnehmer beschäftigt" a.mediumStaff,
   b "large" [largeSource] "Die Kapitalgesellschaft überschreitet mindestens zwei der drei Merkmale einer mittelgroßen Kapitalgesellschaft" a.large,
   b "always-large" [alwaysLargeSource] "Die kapitalmarktorientierte Kapitalgesellschaft gilt als große" a.alwaysLarge,
   b "two-years" [twoYearsSource] "Die Rechtsfolgen der Größenklasse treten wegen zwei aufeinanderfolgender Stichtage ein" a.twoYears,
   b "formation" [formationSource] "Bei Umwandlung oder Neugründung gilt die Klasse des ersten Abschlussstichtags" a.formationRule,
   b "change-of-form" [changeOfFormSource] "Beim Formwechsel gilt weiterhin die Regel der zwei Stichtage" a.changeOfForm,
   b "balance-items" [balanceSumSource] "Die Bilanzsumme besteht aus den Posten A bis E" a.balanceItems,
   b "deficit" [deficitSource] "Ein Fehlbetrag auf der Aktivseite bleibt außer Ansatz" a.deficitExcluded,
   b "employees" [employeesSource] "Die durchschnittliche Zahl der Arbeitnehmer ist aus vier Zählstichtagen ermittelt" a.employees,
   b "micro" [microSource] "Die kleine Kapitalgesellschaft überschreitet höchstens eines der drei Merkmale einer Kleinstkapitalgesellschaft" a.micro,
   b "micro-balance" [microBalanceSource] "Die Bilanzsumme liegt bei höchstens 450 000 Euro" a.microBalance,
   b "micro-revenue" [microRevenueSource] "Die Umsatzerlöse liegen bei höchstens 900 000 Euro" a.microRevenue,
   b "micro-staff" [microStaffSource] "Im Jahresdurchschnitt sind höchstens zehn Arbeitnehmer beschäftigt" a.microStaff,
   b "micro-years" [microYearsSource] "Die Einstufung als Kleinstkapitalgesellschaft folgt den Regeln über Stichtage und Neugründung" a.microYears,
   b "micro-reliefs" [microReliefsSource] "Die Kleinstkapitalgesellschaft nutzt die Regelungen für kleine Kapitalgesellschaften" a.microReliefs,
   b "not-excluded" [excludedSource, investmentSource, participationSource, holdingSource] "Die Gesellschaft gehört nicht zu den ausgeschlossenen Unternehmen" a.notExcluded,
   b "not-investment" [investmentSource] "Die Gesellschaft ist keine Investmentgesellschaft"
     (.all [a.scope investmentSource, .deny (.fact "Die Gesellschaft ist eine Investmentgesellschaft" a.investment [investmentSource])]),
   b "not-participation" [participationSource] "Die Gesellschaft ist keine Unternehmensbeteiligungsgesellschaft"
     (.all [a.scope participationSource, .deny (.fact "Die Gesellschaft ist eine Unternehmensbeteiligungsgesellschaft" a.participation [participationSource])]),
   b "not-holding" [holdingSource] "Die Gesellschaft ist keine reine Beteiligungsverwaltung"
     (.all [a.scope holdingSource, .deny (.fact "Die Gesellschaft hat nur den Zweck, Beteiligungen zu erwerben und zu verwalten" a.holding [holdingSource])])]

/-! ### § 264: Aufstellung -/

structure Preparation extends Ctx where
  sizing : Sizing
  groupAccountsDuty : Evidence := .unknown
  annexPrepared : Bool := false
  annexUnit : Bool := false
  reportPrepared : Bool := false
  cashFlow : Bool := false
  equityStatement : Bool := false
  microRelief : Bool := false
  isStockCorporation : Evidence := .unknown
  /-- Die in § 268 Absatz 7 genannten Angaben stehen unter der Bilanz. -/
  belowBalanceLiabilities : Evidence := .unknown
  /-- Die in § 285 Nummer 9 Buchstabe c genannten Angaben stehen unter der Bilanz. -/
  belowBalanceAdvances : Evidence := .unknown
  /-- Die in § 160 Absatz 3 Satz 2 des Aktiengesetzes genannten Angaben stehen unter der Bilanz. -/
  belowBalanceOwnShares : Evidence := .unknown
  balanceDate : Day
  preparedOn : Day
  orderlyCourse : Evidence := .unknown
  firm : String := ""
  seat : String := ""
  registerCourt : String := ""
  registerNumber : String := ""
  inLiquidation : Evidence := .unknown
  liquidationStated : Bool := false
  principlesObserved : Evidence := .unknown
  trueAndFair : Evidence := .unknown
  specialCircumstances : Evidence := .unknown
  extraInAnnex : Bool := false
  extraBelowBalance : Bool := false
  domesticIssuer : Evidence := .unknown
  section327a : Evidence := .unknown
  declarationGiven : Bool := false
  microReliefsObserved : Evidence := .unknown
  deriving Repr

def Preparation.sizeCls (a : Preparation) : SizeClass := a.sizing.sizeClass

def Preparation.yearStart (a : Preparation) : Day := a.balanceDate.addDays 1

def Preparation.withinMonths (a : Preparation) (months : Nat) : Bool :=
  notAfter a.yearStart a.preparedOn && before a.preparedOn (a.yearStart.addMonthsClip (.ofNat months))

def Preparation.microUsed (a : Preparation) : Bool := a.sizeCls == .micro && a.microRelief

def Preparation.annex (a : Preparation) : Guard := .all [
  a.scope annexSource,
  .any [.check "Die Kleinstkapitalgesellschaft nimmt die Erleichterung für den Anhang in Anspruch" a.microUsed,
        .all [.check "Der Anhang ist aufgestellt" a.annexPrepared,
              .check "Der Anhang bildet mit Bilanz und Gewinn- und Verlustrechnung eine Einheit" a.annexUnit]],
  .any [.check "Eine kleine Kapitalgesellschaft braucht keinen Lagebericht" a.sizing.isSmall,
        .check "Der Lagebericht ist aufgestellt" a.reportPrepared]]

def Preparation.cashFlowRule (a : Preparation) : Guard := .all [
  a.scope cashFlowSource,
  .any [.deny (a.sizing.market.guard cashFlowSource),
        .fact "Die Gesellschaft ist zur Aufstellung eines Konzernabschlusses verpflichtet" a.groupAccountsDuty [cashFlowSource],
        .all [.check "Die Kapitalflussrechnung ist Teil des Jahresabschlusses" a.cashFlow,
              .check "Der Eigenkapitalspiegel ist Teil des Jahresabschlusses" a.equityStatement]]]

def Preparation.threeMonths (a : Preparation) : Guard := .all [
  a.scope deadlineSource,
  .check "Jahresabschluss und Lagebericht sind in den ersten drei Monaten des Geschäftsjahrs aufgestellt" (a.withinMonths 3)]

def Preparation.noReport (a : Preparation) : Guard := .all [
  a.scope smallReportSource,
  .check "Die Gesellschaft ist eine kleine Kapitalgesellschaft" a.sizing.isSmall]

def Preparation.sixMonths (a : Preparation) : Guard := .all [
  a.scope smallDeadlineSource,
  .check "Die Gesellschaft ist eine kleine Kapitalgesellschaft" a.sizing.isSmall,
  .fact "Die spätere Aufstellung entspricht einem ordnungsgemäßen Geschäftsgang" a.orderlyCourse [smallDeadlineSource],
  .check "Der Jahresabschluss ist in den ersten sechs Monaten des Geschäftsjahrs aufgestellt" (a.withinMonths 6)]

def Preparation.microAnnex (a : Preparation) : Guard := .all [
  a.scope microAnnexSource,
  .check "Die Gesellschaft ist eine Kleinstkapitalgesellschaft" (a.sizeCls == .micro),
  .fact "Die Angaben nach § 268 Absatz 7 stehen unter der Bilanz" a.belowBalanceLiabilities [microAnnexSource],
  .fact "Die Angaben nach § 285 Nummer 9 Buchstabe c stehen unter der Bilanz" a.belowBalanceAdvances [microAnnexSource],
  .any [.deny (.fact "Die Gesellschaft ist eine Aktiengesellschaft" a.isStockCorporation [microAnnexSource]),
        .fact "Die Angaben nach § 160 Absatz 3 Satz 2 des Aktiengesetzes stehen unter der Bilanz" a.belowBalanceOwnShares [microAnnexSource]]]

def Preparation.ident (a : Preparation) : Guard := .all [
  a.scope identSource,
  .check "Die Firma ist angegeben" (!a.firm.isEmpty),
  .check "Der Sitz ist angegeben" (!a.seat.isEmpty),
  .check "Das Registergericht ist angegeben" (!a.registerCourt.isEmpty),
  .check "Die Nummer der Handelsregistereintragung ist angegeben" (!a.registerNumber.isEmpty)]

def Preparation.liquidation (a : Preparation) : Guard := .all [
  a.scope liquidationSource,
  .any [.deny (.fact "Die Gesellschaft befindet sich in Liquidation oder Abwicklung" a.inLiquidation [liquidationSource]),
        .check "Die Liquidation oder Abwicklung ist angegeben" a.liquidationStated]]

def Preparation.trueFair (a : Preparation) : Guard := .all [
  a.scope trueFairSource,
  .fact "Die Grundsätze ordnungsmäßiger Buchführung sind beachtet" a.principlesObserved [trueFairSource],
  .fact "Der Jahresabschluss vermittelt ein den tatsächlichen Verhältnissen entsprechendes Bild" a.trueAndFair [trueFairSource]]

def Preparation.extra (a : Preparation) : Guard := .all [
  a.scope extraSource,
  .any [.deny (.fact "Besondere Umstände verhindern das den tatsächlichen Verhältnissen entsprechende Bild" a.specialCircumstances [extraSource]),
        .check "Zusätzliche Angaben stehen im Anhang" a.extraInAnnex,
        .check "Die Kleinstkapitalgesellschaft macht die Angaben unter der Bilanz" a.microUsed]]

def Preparation.oath (a : Preparation) : Guard := .all [
  a.scope oathSource,
  .any [.deny (.fact "Die Gesellschaft ist Inlandsemittent von Wertpapieren" a.domesticIssuer [oathSource]),
        .fact "Die Gesellschaft ist eine Kapitalgesellschaft im Sinne des § 327a" a.section327a [oathSource],
        .check "Die schriftliche Versicherung ist dem Jahresabschluss beigefügt" a.declarationGiven]]

def Preparation.microExtra (a : Preparation) : Guard := .all [
  a.scope microExtraSource,
  .any [.check "Die Gesellschaft nimmt die Erleichterung nach Absatz 1 Satz 5 nicht in Anspruch" (!a.microUsed),
        .deny (.fact "Besondere Umstände verhindern das den tatsächlichen Verhältnissen entsprechende Bild" a.specialCircumstances [microExtraSource]),
        .check "Zusätzliche Angaben stehen unter der Bilanz" a.extraBelowBalance]]

def Preparation.presumption (a : Preparation) : Guard := .all [
  a.scope presumptionSource,
  .check "Die Gesellschaft ist eine Kleinstkapitalgesellschaft" (a.sizeCls == .micro),
  .check "Die Gesellschaft nimmt Erleichterungen für Kleinstkapitalgesellschaften in Anspruch" a.microRelief,
  .fact "Die Erleichterungen für Kleinstkapitalgesellschaften sind beachtet" a.microReliefsObserved [presumptionSource]]

def Preparation.findings (a : Preparation) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "annex" [annexSource] "Anhang und Lagebericht sind aufgestellt, soweit sie verlangt sind" a.annex,
   b "cash-flow" [cashFlowSource] "Kapitalflussrechnung und Eigenkapitalspiegel sind aufgestellt, soweit sie verlangt sind" a.cashFlowRule,
   b "three-months" [deadlineSource] "Jahresabschluss und Lagebericht sind in den ersten drei Monaten aufgestellt" a.threeMonths,
   b "no-report" [smallReportSource] "Die kleine Kapitalgesellschaft braucht keinen Lagebericht aufzustellen" a.noReport,
   b "six-months" [smallDeadlineSource] "Die kleine Kapitalgesellschaft stellt den Jahresabschluss ordnungsgemäß binnen sechs Monaten auf" a.sixMonths,
   b "micro-annex" [microAnnexSource] "Die Kleinstkapitalgesellschaft braucht keinen Anhang, weil sie die Angaben unter der Bilanz macht" a.microAnnex,
   b "ident" [identSource] "Firma, Sitz, Registergericht und Nummer sind im Jahresabschluss angegeben" a.ident,
   b "liquidation" [liquidationSource] "Die Liquidation oder Abwicklung ist im Jahresabschluss angegeben, soweit sie besteht" a.liquidation,
   b "true-fair" [trueFairSource] "Der Jahresabschluss vermittelt ein den tatsächlichen Verhältnissen entsprechendes Bild" a.trueFair,
   b "extra" [extraSource] "Besondere Umstände sind durch zusätzliche Angaben im Anhang ausgeglichen" a.extra,
   b "oath" [oathSource] "Der Inlandsemittent hat die schriftliche Versicherung beigefügt" a.oath,
   b "micro-extra" [microExtraSource] "Die Kleinstkapitalgesellschaft macht zusätzliche Angaben unter der Bilanz" a.microExtra,
   b "presumption" [presumptionSource] "Der Jahresabschluss der Kleinstkapitalgesellschaft gilt als den Erfordernissen entsprechend" a.presumption]

/-! ### Befreiende Konzernrechnungslegung (§ 264 Absatz 3, § 264b) -/

structure Docs where
  resolution : Evidence := .unknown
  declaration : Evidence := .unknown
  groupAccounts : Evidence := .unknown
  groupReport : Evidence := .unknown
  opinion : Evidence := .unknown
  deriving Repr

structure Relief where
  directiveAccounts : Evidence := .unknown
  directiveAudit : Evidence := .unknown
  inNotes : Evidence := .unknown
  own : Docs := {}
  parent : Docs := {}
  reliesOnParent : Evidence := .unknown
  findable : Evidence := .unknown
  languageOk : Evidence := .unknown
  deriving Repr

def Relief.lawful (r : Relief) (src : String) : Guard := .all [
  .fact "Konzernabschluss und Konzernlagebericht sind im Einklang mit der Richtlinie 2013/34/EU aufgestellt" r.directiveAccounts [src],
  .fact "Konzernabschluss und Konzernlagebericht sind im Einklang mit der Richtlinie 2006/43/EG geprüft" r.directiveAudit [src]]

def Relief.noted (r : Relief) (src : String) : Guard :=
  .fact "Die Befreiung ist im Anhang des Konzernabschlusses des Mutterunternehmens angegeben" r.inNotes [src]

def Relief.doc (r : Relief) (src label : String) (own parent : Evidence) : Guard := .any [
  .fact (label ++ " ist für die Gesellschaft offengelegt") own [src],
  .all [.fact "Die Gesellschaft stützt sich auf die Offenlegung des Mutterunternehmens" r.reliesOnParent [src],
        .fact (label ++ " hat das Mutterunternehmen offengelegt") parent [src],
        .fact "Die Unterlage ist im Unternehmensregister unter der Gesellschaft auffindbar" r.findable [src],
        .fact "Die Unterlage ist deutsch, englisch oder mit beglaubigter deutscher Übersetzung offengelegt" r.languageOk [src]]]

def Relief.threeDocs (r : Relief) (src : String) : Guard := .all [
  r.doc src "Der Konzernabschluss" r.own.groupAccounts r.parent.groupAccounts,
  r.doc src "Der Konzernlagebericht" r.own.groupReport r.parent.groupReport,
  r.doc src "Der Bestätigungsvermerk" r.own.opinion r.parent.opinion]

def Relief.fiveDocs (r : Relief) (src : String) : Guard := .all [
  r.doc src "Der Beschluss der Gesellschafter" r.own.resolution r.parent.resolution,
  r.doc src "Die Erklärung des Mutterunternehmens" r.own.declaration r.parent.declaration,
  r.threeDocs src]

/-- Das Mutterunternehmen hat einzelne Unterlagen offengelegt und die Gesellschaft braucht sie nicht erneut offenzulegen. -/
def Relief.parentRoute (r : Relief) (src : String) : Guard := .any [
  .deny (.fact "Die Gesellschaft stützt sich auf die Offenlegung des Mutterunternehmens" r.reliesOnParent [src]),
  .all [.any [.fact "Das Mutterunternehmen hat den Beschluss offengelegt" r.parent.resolution [src],
              .fact "Das Mutterunternehmen hat die Erklärung offengelegt" r.parent.declaration [src],
              .fact "Das Mutterunternehmen hat den Konzernabschluss offengelegt" r.parent.groupAccounts [src],
              .fact "Das Mutterunternehmen hat den Konzernlagebericht offengelegt" r.parent.groupReport [src],
              .fact "Das Mutterunternehmen hat den Bestätigungsvermerk offengelegt" r.parent.opinion [src]],
        .fact "Die Unterlage ist im Unternehmensregister unter der Gesellschaft auffindbar" r.findable [src]]]

def Relief.language (r : Relief) (src : String) : Guard := .any [
  .deny (.fact "Die Gesellschaft stützt sich auf die Offenlegung des Mutterunternehmens" r.reliesOnParent [src]),
  .fact "Die Unterlage ist deutsch, englisch oder mit beglaubigter deutscher Übersetzung offengelegt" r.languageOk [src]]

structure Exemption extends Ctx where
  market : Market := {}
  includedInGroupAccounts : Evidence := .unknown
  parentInEea : Evidence := .unknown
  allPartnersConsented : Evidence := .unknown
  parentGuarantee : Evidence := .unknown
  relief : Relief := {}
  publgParent : Evidence := .unknown
  publgOption : Evidence := .unknown
  deriving Repr

def Exemption.publgExcluded (a : Exemption) (src : String) : Guard := .all [
  .fact "Das Mutterunternehmen hat einen Konzernabschluss nach dem Publizitätsgesetz aufgestellt" a.publgParent [src],
  .fact "Im Konzernabschluss ist das Wahlrecht des § 13 Absatz 3 Satz 1 des Publizitätsgesetzes ausgeübt" a.publgOption [src]]

def Exemption.consent (a : Exemption) : Guard := .all [
  a.scope consentSource,
  .fact "Alle Gesellschafter haben der Befreiung für das Geschäftsjahr zugestimmt" a.allPartnersConsented [consentSource]]

def Exemption.guarantee (a : Exemption) : Guard := .all [
  a.scope guaranteeSource,
  .fact "Das Mutterunternehmen steht für die bis zum Stichtag eingegangenen Verpflichtungen im folgenden Geschäftsjahr ein" a.parentGuarantee [guaranteeSource]]

def Exemption.directives (a : Exemption) : Guard := .all [a.scope directivesSource, a.relief.lawful directivesSource]

def Exemption.notes (a : Exemption) : Guard := .all [a.scope notesSource, a.relief.noted notesSource]

def Exemption.disclosed (a : Exemption) : Guard := .all [a.scope disclosureSource, a.relief.fiveDocs disclosureSource]

def Exemption.subsidiary (a : Exemption) : Guard := .all [
  a.scope subsidiarySource,
  .deny (a.market.guard subsidiarySource),
  .fact "Die Gesellschaft ist Tochterunternehmen im Konzernabschluss eines Mutterunternehmens" a.includedInGroupAccounts [subsidiarySource],
  .fact "Das Mutterunternehmen hat seinen Sitz in der Europäischen Union oder im Europäischen Wirtschaftsraum" a.parentInEea [subsidiarySource],
  .fact "Alle Gesellschafter haben der Befreiung für das Geschäftsjahr zugestimmt" a.allPartnersConsented [subsidiarySource],
  .fact "Das Mutterunternehmen steht für die Verpflichtungen im folgenden Geschäftsjahr ein" a.parentGuarantee [subsidiarySource],
  a.relief.lawful subsidiarySource,
  a.relief.noted subsidiarySource,
  a.relief.fiveDocs subsidiarySource,
  .deny (a.publgExcluded subsidiarySource)]

def Exemption.parentRoute (a : Exemption) : Guard := .all [a.scope parentRouteSource, a.relief.parentRoute parentRouteSource]

def Exemption.language (a : Exemption) : Guard := .all [a.scope languageSource, a.relief.language languageSource]

def Exemption.publg (a : Exemption) : Guard := .all [a.scope publgSource, a.publgExcluded publgSource]

def Exemption.findings (a : Exemption) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "subsidiary" [subsidiarySource] "Die Tochtergesellschaft braucht die Vorschriften der Unterabschnitte nicht anzuwenden" a.subsidiary,
   b "consent" [consentSource] "Alle Gesellschafter haben der Befreiung zugestimmt" a.consent,
   b "guarantee" [guaranteeSource] "Das Mutterunternehmen steht für die Verpflichtungen ein" a.guarantee,
   b "directives" [directivesSource] "Konzernabschluss und Konzernlagebericht sind nach den Richtlinien aufgestellt und geprüft" a.directives,
   b "notes" [notesSource] "Die Befreiung ist im Konzernanhang angegeben" a.notes,
   b "disclosure" [disclosureSource] "Beschluss, Erklärung und Konzernunterlagen sind offengelegt" a.disclosed,
   b "parent-route" [parentRouteSource] "Die Gesellschaft braucht bereits vom Mutterunternehmen offengelegte Unterlagen nicht erneut offenzulegen" a.parentRoute,
   b "language" [languageSource] "Die Offenlegung durch das Mutterunternehmen genügt in Sprache oder Übersetzung" a.language,
   b "publg" [publgSource] "Die Befreiung ist wegen des Wahlrechts nach dem Publizitätsgesetz ausgeschlossen" a.publg]

/-! ### §§ 264a, 264b: Personenhandelsgesellschaften -/

inductive Partner where
  | natural
  | corporation
  | partnership (liable : List Partner)
  deriving Repr

/-- Hinter der Gesellschaft haftet auf einer Stufe der Verbindung eine natürliche Person (Tiefe höchstens `n`). -/
def Partner.reaches : Nat → Partner → Bool
  | 0, _ => false
  | _ + 1, .natural => true
  | _ + 1, .corporation => false
  | n + 1, .partnership ps => ps.any (Partner.reaches n)

def Partner.isNatural : Partner → Bool
  | .natural => true
  | _ => false

/-- Eine Personengesellschaft, bei der ein persönlich haftender Gesellschafter eine natürliche Person ist. -/
def Partner.directBehind : Partner → Bool
  | .partnership ps => ps.any Partner.isNatural
  | _ => false

/-- Eine Personengesellschaft, deren Verbindung sich über weitere Personengesellschaften bis zu einer natürlichen Person fortsetzt. -/
def Partner.chainBehind : Partner → Bool
  | .partnership ps => ps.any (fun q => match q with | .partnership _ => Partner.reaches 8 q | _ => false)
  | _ => false

structure Partnership extends Ctx where
  /-- Es handelt sich um eine offene Handelsgesellschaft oder Kommanditgesellschaft. -/
  ohgOrKg : Evidence := .unknown
  liable : List Partner := []
  organMember : Evidence := .unknown
  deriving Repr

def Partnership.hasNatural (a : Partnership) : Bool := a.liable.any Partner.isNatural
def Partnership.hasBehind (a : Partnership) : Bool := a.liable.any Partner.directBehind
def Partnership.hasChain (a : Partnership) : Bool := a.liable.any Partner.chainBehind

/-- Die Vorschriften des Ersten bis Fünften Unterabschnitts gelten auch für die Gesellschaft. -/
def Partnership.applies (a : Partnership) : Bool := !a.hasNatural && !a.hasBehind && !a.hasChain

def Partnership.rule (a : Partnership) : Guard := .all [
  a.base partnershipSource,
  .fact "Es handelt sich um eine offene Handelsgesellschaft oder Kommanditgesellschaft" a.ohgOrKg [partnershipSource],
  .check "Kein persönlich haftender Gesellschafter ist eine natürliche Person" (!a.hasNatural),
  .check "Kein persönlich haftender Gesellschafter ist eine Personengesellschaft mit einer natürlichen Person als Haftendem" (!a.hasBehind),
  .check "Die Verbindung von Gesellschaften setzt sich nicht bis zu einer natürlichen Person fort" (!a.hasChain)]

def Partnership.noNatural (a : Partnership) : Guard := .all [
  a.base naturalSource,
  .check "Kein persönlich haftender Gesellschafter ist eine natürliche Person" (!a.hasNatural)]

def Partnership.noBehind (a : Partnership) : Guard := .all [
  a.base behindSource,
  .check "Kein persönlich haftender Gesellschafter ist eine Personengesellschaft mit einer natürlichen Person als Haftendem" (!a.hasBehind)]

def Partnership.noChain (a : Partnership) : Guard := .all [
  a.base chainSource,
  .check "Die Verbindung von Gesellschaften setzt sich nicht bis zu einer natürlichen Person fort" (!a.hasChain)]

def Partnership.organ (a : Partnership) : Guard := .all [
  a.base organSource,
  .fact "Es handelt sich um eine offene Handelsgesellschaft oder Kommanditgesellschaft" a.ohgOrKg [organSource],
  .check "Die Vorschriften gelten nach Absatz 1 für die Gesellschaft" a.applies,
  .fact "Der Handelnde ist Mitglied des vertretungsberechtigten Organs einer vertretungsberechtigten Gesellschaft" a.organMember [organSource]]

def Partnership.findings (a : Partnership) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "applies" [partnershipSource] "Die Vorschriften für Kapitalgesellschaften gelten auch für die Personenhandelsgesellschaft" a.rule,
   b "no-natural" [naturalSource] "Kein haftender Gesellschafter ist eine natürliche Person" a.noNatural,
   b "no-behind" [behindSource] "Kein haftender Gesellschafter ist eine Personengesellschaft mit natürlicher Person als Haftendem" a.noBehind,
   b "no-chain" [chainSource] "Keine Kette von Gesellschaften führt zu einer natürlichen Person" a.noChain,
   b "organ" [organSource] "Die Organmitglieder der vertretungsberechtigten Gesellschaft sind gesetzliche Vertreter" a.organ]

structure PartnershipRelief extends Ctx where
  partnership : Partnership
  market : Market := {}
  inGeneralPartnerGroup : Evidence := .unknown
  inParentGroup : Evidence := .unknown
  parentInEea : Evidence := .unknown
  largerGroup : Evidence := .unknown
  relief : Relief := {}
  deriving Repr

def PartnershipRelief.group (a : PartnershipRelief) (src : String) : Guard := .any [
  .fact "Die Gesellschaft ist in Konzernabschluss und Konzernlagebericht eines persönlich haftenden Gesellschafters einbezogen" a.inGeneralPartnerGroup [src],
  .all [.fact "Die Gesellschaft ist in Konzernabschluss und Konzernlagebericht eines Mutterunternehmens einbezogen" a.inParentGroup [src],
        .fact "Das Mutterunternehmen hat seinen Sitz in der Europäischen Union oder im Europäischen Wirtschaftsraum" a.parentInEea [src],
        .fact "In den Konzernabschluss ist eine größere Gesamtheit von Unternehmen einbezogen" a.largerGroup [src]]]

def PartnershipRelief.exempt (a : PartnershipRelief) : Guard := .all [
  a.base partnershipReliefSource,
  .check "Die Gesellschaft ist eine Personenhandelsgesellschaft im Sinne des § 264a Absatz 1" a.partnership.applies,
  .fact "Es handelt sich um eine offene Handelsgesellschaft oder Kommanditgesellschaft" a.partnership.ohgOrKg [partnershipReliefSource],
  .deny (a.market.guard partnershipReliefSource),
  a.group partnershipReliefSource,
  a.relief.lawful partnershipReliefSource,
  a.relief.noted partnershipReliefSource,
  a.relief.threeDocs partnershipReliefSource]

def PartnershipRelief.included (a : PartnershipRelief) : Guard := .all [a.base reliefGroupSource, a.group reliefGroupSource]

def PartnershipRelief.directives (a : PartnershipRelief) : Guard := .all [a.base reliefDirectivesSource, a.relief.lawful reliefDirectivesSource]

def PartnershipRelief.notes (a : PartnershipRelief) : Guard := .all [a.base reliefNotesSource, a.relief.noted reliefNotesSource]

def PartnershipRelief.disclosed (a : PartnershipRelief) : Guard := .all [a.base reliefDisclosureSource, a.relief.threeDocs reliefDisclosureSource]

def PartnershipRelief.route (a : PartnershipRelief) : Guard := .all [
  a.base reliefRouteSource, a.relief.parentRoute reliefRouteSource, a.relief.language reliefRouteSource]

def PartnershipRelief.findings (a : PartnershipRelief) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "exempt" [partnershipReliefSource] "Die Personenhandelsgesellschaft ist von Aufstellung, Prüfung und Offenlegung befreit" a.exempt,
   b "included" [reliefGroupSource] "Die Gesellschaft ist in den Konzernabschluss eines Gesellschafters oder Mutterunternehmens einbezogen" a.included,
   b "directives" [reliefDirectivesSource] "Der Konzernabschluss ist nach den Richtlinien aufgestellt und geprüft" a.directives,
   b "notes" [reliefNotesSource] "Die Befreiung ist im Konzernanhang angegeben" a.notes,
   b "disclosed" [reliefDisclosureSource] "Konzernabschluss, Konzernlagebericht und Bestätigungsvermerk sind offengelegt" a.disclosed,
   b "route" [reliefRouteSource] "Offenlegung durch das Mutterunternehmen genügt in Auffindbarkeit und Sprache" a.route]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-11"), 0⟩
def balance : Day := date("2025-12-31")
def ctx : Ctx :=
  { name := "Jahresabschluss 2025", atTime := evaluation, pinnedVersionApplies := .yes, capitalCompany := .yes }

/-! #### Größenklassen -/

def quarters (y : Nat) (a b c d : Nat) : List Quarter :=
  if y == 2025 then
    [⟨date("2025-03-31"), a, 0, 0⟩, ⟨date("2025-06-30"), b, 0, 0⟩, ⟨date("2025-09-30"), c, 0, 0⟩, ⟨date("2025-12-31"), d, 0, 0⟩]
  else
    [⟨date("2024-03-31"), a, 0, 0⟩, ⟨date("2024-06-30"), b, 0, 0⟩, ⟨date("2024-09-30"), c, 0, 0⟩, ⟨date("2024-12-31"), d, 0, 0⟩]

/-- Zahlen mit den Posten A bis E, Umsatz und gleichmäßiger Beschäftigung. -/
def figures (y : Nat) (assets revenue staff : Nat) : Figures :=
  { fixedAssets := assets - 100000, currentAssets := 100000, revenue := revenue,
    claimedBalanceSum := assets, quarters := quarters y staff staff staff staff, claimedEmployeeSum := 4 * staff }

def smallNow : Figures := figures 2025 5100000 12000000 40
def smallBefore : Figures := figures 2024 4800000 11000000 38
def microNow : Figures := figures 2025 300000 700000 8
def microBefore : Figures := figures 2024 280000 650000 8
def mediumNow : Figures := figures 2025 10000000 20000000 100
def mediumBefore : Figures := figures 2024 9500000 19000000 95
def largeNow : Figures := figures 2025 30000000 60000000 300
def largeBefore : Figures := figures 2024 28000000 55000000 290

def sizing : Sizing :=
  { ctx with
    current := smallNow, prior := some smallBefore, previousBase := .small, previousMicro := false,
    market := { organisedMarketUsed := .no, admissionApplied := .no },
    formation := .no, formwechsel := .no, formerLegalFormExempt := .no,
    investment := .no, participation := .no, holding := .no, otherRegulation := .no }

def microSizing : Sizing := { sizing with current := microNow, prior := some microBefore, previousMicro := true }
def mediumSizing : Sizing := { sizing with current := mediumNow, prior := some mediumBefore, previousBase := .medium }
def largeSizing : Sizing := { sizing with current := largeNow, prior := some largeBefore, previousBase := .large }

theorem classes_follow_two_of_three_merkmale_two_years_and_formation :
    sizing.sizeClass == .small ∧ microSizing.sizeClass == .micro ∧ mediumSizing.sizeClass == .medium ∧
    largeSizing.sizeClass == .large ∧
    sizing.small1.established ∧ sizing.smallBalance.established ∧ sizing.smallRevenue.established ∧ sizing.smallStaff.established ∧
    mediumSizing.medium.established ∧ mediumSizing.mediumBalance.established ∧ mediumSizing.mediumRevenue.established ∧
    mediumSizing.mediumStaff.established ∧ largeSizing.large.established ∧
    sizing.twoYears.established ∧ sizing.balanceItems.established ∧ sizing.deficitExcluded.established ∧
    sizing.employees.established ∧ microSizing.micro.established ∧ microSizing.microYears.established ∧
    microSizing.microReliefs.established ∧ sizing.notExcluded.established ∧
    -- ein einzelnes überschrittenes Merkmal ändert nichts, zwei ändern die Klasse
    ({ sizing with current := { smallNow with revenue := 16000000 } } : Sizing).small1.established ∧
    ({ sizing with current := { smallNow with revenue := 16000000 } } : Sizing).smallRevenue.established false ∧
    ({ sizing with current := { smallNow with revenue := 16000000, claimedBalanceSum := 8000000, currentAssets := 3000000 } } : Sizing).small1.established false ∧
    -- Durchschnitt von genau fünfzig: Summe 200 genügt, 204 nicht
    ({ sizing with current := { smallNow with quarters := quarters 2025 50 50 50 50 } } : Sizing).smallStaff.established ∧
    ({ sizing with current := { smallNow with quarters := quarters 2025 50 50 50 54 } } : Sizing).smallStaff.established false ∧
    ({ sizing with current := { smallNow with quarters := (quarters 2025 50 50 50 50).take 3 } } : Sizing).small1.established false ∧
    ({ sizing with current := { smallNow with revenueMonths := 9 } } : Sizing).smallRevenue.established false ∧
    -- Auszubildende zählen nicht, im Ausland Beschäftigte zählen
    ({ smallNow with quarters := [⟨date("2025-03-31"), 45, 5, 10⟩, ⟨date("2025-06-30"), 45, 5, 10⟩,
        ⟨date("2025-09-30"), 45, 5, 10⟩, ⟨date("2025-12-31"), 45, 5, 10⟩] } : Figures).headcountSum == 160 ∧
    ({ sizing with current := { smallNow with claimedEmployeeSum := 200 } } : Sizing).employees.established false ∧
    ({ sizing with current := { smallNow with quarters := [⟨date("2025-03-31"), 40, 0, 0⟩, ⟨date("2025-06-30"), 40, 0, 0⟩,
        ⟨date("2025-09-30"), 40, 0, 0⟩, ⟨date("2025-11-30"), 40, 0, 0⟩] } } : Sizing).employees.established false ∧
    -- Bilanzsumme ohne Fehlbetrag
    ({ sizing with current := { smallNow with deficit := 500000, claimedBalanceSum := 5600000 } } : Sizing).deficitExcluded.established false ∧
    ({ sizing with current := { smallNow with deficit := 500000, claimedBalanceSum := 5600000 } } : Sizing).balanceItems.established false ∧
    ({ sizing with current := { smallNow with deficit := 500000 } } : Sizing).deficitExcluded.established ∧
    -- kapitalmarktorientiert gilt stets als groß
    ({ sizing with market := { admissionApplied := .yes, organisedMarketUsed := .no } } : Sizing).alwaysLarge.established ∧
    ({ sizing with market := { admissionApplied := .yes, organisedMarketUsed := .no } } : Sizing).sizeClass == .large ∧
    sizing.alwaysLarge.established false := by
  decide +kernel

theorem two_consecutive_year_ends_formation_and_micro_status_decide_the_legal_class :
    -- erst zwei aufeinanderfolgende Stichtage ändern die Klasse
    ({ sizing with current := largeNow } : Sizing).large.established ∧
    ({ sizing with current := largeNow } : Sizing).sizeClass == .small ∧
    ({ sizing with current := largeNow } : Sizing).twoYears.established false ∧
    ({ sizing with current := largeNow, prior := some largeBefore } : Sizing).sizeClass == .large ∧
    ({ sizing with current := largeNow, prior := some largeBefore } : Sizing).twoYears.established ∧
    -- Neugründung und Formwechsel
    ({ sizing with current := mediumNow, prior := none, formation := .yes } : Sizing).sizeClass == .medium ∧
    ({ sizing with current := mediumNow, prior := none, formation := .yes } : Sizing).formationRule.established ∧
    ({ sizing with current := mediumNow, prior := none, formation := .no } : Sizing).sizeClass == .small ∧
    ({ sizing with current := mediumNow, prior := none, formation := .no } : Sizing).formationRule.established false ∧
    ({ sizing with current := mediumNow, prior := none, formation := .unknown } : Sizing).twoYears.established false ∧
    ({ sizing with current := mediumNow, prior := some smallBefore, formation := .yes, formwechsel := .yes, formerLegalFormExempt := .yes } : Sizing).sizeClass == .small ∧
    ({ sizing with current := mediumNow, prior := some smallBefore, formation := .yes, formwechsel := .yes, formerLegalFormExempt := .yes } : Sizing).changeOfForm.established ∧
    ({ sizing with current := mediumNow, prior := some smallBefore, formation := .yes, formwechsel := .yes, formerLegalFormExempt := .yes } : Sizing).formationRule.established false ∧
    ({ sizing with current := mediumNow, prior := some smallBefore, formation := .yes, formwechsel := .yes, formerLegalFormExempt := .no } : Sizing).sizeClass == .medium ∧
    ({ sizing with current := mediumNow, prior := some smallBefore, formation := .yes, formwechsel := .yes, formerLegalFormExempt := .no } : Sizing).changeOfForm.established false ∧
    -- Kleinstkapitalgesellschaft
    ({ microSizing with prior := some smallBefore, previousMicro := false } : Sizing).sizeClass == .small ∧
    ({ microSizing with prior := some smallBefore, previousMicro := false } : Sizing).microYears.established false ∧
    ({ microSizing with prior := some smallBefore, previousMicro := true } : Sizing).sizeClass == .micro ∧
    ({ microSizing with prior := none, formation := .yes, previousMicro := false } : Sizing).sizeClass == .micro ∧
    ({ microSizing with holding := .yes } : Sizing).sizeClass == .small ∧
    ({ microSizing with holding := .yes } : Sizing).notExcluded.established false ∧
    !({ microSizing with investment := .unknown } : Sizing).notExcluded.established ∧
    ({ microSizing with otherRegulation := .yes } : Sizing).microReliefs.established false ∧
    ({ sizing with current := { microNow with revenue := 950000 } } : Sizing).microRevenue.established false ∧
    ({ microSizing with current := { microNow with revenue := 950000 } } : Sizing).micro.established ∧
    ({ microSizing with current := { microNow with revenue := 950000, claimedBalanceSum := 500000, currentAssets := 300000 } } : Sizing).micro.established false := by
  decide +kernel

/-! #### Kapitalmarktorientierung -/

def marketCheck : MarketCheck :=
  { ctx with market := { organisedMarketUsed := .yes, admissionApplied := .no } }

theorem capital_market_orientation_needs_use_or_application_for_admission :
    marketCheck.findings.all (fun b => b.guard.established == (b.id != "market-admission")) ∧
    ({ marketCheck with market := { organisedMarketUsed := .no, admissionApplied := .yes } } : MarketCheck).findings.all
      (fun b => b.guard.established == (b.id != "market-use")) ∧
    ({ marketCheck with market := { organisedMarketUsed := .no, admissionApplied := .no } } : MarketCheck).findings.all
      (fun b => !b.guard.established) ∧
    ({ marketCheck with market := { organisedMarketUsed := .unknown, admissionApplied := .no } } : MarketCheck).findings.all
      (fun b => !b.guard.established) ∧
    ({ marketCheck with capitalCompany := .no } : MarketCheck).findings.all (fun b => !b.guard.established) := by
  decide +kernel

/-! #### § 264: Aufstellung -/

def prep : Preparation :=
  { ctx with
    sizing := mediumSizing, balanceDate := balance, preparedOn := date("2026-03-15"),
    annexPrepared := true, annexUnit := true, reportPrepared := true,
    groupAccountsDuty := .no, cashFlow := false, equityStatement := false,
    firm := "Muster GmbH", seat := "Köln", registerCourt := "Amtsgericht Köln", registerNumber := "HRB 12345",
    inLiquidation := .no, principlesObserved := .yes, trueAndFair := .yes, specialCircumstances := .no,
    domesticIssuer := .no, section327a := .no, orderlyCourse := .yes,
    isStockCorporation := .no, microReliefsObserved := .unknown }

def smallPrep : Preparation := { prep with sizing := sizing, reportPrepared := false }

def microPrep : Preparation :=
  { prep with
    sizing := microSizing, annexPrepared := false, annexUnit := false, reportPrepared := false, microRelief := true,
    belowBalanceLiabilities := .yes, belowBalanceAdvances := .yes, belowBalanceOwnShares := .yes,
    microReliefsObserved := .yes }

def marketPrep : Preparation :=
  { prep with
    sizing := { largeSizing with market := { organisedMarketUsed := .yes, admissionApplied := .no } },
    cashFlow := true, equityStatement := true }

theorem preparation_requires_annex_report_deadline_and_true_and_fair_view :
    prep.annex.established ∧ prep.threeMonths.established ∧ prep.ident.established ∧ prep.liquidation.established ∧
    prep.trueFair.established ∧ prep.extra.established ∧ prep.oath.established ∧ prep.microExtra.established ∧
    prep.cashFlowRule.established ∧ prep.noReport.established false ∧ prep.sixMonths.established false ∧
    prep.microAnnex.established false ∧ prep.presumption.established false ∧
    ({ prep with annexPrepared := false } : Preparation).annex.established false ∧
    ({ prep with annexUnit := false } : Preparation).annex.established false ∧
    ({ prep with reportPrepared := false } : Preparation).annex.established false ∧
    ({ prep with annexPrepared := false, microRelief := true } : Preparation).annex.established false ∧
    smallPrep.annex.established ∧ smallPrep.noReport.established ∧
    ({ smallPrep with reportPrepared := true } : Preparation).noReport.established ∧
    ({ prep with reportPrepared := false } : Preparation).noReport.established false ∧
    -- Fristen: drei Monate, bei kleinen Gesellschaften sechs
    ({ prep with preparedOn := date("2026-03-31") } : Preparation).threeMonths.established ∧
    ({ prep with preparedOn := date("2026-04-01") } : Preparation).threeMonths.established false ∧
    ({ prep with preparedOn := date("2025-12-31") } : Preparation).threeMonths.established false ∧
    ({ prep with preparedOn := date("2026-01-01") } : Preparation).threeMonths.established ∧
    ({ smallPrep with preparedOn := date("2026-05-20") } : Preparation).threeMonths.established false ∧
    ({ smallPrep with preparedOn := date("2026-05-20") } : Preparation).sixMonths.established ∧
    ({ smallPrep with preparedOn := date("2026-06-30") } : Preparation).sixMonths.established ∧
    ({ smallPrep with preparedOn := date("2026-07-01") } : Preparation).sixMonths.established false ∧
    ({ smallPrep with preparedOn := date("2026-05-20"), orderlyCourse := .no } : Preparation).sixMonths.established false ∧
    !({ smallPrep with preparedOn := date("2026-05-20"), orderlyCourse := .unknown } : Preparation).sixMonths.established ∧
    ({ prep with preparedOn := date("2026-05-20") } : Preparation).sixMonths.established false ∧
    -- Kleinstkapitalgesellschaft
    microPrep.microAnnex.established ∧ microPrep.annex.established ∧ microPrep.presumption.established ∧
    ({ microPrep with belowBalanceLiabilities := .no } : Preparation).microAnnex.established false ∧
    !({ microPrep with belowBalanceAdvances := .unknown } : Preparation).microAnnex.established ∧
    ({ microPrep with isStockCorporation := .yes, belowBalanceOwnShares := .no } : Preparation).microAnnex.established false ∧
    ({ microPrep with isStockCorporation := .yes, belowBalanceOwnShares := .yes } : Preparation).microAnnex.established ∧
    ({ microPrep with sizing := smallPrep.sizing } : Preparation).microAnnex.established false ∧
    ({ microPrep with microRelief := false } : Preparation).annex.established false ∧
    ({ microPrep with microReliefsObserved := .no } : Preparation).presumption.established false ∧
    ({ microPrep with microRelief := false } : Preparation).presumption.established false ∧
    -- Kapitalmarkt: Kapitalflussrechnung und Eigenkapitalspiegel
    marketPrep.cashFlowRule.established ∧
    ({ marketPrep with cashFlow := false } : Preparation).cashFlowRule.established false ∧
    ({ marketPrep with equityStatement := false } : Preparation).cashFlowRule.established false ∧
    ({ marketPrep with cashFlow := false, equityStatement := false, groupAccountsDuty := .yes } : Preparation).cashFlowRule.established ∧
    !({ marketPrep with cashFlow := false, groupAccountsDuty := .unknown } : Preparation).cashFlowRule.established ∧
    -- Angaben im Jahresabschluss
    ({ prep with firm := "" } : Preparation).ident.established false ∧
    ({ prep with registerNumber := "" } : Preparation).ident.established false ∧
    ({ prep with inLiquidation := .yes } : Preparation).liquidation.established false ∧
    ({ prep with inLiquidation := .yes, liquidationStated := true } : Preparation).liquidation.established ∧
    ({ prep with trueAndFair := .no } : Preparation).trueFair.established false ∧
    ({ prep with principlesObserved := .no } : Preparation).trueFair.established false ∧
    ({ prep with specialCircumstances := .yes } : Preparation).extra.established false ∧
    ({ prep with specialCircumstances := .yes, extraInAnnex := true } : Preparation).extra.established ∧
    ({ microPrep with specialCircumstances := .yes } : Preparation).extra.established ∧
    ({ microPrep with specialCircumstances := .yes } : Preparation).microExtra.established false ∧
    ({ microPrep with specialCircumstances := .yes, extraBelowBalance := true } : Preparation).microExtra.established ∧
    ({ prep with domesticIssuer := .yes } : Preparation).oath.established false ∧
    ({ prep with domesticIssuer := .yes, declarationGiven := true } : Preparation).oath.established ∧
    ({ prep with domesticIssuer := .yes, section327a := .yes } : Preparation).oath.established := by
  decide +kernel

/-! #### § 264 Absätze 3 und 4: Befreiung von Tochterunternehmen -/

def ownDocs : Docs := { resolution := .yes, declaration := .yes, groupAccounts := .yes, groupReport := .yes, opinion := .yes }

def exemption : Exemption :=
  { ctx with
    market := { organisedMarketUsed := .no, admissionApplied := .no },
    includedInGroupAccounts := .yes, parentInEea := .yes, allPartnersConsented := .yes, parentGuarantee := .yes,
    relief := { directiveAccounts := .yes, directiveAudit := .yes, inNotes := .yes, own := ownDocs, reliesOnParent := .no },
    publgParent := .no, publgOption := .no }

def parentRoute : Relief :=
  { exemption.relief with
    own := { resolution := .yes, declaration := .yes }, parent := { groupAccounts := .yes, groupReport := .yes, opinion := .yes },
    reliesOnParent := .yes, findable := .yes, languageOk := .yes }

theorem subsidiary_exemption_needs_every_condition_and_yields_to_the_publicity_act_option :
    exemption.subsidiary.established ∧ exemption.consent.established ∧ exemption.guarantee.established ∧
    exemption.directives.established ∧ exemption.notes.established ∧ exemption.disclosed.established ∧
    exemption.parentRoute.established ∧ exemption.language.established ∧ exemption.publg.established false ∧
    ({ exemption with relief := parentRoute } : Exemption).subsidiary.established ∧
    ({ exemption with relief := parentRoute } : Exemption).disclosed.established ∧
    ({ exemption with relief := { parentRoute with findable := .no } } : Exemption).parentRoute.established false ∧
    !({ exemption with relief := { parentRoute with findable := .no } } : Exemption).disclosed.established ∧
    ({ exemption with relief := { parentRoute with languageOk := .no } } : Exemption).language.established false ∧
    !({ exemption with relief := { parentRoute with languageOk := .no } } : Exemption).subsidiary.established ∧
    !({ exemption with relief := { parentRoute with parent := {} } } : Exemption).parentRoute.established ∧
    ({ exemption with allPartnersConsented := .no } : Exemption).consent.established false ∧
    ({ exemption with allPartnersConsented := .no } : Exemption).subsidiary.established false ∧
    !({ exemption with parentGuarantee := .unknown } : Exemption).subsidiary.established ∧
    ({ exemption with relief := { exemption.relief with directiveAudit := .no } } : Exemption).directives.established false ∧
    ({ exemption with relief := { exemption.relief with inNotes := .no } } : Exemption).notes.established false ∧
    ({ exemption with relief := { exemption.relief with own := { ownDocs with opinion := .no } } } : Exemption).disclosed.established false ∧
    ({ exemption with relief := { exemption.relief with own := { ownDocs with resolution := .no } } } : Exemption).subsidiary.established false ∧
    ({ exemption with market := { organisedMarketUsed := .yes, admissionApplied := .no } } : Exemption).subsidiary.established false ∧
    !({ exemption with market := { organisedMarketUsed := .no, admissionApplied := .unknown } } : Exemption).subsidiary.established ∧
    ({ exemption with parentInEea := .no } : Exemption).subsidiary.established false ∧
    ({ exemption with includedInGroupAccounts := .no } : Exemption).subsidiary.established false ∧
    ({ exemption with publgParent := .yes, publgOption := .yes } : Exemption).publg.established ∧
    ({ exemption with publgParent := .yes, publgOption := .yes } : Exemption).subsidiary.established false ∧
    ({ exemption with publgParent := .yes, publgOption := .no } : Exemption).subsidiary.established ∧
    ({ exemption with capitalCompany := .no } : Exemption).subsidiary.established false := by
  decide +kernel

/-! #### §§ 264a, 264b -/

def partnership : Partnership :=
  { ctx with ohgOrKg := .yes, liable := [.corporation], organMember := .yes }

def parentOnly : Relief :=
  { directiveAccounts := .yes, directiveAudit := .yes, inNotes := .yes,
    parent := { groupAccounts := .yes, groupReport := .yes, opinion := .yes },
    reliesOnParent := .yes, findable := .yes, languageOk := .yes }

def partnershipRelief : PartnershipRelief :=
  { ctx with
    partnership := partnership, market := { organisedMarketUsed := .no, admissionApplied := .no },
    inGeneralPartnerGroup := .yes, inParentGroup := .no, parentInEea := .no, largerGroup := .no,
    relief := { directiveAccounts := .yes, directiveAudit := .yes, inNotes := .yes,
                own := { groupAccounts := .yes, groupReport := .yes, opinion := .yes }, reliesOnParent := .no } }

theorem partnerships_without_a_natural_person_behind_them_follow_the_corporate_rules_unless_exempt :
    partnership.rule.established ∧ partnership.noNatural.established ∧ partnership.noBehind.established ∧
    partnership.noChain.established ∧ partnership.organ.established ∧
    ({ partnership with liable := [.natural, .corporation] } : Partnership).rule.established false ∧
    ({ partnership with liable := [.natural, .corporation] } : Partnership).noNatural.established false ∧
    ({ partnership with liable := [.partnership [.corporation, .natural]] } : Partnership).noBehind.established false ∧
    ({ partnership with liable := [.partnership [.corporation, .natural]] } : Partnership).noNatural.established ∧
    ({ partnership with liable := [.partnership [.corporation, .natural]] } : Partnership).rule.established false ∧
    ({ partnership with liable := [.partnership [.partnership [.corporation, .natural]]] } : Partnership).noChain.established false ∧
    ({ partnership with liable := [.partnership [.partnership [.corporation, .natural]]] } : Partnership).noBehind.established ∧
    ({ partnership with liable := [.partnership [.partnership [.partnership [.corporation]]]] } : Partnership).rule.established ∧
    ({ partnership with liable := [.partnership [.corporation], .corporation] } : Partnership).applies ∧
    ({ partnership with ohgOrKg := .no } : Partnership).rule.established false ∧
    ({ partnership with organMember := .no } : Partnership).organ.established false ∧
    ({ partnership with liable := [.natural] } : Partnership).organ.established false ∧
    partnershipRelief.exempt.established ∧ partnershipRelief.included.established ∧ partnershipRelief.directives.established ∧
    partnershipRelief.notes.established ∧ partnershipRelief.disclosed.established ∧ partnershipRelief.route.established ∧
    ({ partnershipRelief with inGeneralPartnerGroup := .no } : PartnershipRelief).exempt.established false ∧
    ({ partnershipRelief with inGeneralPartnerGroup := .no, inParentGroup := .yes, parentInEea := .yes, largerGroup := .yes } : PartnershipRelief).exempt.established ∧
    ({ partnershipRelief with inGeneralPartnerGroup := .no, inParentGroup := .yes, parentInEea := .yes, largerGroup := .no } : PartnershipRelief).included.established false ∧
    ({ partnershipRelief with inGeneralPartnerGroup := .no, inParentGroup := .yes, parentInEea := .no, largerGroup := .yes } : PartnershipRelief).exempt.established false ∧
    ({ partnershipRelief with partnership := { partnership with liable := [.natural] } } : PartnershipRelief).exempt.established false ∧
    ({ partnershipRelief with market := { organisedMarketUsed := .yes, admissionApplied := .no } } : PartnershipRelief).exempt.established false ∧
    ({ partnershipRelief with relief := { partnershipRelief.relief with directiveAccounts := .no } } : PartnershipRelief).directives.established false ∧
    ({ partnershipRelief with relief := { partnershipRelief.relief with inNotes := .no } } : PartnershipRelief).exempt.established false ∧
    !({ partnershipRelief with relief := { partnershipRelief.relief with own := { groupAccounts := .yes, groupReport := .yes } } } : PartnershipRelief).disclosed.established ∧
    ({ partnershipRelief with relief := parentOnly } : PartnershipRelief).exempt.established ∧
    ({ partnershipRelief with relief := { parentOnly with languageOk := .no } } : PartnershipRelief).route.established false := by
  decide +kernel

/-! #### Fälle -/

private def marketCase (id description : String) (a : MarketCheck) : PackageCase :=
  ⟨"hgb-corporate-accounts-scope-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft ist die Kapitalmarktorientierung nach § 264d; Inanspruchnahme eines organisierten Marktes und Zulassungsantrag werden als Belege eingegeben."]⟩

private def sizingCase (id description : String) (a : Sizing) : PackageCase :=
  ⟨"hgb-corporate-accounts-scope-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind die Größenklassen nach §§ 267 und 267a; Beträge und Beschäftigtenzahlen sind Eingaben und werden gerechnet, Umwandlung, Neugründung und Art des Unternehmens sind Belege."]⟩

private def preparationCase (id description : String) (a : Preparation) : PackageCase :=
  ⟨"hgb-corporate-accounts-scope-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind Pflichtbestandteile, Aufstellungsfristen und Angaben des Jahresabschlusses nach § 264; Aufstellungstag und Stichtag sind Eingaben und werden gegen die Fristen gerechnet."]⟩

private def exemptionCase (id description : String) (a : Exemption) : PackageCase :=
  ⟨"hgb-corporate-accounts-scope-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft ist die Befreiung von Tochterunternehmen nach § 264 Absätze 3 und 4; Zustimmung, Einstandserklärung, Konzernrechnungslegung und Offenlegung sind Belege."]⟩

private def partnershipCase (id description : String) (a : Partnership) : PackageCase :=
  ⟨"hgb-corporate-accounts-scope-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft ist die Anwendung auf Personenhandelsgesellschaften nach § 264a; die Gesellschafterkette ist Eingabe und wird bis zu einer natürlichen Person verfolgt."]⟩

private def reliefCase (id description : String) (a : PartnershipRelief) : PackageCase :=
  ⟨"hgb-corporate-accounts-scope-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft ist die Befreiung von Personenhandelsgesellschaften nach § 264b; Einbeziehung, Konzernrechnungslegung und Offenlegung sind Belege."]⟩

def cases : List PackageCase := [
  marketCase "market-use" "Die Gesellschaft hat Aktien an einem organisierten Markt ausgegeben." marketCheck,
  marketCase "market-admission" "Die Zulassung von Schuldverschreibungen zum organisierten Markt ist beantragt."
    { marketCheck with market := { organisedMarketUsed := .no, admissionApplied := .yes } },
  marketCase "market-none" "Die Gesellschaft hat keine Wertpapiere am organisierten Markt."
    { marketCheck with market := { organisedMarketUsed := .no, admissionApplied := .no } },
  marketCase "market-unknown" "Ob ein organisierter Markt in Anspruch genommen wird, ist nicht festgestellt."
    { marketCheck with market := { organisedMarketUsed := .unknown, admissionApplied := .no } },
  marketCase "market-not-corporation" "Die Gesellschaft ist keine Kapitalgesellschaft." { marketCheck with capitalCompany := .no },
  sizingCase "sizing-small" "Eine Gesellschaft bleibt an beiden Stichtagen unter allen kleinen Grenzen." sizing,
  sizingCase "sizing-one-merkmal-over" "Allein die Umsatzerlöse überschreiten 15 Millionen Euro; die Gesellschaft bleibt klein."
    { sizing with current := { smallNow with revenue := 16000000 } },
  sizingCase "sizing-two-merkmale-over" "Umsatz und Bilanzsumme überschreiten die kleinen Grenzen; die Gesellschaft ist mittelgroß."
    { sizing with current := { smallNow with revenue := 16000000, claimedBalanceSum := 8000000, currentAssets := 3000000 }, previousBase := .medium,
                  prior := some { smallBefore with revenue := 16000000, claimedBalanceSum := 8000000, currentAssets := 3000000 } },
  sizingCase "sizing-staff-boundary" "Im Jahresdurchschnitt sind genau fünfzig Arbeitnehmer beschäftigt."
    { sizing with current := { smallNow with quarters := quarters 2025 50 50 50 50, claimedEmployeeSum := 200 } },
  sizingCase "sizing-staff-over" "Im Jahresdurchschnitt sind mehr als fünfzig Arbeitnehmer beschäftigt, die Bilanzsumme liegt über der Grenze."
    { sizing with current := { smallNow with quarters := quarters 2025 50 50 50 54, claimedEmployeeSum := 204, claimedBalanceSum := 8000000, currentAssets := 3000000 } },
  sizingCase "sizing-medium" "Eine Gesellschaft liegt an beiden Stichtagen zwischen den kleinen und den großen Grenzen." mediumSizing,
  sizingCase "sizing-large" "Eine Gesellschaft überschreitet an beiden Stichtagen alle mittleren Grenzen." largeSizing,
  sizingCase "sizing-capital-market" "Eine Gesellschaft mit kleinen Zahlen hat die Zulassung von Wertpapieren beantragt und gilt als groß."
    { sizing with market := { organisedMarketUsed := .no, admissionApplied := .yes } },
  sizingCase "sizing-first-year-over" "Eine Gesellschaft überschreitet die Grenzen erst am letzten Stichtag; die Klasse bleibt unverändert."
    { sizing with current := largeNow },
  sizingCase "sizing-two-years-over" "Eine Gesellschaft überschreitet die Grenzen an zwei aufeinanderfolgenden Stichtagen."
    { sizing with current := largeNow, prior := some largeBefore },
  sizingCase "sizing-formation" "Eine neu gegründete Gesellschaft ist am ersten Stichtag mittelgroß."
    { sizing with current := mediumNow, prior := none, formation := .yes },
  sizingCase "sizing-formation-denied" "Die Gesellschaft ist am ersten Stichtag mittelgroß, aber nicht neu gegründet."
    { sizing with current := mediumNow, prior := none, formation := .no },
  sizingCase "sizing-formation-unknown" "Ob die Gesellschaft neu gegründet ist, ist nicht festgestellt."
    { sizing with current := mediumNow, prior := some smallBefore, formation := .unknown },
  sizingCase "sizing-change-of-form-kept" "Eine Gesellschaft mit beschränkter Haftung wechselt die Rechtsform; die Regel der zwei Stichtage gilt weiter."
    { sizing with current := mediumNow, prior := some smallBefore, formation := .yes, formwechsel := .yes, formerLegalFormExempt := .yes },
  sizingCase "sizing-change-of-form-other" "Ein Verein wechselt in die Kapitalgesellschaft; der erste Stichtag entscheidet."
    { sizing with current := mediumNow, prior := some smallBefore, formation := .yes, formwechsel := .yes, formerLegalFormExempt := .no },
  sizingCase "sizing-micro" "Eine Gesellschaft bleibt an beiden Stichtagen unter den Kleinstgrenzen." microSizing,
  sizingCase "sizing-micro-once" "Die Gesellschaft unterschreitet die Kleinstgrenzen erst am letzten Stichtag."
    { microSizing with prior := some smallBefore, previousMicro := false },
  sizingCase "sizing-micro-holding" "Eine reine Beteiligungsgesellschaft hat Kleinstzahlen." { microSizing with holding := .yes },
  sizingCase "sizing-micro-investment-unknown" "Ob eine Investmentgesellschaft vorliegt, ist nicht festgestellt."
    { microSizing with investment := .unknown },
  sizingCase "sizing-micro-other-rule" "Das Gesetz regelt für die Kleinstkapitalgesellschaft etwas anderes."
    { microSizing with otherRegulation := .yes },
  sizingCase "sizing-micro-revenue-over" "Die Umsatzerlöse überschreiten 900 000 Euro, die übrigen Kleinstgrenzen sind eingehalten."
    { microSizing with current := { microNow with revenue := 950000 } },
  sizingCase "sizing-micro-two-over" "Umsatz und Bilanzsumme überschreiten die Kleinstgrenzen."
    { microSizing with current := { microNow with revenue := 950000, claimedBalanceSum := 500000, currentAssets := 300000 }, prior := none, formation := .yes },
  sizingCase "sizing-short-year" "Die Umsatzerlöse beziehen sich nur auf neun Monate."
    { sizing with current := { smallNow with revenueMonths := 9 } },
  sizingCase "sizing-deficit-included" "Die Bilanzsumme enthält einen auf der Aktivseite ausgewiesenen Fehlbetrag."
    { sizing with current := { smallNow with deficit := 500000, claimedBalanceSum := 5600000 } },
  sizingCase "sizing-deficit-excluded" "Ein Fehlbetrag bleibt außer Ansatz."
    { sizing with current := { smallNow with deficit := 500000 } },
  sizingCase "sizing-apprentices" "Auszubildende sind in die Summe der Beschäftigten eingerechnet."
    { sizing with current := { smallNow with quarters := [⟨date("2025-03-31"), 36, 4, 4⟩, ⟨date("2025-06-30"), 36, 4, 4⟩,
        ⟨date("2025-09-30"), 36, 4, 4⟩, ⟨date("2025-12-31"), 36, 4, 4⟩], claimedEmployeeSum := 160 } },
  sizingCase "sizing-apprentices-excluded" "Auszubildende sind abgezogen, im Ausland Beschäftigte mitgezählt."
    { sizing with current := { smallNow with quarters := [⟨date("2025-03-31"), 36, 8, 4⟩, ⟨date("2025-06-30"), 36, 8, 4⟩,
        ⟨date("2025-09-30"), 36, 8, 4⟩, ⟨date("2025-12-31"), 36, 8, 4⟩], claimedEmployeeSum := 160 } },
  sizingCase "sizing-three-counts" "Es sind nur drei Zählstichtage angegeben."
    { sizing with current := { smallNow with quarters := (quarters 2025 40 40 40 40).take 3, claimedEmployeeSum := 120 } },
  sizingCase "sizing-wrong-dates" "Der letzte Zählstichtag ist der 30. November."
    { sizing with current := { smallNow with quarters := [⟨date("2025-03-31"), 40, 0, 0⟩, ⟨date("2025-06-30"), 40, 0, 0⟩,
        ⟨date("2025-09-30"), 40, 0, 0⟩, ⟨date("2025-11-30"), 40, 0, 0⟩] } },
  sizingCase "sizing-not-corporation" "Die Gesellschaft ist keine Kapitalgesellschaft." { sizing with capitalCompany := .no },
  preparationCase "preparation-regular" "Eine mittelgroße Gesellschaft stellt Abschluss, Anhang und Lagebericht im März auf." prep,
  preparationCase "preparation-annex-missing" "Der Anhang fehlt." { prep with annexPrepared := false },
  preparationCase "preparation-annex-separate" "Der Anhang bildet keine Einheit mit Bilanz und Gewinn- und Verlustrechnung." { prep with annexUnit := false },
  preparationCase "preparation-report-missing" "Eine mittelgroße Gesellschaft stellt keinen Lagebericht auf." { prep with reportPrepared := false },
  preparationCase "preparation-late" "Die mittelgroße Gesellschaft stellt den Abschluss im April auf." { prep with preparedOn := date("2026-04-01") },
  preparationCase "preparation-premature" "Der Abschluss wird vor Ablauf des Geschäftsjahrs aufgestellt." { prep with preparedOn := date("2025-12-31") },
  preparationCase "preparation-small" "Eine kleine Gesellschaft stellt keinen Lagebericht auf." smallPrep,
  preparationCase "preparation-small-late" "Eine kleine Gesellschaft stellt den Abschluss im Mai ordnungsgemäß auf."
    { smallPrep with preparedOn := date("2026-05-20") },
  preparationCase "preparation-small-late-disorderly" "Die kleine Gesellschaft stellt im Mai auf, ohne dass ein ordnungsgemäßer Geschäftsgang es verlangt."
    { smallPrep with preparedOn := date("2026-05-20"), orderlyCourse := .no },
  preparationCase "preparation-small-too-late" "Die kleine Gesellschaft stellt erst im Juli auf."
    { smallPrep with preparedOn := date("2026-07-01") },
  preparationCase "preparation-medium-late-orderly" "Die mittelgroße Gesellschaft stellt im Mai auf und beruft sich auf den Geschäftsgang."
    { prep with preparedOn := date("2026-05-20") },
  preparationCase "preparation-micro" "Eine Kleinstkapitalgesellschaft verzichtet auf den Anhang und macht die Angaben unter der Bilanz." microPrep,
  preparationCase "preparation-micro-detail-missing" "Die Angaben zu Haftungsverhältnissen fehlen unter der Bilanz."
    { microPrep with belowBalanceLiabilities := .no },
  preparationCase "preparation-micro-stock" "Die Aktiengesellschaft macht die Angaben zu eigenen Aktien nicht unter der Bilanz."
    { microPrep with isStockCorporation := .yes, belowBalanceOwnShares := .no },
  preparationCase "preparation-micro-not-micro" "Eine kleine Gesellschaft verzichtet auf den Anhang."
    { microPrep with sizing := sizing },
  preparationCase "preparation-micro-reliefs-broken" "Die Kleinstkapitalgesellschaft beachtet die Erleichterungen nicht."
    { microPrep with microReliefsObserved := .no },
  preparationCase "preparation-market" "Eine kapitalmarktorientierte Gesellschaft ergänzt Kapitalflussrechnung und Eigenkapitalspiegel." marketPrep,
  preparationCase "preparation-market-cash-flow-missing" "Die Kapitalflussrechnung fehlt." { marketPrep with cashFlow := false },
  preparationCase "preparation-market-group" "Die kapitalmarktorientierte Gesellschaft stellt einen Konzernabschluss auf."
    { marketPrep with cashFlow := false, equityStatement := false, groupAccountsDuty := .yes },
  preparationCase "preparation-ident-missing" "Das Registergericht ist im Jahresabschluss nicht angegeben." { prep with registerCourt := "" },
  preparationCase "preparation-liquidation" "Die Gesellschaft ist in Liquidation und gibt dies an."
    { prep with inLiquidation := .yes, liquidationStated := true },
  preparationCase "preparation-liquidation-missing" "Die Liquidation ist im Jahresabschluss nicht angegeben." { prep with inLiquidation := .yes },
  preparationCase "preparation-no-true-view" "Der Jahresabschluss vermittelt kein den tatsächlichen Verhältnissen entsprechendes Bild." { prep with trueAndFair := .no },
  preparationCase "preparation-special" "Besondere Umstände werden im Anhang erläutert."
    { prep with specialCircumstances := .yes, extraInAnnex := true },
  preparationCase "preparation-special-missing" "Besondere Umstände bleiben unerläutert." { prep with specialCircumstances := .yes },
  preparationCase "preparation-micro-special" "Die Kleinstkapitalgesellschaft macht die zusätzlichen Angaben unter der Bilanz."
    { microPrep with specialCircumstances := .yes, extraBelowBalance := true },
  preparationCase "preparation-micro-special-missing" "Die Kleinstkapitalgesellschaft macht keine zusätzlichen Angaben."
    { microPrep with specialCircumstances := .yes },
  preparationCase "preparation-issuer" "Der Inlandsemittent fügt die Versicherung bei." { prep with domesticIssuer := .yes, declarationGiven := true },
  preparationCase "preparation-issuer-missing" "Dem Jahresabschluss des Inlandsemittenten fehlt die Versicherung." { prep with domesticIssuer := .yes },
  exemptionCase "exemption-regular" "Das Tochterunternehmen erfüllt alle Befreiungsvoraussetzungen." exemption,
  exemptionCase "exemption-parent-route" "Das Mutterunternehmen hat die Konzernunterlagen offengelegt und sie sind auffindbar."
    { exemption with relief := parentRoute },
  exemptionCase "exemption-parent-not-findable" "Die vom Mutterunternehmen offengelegten Unterlagen sind nicht auffindbar."
    { exemption with relief := { parentRoute with findable := .no } },
  exemptionCase "exemption-parent-language" "Die Unterlagen des Mutterunternehmens sind weder deutsch noch englisch noch übersetzt."
    { exemption with relief := { parentRoute with languageOk := .no } },
  exemptionCase "exemption-no-consent" "Ein Gesellschafter hat nicht zugestimmt." { exemption with allPartnersConsented := .no },
  exemptionCase "exemption-no-guarantee" "Die Einstandserklärung des Mutterunternehmens ist offen." { exemption with parentGuarantee := .unknown },
  exemptionCase "exemption-no-directive" "Der Konzernabschluss ist nicht nach der Prüfungsrichtlinie geprüft."
    { exemption with relief := { exemption.relief with directiveAudit := .no } },
  exemptionCase "exemption-no-notes" "Die Befreiung ist im Konzernanhang nicht angegeben."
    { exemption with relief := { exemption.relief with inNotes := .no } },
  exemptionCase "exemption-no-opinion" "Der Bestätigungsvermerk ist nicht offengelegt."
    { exemption with relief := { exemption.relief with own := { ownDocs with opinion := .no } } },
  exemptionCase "exemption-no-resolution" "Der Beschluss der Gesellschafter ist nicht offengelegt."
    { exemption with relief := { exemption.relief with own := { ownDocs with resolution := .no } } },
  exemptionCase "exemption-capital-market" "Die Tochtergesellschaft ist kapitalmarktorientiert."
    { exemption with market := { organisedMarketUsed := .yes, admissionApplied := .no } },
  exemptionCase "exemption-parent-third-country" "Das Mutterunternehmen hat seinen Sitz außerhalb der Union und des Wirtschaftsraums."
    { exemption with parentInEea := .no },
  exemptionCase "exemption-not-included" "Die Gesellschaft ist nicht in den Konzernabschluss einbezogen."
    { exemption with includedInGroupAccounts := .no },
  exemptionCase "exemption-publicity-act" "Das Mutterunternehmen hat nach dem Publizitätsgesetz das Wahlrecht ausgeübt."
    { exemption with publgParent := .yes, publgOption := .yes },
  exemptionCase "exemption-publicity-act-no-option" "Das Mutterunternehmen stellt nach dem Publizitätsgesetz auf, ohne das Wahlrecht auszuüben."
    { exemption with publgParent := .yes, publgOption := .no },
  partnershipCase "partnership-gmbh-co" "Eine Kommanditgesellschaft hat nur eine Kapitalgesellschaft als persönlich haftenden Gesellschafter." partnership,
  partnershipCase "partnership-natural" "Neben der Kapitalgesellschaft haftet auch eine natürliche Person."
    { partnership with liable := [.natural, .corporation] },
  partnershipCase "partnership-behind" "Persönlich haftender Gesellschafter ist eine Personengesellschaft, hinter der eine natürliche Person haftet."
    { partnership with liable := [.partnership [.corporation, .natural]] },
  partnershipCase "partnership-chain" "Die Verbindung von Gesellschaften setzt sich über eine weitere Personengesellschaft bis zu einer natürlichen Person fort."
    { partnership with liable := [.partnership [.partnership [.corporation, .natural]]] },
  partnershipCase "partnership-chain-without-natural" "Die Kette von Personengesellschaften endet bei einer Kapitalgesellschaft."
    { partnership with liable := [.partnership [.partnership [.partnership [.corporation]]]] },
  partnershipCase "partnership-not-ohg-kg" "Es handelt sich nicht um eine offene Handelsgesellschaft oder Kommanditgesellschaft."
    { partnership with ohgOrKg := .no },
  partnershipCase "partnership-no-organ" "Der Handelnde ist kein Organmitglied der vertretungsberechtigten Gesellschaft."
    { partnership with organMember := .no },
  reliefCase "relief-regular" "Die Kommanditgesellschaft ist in den Konzernabschluss ihrer Komplementärin einbezogen." partnershipRelief,
  reliefCase "relief-not-included" "Die Gesellschaft ist in keinen Konzernabschluss einbezogen."
    { partnershipRelief with inGeneralPartnerGroup := .no },
  reliefCase "relief-parent" "Die Gesellschaft ist in den Konzernabschluss eines Mutterunternehmens mit größerer Gesamtheit einbezogen."
    { partnershipRelief with inGeneralPartnerGroup := .no, inParentGroup := .yes, parentInEea := .yes, largerGroup := .yes },
  reliefCase "relief-parent-small-group" "Der Konzernabschluss des Mutterunternehmens umfasst keine größere Gesamtheit."
    { partnershipRelief with inGeneralPartnerGroup := .no, inParentGroup := .yes, parentInEea := .yes, largerGroup := .no },
  reliefCase "relief-parent-third-country" "Das Mutterunternehmen hat seinen Sitz außerhalb der Union und des Wirtschaftsraums."
    { partnershipRelief with inGeneralPartnerGroup := .no, inParentGroup := .yes, parentInEea := .no, largerGroup := .yes },
  reliefCase "relief-natural-person" "Ein persönlich haftender Gesellschafter ist eine natürliche Person."
    { partnershipRelief with partnership := { partnership with liable := [.natural] } },
  reliefCase "relief-capital-market" "Die Gesellschaft ist kapitalmarktorientiert."
    { partnershipRelief with market := { organisedMarketUsed := .yes, admissionApplied := .no } },
  reliefCase "relief-no-directive" "Der Konzernabschluss ist nicht nach der Bilanzrichtlinie aufgestellt."
    { partnershipRelief with relief := { partnershipRelief.relief with directiveAccounts := .no } },
  reliefCase "relief-no-notes" "Die Befreiung ist im Konzernanhang nicht angegeben."
    { partnershipRelief with relief := { partnershipRelief.relief with inNotes := .no } },
  reliefCase "relief-no-disclosure" "Der Bestätigungsvermerk ist für die Gesellschaft nicht offengelegt."
    { partnershipRelief with relief := { partnershipRelief.relief with own := { groupAccounts := .yes, groupReport := .yes } } },
  reliefCase "relief-parent-route" "Das Mutterunternehmen hat die Konzernunterlagen offengelegt und sie sind auffindbar."
    { partnershipRelief with relief := parentOnly },
  reliefCase "relief-parent-route-language" "Die Unterlagen des Mutterunternehmens sind weder deutsch noch englisch noch übersetzt."
    { partnershipRelief with relief := { parentOnly with languageOk := .no } }
]

end Examples

def package : Package :=
  ⟨"corporate-accounts-scope", "Aufstellungspflicht, Befreiungen und Größenklassen nach §§ 264–267a HGB", Examples.cases⟩

end GermanLegalLean.HGB.CorporateAccountsScope
