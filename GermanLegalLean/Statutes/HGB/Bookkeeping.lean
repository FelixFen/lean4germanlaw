import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.HGB.Bookkeeping

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)

abbrev inv1Source := "hgb.240.1.1.list-assets-and-debts-with-values-at-start"
abbrev inv2Source := "hgb.240.2.1.inventory-for-each-year-end"
abbrev yearLengthSource := "hgb.240.2.2.business-year-at-most-twelve-months"
abbrev invTimeSource := "hgb.240.2.3.inventory-in-proper-course-of-business"
abbrev fixedValueSource := "hgb.240.3.1.fixed-quantity-and-value"
abbrev countCycleSource := "hgb.240.3.2.physical-count-every-three-years"
abbrev groupSource := "hgb.240.4.1.group-similar-items-at-weighted-average"
abbrev samplingSource := "hgb.241.1.1.statistical-sampling-permitted"
abbrev samplingGobSource := "hgb.241.1.2.sampling-method-follows-principles"
abbrev samplingValueSource := "hgb.241.1.3.sampling-equals-physical-count-in-value"
abbrev noCountSource := "hgb.241.2.1.no-physical-count-if-other-procedure-secures-stock"
abbrev separateSource := "hgb.241.3.1.1.separate-inventory-within-window"
abbrev rollSource := "hgb.241.3.1.2.roll-forward-or-back-secures-valuation"
abbrev exempt1Source := "hgb.241a.1.1.sole-trader-below-both-thresholds-two-years"
abbrev exempt2Source := "hgb.241a.2.1.new-business-first-balance-date"
abbrev balanceDutySource := "hgb.242.1.1.opening-balance-and-year-end-balance"
abbrev openingRulesSource := "hgb.242.1.2.opening-balance-follows-annual-accounts-rules"
abbrev incomeStatementSource := "hgb.242.2.1.income-statement-for-each-year-end"
abbrev compositionSource := "hgb.242.3.1.balance-and-income-statement-form-annual-accounts"
abbrev relief242Source := "hgb.242.4.1.paragraphs-1-to-3-not-for-sole-traders-of-241a"
abbrev reliefNewSource := "hgb.242.4.2.new-business-first-balance-date"
abbrev gobSource := "hgb.243.1.1.annual-accounts-follow-principles"
abbrev clearSource := "hgb.243.2.1.clear-and-orderly"
abbrev accountsTimeSource := "hgb.243.3.1.annual-accounts-in-proper-time"
abbrev languageSource := "hgb.244.1.1.german-language-and-euro"
abbrev signSource := "hgb.245.1.1.merchant-signs-with-date"
abbrev partnersSource := "hgb.245.1.2.all-personally-liable-partners-sign"
abbrev completeSource := "hgb.246.1.1.all-assets-debts-deferrals-expenses-income"
abbrev ownerSource := "hgb.246.1.2.assets-in-balance-of-economic-owner"
abbrev debtorSource := "hgb.246.1.3.debts-in-balance-of-debtor"
abbrev goodwillSource := "hgb.246.1.4.acquired-goodwill-is-limited-use-asset"
abbrev offsetBanSource := "hgb.246.2.1.no-offsetting"
abbrev pensionOffsetSource := "hgb.246.2.2.pension-cover-assets-offset-against-debts"
abbrev pensionExcessSource := "hgb.246.2.3.excess-shown-as-separate-asset-item"
abbrev continuitySource := "hgb.246.3.1.recognition-methods-kept"
abbrev continuityExceptionSource := "hgb.246.3.2.exceptions-as-in-252-2"
abbrev categoriesSource := "hgb.247.1.1.balance-categories-shown-separately"
abbrev fixedAssetsSource := "hgb.247.2.1.fixed-assets-only-if-permanent"
abbrev foundationSource := "hgb.248.1.1.no-asset-for-founding-costs"
abbrev equityCostSource := "hgb.248.1.2.no-asset-for-raising-equity"
abbrev insuranceSource := "hgb.248.1.3.no-asset-for-insurance-contract-costs"
abbrev ownIntangibleSource := "hgb.248.2.1.self-created-intangibles-may-be-capitalised"
abbrev bannedIntangibleSource := "hgb.248.2.2.self-created-brands-lists-and-similar-may-not"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

/-- Das Geschäftsjahr vom ersten bis zum letzten Tag dauert höchstens zwölf Monate. -/
def withinTwelveMonths (first last : BGB.Deadlines.Date) : Bool :=
  compare first last != .gt && compare last (first.addMonthsClip (.ofNat 12)) == .lt

/-- Das Datum liegt in den letzten drei Monaten vor oder den ersten zwei Monaten nach dem Stichtag. -/
def inInventoryWindow (balanceDate day : BGB.Deadlines.Date) : Bool :=
  compare day ((balanceDate.addDays 1).subMonthsClip (.ofNat 3)) != .lt &&
  compare day ((balanceDate.addDays 1).addMonthsClip (.ofNat 2)) == .lt

/-- Der Stichtag liegt höchstens drei Jahre nach der letzten körperlichen Bestandsaufnahme. -/
def countIsRecent (lastCount balanceDate : BGB.Deadlines.Date) : Bool :=
  compare balanceDate (lastCount.addMonthsClip (.ofNat 36)) != .gt

/-! ### §§ 240, 241: Inventar -/

inductive FixedKind where
  | tangibleFixed | supplies | other
  deriving BEq, DecidableEq, Repr

inductive GroupKind where
  | stock | otherMovable | other
  deriving BEq, DecidableEq, Repr

structure Inventory where
  name : String
  atTime : Moment
  atBusinessStart : Bool
  yearStart : BGB.Deadlines.Date
  balanceDate : BGB.Deadlines.Date
  merchant : Evidence := .unknown
  /-- Einzelkaufmann im Sinn des § 241a. -/
  relieved : Evidence := .unknown
  listsAssets : Evidence := .unknown
  valuesStated : Evidence := .unknown
  inventoryPrepared : Evidence := .unknown
  timely : Evidence := .unknown
  fixedValueUsed : Bool := false
  fixedKind : FixedKind := .other
  regularlyReplaced : Evidence := .unknown
  minorImportance : Evidence := .unknown
  stableStock : Evidence := .unknown
  lastCount : BGB.Deadlines.Date := date("2000-01-01")
  /-- Abweichung von der Dreijahresfrist ist ausnahmsweise begründet („in der Regel“). -/
  countException : Evidence := .unknown
  grouped : Bool := false
  groupKind : GroupKind := .other
  similar : Evidence := .unknown
  weightedAverage : Evidence := .unknown
  sampling : Bool := false
  recognisedStatistics : Evidence := .unknown
  samplingGob : Evidence := .unknown
  samplingEquivalent : Evidence := .unknown
  noCount : Bool := false
  otherProcedureGob : Evidence := .unknown
  otherProcedureSecures : Evidence := .unknown
  omittedFromInventory : Bool := false
  separateDate : BGB.Deadlines.Date := date("2000-01-01")
  separateByCountOrProcedure : Evidence := .unknown
  separateStatesKindQuantityValue : Evidence := .unknown
  rollProcedureGob : Evidence := .unknown
  rollSecuresValuation : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Inventory.scope (a : Inventory) (source : String) : Guard := .all [
  .check "Das Inventar ist bezeichnet" (!a.name.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source],
  .fact "Es handelt sich um einen Kaufmann" a.merchant [source],
  .deny (.fact "Der Einzelkaufmann ist nach § 241a befreit" a.relieved [source])]

def Inventory.opening (a : Inventory) : Guard := .all [
  a.scope inv1Source,
  .any [.check "Es geht nicht um den Beginn des Handelsgewerbes" (!a.atBusinessStart),
        .all [.fact "Grundstücke, Forderungen, Schulden, bares Geld und sonstige Vermögensgegenstände sind genau verzeichnet" a.listsAssets [inv1Source],
              .fact "Der Wert der einzelnen Vermögensgegenstände und Schulden ist angegeben" a.valuesStated [inv1Source]]]]

def Inventory.yearEnd (a : Inventory) : Guard := .all [
  a.scope inv2Source,
  .any [.check "Es geht um den Beginn des Handelsgewerbes" a.atBusinessStart,
        .fact "Ein Inventar für den Schluss des Geschäftsjahrs ist aufgestellt" a.inventoryPrepared [inv2Source]]]

def Inventory.yearLength (a : Inventory) : Guard := .all [
  a.scope yearLengthSource,
  .check "Das Geschäftsjahr dauert nicht länger als zwölf Monate" (withinTwelveMonths a.yearStart a.balanceDate)]

def Inventory.timeliness (a : Inventory) : Guard := .all [
  a.scope invTimeSource,
  .fact "Die Aufstellung erfolgt innerhalb der dem ordnungsmäßigen Geschäftsgang entsprechenden Zeit" a.timely [invTimeSource]]

def Inventory.fixedValue (a : Inventory) : Guard := .all [
  a.scope fixedValueSource,
  .any [.check "Es wird kein Festwert angesetzt" (!a.fixedValueUsed),
        .all [.check "Sachanlagevermögen oder Roh-, Hilfs- und Betriebsstoffe"
                (a.fixedKind == .tangibleFixed || a.fixedKind == .supplies),
              .fact "Die Gegenstände werden regelmäßig ersetzt" a.regularlyReplaced [fixedValueSource],
              .fact "Ihr Gesamtwert ist für das Unternehmen von nachrangiger Bedeutung" a.minorImportance [fixedValueSource],
              .fact "Bestand in Größe, Wert und Zusammensetzung nur geringen Veränderungen unterworfen" a.stableStock [fixedValueSource]]]]

def Inventory.countCycle (a : Inventory) : Guard := .all [
  a.scope countCycleSource,
  .any [.check "Es wird kein Festwert angesetzt" (!a.fixedValueUsed),
        .check "Die letzte körperliche Bestandsaufnahme liegt höchstens drei Jahre zurück" (countIsRecent a.lastCount a.balanceDate),
        .fact "Eine Ausnahme von der Dreijahresregel ist begründet" a.countException [countCycleSource]]]

def Inventory.groupValue (a : Inventory) : Guard := .all [
  a.scope groupSource,
  .any [.check "Es wird keine Gruppenbewertung angewendet" (!a.grouped),
        .all [.check "Vorratsvermögen oder andere bewegliche Vermögensgegenstände und Schulden" (a.groupKind != .other),
              .fact "Die Gegenstände sind gleichartig oder annähernd gleichwertig" a.similar [groupSource],
              .fact "Sie sind mit dem gewogenen Durchschnittswert angesetzt" a.weightedAverage [groupSource]]]]

def Inventory.samplingAllowed (a : Inventory) : Guard := .all [
  a.scope samplingSource,
  .any [.check "Es werden keine Stichproben verwendet" (!a.sampling),
        .fact "Es wird ein anerkanntes mathematisch-statistisches Verfahren verwendet" a.recognisedStatistics [samplingSource]]]

def Inventory.samplingGobCompliant (a : Inventory) : Guard := .all [
  a.scope samplingGobSource,
  .any [.check "Es werden keine Stichproben verwendet" (!a.sampling),
        .fact "Das Verfahren entspricht den Grundsätzen ordnungsmäßiger Buchführung" a.samplingGob [samplingGobSource]]]

def Inventory.samplingEquivalence (a : Inventory) : Guard := .all [
  a.scope samplingValueSource,
  .any [.check "Es werden keine Stichproben verwendet" (!a.sampling),
        .fact "Der Aussagewert kommt dem einer körperlichen Bestandsaufnahme gleich" a.samplingEquivalent [samplingValueSource]]]

def Inventory.countWaiver (a : Inventory) : Guard := .all [
  a.scope noCountSource,
  .any [.check "Auf die körperliche Bestandsaufnahme wird nicht verzichtet" (!a.noCount),
        .all [.fact "Das andere Verfahren entspricht den Grundsätzen ordnungsmäßiger Buchführung" a.otherProcedureGob [noCountSource],
              .fact "Der Bestand nach Art, Menge und Wert ist auch ohne Bestandsaufnahme gesichert" a.otherProcedureSecures [noCountSource]]]]

def Inventory.separateInventory (a : Inventory) : Guard := .all [
  a.scope separateSource,
  .any [.check "Es wird kein Vermögensgegenstand im Inventar ausgelassen" (!a.omittedFromInventory),
        .all [.fact "Der Bestand ist auf Grund einer Bestandsaufnahme oder eines zulässigen Verfahrens verzeichnet" a.separateByCountOrProcedure [separateSource],
              .fact "Das besondere Inventar gibt Art, Menge und Wert an" a.separateStatesKindQuantityValue [separateSource],
              .check "Das besondere Inventar liegt in den letzten drei Monaten davor oder ersten zwei Monaten danach"
                (inInventoryWindow a.balanceDate a.separateDate)]]]

def Inventory.rollForward (a : Inventory) : Guard := .all [
  a.scope rollSource,
  .any [.check "Es wird kein Vermögensgegenstand im Inventar ausgelassen" (!a.omittedFromInventory),
        .all [.fact "Das Fortschreibungs- oder Rückrechnungsverfahren entspricht den Grundsätzen ordnungsmäßiger Buchführung" a.rollProcedureGob [rollSource],
              .fact "Der Bestand am Stichtag ist dadurch ordnungsgemäß bewertbar" a.rollSecuresValuation [rollSource]]]]

def Inventory.findings (a : Inventory) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "opening" [inv1Source] "Der Kaufmann hat zu Beginn Vermögen und Schulden genau mit Wert verzeichnet" a.opening,
   b "year-end" [inv2Source] "Das Inventar für den Schluss des Geschäftsjahrs ist aufgestellt" a.yearEnd,
   b "year-length" [yearLengthSource] "Das Geschäftsjahr überschreitet zwölf Monate nicht" a.yearLength,
   b "timely" [invTimeSource] "Das Inventar ist in ordnungsmäßiger Zeit aufgestellt" a.timeliness,
   b "fixed-value" [fixedValueSource] "Der Festwert ist zulässig" a.fixedValue,
   b "count-cycle" [countCycleSource] "Die körperliche Bestandsaufnahme ist in der Regel alle drei Jahre erfolgt" a.countCycle,
   b "group" [groupSource] "Die Gruppenbewertung mit gewogenem Durchschnitt ist zulässig" a.groupValue,
   b "sampling" [samplingSource] "Das Stichprobenverfahren ist ein anerkanntes mathematisch-statistisches" a.samplingAllowed,
   b "sampling-gob" [samplingGobSource] "Das Stichprobenverfahren entspricht den Grundsätzen ordnungsmäßiger Buchführung" a.samplingGobCompliant,
   b "sampling-value" [samplingValueSource] "Das Stichprobeninventar hat den Aussagewert einer Bestandsaufnahme" a.samplingEquivalence,
   b "no-count" [noCountSource] "Auf die körperliche Bestandsaufnahme zum Stichtag darf verzichtet werden" a.countWaiver,
   b "separate" [separateSource] "Das besondere Inventar liegt im zulässigen Zeitfenster" a.separateInventory,
   b "roll" [rollSource] "Fortschreibung oder Rückrechnung sichert die Bewertung am Stichtag" a.rollForward]

/-! ### § 241a, § 242 Absatz 4: Befreiung kleiner Einzelkaufleute -/

structure Figures where
  balanceDate : BGB.Deadlines.Date
  /-- Umsatzerlöse in Euro. -/
  sales : Nat
  /-- Jahresüberschuss in Euro; ein Jahresfehlbetrag ist negativ. -/
  surplus : Int
  deriving Repr

def Figures.withinLimits (f : Figures) : Bool := f.sales ≤ 800000 && f.surplus ≤ 80000

/-- Der zweite Abschlussstichtag folgt dem ersten höchstens ein Geschäftsjahr später. -/
def consecutive (f g : Figures) : Bool :=
  compare f.balanceDate g.balanceDate == .lt && compare g.balanceDate (f.balanceDate.addMonthsClip (.ofNat 12)) != .gt

structure Exemption where
  name : String
  atTime : Moment
  soleTrader : Evidence := .unknown
  first : Figures
  second : Option Figures := none
  newlyFounded : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Exemption.scope (a : Exemption) (source : String) : Guard := .all [
  .check "Die Befreiung ist bezeichnet" (!a.name.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source],
  .fact "Es handelt sich um einen Einzelkaufmann" a.soleTrader [source]]

def Exemption.twoYears (a : Exemption) (source : String) : Guard := .all [
  a.scope source,
  match a.second with
  | none => .fact "Zahlen für zwei aufeinander folgende Abschlussstichtage liegen vor" .no [source]
  | some s => .all [
      .check "Die Abschlussstichtage folgen aufeinander" (consecutive a.first s),
      .check "Umsatzerlöse höchstens 800 000 Euro und Jahresüberschuss höchstens 80 000 Euro am ersten Stichtag" a.first.withinLimits,
      .check "Umsatzerlöse höchstens 800 000 Euro und Jahresüberschuss höchstens 80 000 Euro am zweiten Stichtag" s.withinLimits]]

def Exemption.newBusiness (a : Exemption) (source : String) : Guard := .all [
  a.scope source,
  .fact "Es handelt sich um eine Neugründung" a.newlyFounded [source],
  .check "Die Werte werden am ersten Abschlussstichtag nach der Neugründung nicht überschritten" a.first.withinLimits]

def Exemption.books (a : Exemption) : Guard := a.twoYears exempt1Source
def Exemption.booksNew (a : Exemption) : Guard := a.newBusiness exempt2Source
def Exemption.statements (a : Exemption) : Guard := a.twoYears relief242Source
def Exemption.statementsNew (a : Exemption) : Guard := a.newBusiness reliefNewSource

def Exemption.findings (a : Exemption) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "books" [exempt1Source] "§§ 238 bis 241 brauchen nicht angewendet zu werden (zwei Geschäftsjahre unter den Grenzen)" a.books,
   b "books-new" [exempt2Source] "Bei Neugründung tritt die Befreiung schon am ersten Abschlussstichtag ein" a.booksNew,
   b "statements" [relief242Source] "§ 242 Absätze 1 bis 3 sind nicht anzuwenden" a.statements,
   b "statements-new" [reliefNewSource] "Bei Neugründung tritt die Befreiung von § 242 schon am ersten Abschlussstichtag ein" a.statementsNew]

/-! ### §§ 242 bis 245: Aufstellung des Jahresabschlusses -/

inductive Language where
  | german | other
  deriving BEq, DecidableEq, Repr

inductive Currency where
  | euro | other
  deriving BEq, DecidableEq, Repr

structure Accounts where
  name : String
  atTime : Moment
  merchant : Evidence := .unknown
  relieved : Evidence := .unknown
  atBusinessStart : Bool
  balancePrepared : Evidence := .unknown
  openingRulesApplied : Evidence := .unknown
  incomeStatement : Evidence := .unknown
  gob : Evidence := .unknown
  clear : Evidence := .unknown
  orderly : Evidence := .unknown
  timely : Evidence := .unknown
  language : Language := .german
  currency : Currency := .euro
  signedByMerchant : Evidence := .unknown
  dated : Evidence := .unknown
  liablePartners : Nat := 0
  signatures : Nat := 0
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Accounts.scope (a : Accounts) (source : String) : Guard := .all [
  .check "Der Abschluss ist bezeichnet" (!a.name.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source],
  .fact "Es handelt sich um einen Kaufmann" a.merchant [source],
  .deny (.fact "Der Einzelkaufmann ist nach § 241a befreit" a.relieved [source])]

def Accounts.balanceDuty (a : Accounts) : Guard := .all [
  a.scope balanceDutySource,
  .fact (if a.atBusinessStart then "Eine Eröffnungsbilanz ist aufgestellt" else "Eine Bilanz für den Schluss des Geschäftsjahrs ist aufgestellt")
    a.balancePrepared [balanceDutySource]]

def Accounts.openingRules (a : Accounts) : Guard := .all [
  a.scope openingRulesSource,
  .any [.check "Es geht nicht um die Eröffnungsbilanz" (!a.atBusinessStart),
        .fact "Die bilanzbezogenen Vorschriften für den Jahresabschluss sind entsprechend angewendet" a.openingRulesApplied [openingRulesSource]]]

def Accounts.incomeDuty (a : Accounts) : Guard := .all [
  a.scope incomeStatementSource,
  .any [.check "Es geht um den Beginn des Handelsgewerbes" a.atBusinessStart,
        .fact "Eine Gewinn- und Verlustrechnung für das Geschäftsjahr ist aufgestellt" a.incomeStatement [incomeStatementSource]]]

def Accounts.composition (a : Accounts) : Guard := .all [
  a.scope compositionSource,
  .fact "Eine Bilanz liegt vor" a.balancePrepared [compositionSource],
  .any [.check "Beginn des Handelsgewerbes: nur die Eröffnungsbilanz" a.atBusinessStart,
        .fact "Eine Gewinn- und Verlustrechnung liegt vor" a.incomeStatement [compositionSource]]]

def Accounts.relief (a : Accounts) (source : String) : Guard := .all [
  .check "Der Abschluss ist bezeichnet" (!a.name.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source],
  .fact "Es handelt sich um einen Einzelkaufmann nach § 241a" a.relieved [source]]

def Accounts.principles (a : Accounts) : Guard := .all [
  a.scope gobSource,
  .fact "Der Jahresabschluss ist nach den Grundsätzen ordnungsmäßiger Buchführung aufgestellt" a.gob [gobSource]]

def Accounts.clarity (a : Accounts) : Guard := .all [
  a.scope clearSource,
  .fact "Der Jahresabschluss ist klar" a.clear [clearSource],
  .fact "Der Jahresabschluss ist übersichtlich" a.orderly [clearSource]]

def Accounts.timeliness (a : Accounts) : Guard := .all [
  a.scope accountsTimeSource,
  .fact "Aufstellung innerhalb der ordnungsmäßigem Geschäftsgang entsprechenden Zeit" a.timely [accountsTimeSource]]

def Accounts.languageAndCurrency (a : Accounts) : Guard := .all [
  a.scope languageSource,
  .check "Der Jahresabschluss ist in deutscher Sprache aufgestellt" (a.language == .german),
  .check "Der Jahresabschluss ist in Euro aufgestellt" (a.currency == .euro)]

def Accounts.signature (a : Accounts) : Guard := .all [
  a.scope signSource,
  .fact "Der Kaufmann hat unterzeichnet" a.signedByMerchant [signSource],
  .fact "Die Unterschrift trägt das Datum" a.dated [signSource]]

def Accounts.allPartners (a : Accounts) : Guard := .all [
  a.scope partnersSource,
  .any [.check "Es ist höchstens ein persönlich haftender Gesellschafter vorhanden" (a.liablePartners ≤ 1),
        .check "Alle persönlich haftenden Gesellschafter haben unterzeichnet" (a.liablePartners ≤ a.signatures)]]

def Accounts.findings (a : Accounts) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "balance" [balanceDutySource] "Die Eröffnungsbilanz beziehungsweise Bilanz ist aufgestellt" a.balanceDuty,
   b "opening-rules" [openingRulesSource] "Auf die Eröffnungsbilanz sind die Bilanzvorschriften entsprechend angewendet" a.openingRules,
   b "income" [incomeStatementSource] "Die Gewinn- und Verlustrechnung ist aufgestellt" a.incomeDuty,
   b "composition" [compositionSource] "Bilanz und Gewinn- und Verlustrechnung bilden den Jahresabschluss" a.composition,
   b "relief" [relief242Source] "Der Einzelkaufmann nach § 241a braucht § 242 Absätze 1 bis 3 nicht anzuwenden"
     (a.relief relief242Source),
   b "gob" [gobSource] "Der Jahresabschluss ist nach den Grundsätzen ordnungsmäßiger Buchführung aufgestellt" a.principles,
   b "clear" [clearSource] "Der Jahresabschluss ist klar und übersichtlich" a.clarity,
   b "time" [accountsTimeSource] "Der Jahresabschluss ist in der ordnungsmäßigen Zeit aufgestellt" a.timeliness,
   b "language" [languageSource] "Der Jahresabschluss ist in deutscher Sprache und in Euro aufgestellt" a.languageAndCurrency,
   b "sign" [signSource] "Der Kaufmann hat den Jahresabschluss mit Datum unterzeichnet" a.signature,
   b "partners" [partnersSource] "Alle persönlich haftenden Gesellschafter haben unterzeichnet" a.allPartners]

/-! ### § 246: Vollständigkeit, Zurechnung, Verrechnungsverbot -/

inductive Party where
  | merchant | other
  deriving BEq, DecidableEq, Repr

structure Recognition where
  name : String
  atTime : Moment
  allIncluded : Evidence := .unknown
  /-- Das Gesetz bestimmt für den Posten etwas anderes. -/
  statutoryException : Evidence := .unknown
  owner : Party := .merchant
  economicOwner : Option Party := none
  recognisedBy : Party := .merchant
  debtor : Party := .merchant
  debtRecognisedBy : Party := .merchant
  consideration : Nat := 0
  netValue : Nat := 0
  goodwillShown : Nat := 0
  goodwillAsLimitedAsset : Evidence := .unknown
  /-- Es wird ohne gesetzliche Zulassung Aktiv- gegen Passivposten verrechnet. -/
  offsetAssetLiability : Evidence := .unknown
  offsetExpenseIncome : Evidence := .unknown
  offsetLandRights : Evidence := .unknown
  shieldedFromCreditors : Evidence := .unknown
  solelyForPensions : Evidence := .unknown
  coverAssets : Nat := 0
  obligation : Nat := 0
  obligationShown : Nat := 0
  excessShown : Nat := 0
  sameMethods : Evidence := .unknown
  exceptionGround : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Recognition.scope (a : Recognition) (source : String) : Guard := .all [
  .check "Der Jahresabschluss ist bezeichnet" (!a.name.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Recognition.complete (a : Recognition) : Guard := .all [
  a.scope completeSource,
  .any [.fact "Das Gesetz bestimmt etwas anderes" a.statutoryException [completeSource],
        .fact "Sämtliche Vermögensgegenstände, Schulden, Rechnungsabgrenzungsposten, Aufwendungen und Erträge sind enthalten" a.allIncluded [completeSource]]]

/-- Der Gegenstand gehört dem Eigentümer, ist aber wirtschaftlich dem anderen zuzurechnen. -/
def Recognition.assetHolder (a : Recognition) : Party := a.economicOwner.getD a.owner

def Recognition.ownership (a : Recognition) : Guard := .all [
  a.scope ownerSource,
  .check "Der Gegenstand steht in der Bilanz des Eigentümers, bei abweichender wirtschaftlicher Zurechnung in der des wirtschaftlich Berechtigten"
    (a.recognisedBy == a.assetHolder)]

def Recognition.debtsOfDebtor (a : Recognition) : Guard := .all [
  a.scope debtorSource,
  .check "Die Schuld steht in der Bilanz des Schuldners" (a.debtRecognisedBy == a.debtor)]

def Recognition.goodwill (a : Recognition) : Guard := .all [
  a.scope goodwillSource,
  .check "Der angesetzte Geschäfts- oder Firmenwert ist der Betrag, um den die Gegenleistung den Wert der Vermögensgegenstände abzüglich Schulden übersteigt"
    (a.goodwillShown == a.consideration - a.netValue),
  .any [.check "Es besteht kein Unterschiedsbetrag" (a.consideration ≤ a.netValue),
        .fact "Er gilt als zeitlich begrenzt nutzbarer Vermögensgegenstand" a.goodwillAsLimitedAsset [goodwillSource]]]

def Recognition.noOffset (a : Recognition) : Guard := .all [
  a.scope offsetBanSource,
  .deny (.fact "Aktivposten sind mit Passivposten verrechnet" a.offsetAssetLiability [offsetBanSource]),
  .deny (.fact "Aufwendungen sind mit Erträgen verrechnet" a.offsetExpenseIncome [offsetBanSource]),
  .deny (.fact "Grundstücksrechte sind mit Grundstückslasten verrechnet" a.offsetLandRights [offsetBanSource])]

def Recognition.pensionCover (a : Recognition) : Bool := a.shieldedFromCreditors == .yes && a.solelyForPensions == .yes

def Recognition.pensionOffset (a : Recognition) : Guard := .all [
  a.scope pensionOffsetSource,
  .any [.check "Die Vermögensgegenstände sind nicht dem Gläubigerzugriff entzogen und ausschließlich für Altersversorgungsverpflichtungen bestimmt" (!a.pensionCover),
        .check "Die Schuld ist nur mit dem nicht gedeckten Betrag ausgewiesen" (a.obligationShown == a.obligation - a.coverAssets)]]

def Recognition.pensionExcess (a : Recognition) : Guard := .all [
  a.scope pensionExcessSource,
  .any [.check "Die Vermögensgegenstände sind nicht dem Gläubigerzugriff entzogen und ausschließlich für Altersversorgungsverpflichtungen bestimmt" (!a.pensionCover),
        .check "Ein übersteigender Zeitwert ist unter einem gesonderten Posten aktiviert" (a.excessShown == a.coverAssets - a.obligation)]]

def Recognition.continuity (a : Recognition) : Guard := .all [
  a.scope continuitySource,
  .fact "Die Ansatzmethoden des vorhergehenden Jahresabschlusses sind beibehalten" a.sameMethods [continuitySource]]

def Recognition.continuityException (a : Recognition) : Guard := .all [
  a.scope continuityExceptionSource,
  .any [.fact "Die Ansatzmethoden des vorhergehenden Jahresabschlusses sind beibehalten" a.sameMethods [continuityExceptionSource],
        .fact "Ein Ausnahmegrund nach § 252 Absatz 2 liegt vor" a.exceptionGround [continuityExceptionSource]]]

def Recognition.findings (a : Recognition) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "complete" [completeSource] "Der Jahresabschluss enthält alle Posten" a.complete,
   b "owner" [ownerSource] "Der Vermögensgegenstand ist beim richtigen Bilanzierenden ausgewiesen" a.ownership,
   b "debtor" [debtorSource] "Die Schuld ist beim Schuldner ausgewiesen" a.debtsOfDebtor,
   b "goodwill" [goodwillSource] "Der entgeltlich erworbene Geschäfts- oder Firmenwert ist richtig angesetzt" a.goodwill,
   b "no-offset" [offsetBanSource] "Das Verrechnungsverbot ist beachtet" a.noOffset,
   b "pension" [pensionOffsetSource] "Altersversorgungsvermögen ist mit den Schulden verrechnet" a.pensionOffset,
   b "excess" [pensionExcessSource] "Ein Überhang ist gesondert aktiviert" a.pensionExcess,
   b "continuity" [continuitySource] "Die Ansatzmethoden sind beibehalten" a.continuity,
   b "continuity-exception" [continuityExceptionSource] "Eine Abweichung ist nur aus einem Grund nach § 252 Absatz 2 erfolgt" a.continuityException]

/-! ### §§ 247, 248: Inhalt der Bilanz, Bilanzierungsverbote -/

inductive ExpenseKind where
  | foundation | equityRaising | insurance | other
  deriving BEq, DecidableEq, Repr

inductive IntangibleKind where
  | brand | printTitle | publishingRight | customerList | comparable | development | other
  deriving BEq, DecidableEq, Repr

def IntangibleKind.banned : IntangibleKind → Bool
  | .brand | .printTitle | .publishingRight | .customerList | .comparable => true
  | _ => false

structure BalanceSheet where
  name : String
  atTime : Moment
  fixedAssetsShown : Evidence := .unknown
  currentAssetsShown : Evidence := .unknown
  equityShown : Evidence := .unknown
  debtsShown : Evidence := .unknown
  deferralsShown : Evidence := .unknown
  adequatelyBroken : Evidence := .unknown
  classifiedAsFixed : Bool := false
  intendedPermanent : Evidence := .unknown
  expense : ExpenseKind := .other
  expenseCapitalised : Bool := false
  selfCreated : Bool := false
  intangible : Bool := false
  fixedAsset : Bool := false
  intangibleKind : IntangibleKind := .other
  capitalised : Bool := false
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def BalanceSheet.scope (a : BalanceSheet) (source : String) : Guard := .all [
  .check "Die Bilanz ist bezeichnet" (!a.name.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def BalanceSheet.categories (a : BalanceSheet) : Guard := .all [
  a.scope categoriesSource,
  .fact "Anlagevermögen ist gesondert ausgewiesen" a.fixedAssetsShown [categoriesSource],
  .fact "Umlaufvermögen ist gesondert ausgewiesen" a.currentAssetsShown [categoriesSource],
  .fact "Eigenkapital ist gesondert ausgewiesen" a.equityShown [categoriesSource],
  .fact "Schulden sind gesondert ausgewiesen" a.debtsShown [categoriesSource],
  .fact "Rechnungsabgrenzungsposten sind gesondert ausgewiesen" a.deferralsShown [categoriesSource],
  .fact "Die Posten sind hinreichend aufgegliedert" a.adequatelyBroken [categoriesSource]]

def BalanceSheet.fixedAssets (a : BalanceSheet) : Guard := .all [
  a.scope fixedAssetsSource,
  .any [.check "Der Gegenstand ist nicht dem Anlagevermögen zugeordnet" (!a.classifiedAsFixed),
        .fact "Der Gegenstand ist dazu bestimmt, dauernd dem Geschäftsbetrieb zu dienen" a.intendedPermanent [fixedAssetsSource]]]

def BalanceSheet.noExpenseAsset (a : BalanceSheet) (kind : ExpenseKind) (source : String) : Guard := .all [
  a.scope source,
  .any [.check "Es handelt sich nicht um diese Aufwendungen" (a.expense != kind),
        .check "Die Aufwendungen sind nicht als Aktivposten aufgenommen" (!a.expenseCapitalised)]]

def BalanceSheet.foundation (a : BalanceSheet) : Guard := a.noExpenseAsset .foundation foundationSource
def BalanceSheet.equityCost (a : BalanceSheet) : Guard := a.noExpenseAsset .equityRaising equityCostSource
def BalanceSheet.insurance (a : BalanceSheet) : Guard := a.noExpenseAsset .insurance insuranceSource

def BalanceSheet.ownIntangible (a : BalanceSheet) : Guard := .all [
  a.scope ownIntangibleSource,
  .any [.check "Der Gegenstand wird nicht aktiviert" (!a.capitalised),
        .check "Selbst geschaffener immaterieller Vermögensgegenstand des Anlagevermögens, dessen Aktivierung zulässig ist"
          (a.selfCreated && a.intangible && a.fixedAsset && !a.intangibleKind.banned)]]

def BalanceSheet.bannedIntangible (a : BalanceSheet) : Guard := .all [
  a.scope bannedIntangibleSource,
  .any [.check "Es handelt sich nicht um selbst geschaffene Marken, Drucktitel, Verlagsrechte, Kundenlisten oder Vergleichbares"
          (!(a.selfCreated && a.intangible && a.intangibleKind.banned)),
        .check "Der Gegenstand ist nicht als Aktivposten aufgenommen" (!a.capitalised)]]

def BalanceSheet.findings (a : BalanceSheet) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "categories" [categoriesSource] "Anlage- und Umlaufvermögen, Eigenkapital, Schulden und Abgrenzungsposten sind gesondert ausgewiesen" a.categories,
   b "fixed" [fixedAssetsSource] "Das Anlagevermögen enthält nur dauernd dienende Gegenstände" a.fixedAssets,
   b "foundation" [foundationSource] "Gründungsaufwendungen sind nicht aktiviert" a.foundation,
   b "equity-cost" [equityCostSource] "Eigenkapitalbeschaffungskosten sind nicht aktiviert" a.equityCost,
   b "insurance" [insuranceSource] "Versicherungsabschlusskosten sind nicht aktiviert" a.insurance,
   b "own-intangible" [ownIntangibleSource] "Die Aktivierung des selbst geschaffenen immateriellen Gegenstands ist zulässig" a.ownIntangible,
   b "banned-intangible" [bannedIntangibleSource] "Selbst geschaffene Marken, Listen und Vergleichbares sind nicht aktiviert" a.bannedIntangible]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-11"), 0⟩

def inventory : Inventory :=
  { name := "Inventar zum 31.12.2025", atTime := evaluation, atBusinessStart := false,
    yearStart := date("2025-01-01"), balanceDate := date("2025-12-31"), merchant := .yes, relieved := .no,
    listsAssets := .yes, valuesStated := .yes, inventoryPrepared := .yes, timely := .yes,
    fixedValueUsed := true, fixedKind := .tangibleFixed, regularlyReplaced := .yes, minorImportance := .yes,
    stableStock := .yes, lastCount := date("2024-06-30"), countException := .no,
    grouped := true, groupKind := .stock, similar := .yes, weightedAverage := .yes,
    sampling := true, recognisedStatistics := .yes, samplingGob := .yes, samplingEquivalent := .yes,
    noCount := true, otherProcedureGob := .yes, otherProcedureSecures := .yes,
    omittedFromInventory := true, separateDate := date("2025-11-20"), separateByCountOrProcedure := .yes,
    separateStatesKindQuantityValue := .yes, rollProcedureGob := .yes, rollSecuresValuation := .yes,
    pinnedVersionApplies := .yes }

theorem inventory_rules_check_duration_cycle_and_simplifications :
    inventory.opening.established ∧ inventory.yearEnd.established ∧ inventory.yearLength.established ∧
    inventory.fixedValue.established ∧ inventory.countCycle.established ∧ inventory.groupValue.established ∧
    inventory.samplingAllowed.established ∧ inventory.samplingEquivalence.established ∧
    inventory.countWaiver.established ∧ inventory.separateInventory.established ∧ inventory.rollForward.established ∧
    ({ inventory with balanceDate := date("2026-01-01") } : Inventory).yearLength.established false ∧
    ({ inventory with yearStart := date("2025-07-01"), balanceDate := date("2025-12-31") } : Inventory).yearLength.established ∧
    ({ inventory with lastCount := date("2022-12-31") } : Inventory).countCycle.established ∧
    ({ inventory with lastCount := date("2022-12-30") } : Inventory).countCycle.established false ∧
    ({ inventory with lastCount := date("2022-12-30"), countException := .yes } : Inventory).countCycle.established ∧
    ({ inventory with regularlyReplaced := .no } : Inventory).fixedValue.established false ∧
    ({ inventory with fixedKind := .other } : Inventory).fixedValue.established false ∧
    ({ inventory with similar := .no } : Inventory).groupValue.established false ∧
    ({ inventory with samplingEquivalent := .no } : Inventory).samplingEquivalence.established false ∧
    ({ inventory with otherProcedureSecures := .no } : Inventory).countWaiver.established false ∧
    ({ inventory with separateDate := date("2025-09-30") } : Inventory).separateInventory.established false ∧
    ({ inventory with separateDate := date("2026-02-28") } : Inventory).separateInventory.established ∧
    ({ inventory with separateDate := date("2026-03-01") } : Inventory).separateInventory.established false ∧
    ({ inventory with rollSecuresValuation := .no } : Inventory).rollForward.established false ∧
    ({ inventory with relieved := .yes } : Inventory).yearEnd.established false ∧
    !({ inventory with timely := .unknown } : Inventory).timeliness.established := by
  decide +kernel

def exemption : Exemption :=
  { name := "Einzelkaufmann Beispiel", atTime := evaluation, soleTrader := .yes,
    first := ⟨date("2024-12-31"), 800000, 80000⟩, second := some ⟨date("2025-12-31"), 799999, 12000⟩,
    newlyFounded := .no, pinnedVersionApplies := .yes }

theorem small_sole_trader_is_relieved_only_below_both_thresholds_in_two_consecutive_years :
    exemption.books.established ∧ exemption.statements.established ∧
    ({ exemption with second := some ⟨date("2025-12-31"), 800001, 12000⟩ } : Exemption).books.established false ∧
    ({ exemption with second := some ⟨date("2025-12-31"), 700000, 80001⟩ } : Exemption).books.established false ∧
    ({ exemption with first := ⟨date("2024-12-31"), 800001, 0⟩ } : Exemption).statements.established false ∧
    ({ exemption with second := some ⟨date("2025-12-31"), 100000, -5000⟩ } : Exemption).books.established ∧
    ({ exemption with second := some ⟨date("2026-12-31"), 700000, 1000⟩ } : Exemption).books.established false ∧
    ({ exemption with second := none } : Exemption).books.established false ∧
    ({ exemption with soleTrader := .no } : Exemption).books.established false ∧
    ({ exemption with newlyFounded := .yes, second := none } : Exemption).booksNew.established ∧
    ({ exemption with newlyFounded := .yes, second := none, first := ⟨date("2025-12-31"), 900000, 10⟩ } : Exemption).statementsNew.established false ∧
    ({ exemption with newlyFounded := .no, second := none } : Exemption).booksNew.established false := by
  decide +kernel

def accounts : Accounts :=
  { name := "Jahresabschluss 2025", atTime := evaluation, merchant := .yes, relieved := .no, atBusinessStart := false,
    balancePrepared := .yes, openingRulesApplied := .yes, incomeStatement := .yes, gob := .yes, clear := .yes,
    orderly := .yes, timely := .yes, signedByMerchant := .yes, dated := .yes, liablePartners := 3, signatures := 3,
    pinnedVersionApplies := .yes }

theorem annual_accounts_need_balance_income_german_euro_and_all_signatures :
    accounts.balanceDuty.established ∧ accounts.incomeDuty.established ∧ accounts.composition.established ∧
    accounts.languageAndCurrency.established ∧ accounts.signature.established ∧ accounts.allPartners.established ∧
    ({ accounts with relieved := .yes } : Accounts).balanceDuty.established false ∧
    (accounts.relief relief242Source).established false ∧
    (({ accounts with relieved := .yes } : Accounts).relief relief242Source).established ∧
    ({ accounts with incomeStatement := .no } : Accounts).incomeDuty.established false ∧
    ({ accounts with incomeStatement := .no } : Accounts).composition.established false ∧
    ({ accounts with atBusinessStart := true, incomeStatement := .no } : Accounts).composition.established ∧
    ({ accounts with atBusinessStart := true, openingRulesApplied := .no } : Accounts).openingRules.established false ∧
    ({ accounts with language := .other } : Accounts).languageAndCurrency.established false ∧
    ({ accounts with currency := .other } : Accounts).languageAndCurrency.established false ∧
    ({ accounts with signatures := 2 } : Accounts).allPartners.established false ∧
    ({ accounts with liablePartners := 1, signatures := 0 } : Accounts).allPartners.established ∧
    ({ accounts with dated := .no } : Accounts).signature.established false ∧
    ({ accounts with clear := .no } : Accounts).clarity.established false := by
  decide +kernel

def recognition : Recognition :=
  { name := "Jahresabschluss 2025", atTime := evaluation, allIncluded := .yes, statutoryException := .no,
    owner := .other, economicOwner := some .merchant, recognisedBy := .merchant, debtor := .merchant,
    debtRecognisedBy := .merchant, consideration := 500000, netValue := 420000, goodwillShown := 80000,
    goodwillAsLimitedAsset := .yes, offsetAssetLiability := .no, offsetExpenseIncome := .no, offsetLandRights := .no,
    shieldedFromCreditors := .yes, solelyForPensions := .yes, coverAssets := 300000, obligation := 350000,
    obligationShown := 50000, excessShown := 0, sameMethods := .yes, exceptionGround := .no,
    pinnedVersionApplies := .yes }

theorem recognition_follows_economic_ownership_goodwill_and_offsetting_rules :
    recognition.complete.established ∧ recognition.ownership.established ∧ recognition.debtsOfDebtor.established ∧
    recognition.goodwill.established ∧ recognition.noOffset.established ∧
    ({ recognition with recognisedBy := .other } : Recognition).ownership.established false ∧
    ({ recognition with economicOwner := none } : Recognition).ownership.established false ∧
    ({ recognition with economicOwner := none, recognisedBy := .other } : Recognition).ownership.established ∧
    ({ recognition with debtRecognisedBy := .other } : Recognition).debtsOfDebtor.established false ∧
    ({ recognition with goodwillShown := 0 } : Recognition).goodwill.established false ∧
    ({ recognition with goodwillAsLimitedAsset := .no } : Recognition).goodwill.established false ∧
    ({ recognition with consideration := 400000, goodwillShown := 0 } : Recognition).goodwill.established ∧
    ({ recognition with offsetExpenseIncome := .yes } : Recognition).noOffset.established false ∧
    ({ recognition with allIncluded := .no } : Recognition).complete.established false ∧
    ({ recognition with allIncluded := .no, statutoryException := .yes } : Recognition).complete.established := by
  decide +kernel

theorem pension_cover_is_offset_and_excess_is_activated_and_methods_are_kept :
    recognition.pensionOffset.established ∧ recognition.pensionExcess.established ∧
    ({ recognition with obligationShown := 350000 } : Recognition).pensionOffset.established false ∧
    ({ recognition with shieldedFromCreditors := .no, obligationShown := 350000 } : Recognition).pensionOffset.established ∧
    ({ recognition with coverAssets := 400000, obligationShown := 0, excessShown := 50000 } : Recognition).pensionOffset.established ∧
    ({ recognition with coverAssets := 400000, obligationShown := 0, excessShown := 0 } : Recognition).pensionExcess.established false ∧
    ({ recognition with solelyForPensions := .no, obligationShown := 350000 } : Recognition).pensionOffset.established ∧
    recognition.continuity.established ∧ recognition.continuityException.established ∧
    ({ recognition with sameMethods := .no } : Recognition).continuity.established false ∧
    ({ recognition with sameMethods := .no } : Recognition).continuityException.established false ∧
    ({ recognition with sameMethods := .no, exceptionGround := .yes } : Recognition).continuityException.established := by
  decide +kernel

def balanceSheet : BalanceSheet :=
  { name := "Bilanz zum 31.12.2025", atTime := evaluation, fixedAssetsShown := .yes, currentAssetsShown := .yes,
    equityShown := .yes, debtsShown := .yes, deferralsShown := .yes, adequatelyBroken := .yes,
    classifiedAsFixed := true, intendedPermanent := .yes, expense := .other, expenseCapitalised := false,
    selfCreated := true, intangible := true, fixedAsset := true, intangibleKind := .development, capitalised := true,
    pinnedVersionApplies := .yes }

theorem balance_sheet_shows_categories_and_bans_listed_expenses_and_self_created_marks :
    balanceSheet.categories.established ∧ balanceSheet.fixedAssets.established ∧ balanceSheet.foundation.established ∧
    balanceSheet.ownIntangible.established ∧ balanceSheet.bannedIntangible.established ∧
    ({ balanceSheet with deferralsShown := .no } : BalanceSheet).categories.established false ∧
    ({ balanceSheet with adequatelyBroken := .no } : BalanceSheet).categories.established false ∧
    ({ balanceSheet with intendedPermanent := .no } : BalanceSheet).fixedAssets.established false ∧
    ({ balanceSheet with expense := .foundation, expenseCapitalised := true } : BalanceSheet).foundation.established false ∧
    ({ balanceSheet with expense := .foundation, expenseCapitalised := true } : BalanceSheet).equityCost.established ∧
    ({ balanceSheet with expense := .equityRaising, expenseCapitalised := true } : BalanceSheet).equityCost.established false ∧
    ({ balanceSheet with expense := .insurance, expenseCapitalised := true } : BalanceSheet).insurance.established false ∧
    ({ balanceSheet with expense := .insurance, expenseCapitalised := false } : BalanceSheet).insurance.established ∧
    ({ balanceSheet with intangibleKind := .brand } : BalanceSheet).bannedIntangible.established false ∧
    ({ balanceSheet with intangibleKind := .customerList } : BalanceSheet).ownIntangible.established false ∧
    ({ balanceSheet with intangibleKind := .brand, capitalised := false } : BalanceSheet).bannedIntangible.established ∧
    ({ balanceSheet with fixedAsset := false } : BalanceSheet).ownIntangible.established false ∧
    ({ balanceSheet with selfCreated := false, intangibleKind := .brand } : BalanceSheet).bannedIntangible.established := by
  decide +kernel

private def inventoryCase (id description : String) (a : Inventory) : PackageCase :=
  ⟨"hgb-bookkeeping-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind Inventarpflicht, Geschäftsjahresdauer, Festwert, Dreijahresrhythmus, Gruppenbewertung und die Vereinfachungen des § 241; Wertansätze selbst werden als Belege eingegeben."]⟩

private def exemptionCase (id description : String) (a : Exemption) : PackageCase :=
  ⟨"hgb-bookkeeping-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind die Größenmerkmale des § 241a in Euro an zwei aufeinander folgenden Abschlussstichtagen und bei Neugründung am ersten Abschlussstichtag."]⟩

private def accountsCase (id description : String) (a : Accounts) : PackageCase :=
  ⟨"hgb-bookkeeping-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind Aufstellung, Bestandteile, Sprache, Währung und Unterzeichnung des Jahresabschlusses nach §§ 242 bis 245."]⟩

private def recognitionCase (id description : String) (a : Recognition) : PackageCase :=
  ⟨"hgb-bookkeeping-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind Vollständigkeit, Zurechnung, Geschäftswert, Verrechnung und Ansatzstetigkeit nach § 246; Beträge werden als Eingaben übernommen."]⟩

private def balanceCase (id description : String) (a : BalanceSheet) : PackageCase :=
  ⟨"hgb-bookkeeping-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind die gesonderten Bilanzposten nach § 247 und die Ansatzverbote und -wahlrechte nach § 248."]⟩

def cases : List PackageCase := [
  inventoryCase "inventory-regular" "Das Inventar zum 31.12.2025 nutzt Festwert, Gruppenbewertung, Stichprobe und besonderes Inventar zulässig." inventory,
  inventoryCase "inventory-opening" "Der Kaufmann verzeichnet zu Beginn seines Handelsgewerbes Vermögen und Schulden mit Werten."
    { inventory with atBusinessStart := true, yearStart := date("2026-03-01"), balanceDate := date("2026-12-31") },
  inventoryCase "inventory-opening-without-values" "Zu Beginn sind die Werte der Vermögensgegenstände nicht angegeben."
    { inventory with atBusinessStart := true, valuesStated := .no },
  inventoryCase "inventory-year-too-long" "Das Geschäftsjahr dauert dreizehn Monate."
    { inventory with balanceDate := date("2026-01-31") },
  inventoryCase "inventory-count-overdue" "Die letzte körperliche Bestandsaufnahme liegt mehr als drei Jahre zurück."
    { inventory with lastCount := date("2021-06-30") },
  inventoryCase "inventory-fixed-value-unstable" "Der Festwert wird bei schwankendem, nicht regelmäßig ersetztem Bestand angesetzt."
    { inventory with regularlyReplaced := .no, stableStock := .no },
  inventoryCase "inventory-sampling-weak" "Die Stichprobe erreicht nicht den Aussagewert einer Bestandsaufnahme."
    { inventory with samplingEquivalent := .no, samplingGob := .no },
  inventoryCase "inventory-separate-too-early" "Das besondere Inventar ist vier Monate vor dem Stichtag aufgestellt."
    { inventory with separateDate := date("2025-08-31") },
  inventoryCase "inventory-roll-not-secured" "Die Fortschreibung sichert die Bewertung am Stichtag nicht."
    { inventory with rollSecuresValuation := .no },
  inventoryCase "inventory-group-dissimilar" "Ungleichartige Gegenstände sind gruppiert."
    { inventory with similar := .no, weightedAverage := .no },
  inventoryCase "inventory-relieved-trader" "Ein befreiter Einzelkaufmann braucht kein Inventar."
    { inventory with relieved := .yes },
  exemptionCase "exemption-two-years" "Der Einzelkaufmann bleibt zwei Jahre unter den Grenzen." exemption,
  exemptionCase "exemption-sales-exceeded" "Im zweiten Jahr werden 800 001 Euro Umsatz erzielt."
    { exemption with second := some ⟨date("2025-12-31"), 800001, 12000⟩ },
  exemptionCase "exemption-surplus-exceeded" "Im zweiten Jahr beträgt der Jahresüberschuss 80 001 Euro."
    { exemption with second := some ⟨date("2025-12-31"), 100000, 80001⟩ },
  exemptionCase "exemption-gap-year" "Die Zahlen betreffen nicht aufeinander folgende Geschäftsjahre."
    { exemption with second := some ⟨date("2026-12-31"), 100000, 1000⟩ },
  exemptionCase "exemption-new-business" "Bei Neugründung genügt der erste Abschlussstichtag."
    { exemption with newlyFounded := .yes, second := none },
  exemptionCase "exemption-new-business-exceeded" "Die Neugründung überschreitet schon am ersten Stichtag die Umsatzgrenze."
    { exemption with newlyFounded := .yes, second := none, first := ⟨date("2025-12-31"), 900000, 1000⟩ },
  exemptionCase "exemption-no-trader" "Der Betrieb wird nicht von einem Einzelkaufmann geführt."
    { exemption with soleTrader := .no },
  accountsCase "accounts-regular" "Bilanz und Gewinn- und Verlustrechnung sind in Deutsch und Euro aufgestellt und von drei Gesellschaftern datiert unterzeichnet." accounts,
  accountsCase "accounts-no-income-statement" "Die Gewinn- und Verlustrechnung fehlt."
    { accounts with incomeStatement := .no },
  accountsCase "accounts-opening-balance" "Zu Beginn des Handelsgewerbes genügt die Eröffnungsbilanz."
    { accounts with atBusinessStart := true, incomeStatement := .no },
  accountsCase "accounts-english-dollar" "Der Abschluss ist auf Englisch in Dollar aufgestellt."
    { accounts with language := .other, currency := .other },
  accountsCase "accounts-partner-missing" "Einer von drei persönlich haftenden Gesellschaftern hat nicht unterzeichnet."
    { accounts with signatures := 2 },
  accountsCase "accounts-undated" "Die Unterschrift trägt kein Datum."
    { accounts with dated := .no },
  accountsCase "accounts-relieved-trader" "Der Einzelkaufmann ist nach § 241a befreit."
    { accounts with relieved := .yes },
  recognitionCase "recognition-regular" "Treuhandvermögen, Geschäftswert und Pensionsdeckung sind richtig angesetzt." recognition,
  recognitionCase "recognition-wrong-holder" "Der Gegenstand steht beim bloßen Eigentümer statt beim wirtschaftlich Berechtigten."
    { recognition with recognisedBy := .other },
  recognitionCase "recognition-debt-wrong-party" "Die Schuld steht in der Bilanz eines Dritten."
    { recognition with debtRecognisedBy := .other },
  recognitionCase "recognition-goodwill-missing" "Der Geschäftswert wird nicht angesetzt."
    { recognition with goodwillShown := 0, goodwillAsLimitedAsset := .no },
  recognitionCase "recognition-offset" "Aufwendungen werden mit Erträgen verrechnet."
    { recognition with offsetExpenseIncome := .yes },
  recognitionCase "recognition-pension-not-offset" "Das Deckungsvermögen wird nicht mit den Pensionsschulden verrechnet."
    { recognition with obligationShown := 350000 },
  recognitionCase "recognition-pension-excess" "Das Deckungsvermögen übersteigt die Schuld; der Überhang wird gesondert aktiviert."
    { recognition with coverAssets := 400000, obligationShown := 0, excessShown := 50000 },
  recognitionCase "recognition-methods-changed" "Die Ansatzmethode weicht ohne Ausnahmegrund vom Vorjahr ab."
    { recognition with sameMethods := .no },
  recognitionCase "recognition-methods-changed-justified" "Die Ansatzmethode weicht aus einem Grund des § 252 Absatz 2 ab."
    { recognition with sameMethods := .no, exceptionGround := .yes },
  recognitionCase "recognition-incomplete" "Ein Posten fehlt im Jahresabschluss."
    { recognition with allIncluded := .no },
  balanceCase "balance-regular" "Entwicklungsaufwand ist als selbst geschaffener immaterieller Vermögensgegenstand aktiviert." balanceSheet,
  balanceCase "balance-no-deferrals" "Die Rechnungsabgrenzungsposten fehlen im Ausweis."
    { balanceSheet with deferralsShown := .no },
  balanceCase "balance-temporary-in-fixed" "Ein nur vorübergehend gehaltener Gegenstand steht im Anlagevermögen."
    { balanceSheet with intendedPermanent := .no },
  balanceCase "balance-founding-costs" "Gründungskosten sind als Aktivposten aufgenommen."
    { balanceSheet with expense := .foundation, expenseCapitalised := true },
  balanceCase "balance-insurance-costs" "Kosten eines Versicherungsabschlusses sind nicht aktiviert."
    { balanceSheet with expense := .insurance, expenseCapitalised := false },
  balanceCase "balance-brand-capitalised" "Eine selbst geschaffene Marke ist aktiviert."
    { balanceSheet with intangibleKind := .brand },
  balanceCase "balance-own-intangible-not-capitalised" "Der Entwicklungsaufwand wird nicht aktiviert."
    { balanceSheet with capitalised := false }
]

end Examples

def package : Package := ⟨"bookkeeping", "Inventar, Jahresabschluss und Ansatz nach §§ 240–248 HGB", Examples.cases⟩

end GermanLegalLean.HGB.Bookkeeping
