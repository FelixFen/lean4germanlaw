import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.HGB.IncomeStatementLayout

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)

/-! ### Quellen -/

abbrev accountFormSource := "hgb.266.1.1.balance-sheet-in-account-form"
abbrev fullSchemeSource := "hgb.266.1.2.medium-and-large-show-all-items-in-prescribed-order"
abbrev smallSchemeSource := "hgb.266.1.3.small-abridged-with-letters-and-roman-numerals"
abbrev microSchemeSource := "hgb.266.1.4.micro-abridged-with-letters"
abbrev assetSideSource := "hgb.266.2.1.asset-side-scheme"
abbrev liabilitySideSource := "hgb.266.3.1.liability-side-scheme"

abbrev staffelSource := "hgb.275.1.1.staffel-form-by-total-cost-or-cost-of-sales-method"
abbrev orderSource := "hgb.275.1.2.items-in-the-stated-order"
abbrev totalCostSource := "hgb.275.2.1.total-cost-method-items"
abbrev costOfSalesSource := "hgb.275.3.1.cost-of-sales-method-items"
abbrev reserveMovesSource := "hgb.275.4.1.reserve-movements-only-after-annual-result"
abbrev microIncomeSource := "hgb.275.5.1.micro-companies-may-use-the-eight-item-scheme"

abbrev grossResultSource := "hgb.276.1.1.small-and-medium-may-combine-items-into-gross-result"
abbrev grossResultMicroSource := "hgb.276.1.2.relief-not-for-micro-companies-using-the-short-scheme"

abbrev revenueSource := "hgb.277.1.1.revenue-net-of-reductions-and-sales-taxes"
abbrev stockChangeSource := "hgb.277.2.1.stock-changes-by-quantity-and-value-with-usual-write-downs"
abbrev unplannedSource := "hgb.277.3.1.unscheduled-write-downs-separate-or-in-annex"
abbrev takeoverSource := "hgb.277.3.2.loss-takeover-and-profit-transfers-shown-separately"
abbrev discountingSource := "hgb.277.5.1.discounting-under-interest-items"
abbrev currencySource := "hgb.277.5.2.currency-translation-under-other-operating-items"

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

/-! ### § 266: Gliederung der Bilanz -/

/-- Stufe eines Postens: Buchstabe, römische oder arabische Zahl. -/
inductive Level where
  | letter | roman | arabic
  deriving BEq, DecidableEq, Repr

structure Item where
  code : String
  name : String
  level : Level
  deriving Repr

/-- Aktivseite nach § 266 Absatz 2. -/
def assets : List Item := [
  ⟨"A", "Anlagevermögen", .letter⟩,
  ⟨"A.I", "Immaterielle Vermögensgegenstände", .roman⟩,
  ⟨"A.I.1", "Selbst geschaffene gewerbliche Schutzrechte und ähnliche Rechte und Werte", .arabic⟩,
  ⟨"A.I.2", "Entgeltlich erworbene Konzessionen, gewerbliche Schutzrechte und ähnliche Rechte und Werte sowie Lizenzen an solchen Rechten und Werten", .arabic⟩,
  ⟨"A.I.3", "Geschäfts- oder Firmenwert", .arabic⟩,
  ⟨"A.I.4", "Geleistete Anzahlungen", .arabic⟩,
  ⟨"A.II", "Sachanlagen", .roman⟩,
  ⟨"A.II.1", "Grundstücke, grundstücksgleiche Rechte und Bauten einschließlich der Bauten auf fremden Grundstücken", .arabic⟩,
  ⟨"A.II.2", "Technische Anlagen und Maschinen", .arabic⟩,
  ⟨"A.II.3", "Andere Anlagen, Betriebs- und Geschäftsausstattung", .arabic⟩,
  ⟨"A.II.4", "Geleistete Anzahlungen und Anlagen im Bau", .arabic⟩,
  ⟨"A.III", "Finanzanlagen", .roman⟩,
  ⟨"A.III.1", "Anteile an verbundenen Unternehmen", .arabic⟩,
  ⟨"A.III.2", "Ausleihungen an verbundene Unternehmen", .arabic⟩,
  ⟨"A.III.3", "Beteiligungen", .arabic⟩,
  ⟨"A.III.4", "Ausleihungen an Unternehmen, mit denen ein Beteiligungsverhältnis besteht", .arabic⟩,
  ⟨"A.III.5", "Wertpapiere des Anlagevermögens", .arabic⟩,
  ⟨"A.III.6", "Sonstige Ausleihungen", .arabic⟩,
  ⟨"B", "Umlaufvermögen", .letter⟩,
  ⟨"B.I", "Vorräte", .roman⟩,
  ⟨"B.I.1", "Roh-, Hilfs- und Betriebsstoffe", .arabic⟩,
  ⟨"B.I.2", "Unfertige Erzeugnisse, unfertige Leistungen", .arabic⟩,
  ⟨"B.I.3", "Fertige Erzeugnisse und Waren", .arabic⟩,
  ⟨"B.I.4", "Geleistete Anzahlungen", .arabic⟩,
  ⟨"B.II", "Forderungen und sonstige Vermögensgegenstände", .roman⟩,
  ⟨"B.II.1", "Forderungen aus Lieferungen und Leistungen", .arabic⟩,
  ⟨"B.II.2", "Forderungen gegen verbundene Unternehmen", .arabic⟩,
  ⟨"B.II.3", "Forderungen gegen Unternehmen, mit denen ein Beteiligungsverhältnis besteht", .arabic⟩,
  ⟨"B.II.4", "Sonstige Vermögensgegenstände", .arabic⟩,
  ⟨"B.III", "Wertpapiere", .roman⟩,
  ⟨"B.III.1", "Anteile an verbundenen Unternehmen", .arabic⟩,
  ⟨"B.III.2", "Sonstige Wertpapiere", .arabic⟩,
  ⟨"B.IV", "Kassenbestand, Bundesbankguthaben, Guthaben bei Kreditinstituten und Schecks", .roman⟩,
  ⟨"C", "Rechnungsabgrenzungsposten", .letter⟩,
  ⟨"D", "Aktive latente Steuern", .letter⟩,
  ⟨"E", "Aktiver Unterschiedsbetrag aus der Vermögensverrechnung", .letter⟩]

/-- Passivseite nach § 266 Absatz 3. -/
def liabilities : List Item := [
  ⟨"A", "Eigenkapital", .letter⟩,
  ⟨"A.I", "Gezeichnetes Kapital", .roman⟩,
  ⟨"A.II", "Kapitalrücklage", .roman⟩,
  ⟨"A.III", "Gewinnrücklagen", .roman⟩,
  ⟨"A.III.1", "Gesetzliche Rücklage", .arabic⟩,
  ⟨"A.III.2", "Rücklage für Anteile an einem herrschenden oder mehrheitlich beteiligten Unternehmen", .arabic⟩,
  ⟨"A.III.3", "Satzungsmäßige Rücklagen", .arabic⟩,
  ⟨"A.III.4", "Andere Gewinnrücklagen", .arabic⟩,
  ⟨"A.IV", "Gewinnvortrag/Verlustvortrag", .roman⟩,
  ⟨"A.V", "Jahresüberschuss/Jahresfehlbetrag", .roman⟩,
  ⟨"B", "Rückstellungen", .letter⟩,
  ⟨"B.1", "Rückstellungen für Pensionen und ähnliche Verpflichtungen", .arabic⟩,
  ⟨"B.2", "Steuerrückstellungen", .arabic⟩,
  ⟨"B.3", "Sonstige Rückstellungen", .arabic⟩,
  ⟨"C", "Verbindlichkeiten", .letter⟩,
  ⟨"C.1", "Anleihen, davon konvertibel", .arabic⟩,
  ⟨"C.2", "Verbindlichkeiten gegenüber Kreditinstituten", .arabic⟩,
  ⟨"C.3", "Erhaltene Anzahlungen auf Bestellungen", .arabic⟩,
  ⟨"C.4", "Verbindlichkeiten aus Lieferungen und Leistungen", .arabic⟩,
  ⟨"C.5", "Verbindlichkeiten aus der Annahme gezogener Wechsel und der Ausstellung eigener Wechsel", .arabic⟩,
  ⟨"C.6", "Verbindlichkeiten gegenüber verbundenen Unternehmen", .arabic⟩,
  ⟨"C.7", "Verbindlichkeiten gegenüber Unternehmen, mit denen ein Beteiligungsverhältnis besteht", .arabic⟩,
  ⟨"C.8", "Sonstige Verbindlichkeiten, davon aus Steuern, davon im Rahmen der sozialen Sicherheit", .arabic⟩,
  ⟨"D", "Rechnungsabgrenzungsposten", .letter⟩,
  ⟨"E", "Passive latente Steuern", .letter⟩]

/-- Kennungen der Posten, die auf den genannten Stufen stehen, in der vorgeschriebenen Reihenfolge. -/
def Item.codes (scheme : List Item) (levels : List Level) : List String :=
  (scheme.filter fun i => levels.contains i.level).map Item.code

/-- Die Posten des Schemas, die ausgewiesen sind, stehen in dessen Reihenfolge und jeweils einmal. -/
def inOrder (shown scheme : List String) : Bool :=
  let kept := shown.filter scheme.contains
  kept == scheme.filter kept.contains

/-- Alle verlangten Posten sind in der vorgeschriebenen Reihenfolge ausgewiesen (weitere Posten sind unschädlich). -/
def showsAll (shown required : List String) : Bool := shown.filter required.contains == required

structure Bs extends Ctx where
  /-- Die Bilanz ist in Kontoform aufgestellt. -/
  account : Bool := true
  /-- Die Gesellschaft ist mittelgroß oder groß (§ 267 Absatz 2 und 3). -/
  mediumLarge : Evidence := .unknown
  /-- Die Gesellschaft ist klein (§ 267 Absatz 1). -/
  small : Evidence := .unknown
  /-- Die Gesellschaft ist Kleinstkapitalgesellschaft (§ 267a). -/
  micro : Evidence := .unknown
  assetsShown : List String := []
  liabilitiesShown : List String := []
  deriving Repr

def Bs.accountForm (a : Bs) : Guard := .all [
  a.scope accountFormSource,
  .check "Die Bilanz ist in Kontoform aufgestellt" a.account]

/-- Beide Seiten zeigen die für die Größenklasse verlangten Stufen vollständig und in der vorgeschriebenen Reihenfolge. -/
def Bs.requires (a : Bs) (src : String) (label : String) (class_ : Evidence) (levels : List Level) : Guard := .all [
  a.scope src,
  .fact label class_ [src],
  .check "Die Aktivseite zeigt die verlangten Posten gesondert und in der vorgeschriebenen Reihenfolge"
    (showsAll a.assetsShown (Item.codes assets levels)),
  .check "Die Passivseite zeigt die verlangten Posten gesondert und in der vorgeschriebenen Reihenfolge"
    (showsAll a.liabilitiesShown (Item.codes liabilities levels))]

def Bs.full (a : Bs) : Guard :=
  a.requires fullSchemeSource "Die Gesellschaft ist mittelgroß oder groß (§ 267 Absatz 2 und 3)" a.mediumLarge
    [.letter, .roman, .arabic]

def Bs.abridgedSmall (a : Bs) : Guard :=
  a.requires smallSchemeSource "Die Gesellschaft ist klein (§ 267 Absatz 1)" a.small [.letter, .roman]

def Bs.abridgedMicro (a : Bs) : Guard :=
  a.requires microSchemeSource "Die Gesellschaft ist Kleinstkapitalgesellschaft (§ 267a)" a.micro [.letter]

def Bs.assetSide (a : Bs) : Guard := .all [
  a.scope assetSideSource,
  .check "Die Posten der Aktivseite stehen in der Reihenfolge des Absatzes 2 und nur einmal" (inOrder a.assetsShown (Item.codes assets [.letter, .roman, .arabic]))]

def Bs.liabilitySide (a : Bs) : Guard := .all [
  a.scope liabilitySideSource,
  .check "Die Posten der Passivseite stehen in der Reihenfolge des Absatzes 3 und nur einmal" (inOrder a.liabilitiesShown (Item.codes liabilities [.letter, .roman, .arabic]))]

def Bs.findings (a : Bs) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "account-form" [accountFormSource] "Die Bilanz ist in Kontoform aufgestellt" a.accountForm,
   b "full" [fullSchemeSource] "Die mittelgroße oder große Gesellschaft weist alle Posten der Absätze 2 und 3 gesondert in der vorgeschriebenen Reihenfolge aus" a.full,
   b "small" [smallSchemeSource] "Die kleine Gesellschaft weist mindestens die mit Buchstaben und römischen Zahlen bezeichneten Posten in der vorgeschriebenen Reihenfolge aus" a.abridgedSmall,
   b "micro" [microSchemeSource] "Die Kleinstkapitalgesellschaft weist mindestens die mit Buchstaben bezeichneten Posten in der vorgeschriebenen Reihenfolge aus" a.abridgedMicro,
   b "assets" [assetSideSource] "Die Aktivseite folgt der Reihenfolge des Absatzes 2" a.assetSide,
   b "liabilities" [liabilitySideSource] "Die Passivseite folgt der Reihenfolge des Absatzes 3" a.liabilitySide]

/-! ### §§ 275 bis 277: Gewinn- und Verlustrechnung -/

inductive Method where
  | totalCost | costOfSales
  deriving BEq, DecidableEq, Repr

/-- Posten des Gesamtkostenverfahrens (Absatz 2 Nummern 1 bis 17). -/
def totalCostItems : List String :=
  ["1", "2", "3", "4", "5", "6", "7", "8", "9", "10", "11", "12", "13", "14", "15", "16", "17"]

/-- Posten des Umsatzkostenverfahrens (Absatz 3 Nummern 1 bis 16). -/
def costOfSalesItems : List String :=
  ["1", "2", "3", "4", "5", "6", "7", "8", "9", "10", "11", "12", "13", "14", "15", "16"]

/-- Posten der Darstellung der Kleinstkapitalgesellschaften (Absatz 5 Nummern 1 bis 8). -/
def microItems : List String := ["1", "2", "3", "4", "5", "6", "7", "8"]

/-- Nach § 276 zum Rohergebnis zusammenfassbare Posten. -/
def Method.merged : Method → List String
  | .totalCost => ["1", "2", "3", "4", "5"]
  | .costOfSales => ["1", "2", "3", "6"]

/-- Erste Gliederungsebene: das Rohergebnis steht an der Stelle des ersten zusammengefassten Postens (Annahme). -/
def Method.scheme (m : Method) (gross : Bool) : List String :=
  let base := match m with | .totalCost => totalCostItems | .costOfSales => costOfSalesItems
  if gross then "R" :: base.filter (fun c => !m.merged.contains c) else base

/-- Kennung des Postens „Sonstige Zinsen und ähnliche Erträge“. -/
def Method.interestIncomeItem : Method → String | .totalCost => "11" | .costOfSales => "10"
/-- Kennung des Postens „Zinsen und ähnliche Aufwendungen“. -/
def Method.interestExpenseItem : Method → String | .totalCost => "13" | .costOfSales => "12"
/-- Kennung des Postens „Sonstige betriebliche Erträge“. -/
def Method.otherIncomeItem : Method → String | .totalCost => "4" | .costOfSales => "6"
/-- Kennung des Postens „Sonstige betriebliche Aufwendungen“. -/
def Method.otherExpenseItem : Method → String | .totalCost => "8" | .costOfSales => "7"

/-- Eingaben der Gewinn- und Verlustrechnung; Beträge in Euro, Aufwendungen als positive Beträge. -/
structure Guv extends Ctx where
  /-- Das Verfahren; noch keines gewählt, wenn nichts eingetragen ist. -/
  method : Option Method := none
  staffel : Bool := true
  /-- Kennungen der ausgewiesenen Posten in der Reihenfolge der Rechnung. -/
  shown : List String := []
  revenue : Int := 0
  stockChange : Int := 0
  ownWork : Int := 0
  otherIncome : Int := 0
  material : Int := 0
  personnel : Int := 0
  depreciation : Int := 0
  otherExpenses : Int := 0
  partIncome : Int := 0
  securitiesIncome : Int := 0
  interestIncome : Int := 0
  financeWriteDown : Int := 0
  interestExpense : Int := 0
  incomeTax : Int := 0
  otherTaxes : Int := 0
  costOfSales : Int := 0
  selling : Int := 0
  admin : Int := 0
  shownGross : Int := 0
  shownAfterTax : Int := 0
  shownResult : Int := 0
  reserveMovesShown : Bool := false
  reserveMovesAfterResult : Bool := true
  /-- Die Gesellschaft ist Kleinstkapitalgesellschaft (§ 267a). -/
  micro : Evidence := .unknown
  microElected : Bool := false
  microShown : List String := []
  microRevenue : Int := 0
  microOtherIncome : Int := 0
  microMaterial : Int := 0
  microPersonnel : Int := 0
  microDepreciation : Int := 0
  microOtherExpenses : Int := 0
  microTaxes : Int := 0
  microShownResult : Int := 0
  /-- Die Gesellschaft ist klein oder mittelgroß (§ 267 Absatz 1 und 2). -/
  smallOrMedium : Evidence := .unknown
  grossUsed : Bool := false
  shownGrossResult : Int := 0
  -- § 277
  salesGross : Int := 0
  salesDeductions : Int := 0
  salesVat : Int := 0
  salesOtherTaxes : Int := 0
  stockQuantity : Int := 0
  stockPrice : Int := 0
  stockWriteDown : Int := 0
  usualWriteDown : Int := 0
  unplanned : Int := 0
  unplannedSeparate : Bool := false
  unplannedInAnnex : Bool := false
  takeover : Int := 0
  transfers : Int := 0
  takeoverSeparate : Bool := false
  takeoverLabelled : Bool := false
  discountIncome : Int := 0
  discountExpense : Int := 0
  currencyIncome : Int := 0
  currencyExpense : Int := 0
  discountIncomeAt : String := ""
  discountExpenseAt : String := ""
  currencyIncomeAt : String := ""
  currencyExpenseAt : String := ""

/-- Ergebnis nach Steuern im Gesamtkostenverfahren (Nummer 15). -/
def Guv.totalCostAfterTax (a : Guv) : Int :=
  a.revenue + a.stockChange + a.ownWork + a.otherIncome - a.material - a.personnel - a.depreciation - a.otherExpenses
    + a.partIncome + a.securitiesIncome + a.interestIncome - a.financeWriteDown - a.interestExpense - a.incomeTax

/-- Bruttoergebnis vom Umsatz im Umsatzkostenverfahren (Nummer 3). -/
def Guv.grossProfit (a : Guv) : Int := a.revenue - a.costOfSales

/-- Ergebnis nach Steuern im Umsatzkostenverfahren (Nummer 14). -/
def Guv.costOfSalesAfterTax (a : Guv) : Int :=
  a.grossProfit - a.selling - a.admin + a.otherIncome - a.otherExpenses
    + a.partIncome + a.securitiesIncome + a.interestIncome - a.financeWriteDown - a.interestExpense - a.incomeTax

/-- Rohergebnis nach § 276 aus den zusammengefassten Posten. -/
def Guv.grossResult (a : Guv) : Int :=
  match a.method with
  | some .totalCost => a.revenue + a.stockChange + a.ownWork + a.otherIncome - a.material
  | some .costOfSales => a.revenue - a.costOfSales + a.otherIncome
  | none => 0

def Guv.microResult (a : Guv) : Int :=
  a.microRevenue + a.microOtherIncome - a.microMaterial - a.microPersonnel - a.microDepreciation
    - a.microOtherExpenses - a.microTaxes

def Guv.expectedSales (a : Guv) : Int := a.salesGross - a.salesDeductions - a.salesVat - a.salesOtherTaxes

/-- Bestandsveränderung: Menge und Wert, Abschreibungen nur bis zur üblichen Höhe. -/
def Guv.expectedStock (a : Guv) : Int := a.stockQuantity + a.stockPrice - min a.stockWriteDown a.usualWriteDown

def Guv.itemsOrdered (a : Guv) : Bool :=
  match a.method with
  | some m => inOrder a.shown (m.scheme a.grossUsed)
  | none => false

def Guv.staffelForm (a : Guv) : Guard := .all [
  a.scope staffelSource,
  .check "Die Gewinn- und Verlustrechnung ist in Staffelform aufgestellt" a.staffel,
  .check "Ein Verfahren (Gesamtkosten- oder Umsatzkostenverfahren) ist gewählt" a.method.isSome]

def Guv.order (a : Guv) : Guard := .all [
  a.scope orderSource,
  .check "Ein Verfahren ist gewählt" a.method.isSome,
  .check "Die Posten stehen in der angegebenen Reihenfolge" a.itemsOrdered]

def Guv.totalCost (a : Guv) : Guard := .all [
  a.scope totalCostSource,
  .any [.check "Das Gesamtkostenverfahren wird nicht angewandt" (a.method != some .totalCost),
        .all [.check "Die Posten stehen in der Reihenfolge des Absatzes 2" a.itemsOrdered,
              .check "Das Ergebnis nach Steuern ergibt sich aus den Posten 1 bis 14" (a.shownAfterTax == a.totalCostAfterTax),
              .check "Der Jahresüberschuss oder Jahresfehlbetrag ergibt sich nach Abzug der sonstigen Steuern"
                (a.shownResult == a.totalCostAfterTax - a.otherTaxes)]]]

def Guv.costOfSalesRule (a : Guv) : Guard := .all [
  a.scope costOfSalesSource,
  .any [.check "Das Umsatzkostenverfahren wird nicht angewandt" (a.method != some .costOfSales),
        .all [.check "Die Posten stehen in der Reihenfolge des Absatzes 3" a.itemsOrdered,
              .check "Das Bruttoergebnis vom Umsatz ist Umsatzerlöse abzüglich Herstellungskosten" (a.shownGross == a.grossProfit),
              .check "Das Ergebnis nach Steuern ergibt sich aus den Posten 1 bis 13" (a.shownAfterTax == a.costOfSalesAfterTax),
              .check "Der Jahresüberschuss oder Jahresfehlbetrag ergibt sich nach Abzug der sonstigen Steuern"
                (a.shownResult == a.costOfSalesAfterTax - a.otherTaxes)]]]

def Guv.reserveMoves (a : Guv) : Guard := .all [
  a.scope reserveMovesSource,
  .any [.check "Veränderungen der Rücklagen sind nicht in der Gewinn- und Verlustrechnung ausgewiesen" (!a.reserveMovesShown),
        .check "Veränderungen der Rücklagen stehen erst nach dem Jahresüberschuss oder Jahresfehlbetrag" a.reserveMovesAfterResult]]

def Guv.microRule (a : Guv) : Guard := .all [
  a.scope microIncomeSource,
  .any [.check "Die Darstellung nach Absatz 5 wird nicht gewählt" (!a.microElected),
        .all [.fact "Die Gesellschaft ist Kleinstkapitalgesellschaft (§ 267a)" a.micro [microIncomeSource],
              .check "Die acht Posten stehen in der Reihenfolge des Absatzes 5" (inOrder a.microShown microItems),
              .check "Der Jahresüberschuss oder Jahresfehlbetrag ergibt sich aus den Posten 1 bis 7" (a.microShownResult == a.microResult)]]]

/-! #### § 276 -/

def Guv.grossRelief (a : Guv) : Guard := .all [
  a.scope grossResultSource,
  .any [.check "Die Posten werden nicht zum Rohergebnis zusammengefasst" (!a.grossUsed),
        .all [.fact "Die Gesellschaft ist klein oder mittelgroß (§ 267 Absatz 1 und 2)" a.smallOrMedium [grossResultSource],
              .check "Ein Verfahren ist gewählt" a.method.isSome,
              .check "Das Rohergebnis ist die Summe der zusammengefassten Posten" (a.shownGrossResult == a.grossResult),
              .check "Die zusammengefassten Posten stehen nicht zugleich einzeln in der Rechnung"
                (match a.method with | some m => a.shown.all fun c => !m.merged.contains c | none => false)]]]

def Guv.grossReliefMicro (a : Guv) : Guard := .all [
  a.scope grossResultMicroSource,
  .any [.check "Die Kleinstkapitalgesellschaft nutzt die Darstellung nach § 275 Absatz 5 nicht" (!a.microElected),
        .check "Das Rohergebnis wird nicht gebildet" (!a.grossUsed)]]

/-! #### § 277 -/

def Guv.revenueRule (a : Guv) : Guard := .all [
  a.scope revenueSource,
  .check "Die Umsatzerlöse sind nach Abzug von Erlösschmälerungen, Umsatzsteuer und sonstigen direkt mit dem Umsatz verbundenen Steuern ausgewiesen"
    (a.revenue == a.expectedSales)]

def Guv.stockRule (a : Guv) : Guard := .all [
  a.scope stockChangeSource,
  .check "Die Bestandsveränderung umfasst Mengen- und Wertänderungen, Abschreibungen nur bis zur üblichen Höhe"
    (a.stockChange == a.expectedStock)]

def Guv.unplannedRule (a : Guv) : Guard := .all [
  a.scope unplannedSource,
  .any [.check "Es gibt keine außerplanmäßigen Abschreibungen" (a.unplanned == 0),
        .check "Die außerplanmäßigen Abschreibungen sind gesondert ausgewiesen" a.unplannedSeparate,
        .check "Die außerplanmäßigen Abschreibungen sind im Anhang angegeben" a.unplannedInAnnex]]

def Guv.takeoverRule (a : Guv) : Guard := .all [
  a.scope takeoverSource,
  .any [.check "Es gibt keine Verlustübernahme und keine Gewinnabführung" (a.takeover == 0 && a.transfers == 0),
        .all [.check "Die Beträge sind jeweils gesondert ausgewiesen" a.takeoverSeparate,
              .check "Die Posten tragen die entsprechende Bezeichnung" a.takeoverLabelled]]]

def Guv.placedAt (a : Guv) (amount : Int) (placed : String) (item : Method → String) : Guard :=
  .any [.check "Der Betrag ist null" (amount == 0),
        .check "Der Betrag steht gesondert unter dem vorgeschriebenen Posten"
          (match a.method with | some m => !placed.isEmpty && placed == item m | none => false)]

def Guv.discountingRule (a : Guv) : Guard := .all [
  a.scope discountingSource,
  a.placedAt a.discountIncome a.discountIncomeAt Method.interestIncomeItem,
  a.placedAt a.discountExpense a.discountExpenseAt Method.interestExpenseItem]

def Guv.currencyRule (a : Guv) : Guard := .all [
  a.scope currencySource,
  a.placedAt a.currencyIncome a.currencyIncomeAt Method.otherIncomeItem,
  a.placedAt a.currencyExpense a.currencyExpenseAt Method.otherExpenseItem]

def Guv.findings275 (a : Guv) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "staffel" [staffelSource] "Die Gewinn- und Verlustrechnung ist in Staffelform nach einem der beiden Verfahren aufgestellt" a.staffelForm,
   b "order" [orderSource] "Die Posten stehen in der angegebenen Reihenfolge" a.order,
   b "total-cost" [totalCostSource] "Das Gesamtkostenverfahren führt von den Posten zum Jahresüberschuss" a.totalCost,
   b "cost-of-sales" [costOfSalesSource] "Das Umsatzkostenverfahren führt von den Posten zum Jahresüberschuss" a.costOfSalesRule,
   b "reserve-moves" [reserveMovesSource] "Rücklagenveränderungen stehen erst nach dem Jahresüberschuss" a.reserveMoves,
   b "micro" [microIncomeSource] "Die Kleinstkapitalgesellschaft stellt die Rechnung zulässig in acht Posten dar" a.microRule]

def Guv.findings276 (a : Guv) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "gross-result" [grossResultSource] "Die zusammengefassten Posten bilden das Rohergebnis" a.grossRelief,
   b "gross-result-micro" [grossResultMicroSource] "Die Erleichterung wird nicht neben der Darstellung nach § 275 Absatz 5 genutzt" a.grossReliefMicro]

def Guv.findings277 (a : Guv) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "revenue" [revenueSource] "Die Umsatzerlöse sind um Erlösschmälerungen und Steuern bereinigt" a.revenueRule,
   b "stock" [stockChangeSource] "Die Bestandsveränderung folgt Menge, Wert und üblichen Abschreibungen" a.stockRule,
   b "unplanned" [unplannedSource] "Außerplanmäßige Abschreibungen sind gesondert oder im Anhang angegeben" a.unplannedRule,
   b "takeover" [takeoverSource] "Verlustübernahme und Gewinnabführung sind gesondert und entsprechend bezeichnet" a.takeoverRule,
   b "discounting" [discountingSource] "Erträge und Aufwendungen aus der Abzinsung stehen gesondert unter den Zinsposten" a.discountingRule,
   b "currency" [currencySource] "Erträge und Aufwendungen aus der Währungsumrechnung stehen gesondert unter den sonstigen betrieblichen Posten" a.currencyRule]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-11"), 0⟩
def ctx : Ctx :=
  { name := "Jahresabschluss 2025", atTime := evaluation, pinnedVersionApplies := .yes, capitalCompany := .yes }

/-! #### § 266 -/

def fullAssets : List String := Item.codes assets [.letter, .roman, .arabic]
def fullLiabilities : List String := Item.codes liabilities [.letter, .roman, .arabic]

def bs : Bs :=
  { ctx with mediumLarge := .yes, small := .no, micro := .no, assetsShown := fullAssets, liabilitiesShown := fullLiabilities }

def bsSmall : Bs :=
  { ctx with mediumLarge := .no, small := .yes, micro := .no, assetsShown := Item.codes assets [.letter, .roman], liabilitiesShown := Item.codes liabilities [.letter, .roman] }

def bsMicro : Bs :=
  { ctx with mediumLarge := .no, small := .no, micro := .yes, assetsShown := Item.codes assets [.letter], liabilitiesShown := Item.codes liabilities [.letter] }

/-- Aktivseite mit vertauschten Posten B und C. -/
def swapped : List String := ["A", "A.I", "A.I.1", "C", "B"]

theorem balance_sheet_follows_account_form_and_class_dependent_scheme :
    bs.accountForm.established ∧ bs.full.established ∧ bs.assetSide.established ∧ bs.liabilitySide.established ∧
    bsSmall.abridgedSmall.established ∧ bsMicro.abridgedMicro.established ∧
    -- Kontoform
    ({ bs with account := false } : Bs).accountForm.established false ∧
    -- mittelgroße und große Gesellschaften brauchen jede Stufe
    ({ bs with assetsShown := Item.codes assets [.letter, .roman] } : Bs).full.established false ∧
    ({ bs with liabilitiesShown := Item.codes liabilities [.letter] } : Bs).full.established false ∧
    -- die kleine Gesellschaft braucht Buchstaben und römische Zahlen, nicht nur Buchstaben
    ({ bsSmall with assetsShown := Item.codes assets [.letter] } : Bs).abridgedSmall.established false ∧
    ({ bsSmall with liabilitiesShown := Item.codes liabilities [.letter] } : Bs).abridgedSmall.established false ∧
    -- die Kleinstkapitalgesellschaft braucht jeden Buchstaben
    ({ bsMicro with liabilitiesShown := ["A", "B", "C", "D"] } : Bs).abridgedMicro.established false ∧
    -- Reihenfolge
    ({ bs with assetsShown := swapped } : Bs).assetSide.established false ∧
    ({ bs with liabilitiesShown := ["A", "A.I", "A.II", "A.IV", "A.III"] } : Bs).liabilitySide.established false ∧
    -- Größenklasse
    ({ bs with mediumLarge := .no } : Bs).full.established false ∧
    !({ bs with mediumLarge := .unknown } : Bs).full.established ∧
    ({ bsSmall with capitalCompany := .no } : Bs).abridgedSmall.established false := by
  decide +kernel

/-! #### § 275 -/

/-- Beispiel im Gesamtkostenverfahren. Nummer 15: 1.000.000 + 20.000 + 10.000 + 30.000 − 300.000 − 400.000 − 80.000 − 60.000
    + 10.000 + 5.000 + 2.000 − 7.000 − 20.000 − 50.000 = 160.000; Jahresüberschuss nach 5.000 sonstigen Steuern: 155.000. -/
def guv : Guv :=
  { ctx with
    method := some .totalCost, shown := totalCostItems,
    revenue := 1000000, stockChange := 20000, ownWork := 10000, otherIncome := 30000, material := 300000,
    personnel := 400000, depreciation := 80000, otherExpenses := 60000, partIncome := 10000, securitiesIncome := 5000,
    interestIncome := 2000, financeWriteDown := 7000, interestExpense := 20000, incomeTax := 50000, otherTaxes := 5000,
    shownAfterTax := 160000, shownResult := 155000,
    micro := .no, smallOrMedium := .yes }

/-- Umsatzkostenverfahren: Bruttoergebnis 400.000; Ergebnis nach Steuern 400.000 − 150.000 − 90.000 + 30.000 − 60.000
    + 10.000 + 5.000 + 2.000 − 7.000 − 20.000 − 50.000 = 70.000; Jahresüberschuss nach 5.000 sonstigen Steuern: 65.000. -/
def guvUkv : Guv :=
  { guv with
    method := some .costOfSales, shown := costOfSalesItems, stockChange := 0, ownWork := 0, material := 0,
    personnel := 0, depreciation := 0, costOfSales := 600000, selling := 150000, admin := 90000,
    shownGross := 400000, shownAfterTax := 70000, shownResult := 65000 }

/-- Kleinstkapitalgesellschaft: 200.000 + 5.000 − 60.000 − 50.000 − 10.000 − 30.000 − 15.000 = 40.000. -/
def guvMicro : Guv :=
  { ctx with
    micro := .yes, microElected := true, microShown := microItems, microRevenue := 200000, microOtherIncome := 5000,
    microMaterial := 60000, microPersonnel := 50000, microDepreciation := 10000, microOtherExpenses := 30000,
    microTaxes := 15000, microShownResult := 40000 }

theorem staffel_form_and_order_of_items_follow_the_chosen_method :
    guv.staffelForm.established ∧ guv.order.established ∧ guvUkv.staffelForm.established ∧ guvUkv.order.established ∧
    -- Staffelform
    ({ guv with staffel := false } : Guv).staffelForm.established false ∧
    -- ein Verfahren muss gewählt sein
    ({ guv with method := none } : Guv).staffelForm.established false ∧
    ({ guv with method := none } : Guv).order.established false ∧
    -- Reihenfolge
    ({ guv with shown := ["2", "1"] ++ totalCostItems.drop 2 } : Guv).order.established false ∧
    ({ guvUkv with shown := ["1", "3", "2"] ++ costOfSalesItems.drop 3 } : Guv).order.established false ∧
    -- jeder Posten steht nur einmal
    ({ guv with shown := ["1", "1"] ++ totalCostItems.drop 1 } : Guv).order.established false ∧
    ({ guv with capitalCompany := .no } : Guv).order.established false := by
  decide +kernel

theorem result_follows_from_the_items_in_both_methods :
    guv.totalCost.established ∧ guvUkv.costOfSalesRule.established ∧
    -- das jeweils andere Verfahren ist nicht ausgelöst
    guvUkv.totalCost.established ∧ guv.costOfSalesRule.established ∧
    -- Gesamtkostenverfahren
    ({ guv with shownAfterTax := 150000 } : Guv).totalCost.established false ∧
    ({ guv with shownResult := 160000 } : Guv).totalCost.established false ∧
    ({ guv with incomeTax := 60000 } : Guv).totalCost.established false ∧
    ({ guv with shown := totalCostItems.reverse } : Guv).totalCost.established false ∧
    -- Umsatzkostenverfahren
    ({ guvUkv with shownGross := 450000 } : Guv).costOfSalesRule.established false ∧
    ({ guvUkv with shownAfterTax := 80000 } : Guv).costOfSalesRule.established false ∧
    ({ guvUkv with shownResult := 70000 } : Guv).costOfSalesRule.established false ∧
    ({ guvUkv with admin := 100000 } : Guv).costOfSalesRule.established false ∧
    ({ guvUkv with pinnedVersionApplies := .no } : Guv).costOfSalesRule.established false := by
  decide +kernel

theorem reserve_moves_follow_the_result_and_micro_companies_use_the_short_scheme :
    guv.reserveMoves.established ∧ ({ guv with reserveMovesShown := true } : Guv).reserveMoves.established ∧
    guvMicro.microRule.established ∧ guv.microRule.established ∧
    -- Rücklagenveränderungen vor dem Ergebnis
    ({ guv with reserveMovesShown := true, reserveMovesAfterResult := false } : Guv).reserveMoves.established false ∧
    -- Kleinstkapitalgesellschaft
    ({ guvMicro with microShownResult := 45000 } : Guv).microRule.established false ∧
    ({ guvMicro with microShown := ["2", "1", "3", "4", "5", "6", "7", "8"] } : Guv).microRule.established false ∧
    ({ guvMicro with micro := .no } : Guv).microRule.established false ∧
    !({ guvMicro with micro := .unknown } : Guv).microRule.established ∧
    ({ guvMicro with microTaxes := 20000 } : Guv).microRule.established false := by
  decide +kernel

/-! #### § 276 -/

/-- Gesamtkostenverfahren mit Rohergebnis: 1.000.000 + 20.000 + 10.000 + 30.000 − 300.000 = 760.000. -/
def guvGross : Guv :=
  { guv with grossUsed := true, shownGrossResult := 760000, shown := "R" :: totalCostItems.drop 5 }

/-- Umsatzkostenverfahren mit Rohergebnis: 1.000.000 − 600.000 + 30.000 = 430.000. -/
def guvUkvGross : Guv :=
  { guvUkv with grossUsed := true, shownGrossResult := 430000, shown := "R" :: ["4", "5"] ++ costOfSalesItems.drop 6 }

theorem small_and_medium_companies_may_combine_items_into_a_gross_result :
    guvGross.grossRelief.established ∧ guvUkvGross.grossRelief.established ∧ guv.grossRelief.established ∧
    guvGross.grossReliefMicro.established ∧ guv.grossReliefMicro.established ∧
    guvGross.order.established ∧ guvUkvGross.order.established ∧
    -- falsche Summe
    ({ guvGross with shownGrossResult := 700000 } : Guv).grossRelief.established false ∧
    ({ guvUkvGross with shownGrossResult := 400000 } : Guv).grossRelief.established false ∧
    -- zusammengefasste Posten stehen weiter einzeln
    ({ guvGross with shown := "R" :: totalCostItems } : Guv).grossRelief.established false ∧
    -- Größenklasse
    ({ guvGross with smallOrMedium := .no } : Guv).grossRelief.established false ∧
    !({ guvGross with smallOrMedium := .unknown } : Guv).grossRelief.established ∧
    -- keine Verbindung mit § 275 Absatz 5
    ({ guvGross with microElected := true } : Guv).grossReliefMicro.established false ∧
    ({ guv with microElected := true } : Guv).grossReliefMicro.established ∧
    -- Reihenfolge nach dem Zusammenfassen
    ({ guvGross with shown := totalCostItems.drop 5 ++ ["R"] } : Guv).order.established false := by
  decide +kernel

/-! #### § 277 -/

def items : Guv :=
  { guv with
    salesGross := 1250000, salesDeductions := 30000, salesVat := 190000, salesOtherTaxes := 30000,
    stockQuantity := 15000, stockPrice := 10000, stockWriteDown := 8000, usualWriteDown := 5000,
    unplanned := 12000, unplannedSeparate := true,
    takeover := 7000, transfers := 3000, takeoverSeparate := true, takeoverLabelled := true,
    discountIncome := 500, discountExpense := 1500, currencyIncome := 2500, currencyExpense := 1000,
    discountIncomeAt := "11", discountExpenseAt := "13", currencyIncomeAt := "4", currencyExpenseAt := "8" }

theorem revenue_stock_and_special_items_follow_the_rules_of_277_1_to_3 :
    items.revenueRule.established ∧ items.stockRule.established ∧ items.unplannedRule.established ∧
    items.takeoverRule.established ∧
    ({ items with unplannedSeparate := false, unplannedInAnnex := true } : Guv).unplannedRule.established ∧
    ({ items with unplanned := 0, unplannedSeparate := false } : Guv).unplannedRule.established ∧
    ({ items with takeover := 0, transfers := 0, takeoverSeparate := false } : Guv).takeoverRule.established ∧
    -- Umsatzerlöse
    ({ items with revenue := 1250000 } : Guv).revenueRule.established false ∧
    ({ items with salesVat := 0 } : Guv).revenueRule.established false ∧
    -- Bestandsveränderung
    ({ items with stockChange := 17000 } : Guv).stockRule.established false ∧
    ({ items with usualWriteDown := 8000 } : Guv).stockRule.established false ∧
    -- außerplanmäßige Abschreibungen
    ({ items with unplannedSeparate := false } : Guv).unplannedRule.established false ∧
    -- Verlustübernahme und Gewinnabführung
    ({ items with takeoverSeparate := false } : Guv).takeoverRule.established false ∧
    ({ items with takeoverLabelled := false } : Guv).takeoverRule.established false ∧
    ({ items with transfers := 0, takeoverSeparate := false } : Guv).takeoverRule.established false := by
  decide +kernel

theorem discounting_and_currency_items_stand_under_the_prescribed_items_of_the_method :
    items.discountingRule.established ∧ items.currencyRule.established ∧
    ({ items with method := some .costOfSales, discountIncomeAt := "10", discountExpenseAt := "12", currencyIncomeAt := "6", currencyExpenseAt := "7" } : Guv).discountingRule.established ∧
    ({ items with method := some .costOfSales, discountIncomeAt := "10", discountExpenseAt := "12", currencyIncomeAt := "6", currencyExpenseAt := "7" } : Guv).currencyRule.established ∧
    ({ items with discountIncome := 0, discountExpense := 0, discountIncomeAt := "", discountExpenseAt := "" } : Guv).discountingRule.established ∧
    -- falscher Posten
    ({ items with discountIncomeAt := "4" } : Guv).discountingRule.established false ∧
    ({ items with discountExpenseAt := "12" } : Guv).discountingRule.established false ∧
    ({ items with currencyIncomeAt := "11" } : Guv).currencyRule.established false ∧
    ({ items with currencyExpenseAt := "7" } : Guv).currencyRule.established false ∧
    -- nicht gesondert ausgewiesen
    ({ items with discountIncomeAt := "" } : Guv).discountingRule.established false ∧
    ({ items with currencyExpenseAt := "" } : Guv).currencyRule.established false ∧
    ({ items with method := none } : Guv).currencyRule.established false := by
  decide +kernel

/-! #### Fälle -/

private def bsCase (id description : String) (a : Bs) : PackageCase :=
  ⟨"hgb-income-statement-layout-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft ist die Gliederung der Bilanz nach § 266; die ausgewiesenen Posten sind Eingaben als Kennungen des gesetzlichen Schemas, die verlangten Stufen und ihre Reihenfolge werden gerechnet, die Größenklasse ist ein Beleg."]⟩

private def guvCase (id description : String) (a : Guv) : PackageCase :=
  ⟨"hgb-income-statement-layout-" ++ id, description, a.findings275, a.atTime.tick?, [],
    ["Geprüft ist die Gliederung der Gewinn- und Verlustrechnung nach § 275; Posten und Beträge in Euro sind Eingaben, Bruttoergebnis, Ergebnis nach Steuern und Jahresüberschuss werden aus den Posten beider Verfahren gerechnet, die Einordnung als Kleinstkapitalgesellschaft ist ein Beleg."]⟩

private def grossCase (id description : String) (a : Guv) : PackageCase :=
  ⟨"hgb-income-statement-layout-" ++ id, description, a.findings276, a.atTime.tick?, [],
    ["Geprüft ist die Erleichterung des § 276; das Rohergebnis wird aus den zusammengefassten Posten gerechnet, die Einordnung als kleine oder mittelgroße Kapitalgesellschaft ist ein Beleg."]⟩

private def itemCase (id description : String) (a : Guv) : PackageCase :=
  ⟨"hgb-income-statement-layout-" ++ id, description, a.findings277, a.atTime.tick?, [],
    ["Geprüft sind die Vorschriften zu einzelnen Posten nach § 277; Umsatzerlöse und Bestandsveränderung werden aus Beträgen in Euro gerechnet, der gesonderte Ausweis steht als Eingabe mit der Kennung des Postens."]⟩

def cases : List PackageCase := [
  bsCase "bs-full" "Eine große Gesellschaft stellt die Bilanz in Kontoform mit allen Posten des Schemas auf." bs,
  bsCase "bs-small" "Eine kleine Gesellschaft stellt eine verkürzte Bilanz mit Buchstaben und römischen Zahlen auf." bsSmall,
  bsCase "bs-micro" "Eine Kleinstkapitalgesellschaft stellt eine verkürzte Bilanz nur mit den Buchstaben auf." bsMicro,
  bsCase "bs-not-account-form" "Die Bilanz ist nicht in Kontoform aufgestellt." { bs with account := false },
  bsCase "bs-large-abridged" "Die große Gesellschaft stellt auf der Aktivseite nur eine verkürzte Bilanz auf."
    { bs with assetsShown := Item.codes assets [.letter, .roman] },
  bsCase "bs-large-liabilities-abridged" "Die große Gesellschaft verkürzt die Passivseite auf die Buchstaben."
    { bs with liabilitiesShown := Item.codes liabilities [.letter] },
  bsCase "bs-small-letters-only" "Die kleine Gesellschaft weist auf der Aktivseite nur Buchstaben aus."
    { bsSmall with assetsShown := Item.codes assets [.letter] },
  bsCase "bs-micro-missing-letter" "Die Kleinstkapitalgesellschaft lässt auf der Passivseite einen Buchstabenposten weg."
    { bsMicro with liabilitiesShown := ["A", "B", "C", "D"] },
  bsCase "bs-assets-misordered" "Die Aktivseite weist die Posten nicht in der vorgeschriebenen Reihenfolge aus."
    { bs with assetsShown := swapped },
  bsCase "bs-liabilities-misordered" "Die Passivseite weist die Gewinnrücklagen nach dem Gewinnvortrag aus."
    { bs with liabilitiesShown := ["A", "A.I", "A.II", "A.IV", "A.III"] },
  bsCase "bs-size-unknown" "Die Größenklasse der Gesellschaft ist nicht festgestellt."
    { bs with mediumLarge := .unknown, small := .unknown, micro := .unknown },
  bsCase "bs-not-corporation" "Die Gesellschaft ist keine Kapitalgesellschaft." { bsSmall with capitalCompany := .no },
  guvCase "guv-total-cost" "Die Gesellschaft stellt die Gewinn- und Verlustrechnung nach dem Gesamtkostenverfahren auf." guv,
  guvCase "guv-cost-of-sales" "Die Gesellschaft stellt die Gewinn- und Verlustrechnung nach dem Umsatzkostenverfahren auf." guvUkv,
  guvCase "guv-micro" "Eine Kleinstkapitalgesellschaft stellt die Rechnung in acht Posten dar." guvMicro,
  guvCase "guv-not-staffel" "Die Gewinn- und Verlustrechnung ist nicht in Staffelform aufgestellt." { guv with staffel := false },
  guvCase "guv-no-method" "Die Gesellschaft hat kein Verfahren gewählt." { guv with method := none },
  guvCase "guv-misordered" "Die Posten der Gewinn- und Verlustrechnung stehen nicht in der vorgeschriebenen Reihenfolge."
    { guv with shown := ["2", "1"] ++ totalCostItems.drop 2 },
  guvCase "guv-ukv-misordered" "Im Umsatzkostenverfahren steht das Bruttoergebnis vor den Herstellungskosten."
    { guvUkv with shown := ["1", "3", "2"] ++ costOfSalesItems.drop 3 },
  guvCase "guv-after-tax-wrong" "Das Ergebnis nach Steuern stimmt nicht mit den Posten überein." { guv with shownAfterTax := 150000 },
  guvCase "guv-result-ignores-other-taxes" "Der Jahresüberschuss berücksichtigt die sonstigen Steuern nicht." { guv with shownResult := 160000 },
  guvCase "guv-ukv-gross-wrong" "Das Bruttoergebnis vom Umsatz weicht von Umsatzerlösen abzüglich Herstellungskosten ab."
    { guvUkv with shownGross := 450000 },
  guvCase "guv-ukv-result-wrong" "Der Jahresüberschuss im Umsatzkostenverfahren stimmt nicht mit den Posten überein."
    { guvUkv with shownResult := 70000 },
  guvCase "guv-reserve-moves-after-result" "Rücklagenveränderungen stehen nach dem Jahresüberschuss." { guv with reserveMovesShown := true },
  guvCase "guv-reserve-moves-before-result" "Rücklagenveränderungen stehen vor dem Jahresüberschuss."
    { guv with reserveMovesShown := true, reserveMovesAfterResult := false },
  guvCase "guv-micro-result-wrong" "Der Jahresüberschuss der Kleinstkapitalgesellschaft stimmt nicht mit den Posten überein."
    { guvMicro with microShownResult := 45000 },
  guvCase "guv-micro-not-micro" "Die Gesellschaft wählt die Darstellung für Kleinstkapitalgesellschaften, ist aber keine."
    { guvMicro with micro := .no },
  guvCase "guv-micro-unknown" "Ob die Gesellschaft Kleinstkapitalgesellschaft ist, ist nicht festgestellt."
    { guvMicro with micro := .unknown },
  guvCase "guv-not-corporation" "Die Gesellschaft ist keine Kapitalgesellschaft." { guv with capitalCompany := .no },
  grossCase "gross-total-cost" "Die kleine Gesellschaft fasst die Posten 1 bis 5 des Gesamtkostenverfahrens zum Rohergebnis zusammen." guvGross,
  grossCase "gross-cost-of-sales" "Die kleine Gesellschaft fasst die Posten 1 bis 3 und 6 des Umsatzkostenverfahrens zum Rohergebnis zusammen." guvUkvGross,
  grossCase "gross-unused" "Die Gesellschaft bildet kein Rohergebnis." guv,
  grossCase "gross-wrong-sum" "Das Rohergebnis weicht von der Summe der zusammengefassten Posten ab." { guvGross with shownGrossResult := 700000 },
  grossCase "gross-items-also-shown" "Die zusammengefassten Posten stehen zusätzlich einzeln in der Rechnung." { guvGross with shown := "R" :: totalCostItems },
  grossCase "gross-large" "Eine große Gesellschaft fasst Posten zum Rohergebnis zusammen." { guvGross with smallOrMedium := .no },
  grossCase "gross-size-unknown" "Ob die Gesellschaft klein oder mittelgroß ist, ist nicht festgestellt." { guvGross with smallOrMedium := .unknown },
  grossCase "gross-with-micro-scheme" "Die Kleinstkapitalgesellschaft wählt die Darstellung nach Absatz 5 und bildet zugleich ein Rohergebnis."
    { guvGross with microElected := true, micro := .yes },
  itemCase "items-regular" "Umsatz, Bestandsveränderung und besondere Posten sind nach § 277 ausgewiesen." items,
  itemCase "items-ukv" "Im Umsatzkostenverfahren stehen die Zins- und Währungsposten unter den Nummern dieses Verfahrens."
    { items with method := some .costOfSales, discountIncomeAt := "10", discountExpenseAt := "12", currencyIncomeAt := "6", currencyExpenseAt := "7" },
  itemCase "items-unplanned-in-annex" "Außerplanmäßige Abschreibungen sind nur im Anhang angegeben."
    { items with unplannedSeparate := false, unplannedInAnnex := true },
  itemCase "items-unplanned-hidden" "Außerplanmäßige Abschreibungen sind weder gesondert ausgewiesen noch im Anhang angegeben."
    { items with unplannedSeparate := false },
  itemCase "items-revenue-gross" "Die Umsatzerlöse sind ohne Abzug von Umsatzsteuer ausgewiesen." { items with revenue := 1250000 },
  itemCase "items-revenue-without-vat" "Die Umsatzsteuer ist nicht angefallen, die Erlöse weichen dennoch ab." { items with salesVat := 0 },
  itemCase "items-stock-excess-write-down" "Die Bestandsveränderung berücksichtigt Abschreibungen auch über die übliche Höhe hinaus."
    { items with stockChange := 17000 },
  itemCase "items-stock-wrong-usual" "Die üblichen Abschreibungen sind höher angesetzt." { items with usualWriteDown := 8000 },
  itemCase "items-takeover-not-separate" "Verlustübernahme und Gewinnabführung sind nicht gesondert ausgewiesen." { items with takeoverSeparate := false },
  itemCase "items-takeover-not-labelled" "Die Posten aus Gewinnabführung tragen keine entsprechende Bezeichnung." { items with takeoverLabelled := false },
  itemCase "items-takeover-none" "Es gibt weder Verlustübernahme noch Gewinnabführung."
    { items with takeover := 0, transfers := 0, takeoverSeparate := false },
  itemCase "items-discount-misplaced" "Der Ertrag aus der Abzinsung steht unter den sonstigen betrieblichen Erträgen." { items with discountIncomeAt := "4" },
  itemCase "items-discount-expense-misplaced" "Der Aufwand aus der Abzinsung steht unter einem anderen Posten." { items with discountExpenseAt := "12" },
  itemCase "items-currency-misplaced" "Der Ertrag aus der Währungsumrechnung steht unter den Zinserträgen." { items with currencyIncomeAt := "11" },
  itemCase "items-currency-not-separate" "Der Aufwand aus der Währungsumrechnung ist nicht gesondert ausgewiesen." { items with currencyExpenseAt := "" },
  itemCase "items-no-method" "Es ist kein Verfahren gewählt, der Posten kann nicht zugeordnet werden." { items with method := none }
]

end Examples

def package : Package :=
  ⟨"income-statement-layout", "Gliederung der Bilanz und der Gewinn- und Verlustrechnung nach §§ 266 und 275–277 HGB", Examples.cases⟩

end GermanLegalLean.HGB.IncomeStatementLayout
