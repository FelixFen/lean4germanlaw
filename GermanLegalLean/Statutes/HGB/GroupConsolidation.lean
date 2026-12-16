import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.HGB.GroupConsolidation

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)

abbrev Day := BGB.Deadlines.Date

/-! ### Quellen -/

abbrev src_301_1_1 := "hgb.301.1.1.shares-set-off-against-the-equity-share"
abbrev src_301_1_2 := "hgb.301.1.2.equity-at-fair-value"
abbrev src_301_1_3 := "hgb.301.1.3.provisions-and-deferred-taxes-measured-by-their-rules"
abbrev src_301_2_1 := "hgb.301.2.1.set-off-at-the-date-of-becoming-a-subsidiary"
abbrev src_301_2_2 := "hgb.301.2.2.provisional-values-adjusted-within-twelve-months"
abbrev src_301_2_3 := "hgb.301.2.3.first-group-accounts-use-the-date-of-inclusion"
abbrev src_301_2_4 := "hgb.301.2.4.first-inclusion-after-a-waiver-uses-the-date-of-inclusion"
abbrev src_301_2_5 := "hgb.301.2.5.exceptionally-the-date-of-becoming-a-subsidiary-with-a-note"
abbrev src_301_3_1 := "hgb.301.3.1.difference-shown-as-goodwill-or-negative-difference"
abbrev src_301_3_2 := "hgb.301.3.2.item-and-material-changes-explained-in-the-annex"
abbrev src_301_4_1 := "hgb.301.4.1.subsidiarys-shares-in-the-parent-deducted-from-subscribed-capital"
abbrev src_303_1_1 := "hgb.303.1.1.intragroup-items-left-out"
abbrev src_303_2_1 := "hgb.303.2.1.left-in-if-only-of-minor-importance"
abbrev src_304_1_1 := "hgb.304.1.1.assets-from-intragroup-supplies-at-the-single-entity-value"
abbrev src_304_2_1 := "hgb.304.2.1.interim-results-kept-if-only-of-minor-importance"
abbrev src_305_1_1 := "hgb.305.1.1.intragroup-income-and-expenses-set-off"
abbrev src_305_1_1_1 := "hgb.305.1.1.1.revenue-set-off-against-expenses"
abbrev src_305_1_1_2 := "hgb.305.1.1.2.other-income-set-off-against-expenses"
abbrev src_305_2_1 := "hgb.305.2.1.left-in-if-only-of-minor-importance"
abbrev src_306_1 := "hgb.306.1.temporary-differences-from-consolidation-give-deferred-taxes"
abbrev src_306_2 := "hgb.306.2.deferred-taxes-may-be-shown-gross"
abbrev src_306_3 := "hgb.306.3.no-deferred-tax-on-the-initial-difference"
abbrev src_306_4 := "hgb.306.4.no-deferred-tax-on-outside-basis-differences"
abbrev src_306_5 := "hgb.306.5.paragraph-274-paragraphs-2-and-3-apply-alike"
abbrev src_306_6 := "hgb.306.6.items-may-be-combined-with-those-of-paragraph-274"
abbrev src_307_1_1 := "hgb.307.1.1.balance-sheet-item-for-the-other-shareholders"
abbrev src_307_2_1 := "hgb.307.2.1.income-statement-item-for-the-other-shareholders"
abbrev src_308_1_1 := "hgb.308.1.1.uniform-valuation-by-the-parents-methods"
abbrev src_308_1_2 := "hgb.308.1.2.valuation-options-exercised-independently"
abbrev src_308_1_3 := "hgb.308.1.3.departures-from-the-parents-methods-stated-and-reasoned"
abbrev src_308_2_1 := "hgb.308.2.1.differently-valued-items-revalued"
abbrev src_308_2_2 := "hgb.308.2.2.sector-specific-values-kept-with-a-note"
abbrev src_308_2_3 := "hgb.308.2.3.uniform-valuation-omitted-if-only-of-minor-importance"
abbrev src_308_2_4 := "hgb.308.2.4.departures-in-exceptional-cases-stated-and-reasoned"
abbrev src_308a_1 := "hgb.308a.1.balance-sheet-items-at-closing-rate-equity-at-historical-rate"
abbrev src_308a_2 := "hgb.308a.2.income-statement-items-at-the-average-rate"
abbrev src_308a_3 := "hgb.308a.3.translation-difference-shown-in-group-equity"
abbrev src_308a_4 := "hgb.308a.4.difference-released-through-profit-on-disposal"
abbrev src_309_1_1 := "hgb.309.1.1.goodwill-amortised-by-the-rules-of-the-first-section"
abbrev src_309_2_1 := "hgb.309.2.1.negative-difference-may-be-released-through-profit"
abbrev src_310_1_1 := "hgb.310.1.1.jointly-run-undertaking-included-in-proportion-to-capital"
abbrev src_310_2_1 := "hgb.310.2.1.listed-rules-apply-alike"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

/-- Gemeinsame Eingaben jeder Prüfung. Beträge sind ganze Euro. -/
structure Ctx where
  name : String
  atTime : Moment
  pinnedVersionApplies : Evidence := .unknown

def Ctx.base (c : Ctx) (source : String) : Guard := .all [
  .check "Der Gegenstand der Prüfung ist bezeichnet" (!c.name.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" c.pinnedVersionApplies [source]]

private def notAfter (a b : Day) : Bool := compare a b != .gt

private def sameDay (a b : Day) : Bool := compare a b == .eq

/-! ### § 301: Kapitalkonsolidierung -/

structure Offset extends Ctx where
  /-- Wertansatz der dem Mutterunternehmen gehörenden Anteile. -/
  carrying : Int := 0
  /-- Das in der Verrechnung angesetzte Eigenkapital des Tochterunternehmens. -/
  equityFair : Int := 0
  /-- Zeitwert der aufzunehmenden Vermögensgegenstände, Schulden, Rechnungsabgrenzungsposten und Sonderposten, saldiert. -/
  netFairValues : Int := 0
  /-- Anteil des Mutterunternehmens am Kapital in vom Hundert. -/
  sharePercent : Nat := 100
  /-- Der mit dem Wertansatz der Anteile verrechnete Eigenkapitalbetrag. -/
  offsetAmount : Int := 0
  provisionsPer253 : Evidence := .unknown
  deferredPer274 : Evidence := .unknown
  becameSubsidiary : Day := date("2025-01-01")
  /-- Zeitpunkt, auf den die zugrunde gelegten Wertansätze lauten. -/
  basisDate : Day := date("2025-01-01")
  /-- Die Wertansätze lassen sich zum Zeitpunkt des Tochterwerdens nicht endgültig ermitteln. -/
  provisional : Bool := false
  adjustedOn : Option Day := none
  firstGroupAccounts : Bool := false
  becameInThisYear : Bool := true
  firstInclusionAfter296 : Bool := false
  inclusionDate : Day := date("2025-12-31")
  exceptional : Evidence := .unknown
  exceptionStated : Bool := false
  exceptionReasoned : Bool := false
  goodwillShown : Int := 0
  negativeShown : Int := 0
  explainedItem : Bool := false
  materialChange : Evidence := .unknown
  changeExplained : Bool := false
  holdsParentShares : Bool := false
  nominal : Option Nat := none
  computedValue : Nat := 0
  deducted : Int := 0
  preColumn : Bool := false

/-- Auf die Anteile des Mutterunternehmens entfallender Betrag des Eigenkapitals. -/
def Offset.equityShare (a : Offset) : Int := a.equityFair * (a.sharePercent : Int) / 100

/-- Verbleibender Unterschiedsbetrag; positiv auf der Aktivseite. -/
def Offset.diff (a : Offset) : Int := a.carrying - a.equityShare

/-- Erstmaliger Konzernabschluss (Tochterwerden in früherem Jahr) oder erstmalige Einbeziehung nach Verzicht. -/
def Offset.later (a : Offset) : Bool := (a.firstGroupAccounts && !a.becameInThisYear) || a.firstInclusionAfter296

def Offset.deadline (a : Offset) : Day := a.becameSubsidiary.addMonthsClip (.ofNat 12)

def Offset.adjustedInTime (a : Offset) : Bool :=
  match a.adjustedOn with
  | some d => notAfter d a.deadline
  | none => false

def Offset.rule_301_1_1 (a : Offset) : Guard := .all [
  a.base src_301_1_1,
  .check "Das Mutterunternehmen hält Anteile am Tochterunternehmen" (0 < a.sharePercent),
  .check "Der verrechnete Betrag entspricht dem auf die Anteile entfallenden Eigenkapital" (a.offsetAmount == a.equityShare)]

def Offset.rule_301_1_2 (a : Offset) : Guard := .all [
  a.base src_301_1_2,
  .check "Das Eigenkapital entspricht dem Zeitwert der aufzunehmenden Vermögensgegenstände, Schulden, Rechnungsabgrenzungsposten und Sonderposten" (a.equityFair == a.netFairValues)]

def Offset.rule_301_1_3 (a : Offset) : Guard := .all [
  a.base src_301_1_3,
  .fact "Die Rückstellungen sind nach § 253 Absatz 1 Satz 2 und 3 und Absatz 2 bewertet" a.provisionsPer253 [src_301_1_3],
  .fact "Die latenten Steuern sind nach § 274 Absatz 2 bewertet" a.deferredPer274 [src_301_1_3]]

def Offset.rule_301_2_5 (a : Offset) : Guard := .all [
  a.base src_301_2_5,
  .check "Es liegt ein Fall des Satzes 3 oder 4 vor" a.later,
  .fact "Es liegt ein Ausnahmefall vor" a.exceptional [src_301_2_5],
  .check "Die Anwendung ist im Konzernanhang angegeben" a.exceptionStated,
  .check "Die Anwendung ist im Konzernanhang begründet" a.exceptionReasoned,
  .check "Die Wertansätze zum Zeitpunkt des Tochterwerdens sind zugrunde gelegt" (sameDay a.basisDate a.becameSubsidiary)]

def Offset.rule_301_2_1 (a : Offset) : Guard := .all [
  a.base src_301_2_1,
  .any [.all [.check "Weder Satz 3 noch Satz 4 greift" (!a.later),
              .check "Die Wertansätze zum Zeitpunkt, zu dem das Unternehmen Tochterunternehmen geworden ist, sind zugrunde gelegt" (sameDay a.basisDate a.becameSubsidiary)],
        a.rule_301_2_5]]

def Offset.rule_301_2_2 (a : Offset) : Guard := .all [
  a.base src_301_2_2,
  .check "Die Wertansätze sind zum Zeitpunkt des Tochterwerdens nicht endgültig zu ermitteln" a.provisional,
  .check "Die Anpassung ist innerhalb der folgenden zwölf Monate erfolgt" a.adjustedInTime]

def Offset.rule_301_2_3 (a : Offset) : Guard := .all [
  a.base src_301_2_3,
  .check "Das Mutterunternehmen stellt erstmalig einen Konzernabschluss auf und das Tochterunternehmen ist nicht im Berichtsjahr Tochterunternehmen geworden" (a.firstGroupAccounts && !a.becameInThisYear),
  .any [.check "Die Wertansätze zum Zeitpunkt der Einbeziehung sind zugrunde gelegt" (sameDay a.basisDate a.inclusionDate),
        a.rule_301_2_5]]

def Offset.rule_301_2_4 (a : Offset) : Guard := .all [
  a.base src_301_2_4,
  .check "Ein Tochterunternehmen wird erstmals einbezogen, auf das bisher nach § 296 verzichtet wurde" a.firstInclusionAfter296,
  .any [.check "Die Wertansätze zum Zeitpunkt der Einbeziehung sind zugrunde gelegt" (sameDay a.basisDate a.inclusionDate),
        a.rule_301_2_5]]

def Offset.rule_301_3_1 (a : Offset) : Guard := .all [
  a.base src_301_3_1,
  .check "Ein aktiver Unterschiedsbetrag ist als Geschäfts- oder Firmenwert ausgewiesen" (a.goodwillShown == max a.diff 0),
  .check "Ein passiver Unterschiedsbetrag ist als Unterschiedsbetrag aus der Kapitalkonsolidierung nach dem Eigenkapital ausgewiesen" (a.negativeShown == max (-a.diff) 0)]

def Offset.rule_301_3_2 (a : Offset) : Guard := .all [
  a.base src_301_3_2,
  .check "Ein Unterschiedsbetrag besteht" (a.diff != 0),
  .check "Der Posten ist im Konzernanhang erläutert" a.explainedItem,
  .any [.neg (.fact "Der Posten hat sich gegenüber dem Vorjahr wesentlich geändert" a.materialChange [src_301_3_2]),
        .check "Die wesentliche Änderung ist im Konzernanhang erläutert" a.changeExplained]]

def Offset.rule_301_4_1 (a : Offset) : Guard := .all [
  a.base src_301_4_1,
  .check "Ein einbezogenes Tochterunternehmen hält Anteile am Mutterunternehmen" a.holdsParentShares,
  .check "Abgesetzt ist der Nennwert, ohne Nennwert der rechnerische Wert" (a.deducted == ((a.nominal.getD a.computedValue : Nat) : Int)),
  .check "Die Absetzung erfolgt in der Vorspalte offen vom Posten gezeichnetes Kapital" a.preColumn]

/-! ### § 303: Schuldenkonsolidierung -/

structure Intra where
  name : String
  amount : Int := 0
  /-- Gegenpartei ist ein in den Konzernabschluss einbezogenes Unternehmen. -/
  intragroup : Bool := true
  eliminated : Bool := false

structure Elim extends Ctx where
  items : List Intra := []
  immaterial : Evidence := .unknown

def Elim.rule_303_2_1 (a : Elim) : Guard := .all [
  a.base src_303_2_1,
  .fact "Die wegzulassenden Beträge sind für die Vermittlung des Bildes der Vermögens-, Finanz- und Ertragslage nur von untergeordneter Bedeutung" a.immaterial [src_303_2_1]]

def Elim.rule_303_1_1 (a : Elim) : Guard := .all [
  a.base src_303_1_1,
  .check "Es bestehen Posten zwischen einbezogenen Unternehmen" (a.items.any (·.intragroup)),
  .all (a.items.map fun z => .any [
    .check s!"{z.name}: kein konzerninterner Posten oder weggelassen" (!z.intragroup || z.eliminated),
    a.rule_303_2_1])]

/-! ### § 304: Behandlung der Zwischenergebnisse -/

structure Supply where
  name : String
  intragroup : Bool := true
  /-- Wertansatz im Einzelabschluss des erwerbenden Unternehmens. -/
  supplyValue : Int := 0
  /-- Betrag, zu dem der Vermögensgegenstand in der Jahresbilanz eines einzigen Unternehmens angesetzt werden könnte. -/
  singleEntityValue : Int := 0
  carrying : Int := 0
  /-- Eliminiertes Zwischenergebnis; positiv als Zwischengewinn. -/
  eliminated : Int := 0

structure Interim extends Ctx where
  items : List Supply := []
  immaterial : Evidence := .unknown

def Supply.interim (z : Supply) : Int := z.supplyValue - z.singleEntityValue

def Interim.rule_304_2_1 (a : Interim) : Guard := .all [
  a.base src_304_2_1,
  .fact "Die Behandlung der Zwischenergebnisse ist für die Vermittlung des Bildes der Vermögens-, Finanz- und Ertragslage nur von untergeordneter Bedeutung" a.immaterial [src_304_2_1]]

def Interim.rule_304_1_1 (a : Interim) : Guard := .all [
  a.base src_304_1_1,
  .check "Es bestehen Vermögensgegenstände aus konzerninternen Lieferungen" (a.items.any (·.intragroup)),
  .all (a.items.map fun z => .any [
    .check s!"{z.name}: kein konzerninterner Gegenstand oder mit dem Einheitswert angesetzt und das Zwischenergebnis eliminiert"
      (!z.intragroup || (z.carrying == z.singleEntityValue && z.eliminated == z.interim)),
    a.rule_304_2_1])]

/-! ### § 305: Aufwands- und Ertragskonsolidierung -/

structure IncExp extends Ctx where
  /-- Konzerninterne Erlöse aus Lieferungen und Leistungen. -/
  revenue : Int := 0
  stockIncrease : Int := 0
  ownWork : Int := 0
  revenueOffset : Int := 0
  revenueExpenseOffset : Int := 0
  otherIncome : Int := 0
  otherOwnWork : Int := 0
  otherOffset : Int := 0
  otherExpenseOffset : Int := 0
  immaterial : Evidence := .unknown

def IncExp.rule_305_2_1 (a : IncExp) : Guard := .all [
  a.base src_305_2_1,
  .fact "Die wegzulassenden Beträge sind für die Vermittlung des Bildes der Vermögens-, Finanz- und Ertragslage nur von untergeordneter Bedeutung" a.immaterial [src_305_2_1]]

def IncExp.rule_305_1_1_1 (a : IncExp) : Guard := .all [
  a.base src_305_1_1_1,
  .check "Konzerninterne Umsatzerlöse bestehen" (0 < a.revenue),
  .any [.all [.check "Als Bestandserhöhung und aktivierte Eigenleistung ausgewiesene Teile liegen zwischen null und den Erlösen" (0 ≤ a.stockIncrease + a.ownWork && a.stockIncrease + a.ownWork ≤ a.revenue),
              .check "Verrechnet sind die Erlöse ohne die als Bestandserhöhung oder aktivierte Eigenleistung auszuweisenden Teile" (a.revenueOffset == a.revenue - a.stockIncrease - a.ownWork),
              .check "Mit den Erlösen sind gleich hohe Aufwendungen verrechnet" (a.revenueExpenseOffset == a.revenueOffset)],
        a.rule_305_2_1]]

def IncExp.rule_305_1_1_2 (a : IncExp) : Guard := .all [
  a.base src_305_1_1_2,
  .check "Andere konzerninterne Erträge bestehen" (0 < a.otherIncome),
  .any [.all [.check "Der als aktivierte Eigenleistung ausgewiesene Teil liegt zwischen null und den Erträgen" (0 ≤ a.otherOwnWork && a.otherOwnWork ≤ a.otherIncome),
              .check "Verrechnet sind die Erträge ohne die als aktivierte Eigenleistung auszuweisenden Teile" (a.otherOffset == a.otherIncome - a.otherOwnWork),
              .check "Mit den Erträgen sind gleich hohe Aufwendungen verrechnet" (a.otherExpenseOffset == a.otherOffset)],
        a.rule_305_2_1]]

def IncExp.rule_305_1_1 (a : IncExp) : Guard := .all [
  a.base src_305_1_1, a.rule_305_1_1_1, a.rule_305_1_1_2]

/-! ### § 306: Latente Steuern -/

inductive Origin where
  | consolidation | initialDifference | outsideBasis
  deriving BEq, DecidableEq

structure Temp where
  name : String
  origin : Origin := .consolidation
  isAsset : Bool := true
  /-- Handelsrechtlicher Wertansatz im Konzernabschluss. -/
  hgb : Int := 0
  tax : Int := 0
  reverses : Evidence := .unknown
  /-- Für die Differenz ist eine latente Steuer angesetzt. -/
  recognised : Bool := false

structure Deferred extends Ctx where
  diffs : List Temp := []
  /-- Steuersatz in Promille. -/
  ratePermille : Nat := 300
  recPassive : Int := 0
  recActive : Int := 0
  grossShown : Bool := false
  per274 : Evidence := .unknown
  items274 : Evidence := .unknown
  combined : Bool := false

/-- Steuerbelastung (positiv) oder Steuerentlastung (negativ) der Differenz. -/
def Temp.burden (d : Temp) (rate : Nat) : Int :=
  (if d.isAsset then d.hgb - d.tax else d.tax - d.hgb) * (rate : Int) / 1000

def Deferred.counted (a : Deferred) : List Temp :=
  a.diffs.filter fun d => d.origin == .consolidation && d.reverses == .yes

def Deferred.passiveGross (a : Deferred) : Int :=
  (a.counted.map fun d => max (d.burden a.ratePermille) 0).foldl (· + ·) 0

def Deferred.activeGross (a : Deferred) : Int :=
  (a.counted.map fun d => max (-(d.burden a.ratePermille)) 0).foldl (· + ·) 0

def Deferred.net (a : Deferred) : Int := a.passiveGross - a.activeGross

def Deferred.rule_306_1 (a : Deferred) : Guard := .all [
  a.base src_306_1,
  .check "Es bestehen Differenzen aus Konsolidierungsmaßnahmen" (a.diffs.any fun d => d.origin == .consolidation),
  .all (a.diffs.filter (·.origin == .consolidation) |>.map fun d => .any [
    .fact s!"{d.name}: Die Differenz baut sich in späteren Geschäftsjahren voraussichtlich ab" d.reverses [src_306_1],
    .neg (.fact s!"{d.name}: Die Differenz baut sich in späteren Geschäftsjahren voraussichtlich ab" d.reverses [src_306_1])]),
  .check "Passive abzüglich aktive latente Steuern entsprechen der insgesamt sich ergebenden Steuerbelastung oder -entlastung" (a.recPassive - a.recActive == a.net),
  .check "Bei verrechnetem Ansatz ist nur der Überhang ausgewiesen" (a.grossShown || (a.recPassive == max a.net 0 && a.recActive == max (-a.net) 0))]

def Deferred.rule_306_2 (a : Deferred) : Guard := .all [
  a.base src_306_2,
  .check "Belastung und Entlastung sind unverrechnet angesetzt" a.grossShown,
  .check "Die passiven latenten Steuern entsprechen der gesamten Steuerbelastung" (a.recPassive == a.passiveGross),
  .check "Die aktiven latenten Steuern entsprechen der gesamten Steuerentlastung" (a.recActive == a.activeGross)]

def Deferred.rule_306_3 (a : Deferred) : Guard := .all [
  a.base src_306_3,
  .check "Es bestehen Differenzen aus dem erstmaligen Ansatz des Unterschiedsbetrags" (a.diffs.any fun d => d.origin == .initialDifference),
  .all (a.diffs.filter (·.origin == .initialDifference) |>.map fun d =>
    .check s!"{d.name}: Für die Differenz ist keine latente Steuer angesetzt" (!d.recognised))]

def Deferred.rule_306_4 (a : Deferred) : Guard := .all [
  a.base src_306_4,
  .check "Es bestehen Differenzen zwischen dem steuerlichen Wertansatz einer Beteiligung und dem Nettovermögen" (a.diffs.any fun d => d.origin == .outsideBasis),
  .all (a.diffs.filter (·.origin == .outsideBasis) |>.map fun d =>
    .check s!"{d.name}: Für die Differenz ist keine latente Steuer angesetzt" (!d.recognised))]

def Deferred.rule_306_5 (a : Deferred) : Guard := .all [
  a.base src_306_5,
  .fact "§ 274 Absatz 2 und 3 ist entsprechend angewandt" a.per274 [src_306_5]]

def Deferred.rule_306_6 (a : Deferred) : Guard := .all [
  a.base src_306_6,
  .fact "Posten nach § 274 bestehen" a.items274 [src_306_6],
  .check "Die Posten sind mit den Posten nach § 274 zusammengefasst" a.combined]

/-! ### § 307: Anteile anderer Gesellschafter -/

structure Minority extends Ctx where
  /-- Anteil des Mutterunternehmens in vom Hundert. -/
  parentPercent : Nat := 100
  equity : Int := 0
  shownEquity : Int := 0
  shownInEquity : Bool := false
  result : Int := 0
  shownResult : Int := 0
  shownAfterResult : Bool := false

def Minority.others (a : Minority) : Nat := 100 - a.parentPercent

def Minority.rule_307_1_1 (a : Minority) : Guard := .all [
  a.base src_307_1_1,
  .check "Anteile anderer Gesellschafter bestehen" (a.parentPercent < 100),
  .check "Der Ausgleichsposten entspricht dem Anteil der anderen Gesellschafter am Eigenkapital" (a.shownEquity == a.equity * (a.others : Int) / 100),
  .check "Der Posten nicht beherrschende Anteile steht gesondert innerhalb des Eigenkapitals" a.shownInEquity]

def Minority.rule_307_2_1 (a : Minority) : Guard := .all [
  a.base src_307_2_1,
  .check "Anteile anderer Gesellschafter bestehen" (a.parentPercent < 100),
  .check "Ausgewiesen sind Gewinn oder Verlust in Höhe des Anteils der anderen Gesellschafter am Jahresergebnis" (a.shownResult == a.result * (a.others : Int) / 100),
  .check "Der Posten nicht beherrschende Anteile steht gesondert nach dem Jahresüberschuss oder Jahresfehlbetrag" a.shownAfterResult]

/-! ### § 308: Einheitliche Bewertung -/

inductive Dep where
  | same | sector | immaterial | exceptional
  deriving BEq, DecidableEq

structure Asset where
  name : String
  /-- Wert nach den Methoden des Einzelabschlusses. -/
  subValue : Int := 0
  /-- Wert nach den im Konzernabschluss anzuwendenden Methoden. -/
  groupValue : Int := 0
  taken : Int := 0
  revalued : Bool := false
  departure : Dep := .same

structure Uniform extends Ctx where
  items : List Asset := []
  optionPermitted : Evidence := .unknown
  groupDecision : Bool := false
  deviates : Bool := false
  deviationStated : Bool := false
  deviationReasoned : Bool := false
  sectorBasis : Evidence := .unknown
  annexHint : Bool := false
  immaterial : Evidence := .unknown
  exceptional : Evidence := .unknown
  exceptionStated : Bool := false
  exceptionReasoned : Bool := false

def Uniform.rule_308_2_2 (a : Uniform) : Guard := .all [
  a.base src_308_2_2,
  .fact "Der Wertansatz beruht auf Vorschriften für Kreditinstitute oder Versicherungsunternehmen wegen der Besonderheiten des Geschäftszweigs" a.sectorBasis [src_308_2_2],
  .check "Im Konzernanhang ist auf die Anwendung der Ausnahme hingewiesen" a.annexHint]

def Uniform.rule_308_2_3 (a : Uniform) : Guard := .all [
  a.base src_308_2_3,
  .fact "Die Auswirkungen der einheitlichen Bewertung sind für die Vermittlung des Bildes der Vermögens-, Finanz- und Ertragslage nur von untergeordneter Bedeutung" a.immaterial [src_308_2_3]]

def Uniform.rule_308_2_4 (a : Uniform) : Guard := .all [
  a.base src_308_2_4,
  .fact "Es liegt ein Ausnahmefall vor" a.exceptional [src_308_2_4],
  .check "Die Abweichung ist im Konzernanhang angegeben" a.exceptionStated,
  .check "Die Abweichung ist im Konzernanhang begründet" a.exceptionReasoned]

/-- Ein Posten ist einheitlich bewertet oder trägt die Abweichung, die er geltend macht. -/
def Uniform.itemOk (a : Uniform) (i : Asset) : Guard :=
  match i.departure with
  | .same => .check s!"{i.name}: Der übernommene Wert entspricht dem nach den Konzernmethoden ermittelten" (i.taken == i.groupValue)
  | .sector => a.rule_308_2_2
  | .immaterial => a.rule_308_2_3
  | .exceptional => a.rule_308_2_4

def Uniform.rule_308_1_1 (a : Uniform) : Guard := .all [
  a.base src_308_1_1,
  .check "Es sind Vermögensgegenstände oder Schulden übernommen" (!a.items.isEmpty),
  .all (a.items.map a.itemOk)]

def Uniform.rule_308_1_2 (a : Uniform) : Guard := .all [
  a.base src_308_1_2,
  .fact "Das Bewertungswahlrecht ist nach dem Recht des Mutterunternehmens zulässig" a.optionPermitted [src_308_1_2],
  .check "Die gesetzlichen Vertreter üben das Wahlrecht im Konzernabschluss eigenständig aus" a.groupDecision]

def Uniform.rule_308_1_3 (a : Uniform) : Guard := .all [
  a.base src_308_1_3,
  .any [.check "Die Bewertungsmethoden des Mutterunternehmens sind beibehalten" (!a.deviates),
        .all [.check "Die Abweichung ist im Konzernanhang angegeben" a.deviationStated,
              .check "Die Abweichung ist im Konzernanhang begründet" a.deviationReasoned]]]

def Uniform.rule_308_2_1 (a : Uniform) : Guard := .all [
  a.base src_308_2_1,
  .check "Es bestehen abweichend bewertete Vermögensgegenstände oder Schulden" (a.items.any fun i => i.subValue != i.groupValue),
  .all (a.items.map fun i => .any [
    .check s!"{i.name}: nicht abweichend bewertet" (i.subValue == i.groupValue),
    .all [.check s!"{i.name}: neu bewertet" i.revalued, a.itemOk i]])]

/-! ### § 308a: Währungsumrechnung -/

inductive Art where
  | aktiv | fremd | eigen | ergebnis
  deriving BEq, DecidableEq

structure Line where
  name : String
  art : Art
  /-- Betrag in fremder Währung. -/
  amount : Int := 0
  /-- Umgerechneter Betrag in Euro. -/
  euro : Int := 0

structure Currency extends Ctx where
  /-- Kurse in Zehntausendstel Euro je Einheit fremder Währung. -/
  closingRate : Nat := 10000
  historicalRate : Nat := 10000
  averageRate : Nat := 10000
  lines : List Line := []
  diffShown : Int := 0
  diffInEquity : Bool := false
  disposalPercent : Nat := 0
  released : Int := 0
  releasedThroughProfit : Bool := false

def Line.conv (l : Line) (rate : Nat) : Int := l.amount * (rate : Int) / 10000

def Currency.activeEuro (a : Currency) : Int :=
  (a.lines.filter (·.art == .aktiv) |>.map (·.euro)).foldl (· + ·) 0

def Currency.passiveEuro (a : Currency) : Int :=
  (a.lines.filter (·.art != .aktiv) |>.map (·.euro)).foldl (· + ·) 0

/-- Umrechnungsdifferenz: Aktiva abzüglich Passiva in Euro. -/
def Currency.diff (a : Currency) : Int := a.activeEuro - a.passiveEuro

def Currency.rule_308a_1 (a : Currency) : Guard := .all [
  a.base src_308a_1,
  .check "Bilanzposten sind vorhanden" (a.lines.any (·.art != .ergebnis)),
  .all (a.lines.filter (·.art != .ergebnis) |>.map fun l =>
    .check s!"{l.name}: umgerechnet zum historischen Kurs beim Eigenkapital, sonst zum Devisenkassamittelkurs am Abschlussstichtag"
      (l.euro == l.conv (if l.art == .eigen then a.historicalRate else a.closingRate)))]

def Currency.rule_308a_2 (a : Currency) : Guard := .all [
  a.base src_308a_2,
  .check "Posten der Gewinn- und Verlustrechnung sind vorhanden" (a.lines.any (·.art == .ergebnis)),
  .all (a.lines.filter (·.art == .ergebnis) |>.map fun l =>
    .check s!"{l.name}: zum Durchschnittskurs umgerechnet" (l.euro == l.conv a.averageRate))]

def Currency.rule_308a_3 (a : Currency) : Guard := .all [
  a.base src_308a_3,
  .check "Der ausgewiesene Betrag entspricht der Umrechnungsdifferenz" (a.diffShown == a.diff),
  .check "Der Posten Eigenkapitaldifferenz aus Währungsumrechnung steht im Konzerneigenkapital nach den Rücklagen" a.diffInEquity]

def Currency.rule_308a_4 (a : Currency) : Guard := .all [
  a.base src_308a_4,
  .check "Das Tochterunternehmen scheidet ganz oder teilweise aus" (0 < a.disposalPercent),
  .check "Aufgelöst ist der Posten in Höhe des ausscheidenden Anteils" (a.released == a.diffShown * (a.disposalPercent : Int) / 100),
  .check "Die Auflösung ist erfolgswirksam" a.releasedThroughProfit]

/-! ### § 309: Behandlung des Unterschiedsbetrags -/

structure Diff extends Ctx where
  goodwill : Int := 0
  /-- Nutzungsdauer in Jahren; ohne Angabe nicht verlässlich zu schätzen. -/
  life : Option Nat := none
  amortisation : Int := 0
  negativeDiff : Int := 0
  released : Int := 0
  conforms : Evidence := .unknown
  throughProfit : Bool := false

/-- Nutzungsdauer; bei nicht verlässlicher Schätzung zehn Jahre (§ 253 Absatz 3 Satz 3 bis 4, entsprechend für den Geschäfts- oder Firmenwert). -/
def Diff.years (a : Diff) : Nat := a.life.getD 10

def Diff.rule_309_1_1 (a : Diff) : Guard := .all [
  a.base src_309_1_1,
  .check "Ein Geschäfts- oder Firmenwert besteht" (0 < a.goodwill),
  .check "Die Nutzungsdauer ist größer null" (0 < a.years),
  .check "Die jährliche planmäßige Abschreibung verteilt den Wert linear auf die Nutzungsdauer" (a.amortisation == a.goodwill / (a.years : Int))]

def Diff.rule_309_2_1 (a : Diff) : Guard := .all [
  a.base src_309_2_1,
  .check "Ein passiver Unterschiedsbetrag besteht" (0 < a.negativeDiff),
  .fact "Die Auflösung entspricht den Grundsätzen der §§ 297 und 298 in Verbindung mit den Vorschriften des Ersten Abschnitts" a.conforms [src_309_2_1],
  .check "Aufgelöst ist höchstens der verbleibende Betrag" (0 ≤ a.released && a.released ≤ a.negativeDiff),
  .check "Die Auflösung ist ergebniswirksam" a.throughProfit]

/-! ### § 310: Anteilmäßige Konsolidierung -/

structure Joint extends Ctx where
  joint : Evidence := .unknown
  /-- Zahl der nicht in den Konzernabschluss einbezogenen Mitgesellschafter. -/
  partners : Nat := 0
  capitalPercent : Nat := 0
  totalAssets : Int := 0
  includedAssets : Int := 0
  included : Bool := false
  applied : List String := []

def requiredRefs : List String :=
  ["297", "298", "299", "300", "301", "303", "304", "305", "306", "308", "308a", "309"]

def Joint.rule_310_1_1 (a : Joint) : Guard := .all [
  a.base src_310_1_1,
  .fact "Ein Mutter- oder Tochterunternehmen führt das andere Unternehmen gemeinsam mit anderen" a.joint [src_310_1_1],
  .check "Mindestens ein Mitgesellschafter ist nicht in den Konzernabschluss einbezogen" (1 ≤ a.partners),
  .check "Dem Mutterunternehmen gehört ein Kapitalanteil" (0 < a.capitalPercent),
  .any [.check "Das andere Unternehmen wird nicht einbezogen" (!a.included),
        .check "Einbezogen sind die Posten entsprechend dem Kapitalanteil" (a.includedAssets == a.totalAssets * (a.capitalPercent : Int) / 100)]]

def Joint.rule_310_2_1 (a : Joint) : Guard := .all [
  a.base src_310_2_1,
  .check "Das andere Unternehmen ist anteilmäßig einbezogen" a.included,
  .check "Die §§ 297 bis 301, 303 bis 306, 308, 308a und 309 sind entsprechend angewandt" (requiredRefs.all a.applied.contains)]

/-! ### Findings -/

def Offset.findings301 (a : Offset) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "shares-set-off-against-the-equity-share" [src_301_1_1] "Der Wertansatz der Anteile ist mit dem auf sie entfallenden Eigenkapital des Tochterunternehmens verrechnet" a.rule_301_1_1,
   b "equity-at-fair-value" [src_301_1_2] "Das Eigenkapital ist mit dem Zeitwert der aufzunehmenden Posten angesetzt" a.rule_301_1_2,
   b "provisions-and-deferred-taxes-measured-by-their-rules" [src_301_1_3] "Rückstellungen und latente Steuern sind nach den Vorschriften der §§ 253 und 274 bewertet" a.rule_301_1_3,
   b "set-off-at-the-date-of-becoming-a-subsidiary" [src_301_2_1] "Die Verrechnung beruht auf den Wertansätzen zum Zeitpunkt, zu dem das Unternehmen Tochterunternehmen geworden ist" a.rule_301_2_1,
   b "provisional-values-adjusted-within-twelve-months" [src_301_2_2] "Nicht endgültig ermittelbare Wertansätze sind innerhalb von zwölf Monaten angepasst" a.rule_301_2_2,
   b "first-group-accounts-use-the-date-of-inclusion" [src_301_2_3] "Beim erstmaligen Konzernabschluss gelten die Wertansätze zum Zeitpunkt der Einbeziehung" a.rule_301_2_3,
   b "first-inclusion-after-a-waiver-uses-the-date-of-inclusion" [src_301_2_4] "Bei der erstmaligen Einbeziehung nach einem Verzicht gelten die Wertansätze zum Zeitpunkt der Einbeziehung" a.rule_301_2_4,
   b "exceptionally-the-date-of-becoming-a-subsidiary-with-a-note" [src_301_2_5] "In einem Ausnahmefall sind die Wertansätze nach Satz 1 zugrunde gelegt und im Konzernanhang angegeben und begründet" a.rule_301_2_5,
   b "difference-shown-as-goodwill-or-negative-difference" [src_301_3_1] "Der Unterschiedsbetrag ist als Geschäfts- oder Firmenwert beziehungsweise als Unterschiedsbetrag aus der Kapitalkonsolidierung ausgewiesen" a.rule_301_3_1,
   b "item-and-material-changes-explained-in-the-annex" [src_301_3_2] "Der Posten und wesentliche Änderungen gegenüber dem Vorjahr sind im Konzernanhang erläutert" a.rule_301_3_2,
   b "subsidiarys-shares-in-the-parent-deducted-from-subscribed-capital" [src_301_4_1] "Anteile eines Tochterunternehmens am Mutterunternehmen sind mit dem Nennwert offen vom gezeichneten Kapital abgesetzt" a.rule_301_4_1]

def Elim.findings303 (a : Elim) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "intragroup-items-left-out" [src_303_1_1] "Konzerninterne Ausleihungen, Forderungen, Rückstellungen, Verbindlichkeiten und Rechnungsabgrenzungsposten sind weggelassen" a.rule_303_1_1,
   b "left-in-if-only-of-minor-importance" [src_303_2_1] "Die Schuldenkonsolidierung darf unterbleiben, weil die Beträge nur von untergeordneter Bedeutung sind" a.rule_303_2_1]

def Interim.findings304 (a : Interim) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "assets-from-intragroup-supplies-at-the-single-entity-value" [src_304_1_1] "Vermögensgegenstände aus konzerninternen Lieferungen sind ohne Zwischenergebnis angesetzt" a.rule_304_1_1,
   b "interim-results-kept-if-only-of-minor-importance" [src_304_2_1] "Die Zwischenergebnisse dürfen bleiben, weil ihre Behandlung nur von untergeordneter Bedeutung ist" a.rule_304_2_1]

def IncExp.findings305 (a : IncExp) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "intragroup-income-and-expenses-set-off" [src_305_1_1] "Konzerninterne Erlöse und andere Erträge sind mit den auf sie entfallenden Aufwendungen verrechnet" a.rule_305_1_1,
   b "revenue-set-off-against-expenses" [src_305_1_1_1] "Konzerninterne Umsatzerlöse sind mit den Aufwendungen verrechnet, soweit sie nicht als Bestandserhöhung oder aktivierte Eigenleistung auszuweisen sind" a.rule_305_1_1_1,
   b "other-income-set-off-against-expenses" [src_305_1_1_2] "Andere konzerninterne Erträge sind mit den Aufwendungen verrechnet, soweit sie nicht als aktivierte Eigenleistung auszuweisen sind" a.rule_305_1_1_2,
   b "left-in-if-only-of-minor-importance" [src_305_2_1] "Die Aufwands- und Ertragskonsolidierung darf unterbleiben, weil die Beträge nur von untergeordneter Bedeutung sind" a.rule_305_2_1]

def Deferred.findings306 (a : Deferred) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "temporary-differences-from-consolidation-give-deferred-taxes" [src_306_1] "Die Gesamtbelastung ist als passive, die Gesamtentlastung als aktive latente Steuer angesetzt" a.rule_306_1,
   b "deferred-taxes-may-be-shown-gross" [src_306_2] "Steuerbelastung und Steuerentlastung sind unverrechnet angesetzt" a.rule_306_2,
   b "no-deferred-tax-on-the-initial-difference" [src_306_3] "Für Differenzen aus dem erstmaligen Ansatz des Unterschiedsbetrags ist keine latente Steuer angesetzt" a.rule_306_3,
   b "no-deferred-tax-on-outside-basis-differences" [src_306_4] "Für Differenzen zwischen dem steuerlichen Wertansatz einer Beteiligung und dem Nettovermögen ist keine latente Steuer angesetzt" a.rule_306_4,
   b "paragraph-274-paragraphs-2-and-3-apply-alike" [src_306_5] "§ 274 Absatz 2 und 3 ist entsprechend angewandt" a.rule_306_5,
   b "items-may-be-combined-with-those-of-paragraph-274" [src_306_6] "Die Posten sind mit den Posten nach § 274 zusammengefasst" a.rule_306_6]

def Minority.findings307 (a : Minority) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "balance-sheet-item-for-the-other-shareholders" [src_307_1_1] "Die nicht beherrschenden Anteile sind in Höhe des Anteils am Eigenkapital innerhalb des Eigenkapitals gesondert ausgewiesen" a.rule_307_1_1,
   b "income-statement-item-for-the-other-shareholders" [src_307_2_1] "Gewinn und Verlust der anderen Gesellschafter sind nach dem Jahresergebnis gesondert ausgewiesen" a.rule_307_2_1]

def Uniform.findings308 (a : Uniform) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "uniform-valuation-by-the-parents-methods" [src_308_1_1] "Die übernommenen Vermögensgegenstände und Schulden sind nach den Methoden des Mutterunternehmens einheitlich bewertet" a.rule_308_1_1,
   b "valuation-options-exercised-independently" [src_308_1_2] "Ein Bewertungswahlrecht darf im Konzernabschluss unabhängig von seiner Ausübung in den Einzelabschlüssen ausgeübt werden" a.rule_308_1_2,
   b "departures-from-the-parents-methods-stated-and-reasoned" [src_308_1_3] "Abweichungen von den Methoden des Mutterunternehmens sind im Konzernanhang angegeben und begründet" a.rule_308_1_3,
   b "differently-valued-items-revalued" [src_308_2_1] "Abweichend bewertete Posten sind nach den Methoden des Konzernabschlusses neu bewertet" a.rule_308_2_1,
   b "sector-specific-values-kept-with-a-note" [src_308_2_2] "Branchenbedingte Wertansätze sind beibehalten und im Konzernanhang angegeben" a.rule_308_2_2,
   b "uniform-valuation-omitted-if-only-of-minor-importance" [src_308_2_3] "Die einheitliche Bewertung darf unterbleiben, weil ihre Auswirkungen nur von untergeordneter Bedeutung sind" a.rule_308_2_3,
   b "departures-in-exceptional-cases-stated-and-reasoned" [src_308_2_4] "Eine Abweichung in einem Ausnahmefall ist im Konzernanhang angegeben und begründet" a.rule_308_2_4]

def Currency.findings308a (a : Currency) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "balance-sheet-items-at-closing-rate-equity-at-historical-rate" [src_308a_1] "Bilanzposten sind zum Devisenkassamittelkurs, das Eigenkapital zum historischen Kurs umgerechnet" a.rule_308a_1,
   b "income-statement-items-at-the-average-rate" [src_308a_2] "Die Posten der Gewinn- und Verlustrechnung sind zum Durchschnittskurs umgerechnet" a.rule_308a_2,
   b "translation-difference-shown-in-group-equity" [src_308a_3] "Die Umrechnungsdifferenz ist im Konzerneigenkapital nach den Rücklagen ausgewiesen" a.rule_308a_3,
   b "difference-released-through-profit-on-disposal" [src_308a_4] "Beim Ausscheiden ist der Posten in entsprechender Höhe erfolgswirksam aufgelöst" a.rule_308a_4]

def Diff.findings309 (a : Diff) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "goodwill-amortised-by-the-rules-of-the-first-section" [src_309_1_1] "Der Geschäfts- oder Firmenwert ist nach den Vorschriften des Ersten Abschnitts planmäßig abgeschrieben" a.rule_309_1_1,
   b "negative-difference-may-be-released-through-profit" [src_309_2_1] "Der passive Unterschiedsbetrag ist ergebniswirksam aufgelöst" a.rule_309_2_1]

def Joint.findings310 (a : Joint) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "jointly-run-undertaking-included-in-proportion-to-capital" [src_310_1_1] "Das gemeinsam geführte Unternehmen darf entsprechend den Kapitalanteilen anteilmäßig einbezogen werden" a.rule_310_1_1,
   b "listed-rules-apply-alike" [src_310_2_1] "Die genannten Vorschriften sind auf die anteilmäßige Konsolidierung entsprechend angewandt" a.rule_310_2_1]


namespace Examples

def evaluation : Moment := ⟨date("2026-12-15"), 0⟩

def ctx : Ctx :=
  { name := "Konzernabschluss 2025", atTime := evaluation, pinnedVersionApplies := .yes }

/-- Erwerb von 80 vom Hundert; Eigenkapital zum Zeitwert 900, Anteile mit 1000 angesetzt, Unterschiedsbetrag 280 aktiv. -/
def ex301 : Offset :=
  { ctx with
    carrying := 1000, equityFair := 900, netFairValues := 900, sharePercent := 80, offsetAmount := 720,
    provisionsPer253 := .yes, deferredPer274 := .yes,
    becameSubsidiary := date("2025-03-01"), basisDate := date("2025-03-01"), provisional := false, adjustedOn := none,
    firstGroupAccounts := false, becameInThisYear := true, firstInclusionAfter296 := false, inclusionDate := date("2025-12-31"),
    exceptional := .no, exceptionStated := false, exceptionReasoned := false,
    goodwillShown := 280, negativeShown := 0, explainedItem := true, materialChange := .no, changeExplained := false,
    holdsParentShares := true, nominal := some 50, computedValue := 0, deducted := 50, preColumn := true }

def ex303 : Elim :=
  { ctx with
    items := [{ name := "Darlehensforderung", amount := 500, eliminated := true },
              { name := "Verbindlichkeit aus Lieferungen", amount := 120, eliminated := true },
              { name := "Forderung gegen Dritte", amount := 70, intragroup := false }],
    immaterial := .no }

def ex304 : Interim :=
  { ctx with
    items := [{ name := "Maschine", supplyValue := 1200, singleEntityValue := 1000, carrying := 1000, eliminated := 200 },
              { name := "Handelsware von Dritten", intragroup := false }],
    immaterial := .no }

def ex305 : IncExp :=
  { ctx with
    revenue := 1000, stockIncrease := 100, ownWork := 50, revenueOffset := 850, revenueExpenseOffset := 850,
    otherIncome := 300, otherOwnWork := 40, otherOffset := 260, otherExpenseOffset := 260, immaterial := .no }

def tdA : Temp := { name := "Zwischengewinn Maschine", hgb := 1000, tax := 1200, reverses := .yes }
def tdB : Temp := { name := "Stille Reserven Grundstück", hgb := 1500, tax := 1000, reverses := .yes }
def tdC : Temp := { name := "Geschäftswert", origin := .initialDifference, hgb := 280, tax := 0 }
def tdD : Temp := { name := "Beteiligung Tochter", origin := .outsideBasis, hgb := 900, tax := 700 }

/-- Entlastung 60 und Belastung 150 bei 30 vom Hundert; saldiert 90 passive latente Steuern. -/
def ex306 : Deferred :=
  { ctx with
    diffs := [tdA, tdB, tdC, tdD], ratePermille := 300, recPassive := 90, recActive := 0, grossShown := false,
    per274 := .yes, items274 := .yes, combined := false }

def ex307 : Minority :=
  { ctx with
    parentPercent := 80, equity := 900, shownEquity := 180, shownInEquity := true,
    result := 100, shownResult := 20, shownAfterResult := true }

def assetA : Asset := { name := "Vorräte", subValue := 100, groupValue := 90, taken := 90, revalued := true }
def assetB : Asset := { name := "Maschine", subValue := 200, groupValue := 200, taken := 200 }

def ex308 : Uniform :=
  { ctx with
    items := [assetA, assetB], optionPermitted := .yes, groupDecision := true, deviates := false,
    deviationStated := false, deviationReasoned := false, sectorBasis := .no, annexHint := false,
    immaterial := .no, exceptional := .no, exceptionStated := false, exceptionReasoned := false }

def lnA : Line := { name := "Anlagevermögen", art := .aktiv, amount := 10000, euro := 9000 }
def lnF : Line := { name := "Verbindlichkeiten", art := .fremd, amount := 4000, euro := 3600 }
def lnE : Line := { name := "Gezeichnetes Kapital", art := .eigen, amount := 5000, euro := 4000 }
def lnR : Line := { name := "Jahresüberschuss", art := .ergebnis, amount := 1000, euro := 850 }

/-- Kurse 0,90 (Stichtag), 0,80 (historisch), 0,85 (Durchschnitt); Differenz 9000 - 8450 = 550. -/
def ex308a : Currency :=
  { ctx with
    closingRate := 9000, historicalRate := 8000, averageRate := 8500, lines := [lnA, lnF, lnE, lnR],
    diffShown := 550, diffInEquity := true, disposalPercent := 0, released := 0, releasedThroughProfit := false }

def ex309 : Diff :=
  { ctx with
    goodwill := 280, life := some 5, amortisation := 56, negativeDiff := 120, released := 40,
    conforms := .yes, throughProfit := true }

def ex310 : Joint :=
  { ctx with
    joint := .yes, partners := 1, capitalPercent := 50, totalAssets := 2000, includedAssets := 1000,
    included := true, applied := requiredRefs }


private def mkCase (note id description : String) (findings : List (Branch String)) (t : Option Tick) : PackageCase :=
  ⟨"hgb-group-consolidation-" ++ id, description, findings, t, [], [note]⟩

def in_301_full : Offset := ex301
def case_301_full : PackageCase := mkCase "Geprüft ist die Kapitalkonsolidierung nach § 301; Verrechnungsbetrag, Unterschiedsbetrag, Absetzung eigener Anteile und die Zwölfmonatsfrist werden gerechnet, Ausnahmefall und Wertungsbegriffe sind Belege." "301-full" "Anteile von 80 vom Hundert sind mit dem Eigenkapital zum Zeitwert verrechnet; der aktive Unterschiedsbetrag ist als Geschäftswert ausgewiesen und erläutert." (in_301_full.findings301) in_301_full.atTime.tick?
def in_301_offset_below_the_equity_share : Offset := ({ ex301 with offsetAmount := 700 } : Offset)
def case_301_offset_below_the_equity_share : PackageCase := mkCase "Geprüft ist die Kapitalkonsolidierung nach § 301; Verrechnungsbetrag, Unterschiedsbetrag, Absetzung eigener Anteile und die Zwölfmonatsfrist werden gerechnet, Ausnahmefall und Wertungsbegriffe sind Belege." "301-offset-below-the-equity-share" "Verrechnet ist weniger als der auf die Anteile entfallende Eigenkapitalbetrag." (in_301_offset_below_the_equity_share.findings301) in_301_offset_below_the_equity_share.atTime.tick?
def in_301_equity_not_at_fair_value : Offset := ({ ex301 with equityFair := 880 } : Offset)
def case_301_equity_not_at_fair_value : PackageCase := mkCase "Geprüft ist die Kapitalkonsolidierung nach § 301; Verrechnungsbetrag, Unterschiedsbetrag, Absetzung eigener Anteile und die Zwölfmonatsfrist werden gerechnet, Ausnahmefall und Wertungsbegriffe sind Belege." "301-equity-not-at-fair-value" "Das Eigenkapital weicht vom Zeitwert der aufzunehmenden Posten ab." (in_301_equity_not_at_fair_value.findings301) in_301_equity_not_at_fair_value.atTime.tick?
def in_301_provisions_unknown : Offset := ({ ex301 with provisionsPer253 := .unknown } : Offset)
def case_301_provisions_unknown : PackageCase := mkCase "Geprüft ist die Kapitalkonsolidierung nach § 301; Verrechnungsbetrag, Unterschiedsbetrag, Absetzung eigener Anteile und die Zwölfmonatsfrist werden gerechnet, Ausnahmefall und Wertungsbegriffe sind Belege." "301-provisions-unknown" "Ob die Rückstellungen nach § 253 bewertet sind, ist nicht festgestellt." (in_301_provisions_unknown.findings301) in_301_provisions_unknown.atTime.tick?
def in_301_deferred_taxes_not_measured_by_their_rule : Offset := ({ ex301 with deferredPer274 := .no } : Offset)
def case_301_deferred_taxes_not_measured_by_their_rule : PackageCase := mkCase "Geprüft ist die Kapitalkonsolidierung nach § 301; Verrechnungsbetrag, Unterschiedsbetrag, Absetzung eigener Anteile und die Zwölfmonatsfrist werden gerechnet, Ausnahmefall und Wertungsbegriffe sind Belege." "301-deferred-taxes-not-measured-by-their-rule" "Die latenten Steuern sind nicht nach § 274 Absatz 2 bewertet." (in_301_deferred_taxes_not_measured_by_their_rule.findings301) in_301_deferred_taxes_not_measured_by_their_rule.atTime.tick?
def in_301_date_of_inclusion_without_ground : Offset := ({ ex301 with basisDate := date("2025-12-31") } : Offset)
def case_301_date_of_inclusion_without_ground : PackageCase := mkCase "Geprüft ist die Kapitalkonsolidierung nach § 301; Verrechnungsbetrag, Unterschiedsbetrag, Absetzung eigener Anteile und die Zwölfmonatsfrist werden gerechnet, Ausnahmefall und Wertungsbegriffe sind Belege." "301-date-of-inclusion-without-ground" "Die Wertansätze zum Einbeziehungszeitpunkt sind ohne Fall der Sätze 3 und 4 zugrunde gelegt." (in_301_date_of_inclusion_without_ground.findings301) in_301_date_of_inclusion_without_ground.atTime.tick?
def in_301_provisional_values_adjusted_in_time : Offset := ({ ex301 with provisional := true, adjustedOn := some date("2026-03-01") } : Offset)
def case_301_provisional_values_adjusted_in_time : PackageCase := mkCase "Geprüft ist die Kapitalkonsolidierung nach § 301; Verrechnungsbetrag, Unterschiedsbetrag, Absetzung eigener Anteile und die Zwölfmonatsfrist werden gerechnet, Ausnahmefall und Wertungsbegriffe sind Belege." "301-provisional-values-adjusted-in-time" "Die Wertansätze sind am letzten Tag der zwölf Monate angepasst." (in_301_provisional_values_adjusted_in_time.findings301) in_301_provisional_values_adjusted_in_time.atTime.tick?
def in_301_provisional_values_adjusted_one_day_late : Offset := ({ ex301 with provisional := true, adjustedOn := some date("2026-03-02") } : Offset)
def case_301_provisional_values_adjusted_one_day_late : PackageCase := mkCase "Geprüft ist die Kapitalkonsolidierung nach § 301; Verrechnungsbetrag, Unterschiedsbetrag, Absetzung eigener Anteile und die Zwölfmonatsfrist werden gerechnet, Ausnahmefall und Wertungsbegriffe sind Belege." "301-provisional-values-adjusted-one-day-late" "Die Anpassung erfolgt einen Tag nach Ablauf der zwölf Monate." (in_301_provisional_values_adjusted_one_day_late.findings301) in_301_provisional_values_adjusted_one_day_late.atTime.tick?
def in_301_provisional_values_not_adjusted : Offset := ({ ex301 with provisional := true, adjustedOn := none } : Offset)
def case_301_provisional_values_not_adjusted : PackageCase := mkCase "Geprüft ist die Kapitalkonsolidierung nach § 301; Verrechnungsbetrag, Unterschiedsbetrag, Absetzung eigener Anteile und die Zwölfmonatsfrist werden gerechnet, Ausnahmefall und Wertungsbegriffe sind Belege." "301-provisional-values-not-adjusted" "Die vorläufigen Wertansätze sind nicht angepasst." (in_301_provisional_values_not_adjusted.findings301) in_301_provisional_values_not_adjusted.atTime.tick?
def in_301_first_group_accounts : Offset := ({ ex301 with firstGroupAccounts := true, becameInThisYear := false, becameSubsidiary := date("2024-06-30"), basisDate := date("2025-12-31") } : Offset)
def case_301_first_group_accounts : PackageCase := mkCase "Geprüft ist die Kapitalkonsolidierung nach § 301; Verrechnungsbetrag, Unterschiedsbetrag, Absetzung eigener Anteile und die Zwölfmonatsfrist werden gerechnet, Ausnahmefall und Wertungsbegriffe sind Belege." "301-first-group-accounts" "Das Mutterunternehmen stellt erstmals einen Konzernabschluss auf; das Tochterunternehmen ist früher Tochterunternehmen geworden." (in_301_first_group_accounts.findings301) in_301_first_group_accounts.atTime.tick?
def in_301_first_group_accounts_subsidiary_of_this_year : Offset := ({ ex301 with firstGroupAccounts := true, becameInThisYear := true } : Offset)
def case_301_first_group_accounts_subsidiary_of_this_year : PackageCase := mkCase "Geprüft ist die Kapitalkonsolidierung nach § 301; Verrechnungsbetrag, Unterschiedsbetrag, Absetzung eigener Anteile und die Zwölfmonatsfrist werden gerechnet, Ausnahmefall und Wertungsbegriffe sind Belege." "301-first-group-accounts-subsidiary-of-this-year" "Erstmaliger Konzernabschluss, das Unternehmen ist aber im Berichtsjahr Tochterunternehmen geworden." (in_301_first_group_accounts_subsidiary_of_this_year.findings301) in_301_first_group_accounts_subsidiary_of_this_year.atTime.tick?
def in_301_first_inclusion_after_a_waiver : Offset := ({ ex301 with firstInclusionAfter296 := true, becameSubsidiary := date("2024-06-30"), basisDate := date("2025-12-31") } : Offset)
def case_301_first_inclusion_after_a_waiver : PackageCase := mkCase "Geprüft ist die Kapitalkonsolidierung nach § 301; Verrechnungsbetrag, Unterschiedsbetrag, Absetzung eigener Anteile und die Zwölfmonatsfrist werden gerechnet, Ausnahmefall und Wertungsbegriffe sind Belege." "301-first-inclusion-after-a-waiver" "Ein Tochterunternehmen wird erstmals einbezogen, nachdem nach § 296 verzichtet wurde." (in_301_first_inclusion_after_a_waiver.findings301) in_301_first_inclusion_after_a_waiver.atTime.tick?
def in_301_exception_with_note : Offset := ({ ex301 with firstGroupAccounts := true, becameInThisYear := false, becameSubsidiary := date("2024-06-30"), basisDate := date("2024-06-30"), exceptional := .yes, exceptionStated := true, exceptionReasoned := true } : Offset)
def case_301_exception_with_note : PackageCase := mkCase "Geprüft ist die Kapitalkonsolidierung nach § 301; Verrechnungsbetrag, Unterschiedsbetrag, Absetzung eigener Anteile und die Zwölfmonatsfrist werden gerechnet, Ausnahmefall und Wertungsbegriffe sind Belege." "301-exception-with-note" "In einem Ausnahmefall gelten die Wertansätze zum Zeitpunkt des Tochterwerdens; Anhangangabe und Begründung liegen vor." (in_301_exception_with_note.findings301) in_301_exception_with_note.atTime.tick?
def in_301_exception_not_reasoned : Offset := ({ ex301 with firstGroupAccounts := true, becameInThisYear := false, becameSubsidiary := date("2024-06-30"), basisDate := date("2024-06-30"), exceptional := .yes, exceptionStated := true, exceptionReasoned := false } : Offset)
def case_301_exception_not_reasoned : PackageCase := mkCase "Geprüft ist die Kapitalkonsolidierung nach § 301; Verrechnungsbetrag, Unterschiedsbetrag, Absetzung eigener Anteile und die Zwölfmonatsfrist werden gerechnet, Ausnahmefall und Wertungsbegriffe sind Belege." "301-exception-not-reasoned" "Der Ausnahmefall ist im Konzernanhang nicht begründet." (in_301_exception_not_reasoned.findings301) in_301_exception_not_reasoned.atTime.tick?
def in_301_exception_unknown : Offset := ({ ex301 with firstGroupAccounts := true, becameInThisYear := false, becameSubsidiary := date("2024-06-30"), basisDate := date("2024-06-30"), exceptional := .unknown, exceptionStated := true, exceptionReasoned := true } : Offset)
def case_301_exception_unknown : PackageCase := mkCase "Geprüft ist die Kapitalkonsolidierung nach § 301; Verrechnungsbetrag, Unterschiedsbetrag, Absetzung eigener Anteile und die Zwölfmonatsfrist werden gerechnet, Ausnahmefall und Wertungsbegriffe sind Belege." "301-exception-unknown" "Ob ein Ausnahmefall vorliegt, ist nicht festgestellt." (in_301_exception_unknown.findings301) in_301_exception_unknown.atTime.tick?
def in_301_negative_difference : Offset := ({ ex301 with carrying := 600, goodwillShown := 0, negativeShown := 120 } : Offset)
def case_301_negative_difference : PackageCase := mkCase "Geprüft ist die Kapitalkonsolidierung nach § 301; Verrechnungsbetrag, Unterschiedsbetrag, Absetzung eigener Anteile und die Zwölfmonatsfrist werden gerechnet, Ausnahmefall und Wertungsbegriffe sind Belege." "301-negative-difference" "Der Unterschiedsbetrag liegt auf der Passivseite und ist als Unterschiedsbetrag aus der Kapitalkonsolidierung ausgewiesen." (in_301_negative_difference.findings301) in_301_negative_difference.atTime.tick?
def in_301_goodwill_shown_too_low : Offset := ({ ex301 with goodwillShown := 270 } : Offset)
def case_301_goodwill_shown_too_low : PackageCase := mkCase "Geprüft ist die Kapitalkonsolidierung nach § 301; Verrechnungsbetrag, Unterschiedsbetrag, Absetzung eigener Anteile und die Zwölfmonatsfrist werden gerechnet, Ausnahmefall und Wertungsbegriffe sind Belege." "301-goodwill-shown-too-low" "Der Geschäftswert ist niedriger als der aktive Unterschiedsbetrag ausgewiesen." (in_301_goodwill_shown_too_low.findings301) in_301_goodwill_shown_too_low.atTime.tick?
def in_301_no_difference : Offset := ({ ex301 with carrying := 720, goodwillShown := 0 } : Offset)
def case_301_no_difference : PackageCase := mkCase "Geprüft ist die Kapitalkonsolidierung nach § 301; Verrechnungsbetrag, Unterschiedsbetrag, Absetzung eigener Anteile und die Zwölfmonatsfrist werden gerechnet, Ausnahmefall und Wertungsbegriffe sind Belege." "301-no-difference" "Die Anteile entsprechen genau dem Eigenkapitalanteil; kein Unterschiedsbetrag verbleibt." (in_301_no_difference.findings301) in_301_no_difference.atTime.tick?
def in_301_change_explained : Offset := ({ ex301 with materialChange := .yes, changeExplained := true } : Offset)
def case_301_change_explained : PackageCase := mkCase "Geprüft ist die Kapitalkonsolidierung nach § 301; Verrechnungsbetrag, Unterschiedsbetrag, Absetzung eigener Anteile und die Zwölfmonatsfrist werden gerechnet, Ausnahmefall und Wertungsbegriffe sind Belege." "301-change-explained" "Der Posten hat sich wesentlich geändert; die Änderung ist erläutert." (in_301_change_explained.findings301) in_301_change_explained.atTime.tick?
def in_301_change_not_explained : Offset := ({ ex301 with materialChange := .yes, changeExplained := false } : Offset)
def case_301_change_not_explained : PackageCase := mkCase "Geprüft ist die Kapitalkonsolidierung nach § 301; Verrechnungsbetrag, Unterschiedsbetrag, Absetzung eigener Anteile und die Zwölfmonatsfrist werden gerechnet, Ausnahmefall und Wertungsbegriffe sind Belege." "301-change-not-explained" "Der Posten hat sich wesentlich geändert; die Änderung ist nicht erläutert." (in_301_change_not_explained.findings301) in_301_change_not_explained.atTime.tick?
def in_301_change_unknown : Offset := ({ ex301 with materialChange := .unknown } : Offset)
def case_301_change_unknown : PackageCase := mkCase "Geprüft ist die Kapitalkonsolidierung nach § 301; Verrechnungsbetrag, Unterschiedsbetrag, Absetzung eigener Anteile und die Zwölfmonatsfrist werden gerechnet, Ausnahmefall und Wertungsbegriffe sind Belege." "301-change-unknown" "Ob sich der Posten wesentlich geändert hat, ist nicht festgestellt." (in_301_change_unknown.findings301) in_301_change_unknown.atTime.tick?
def in_301_item_not_explained : Offset := ({ ex301 with explainedItem := false } : Offset)
def case_301_item_not_explained : PackageCase := mkCase "Geprüft ist die Kapitalkonsolidierung nach § 301; Verrechnungsbetrag, Unterschiedsbetrag, Absetzung eigener Anteile und die Zwölfmonatsfrist werden gerechnet, Ausnahmefall und Wertungsbegriffe sind Belege." "301-item-not-explained" "Der Unterschiedsbetrag ist im Konzernanhang nicht erläutert." (in_301_item_not_explained.findings301) in_301_item_not_explained.atTime.tick?
def in_301_parent_shares_without_nominal_value : Offset := ({ ex301 with nominal := none, computedValue := 40, deducted := 40 } : Offset)
def case_301_parent_shares_without_nominal_value : PackageCase := mkCase "Geprüft ist die Kapitalkonsolidierung nach § 301; Verrechnungsbetrag, Unterschiedsbetrag, Absetzung eigener Anteile und die Zwölfmonatsfrist werden gerechnet, Ausnahmefall und Wertungsbegriffe sind Belege." "301-parent-shares-without-nominal-value" "Die Anteile am Mutterunternehmen haben keinen Nennwert; der rechnerische Wert ist abgesetzt." (in_301_parent_shares_without_nominal_value.findings301) in_301_parent_shares_without_nominal_value.atTime.tick?
def in_301_parent_shares_deducted_wrongly : Offset := ({ ex301 with deducted := 45 } : Offset)
def case_301_parent_shares_deducted_wrongly : PackageCase := mkCase "Geprüft ist die Kapitalkonsolidierung nach § 301; Verrechnungsbetrag, Unterschiedsbetrag, Absetzung eigener Anteile und die Zwölfmonatsfrist werden gerechnet, Ausnahmefall und Wertungsbegriffe sind Belege." "301-parent-shares-deducted-wrongly" "Abgesetzt ist ein anderer Betrag als der Nennwert." (in_301_parent_shares_deducted_wrongly.findings301) in_301_parent_shares_deducted_wrongly.atTime.tick?
def in_301_parent_shares_not_in_the_pre_column : Offset := ({ ex301 with preColumn := false } : Offset)
def case_301_parent_shares_not_in_the_pre_column : PackageCase := mkCase "Geprüft ist die Kapitalkonsolidierung nach § 301; Verrechnungsbetrag, Unterschiedsbetrag, Absetzung eigener Anteile und die Zwölfmonatsfrist werden gerechnet, Ausnahmefall und Wertungsbegriffe sind Belege." "301-parent-shares-not-in-the-pre-column" "Die Absetzung erfolgt nicht in der Vorspalte." (in_301_parent_shares_not_in_the_pre_column.findings301) in_301_parent_shares_not_in_the_pre_column.atTime.tick?
def in_301_no_parent_shares : Offset := ({ ex301 with holdsParentShares := false } : Offset)
def case_301_no_parent_shares : PackageCase := mkCase "Geprüft ist die Kapitalkonsolidierung nach § 301; Verrechnungsbetrag, Unterschiedsbetrag, Absetzung eigener Anteile und die Zwölfmonatsfrist werden gerechnet, Ausnahmefall und Wertungsbegriffe sind Belege." "301-no-parent-shares" "Kein Tochterunternehmen hält Anteile am Mutterunternehmen." (in_301_no_parent_shares.findings301) in_301_no_parent_shares.atTime.tick?
def in_301_other_version : Offset := ({ ex301 with pinnedVersionApplies := .no } : Offset)
def case_301_other_version : PackageCase := mkCase "Geprüft ist die Kapitalkonsolidierung nach § 301; Verrechnungsbetrag, Unterschiedsbetrag, Absetzung eigener Anteile und die Zwölfmonatsfrist werden gerechnet, Ausnahmefall und Wertungsbegriffe sind Belege." "301-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_301_other_version.findings301) in_301_other_version.atTime.tick?

def in_303_full : Elim := ex303
def case_303_full : PackageCase := mkCase "Geprüft ist die Schuldenkonsolidierung nach § 303; die untergeordnete Bedeutung ist Beleg." "303-full" "Konzerninterne Forderung und Verbindlichkeit sind weggelassen; die Forderung gegen Dritte bleibt." (in_303_full.findings303) in_303_full.atTime.tick?
def in_303_provision_left_in : Elim := ({ ex303 with items := [{ name := "Rückstellung", amount := 80 }] } : Elim)
def case_303_provision_left_in : PackageCase := mkCase "Geprüft ist die Schuldenkonsolidierung nach § 303; die untergeordnete Bedeutung ist Beleg." "303-provision-left-in" "Eine konzerninterne Rückstellung ist nicht weggelassen; ihre Bedeutung ist nicht untergeordnet." (in_303_provision_left_in.findings303) in_303_provision_left_in.atTime.tick?
def in_303_left_in_of_minor_importance : Elim := ({ ex303 with items := [{ name := "Rückstellung", amount := 80 }], immaterial := .yes } : Elim)
def case_303_left_in_of_minor_importance : PackageCase := mkCase "Geprüft ist die Schuldenkonsolidierung nach § 303; die untergeordnete Bedeutung ist Beleg." "303-left-in-of-minor-importance" "Die nicht weggelassene Rückstellung ist von untergeordneter Bedeutung." (in_303_left_in_of_minor_importance.findings303) in_303_left_in_of_minor_importance.atTime.tick?
def in_303_minor_importance_unknown : Elim := ({ ex303 with items := [{ name := "Rückstellung", amount := 80 }], immaterial := .unknown } : Elim)
def case_303_minor_importance_unknown : PackageCase := mkCase "Geprüft ist die Schuldenkonsolidierung nach § 303; die untergeordnete Bedeutung ist Beleg." "303-minor-importance-unknown" "Ob der Betrag nur von untergeordneter Bedeutung ist, ist nicht festgestellt." (in_303_minor_importance_unknown.findings303) in_303_minor_importance_unknown.atTime.tick?
def in_303_only_items_with_third_parties : Elim := ({ ex303 with items := [{ name := "Forderung gegen Dritte", amount := 70, intragroup := false }] } : Elim)
def case_303_only_items_with_third_parties : PackageCase := mkCase "Geprüft ist die Schuldenkonsolidierung nach § 303; die untergeordnete Bedeutung ist Beleg." "303-only-items-with-third-parties" "Es bestehen nur Posten gegenüber Dritten." (in_303_only_items_with_third_parties.findings303) in_303_only_items_with_third_parties.atTime.tick?
def in_303_accrual_eliminated : Elim := ({ ex303 with items := [{ name := "Rechnungsabgrenzungsposten", amount := 30, eliminated := true }] } : Elim)
def case_303_accrual_eliminated : PackageCase := mkCase "Geprüft ist die Schuldenkonsolidierung nach § 303; die untergeordnete Bedeutung ist Beleg." "303-accrual-eliminated" "Ein entsprechender Rechnungsabgrenzungsposten ist weggelassen." (in_303_accrual_eliminated.findings303) in_303_accrual_eliminated.atTime.tick?
def in_303_other_version : Elim := ({ ex303 with pinnedVersionApplies := .no } : Elim)
def case_303_other_version : PackageCase := mkCase "Geprüft ist die Schuldenkonsolidierung nach § 303; die untergeordnete Bedeutung ist Beleg." "303-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_303_other_version.findings303) in_303_other_version.atTime.tick?

def in_304_full : Interim := ex304
def case_304_full : PackageCase := mkCase "Geprüft ist die Behandlung der Zwischenergebnisse nach § 304; Einheitswert und Zwischenergebnis werden gerechnet, die untergeordnete Bedeutung ist Beleg." "304-full" "Die konzernintern gelieferte Maschine ist ohne Zwischengewinn angesetzt." (in_304_full.findings304) in_304_full.atTime.tick?
def in_304_carried_at_the_supply_price : Interim := ({ ex304 with items := [{ name := "Maschine", supplyValue := 1200, singleEntityValue := 1000, carrying := 1200, eliminated := 0 }] } : Interim)
def case_304_carried_at_the_supply_price : PackageCase := mkCase "Geprüft ist die Behandlung der Zwischenergebnisse nach § 304; Einheitswert und Zwischenergebnis werden gerechnet, die untergeordnete Bedeutung ist Beleg." "304-carried-at-the-supply-price" "Die Maschine ist mit dem Lieferpreis angesetzt; das Zwischenergebnis ist nicht eliminiert." (in_304_carried_at_the_supply_price.findings304) in_304_carried_at_the_supply_price.atTime.tick?
def in_304_interim_profit_eliminated_in_part : Interim := ({ ex304 with items := [{ name := "Maschine", supplyValue := 1200, singleEntityValue := 1000, carrying := 1000, eliminated := 150 }] } : Interim)
def case_304_interim_profit_eliminated_in_part : PackageCase := mkCase "Geprüft ist die Behandlung der Zwischenergebnisse nach § 304; Einheitswert und Zwischenergebnis werden gerechnet, die untergeordnete Bedeutung ist Beleg." "304-interim-profit-eliminated-in-part" "Vom Zwischengewinn von 200 sind nur 150 eliminiert." (in_304_interim_profit_eliminated_in_part.findings304) in_304_interim_profit_eliminated_in_part.atTime.tick?
def in_304_interim_loss : Interim := ({ ex304 with items := [{ name := "Maschine", supplyValue := 800, singleEntityValue := 1000, carrying := 1000, eliminated := -200 }] } : Interim)
def case_304_interim_loss : PackageCase := mkCase "Geprüft ist die Behandlung der Zwischenergebnisse nach § 304; Einheitswert und Zwischenergebnis werden gerechnet, die untergeordnete Bedeutung ist Beleg." "304-interim-loss" "Der Lieferpreis liegt unter dem Einheitswert; der Zwischenverlust ist eliminiert." (in_304_interim_loss.findings304) in_304_interim_loss.atTime.tick?
def in_304_kept_of_minor_importance : Interim := ({ ex304 with items := [{ name := "Maschine", supplyValue := 1200, singleEntityValue := 1000, carrying := 1200, eliminated := 0 }], immaterial := .yes } : Interim)
def case_304_kept_of_minor_importance : PackageCase := mkCase "Geprüft ist die Behandlung der Zwischenergebnisse nach § 304; Einheitswert und Zwischenergebnis werden gerechnet, die untergeordnete Bedeutung ist Beleg." "304-kept-of-minor-importance" "Das Zwischenergebnis bleibt, weil seine Behandlung nur von untergeordneter Bedeutung ist." (in_304_kept_of_minor_importance.findings304) in_304_kept_of_minor_importance.atTime.tick?
def in_304_minor_importance_unknown : Interim := ({ ex304 with items := [{ name := "Maschine", supplyValue := 1200, singleEntityValue := 1000, carrying := 1200, eliminated := 0 }], immaterial := .unknown } : Interim)
def case_304_minor_importance_unknown : PackageCase := mkCase "Geprüft ist die Behandlung der Zwischenergebnisse nach § 304; Einheitswert und Zwischenergebnis werden gerechnet, die untergeordnete Bedeutung ist Beleg." "304-minor-importance-unknown" "Ob die Behandlung nur von untergeordneter Bedeutung ist, ist nicht festgestellt." (in_304_minor_importance_unknown.findings304) in_304_minor_importance_unknown.atTime.tick?
def in_304_no_intragroup_supplies : Interim := ({ ex304 with items := [{ name := "Handelsware von Dritten", intragroup := false }] } : Interim)
def case_304_no_intragroup_supplies : PackageCase := mkCase "Geprüft ist die Behandlung der Zwischenergebnisse nach § 304; Einheitswert und Zwischenergebnis werden gerechnet, die untergeordnete Bedeutung ist Beleg." "304-no-intragroup-supplies" "Es bestehen keine konzerninternen Lieferungen." (in_304_no_intragroup_supplies.findings304) in_304_no_intragroup_supplies.atTime.tick?
def in_304_other_version : Interim := ({ ex304 with pinnedVersionApplies := .no } : Interim)
def case_304_other_version : PackageCase := mkCase "Geprüft ist die Behandlung der Zwischenergebnisse nach § 304; Einheitswert und Zwischenergebnis werden gerechnet, die untergeordnete Bedeutung ist Beleg." "304-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_304_other_version.findings304) in_304_other_version.atTime.tick?

def in_305_full : IncExp := ex305
def case_305_full : PackageCase := mkCase "Geprüft ist die Aufwands- und Ertragskonsolidierung nach § 305; die zu verrechnenden Beträge werden gerechnet, die untergeordnete Bedeutung ist Beleg." "305-full" "Konzerninterne Erlöse und Erträge sind ohne die aktivierten Teile mit den Aufwendungen verrechnet." (in_305_full.findings305) in_305_full.atTime.tick?
def in_305_revenue_set_off_without_capitalised_parts : IncExp := ({ ex305 with revenueOffset := 1000, revenueExpenseOffset := 1000 } : IncExp)
def case_305_revenue_set_off_without_capitalised_parts : PackageCase := mkCase "Geprüft ist die Aufwands- und Ertragskonsolidierung nach § 305; die zu verrechnenden Beträge werden gerechnet, die untergeordnete Bedeutung ist Beleg." "305-revenue-set-off-without-capitalised-parts" "Die Erlöse sind ohne Abzug der aktivierten Teile verrechnet." (in_305_revenue_set_off_without_capitalised_parts.findings305) in_305_revenue_set_off_without_capitalised_parts.atTime.tick?
def in_305_expenses_not_set_off : IncExp := ({ ex305 with revenueExpenseOffset := 800 } : IncExp)
def case_305_expenses_not_set_off : PackageCase := mkCase "Geprüft ist die Aufwands- und Ertragskonsolidierung nach § 305; die zu verrechnenden Beträge werden gerechnet, die untergeordnete Bedeutung ist Beleg." "305-expenses-not-set-off" "Mit den Erlösen sind zu wenig Aufwendungen verrechnet." (in_305_expenses_not_set_off.findings305) in_305_expenses_not_set_off.atTime.tick?
def in_305_capitalised_parts_exceed_the_revenue : IncExp := ({ ex305 with stockIncrease := 900, ownWork := 200, revenueOffset := -100, revenueExpenseOffset := -100 } : IncExp)
def case_305_capitalised_parts_exceed_the_revenue : PackageCase := mkCase "Geprüft ist die Aufwands- und Ertragskonsolidierung nach § 305; die zu verrechnenden Beträge werden gerechnet, die untergeordnete Bedeutung ist Beleg." "305-capitalised-parts-exceed-the-revenue" "Die als Bestandserhöhung und Eigenleistung ausgewiesenen Teile übersteigen die Erlöse." (in_305_capitalised_parts_exceed_the_revenue.findings305) in_305_capitalised_parts_exceed_the_revenue.atTime.tick?
def in_305_other_income_set_off_in_full : IncExp := ({ ex305 with otherOffset := 300, otherExpenseOffset := 300 } : IncExp)
def case_305_other_income_set_off_in_full : PackageCase := mkCase "Geprüft ist die Aufwands- und Ertragskonsolidierung nach § 305; die zu verrechnenden Beträge werden gerechnet, die untergeordnete Bedeutung ist Beleg." "305-other-income-set-off-in-full" "Die anderen Erträge sind einschließlich des aktivierten Teils verrechnet." (in_305_other_income_set_off_in_full.findings305) in_305_other_income_set_off_in_full.atTime.tick?
def in_305_left_out_of_minor_importance : IncExp := ({ ex305 with revenueOffset := 0, revenueExpenseOffset := 0, otherOffset := 0, otherExpenseOffset := 0, immaterial := .yes } : IncExp)
def case_305_left_out_of_minor_importance : PackageCase := mkCase "Geprüft ist die Aufwands- und Ertragskonsolidierung nach § 305; die zu verrechnenden Beträge werden gerechnet, die untergeordnete Bedeutung ist Beleg." "305-left-out-of-minor-importance" "Die Beträge sind von untergeordneter Bedeutung und nicht weggelassen." (in_305_left_out_of_minor_importance.findings305) in_305_left_out_of_minor_importance.atTime.tick?
def in_305_minor_importance_unknown : IncExp := ({ ex305 with revenueOffset := 0, revenueExpenseOffset := 0, otherOffset := 0, otherExpenseOffset := 0, immaterial := .unknown } : IncExp)
def case_305_minor_importance_unknown : PackageCase := mkCase "Geprüft ist die Aufwands- und Ertragskonsolidierung nach § 305; die zu verrechnenden Beträge werden gerechnet, die untergeordnete Bedeutung ist Beleg." "305-minor-importance-unknown" "Ob die Beträge nur von untergeordneter Bedeutung sind, ist nicht festgestellt." (in_305_minor_importance_unknown.findings305) in_305_minor_importance_unknown.atTime.tick?
def in_305_no_intragroup_revenue : IncExp := ({ ex305 with revenue := 0, stockIncrease := 0, ownWork := 0, revenueOffset := 0, revenueExpenseOffset := 0 } : IncExp)
def case_305_no_intragroup_revenue : PackageCase := mkCase "Geprüft ist die Aufwands- und Ertragskonsolidierung nach § 305; die zu verrechnenden Beträge werden gerechnet, die untergeordnete Bedeutung ist Beleg." "305-no-intragroup-revenue" "Es bestehen keine konzerninternen Umsatzerlöse." (in_305_no_intragroup_revenue.findings305) in_305_no_intragroup_revenue.atTime.tick?
def in_305_other_version : IncExp := ({ ex305 with pinnedVersionApplies := .no } : IncExp)
def case_305_other_version : PackageCase := mkCase "Geprüft ist die Aufwands- und Ertragskonsolidierung nach § 305; die zu verrechnenden Beträge werden gerechnet, die untergeordnete Bedeutung ist Beleg." "305-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_305_other_version.findings305) in_305_other_version.atTime.tick?

def in_306_full : Deferred := ex306
def case_306_full : PackageCase := mkCase "Geprüft sind die latenten Steuern aus Konsolidierungsmaßnahmen nach § 306; Belastung, Entlastung und Saldo werden aus Wertansätzen und Steuersatz gerechnet, der Abbau der Differenz ist Beleg." "306-full" "Entlastung 60 und Belastung 150 sind saldiert als 90 passive latente Steuern angesetzt; Sonderdifferenzen bleiben außer Ansatz." (in_306_full.findings306) in_306_full.atTime.tick?
def in_306_shown_gross : Deferred := ({ ex306 with recPassive := 150, recActive := 60, grossShown := true } : Deferred)
def case_306_shown_gross : PackageCase := mkCase "Geprüft sind die latenten Steuern aus Konsolidierungsmaßnahmen nach § 306; Belastung, Entlastung und Saldo werden aus Wertansätzen und Steuersatz gerechnet, der Abbau der Differenz ist Beleg." "306-shown-gross" "Belastung 150 und Entlastung 60 sind unverrechnet angesetzt." (in_306_shown_gross.findings306) in_306_shown_gross.atTime.tick?
def in_306_gross_not_matching : Deferred := ({ ex306 with grossShown := true } : Deferred)
def case_306_gross_not_matching : PackageCase := mkCase "Geprüft sind die latenten Steuern aus Konsolidierungsmaßnahmen nach § 306; Belastung, Entlastung und Saldo werden aus Wertansätzen und Steuersatz gerechnet, der Abbau der Differenz ist Beleg." "306-gross-not-matching" "Unverrechnet ausgewiesen, aber die Beträge entsprechen dem Saldo." (in_306_gross_not_matching.findings306) in_306_gross_not_matching.atTime.tick?
def in_306_net_amount_wrong : Deferred := ({ ex306 with recPassive := 150 } : Deferred)
def case_306_net_amount_wrong : PackageCase := mkCase "Geprüft sind die latenten Steuern aus Konsolidierungsmaßnahmen nach § 306; Belastung, Entlastung und Saldo werden aus Wertansätzen und Steuersatz gerechnet, der Abbau der Differenz ist Beleg." "306-net-amount-wrong" "Die passiven latenten Steuern entsprechen nicht dem Saldo." (in_306_net_amount_wrong.findings306) in_306_net_amount_wrong.atTime.tick?
def in_306_net_not_offset_although_netted : Deferred := ({ ex306 with recPassive := 150, recActive := 60 } : Deferred)
def case_306_net_not_offset_although_netted : PackageCase := mkCase "Geprüft sind die latenten Steuern aus Konsolidierungsmaßnahmen nach § 306; Belastung, Entlastung und Saldo werden aus Wertansätzen und Steuersatz gerechnet, der Abbau der Differenz ist Beleg." "306-net-not-offset-although-netted" "Belastung und Entlastung sind unverrechnet angesetzt, ohne dass dies erklärt ist." (in_306_net_not_offset_although_netted.findings306) in_306_net_not_offset_although_netted.atTime.tick?
def in_306_temporary_difference_does_not_reverse : Deferred := ({ ex306 with diffs := [tdA, { tdB with reverses := .no }, tdC, tdD], recPassive := 0, recActive := 60 } : Deferred)
def case_306_temporary_difference_does_not_reverse : PackageCase := mkCase "Geprüft sind die latenten Steuern aus Konsolidierungsmaßnahmen nach § 306; Belastung, Entlastung und Saldo werden aus Wertansätzen und Steuersatz gerechnet, der Abbau der Differenz ist Beleg." "306-temporary-difference-does-not-reverse" "Die Differenz des Grundstücks baut sich nicht ab; nur die Entlastung von 60 ist angesetzt." (in_306_temporary_difference_does_not_reverse.findings306) in_306_temporary_difference_does_not_reverse.atTime.tick?
def in_306_reversal_unknown : Deferred := ({ ex306 with diffs := [tdA, { tdB with reverses := .unknown }, tdC, tdD] } : Deferred)
def case_306_reversal_unknown : PackageCase := mkCase "Geprüft sind die latenten Steuern aus Konsolidierungsmaßnahmen nach § 306; Belastung, Entlastung und Saldo werden aus Wertansätzen und Steuersatz gerechnet, der Abbau der Differenz ist Beleg." "306-reversal-unknown" "Ob sich die Differenz des Grundstücks abbaut, ist nicht festgestellt." (in_306_reversal_unknown.findings306) in_306_reversal_unknown.atTime.tick?
def in_306_initial_difference_recognised : Deferred := ({ ex306 with diffs := [tdA, tdB, { tdC with recognised := true }, tdD] } : Deferred)
def case_306_initial_difference_recognised : PackageCase := mkCase "Geprüft sind die latenten Steuern aus Konsolidierungsmaßnahmen nach § 306; Belastung, Entlastung und Saldo werden aus Wertansätzen und Steuersatz gerechnet, der Abbau der Differenz ist Beleg." "306-initial-difference-recognised" "Auf die Differenz aus dem erstmaligen Ansatz des Unterschiedsbetrags ist eine latente Steuer angesetzt." (in_306_initial_difference_recognised.findings306) in_306_initial_difference_recognised.atTime.tick?
def in_306_no_initial_difference : Deferred := ({ ex306 with diffs := [tdA, tdB, tdD] } : Deferred)
def case_306_no_initial_difference : PackageCase := mkCase "Geprüft sind die latenten Steuern aus Konsolidierungsmaßnahmen nach § 306; Belastung, Entlastung und Saldo werden aus Wertansätzen und Steuersatz gerechnet, der Abbau der Differenz ist Beleg." "306-no-initial-difference" "Es bestehen keine Differenzen aus dem erstmaligen Ansatz des Unterschiedsbetrags." (in_306_no_initial_difference.findings306) in_306_no_initial_difference.atTime.tick?
def in_306_outside_basis_recognised : Deferred := ({ ex306 with diffs := [tdA, tdB, tdC, { tdD with recognised := true }] } : Deferred)
def case_306_outside_basis_recognised : PackageCase := mkCase "Geprüft sind die latenten Steuern aus Konsolidierungsmaßnahmen nach § 306; Belastung, Entlastung und Saldo werden aus Wertansätzen und Steuersatz gerechnet, der Abbau der Differenz ist Beleg." "306-outside-basis-recognised" "Auf die Differenz bei der Beteiligung ist eine latente Steuer angesetzt." (in_306_outside_basis_recognised.findings306) in_306_outside_basis_recognised.atTime.tick?
def in_306_paragraph_274_not_applied : Deferred := ({ ex306 with per274 := .no } : Deferred)
def case_306_paragraph_274_not_applied : PackageCase := mkCase "Geprüft sind die latenten Steuern aus Konsolidierungsmaßnahmen nach § 306; Belastung, Entlastung und Saldo werden aus Wertansätzen und Steuersatz gerechnet, der Abbau der Differenz ist Beleg." "306-paragraph-274-not-applied" "§ 274 Absatz 2 und 3 ist nicht entsprechend angewandt." (in_306_paragraph_274_not_applied.findings306) in_306_paragraph_274_not_applied.atTime.tick?
def in_306_paragraph_274_unknown : Deferred := ({ ex306 with per274 := .unknown } : Deferred)
def case_306_paragraph_274_unknown : PackageCase := mkCase "Geprüft sind die latenten Steuern aus Konsolidierungsmaßnahmen nach § 306; Belastung, Entlastung und Saldo werden aus Wertansätzen und Steuersatz gerechnet, der Abbau der Differenz ist Beleg." "306-paragraph-274-unknown" "Ob § 274 entsprechend angewandt ist, ist nicht festgestellt." (in_306_paragraph_274_unknown.findings306) in_306_paragraph_274_unknown.atTime.tick?
def in_306_items_combined : Deferred := ({ ex306 with combined := true } : Deferred)
def case_306_items_combined : PackageCase := mkCase "Geprüft sind die latenten Steuern aus Konsolidierungsmaßnahmen nach § 306; Belastung, Entlastung und Saldo werden aus Wertansätzen und Steuersatz gerechnet, der Abbau der Differenz ist Beleg." "306-items-combined" "Die Posten sind mit den Posten nach § 274 zusammengefasst." (in_306_items_combined.findings306) in_306_items_combined.atTime.tick?
def in_306_no_items_of_paragraph_274 : Deferred := ({ ex306 with items274 := .no, combined := true } : Deferred)
def case_306_no_items_of_paragraph_274 : PackageCase := mkCase "Geprüft sind die latenten Steuern aus Konsolidierungsmaßnahmen nach § 306; Belastung, Entlastung und Saldo werden aus Wertansätzen und Steuersatz gerechnet, der Abbau der Differenz ist Beleg." "306-no-items-of-paragraph-274" "Es bestehen keine Posten nach § 274, die sich zusammenfassen ließen." (in_306_no_items_of_paragraph_274.findings306) in_306_no_items_of_paragraph_274.atTime.tick?
def in_306_other_version : Deferred := ({ ex306 with pinnedVersionApplies := .no } : Deferred)
def case_306_other_version : PackageCase := mkCase "Geprüft sind die latenten Steuern aus Konsolidierungsmaßnahmen nach § 306; Belastung, Entlastung und Saldo werden aus Wertansätzen und Steuersatz gerechnet, der Abbau der Differenz ist Beleg." "306-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_306_other_version.findings306) in_306_other_version.atTime.tick?

def in_307_full : Minority := ex307
def case_307_full : PackageCase := mkCase "Geprüft ist der Ausweis nicht beherrschender Anteile nach § 307; die Anteile an Eigenkapital und Ergebnis werden gerechnet." "307-full" "Anteile anderer Gesellschafter von 20 vom Hundert sind in der Bilanz und in der Gewinn- und Verlustrechnung gesondert ausgewiesen." (in_307_full.findings307) in_307_full.atTime.tick?
def in_307_wholly_owned : Minority := ({ ex307 with parentPercent := 100, shownEquity := 0, shownResult := 0 } : Minority)
def case_307_wholly_owned : PackageCase := mkCase "Geprüft ist der Ausweis nicht beherrschender Anteile nach § 307; die Anteile an Eigenkapital und Ergebnis werden gerechnet." "307-wholly-owned" "Das Mutterunternehmen hält alle Anteile." (in_307_wholly_owned.findings307) in_307_wholly_owned.atTime.tick?
def in_307_equity_share_wrong : Minority := ({ ex307 with shownEquity := 200 } : Minority)
def case_307_equity_share_wrong : PackageCase := mkCase "Geprüft ist der Ausweis nicht beherrschender Anteile nach § 307; die Anteile an Eigenkapital und Ergebnis werden gerechnet." "307-equity-share-wrong" "Der Ausgleichsposten weicht vom Anteil am Eigenkapital ab." (in_307_equity_share_wrong.findings307) in_307_equity_share_wrong.atTime.tick?
def in_307_not_shown_within_equity : Minority := ({ ex307 with shownInEquity := false } : Minority)
def case_307_not_shown_within_equity : PackageCase := mkCase "Geprüft ist der Ausweis nicht beherrschender Anteile nach § 307; die Anteile an Eigenkapital und Ergebnis werden gerechnet." "307-not-shown-within-equity" "Der Posten steht nicht innerhalb des Eigenkapitals." (in_307_not_shown_within_equity.findings307) in_307_not_shown_within_equity.atTime.tick?
def in_307_result_share_wrong : Minority := ({ ex307 with shownResult := 25 } : Minority)
def case_307_result_share_wrong : PackageCase := mkCase "Geprüft ist der Ausweis nicht beherrschender Anteile nach § 307; die Anteile an Eigenkapital und Ergebnis werden gerechnet." "307-result-share-wrong" "Der ausgewiesene Gewinnanteil weicht vom Anteil am Jahresergebnis ab." (in_307_result_share_wrong.findings307) in_307_result_share_wrong.atTime.tick?
def in_307_loss_share : Minority := ({ ex307 with result := -50, shownResult := -10 } : Minority)
def case_307_loss_share : PackageCase := mkCase "Geprüft ist der Ausweis nicht beherrschender Anteile nach § 307; die Anteile an Eigenkapital und Ergebnis werden gerechnet." "307-loss-share" "Das Jahresergebnis ist ein Verlust; der Verlustanteil ist ausgewiesen." (in_307_loss_share.findings307) in_307_loss_share.atTime.tick?
def in_307_not_shown_after_the_result : Minority := ({ ex307 with shownAfterResult := false } : Minority)
def case_307_not_shown_after_the_result : PackageCase := mkCase "Geprüft ist der Ausweis nicht beherrschender Anteile nach § 307; die Anteile an Eigenkapital und Ergebnis werden gerechnet." "307-not-shown-after-the-result" "Der Posten steht nicht nach dem Jahresüberschuss." (in_307_not_shown_after_the_result.findings307) in_307_not_shown_after_the_result.atTime.tick?
def in_307_other_version : Minority := ({ ex307 with pinnedVersionApplies := .no } : Minority)
def case_307_other_version : PackageCase := mkCase "Geprüft ist der Ausweis nicht beherrschender Anteile nach § 307; die Anteile an Eigenkapital und Ergebnis werden gerechnet." "307-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_307_other_version.findings307) in_307_other_version.atTime.tick?

def in_308_full : Uniform := ex308
def case_308_full : PackageCase := mkCase "Geprüft ist die einheitliche Bewertung nach § 308; Wertansätze sind Eingaben, Wahlrecht, Branchenausnahme, untergeordnete Bedeutung und Ausnahmefall sind Belege." "308-full" "Abweichend bewertete Vorräte sind nach den Konzernmethoden neu bewertet übernommen." (in_308_full.findings308) in_308_full.atTime.tick?
def in_308_item_not_revalued : Uniform := ({ ex308 with items := [{ assetA with taken := 100, revalued := false }, assetB] } : Uniform)
def case_308_item_not_revalued : PackageCase := mkCase "Geprüft ist die einheitliche Bewertung nach § 308; Wertansätze sind Eingaben, Wahlrecht, Branchenausnahme, untergeordnete Bedeutung und Ausnahmefall sind Belege." "308-item-not-revalued" "Die Vorräte sind nicht neu bewertet übernommen." (in_308_item_not_revalued.findings308) in_308_item_not_revalued.atTime.tick?
def in_308_option_not_permitted : Uniform := ({ ex308 with optionPermitted := .no } : Uniform)
def case_308_option_not_permitted : PackageCase := mkCase "Geprüft ist die einheitliche Bewertung nach § 308; Wertansätze sind Eingaben, Wahlrecht, Branchenausnahme, untergeordnete Bedeutung und Ausnahmefall sind Belege." "308-option-not-permitted" "Das Bewertungswahlrecht besteht nach dem Recht des Mutterunternehmens nicht." (in_308_option_not_permitted.findings308) in_308_option_not_permitted.atTime.tick?
def in_308_option_unknown : Uniform := ({ ex308 with optionPermitted := .unknown } : Uniform)
def case_308_option_unknown : PackageCase := mkCase "Geprüft ist die einheitliche Bewertung nach § 308; Wertansätze sind Eingaben, Wahlrecht, Branchenausnahme, untergeordnete Bedeutung und Ausnahmefall sind Belege." "308-option-unknown" "Ob das Wahlrecht besteht, ist nicht festgestellt." (in_308_option_unknown.findings308) in_308_option_unknown.atTime.tick?
def in_308_departure_stated_and_reasoned : Uniform := ({ ex308 with deviates := true, deviationStated := true, deviationReasoned := true } : Uniform)
def case_308_departure_stated_and_reasoned : PackageCase := mkCase "Geprüft ist die einheitliche Bewertung nach § 308; Wertansätze sind Eingaben, Wahlrecht, Branchenausnahme, untergeordnete Bedeutung und Ausnahmefall sind Belege." "308-departure-stated-and-reasoned" "Von den Methoden des Mutterunternehmens wird abgewichen; Angabe und Begründung liegen vor." (in_308_departure_stated_and_reasoned.findings308) in_308_departure_stated_and_reasoned.atTime.tick?
def in_308_departure_not_reasoned : Uniform := ({ ex308 with deviates := true, deviationStated := true, deviationReasoned := false } : Uniform)
def case_308_departure_not_reasoned : PackageCase := mkCase "Geprüft ist die einheitliche Bewertung nach § 308; Wertansätze sind Eingaben, Wahlrecht, Branchenausnahme, untergeordnete Bedeutung und Ausnahmefall sind Belege." "308-departure-not-reasoned" "Die Abweichung ist angegeben, aber nicht begründet." (in_308_departure_not_reasoned.findings308) in_308_departure_not_reasoned.atTime.tick?
def in_308_sector_value_kept_with_note : Uniform := ({ ex308 with items := [{ assetA with taken := 100, departure := .sector }, assetB], sectorBasis := .yes, annexHint := true } : Uniform)
def case_308_sector_value_kept_with_note : PackageCase := mkCase "Geprüft ist die einheitliche Bewertung nach § 308; Wertansätze sind Eingaben, Wahlrecht, Branchenausnahme, untergeordnete Bedeutung und Ausnahmefall sind Belege." "308-sector-value-kept-with-note" "Ein branchenbedingter Wertansatz ist beibehalten und im Konzernanhang angegeben." (in_308_sector_value_kept_with_note.findings308) in_308_sector_value_kept_with_note.atTime.tick?
def in_308_sector_value_kept_without_note : Uniform := ({ ex308 with items := [{ assetA with taken := 100, departure := .sector }, assetB], sectorBasis := .yes, annexHint := false } : Uniform)
def case_308_sector_value_kept_without_note : PackageCase := mkCase "Geprüft ist die einheitliche Bewertung nach § 308; Wertansätze sind Eingaben, Wahlrecht, Branchenausnahme, untergeordnete Bedeutung und Ausnahmefall sind Belege." "308-sector-value-kept-without-note" "Ein branchenbedingter Wertansatz ist ohne Hinweis im Konzernanhang beibehalten." (in_308_sector_value_kept_without_note.findings308) in_308_sector_value_kept_without_note.atTime.tick?
def in_308_sector_basis_unknown : Uniform := ({ ex308 with items := [{ assetA with taken := 100, departure := .sector }, assetB], sectorBasis := .unknown, annexHint := true } : Uniform)
def case_308_sector_basis_unknown : PackageCase := mkCase "Geprüft ist die einheitliche Bewertung nach § 308; Wertansätze sind Eingaben, Wahlrecht, Branchenausnahme, untergeordnete Bedeutung und Ausnahmefall sind Belege." "308-sector-basis-unknown" "Ob der Wertansatz auf Branchenvorschriften beruht, ist nicht festgestellt." (in_308_sector_basis_unknown.findings308) in_308_sector_basis_unknown.atTime.tick?
def in_308_minor_importance : Uniform := ({ ex308 with items := [{ assetA with taken := 100, departure := .immaterial }, assetB], immaterial := .yes } : Uniform)
def case_308_minor_importance : PackageCase := mkCase "Geprüft ist die einheitliche Bewertung nach § 308; Wertansätze sind Eingaben, Wahlrecht, Branchenausnahme, untergeordnete Bedeutung und Ausnahmefall sind Belege." "308-minor-importance" "Die Neubewertung unterbleibt, weil ihre Auswirkungen nur von untergeordneter Bedeutung sind." (in_308_minor_importance.findings308) in_308_minor_importance.atTime.tick?
def in_308_minor_importance_unknown : Uniform := ({ ex308 with items := [{ assetA with taken := 100, departure := .immaterial }, assetB], immaterial := .unknown } : Uniform)
def case_308_minor_importance_unknown : PackageCase := mkCase "Geprüft ist die einheitliche Bewertung nach § 308; Wertansätze sind Eingaben, Wahlrecht, Branchenausnahme, untergeordnete Bedeutung und Ausnahmefall sind Belege." "308-minor-importance-unknown" "Ob die Auswirkungen nur von untergeordneter Bedeutung sind, ist nicht festgestellt." (in_308_minor_importance_unknown.findings308) in_308_minor_importance_unknown.atTime.tick?
def in_308_exceptional_departure_reasoned : Uniform := ({ ex308 with items := [{ assetA with taken := 100, departure := .exceptional }, assetB], exceptional := .yes, exceptionStated := true, exceptionReasoned := true } : Uniform)
def case_308_exceptional_departure_reasoned : PackageCase := mkCase "Geprüft ist die einheitliche Bewertung nach § 308; Wertansätze sind Eingaben, Wahlrecht, Branchenausnahme, untergeordnete Bedeutung und Ausnahmefall sind Belege." "308-exceptional-departure-reasoned" "Ein Ausnahmefall rechtfertigt die Abweichung; sie ist angegeben und begründet." (in_308_exceptional_departure_reasoned.findings308) in_308_exceptional_departure_reasoned.atTime.tick?
def in_308_exceptional_departure_not_stated : Uniform := ({ ex308 with items := [{ assetA with taken := 100, departure := .exceptional }, assetB], exceptional := .yes, exceptionStated := false, exceptionReasoned := true } : Uniform)
def case_308_exceptional_departure_not_stated : PackageCase := mkCase "Geprüft ist die einheitliche Bewertung nach § 308; Wertansätze sind Eingaben, Wahlrecht, Branchenausnahme, untergeordnete Bedeutung und Ausnahmefall sind Belege." "308-exceptional-departure-not-stated" "Der Ausnahmefall ist im Konzernanhang nicht angegeben." (in_308_exceptional_departure_not_stated.findings308) in_308_exceptional_departure_not_stated.atTime.tick?
def in_308_all_values_alike : Uniform := ({ ex308 with items := [assetB] } : Uniform)
def case_308_all_values_alike : PackageCase := mkCase "Geprüft ist die einheitliche Bewertung nach § 308; Wertansätze sind Eingaben, Wahlrecht, Branchenausnahme, untergeordnete Bedeutung und Ausnahmefall sind Belege." "308-all-values-alike" "Alle Posten sind schon nach den Konzernmethoden bewertet." (in_308_all_values_alike.findings308) in_308_all_values_alike.atTime.tick?
def in_308_other_version : Uniform := ({ ex308 with pinnedVersionApplies := .no } : Uniform)
def case_308_other_version : PackageCase := mkCase "Geprüft ist die einheitliche Bewertung nach § 308; Wertansätze sind Eingaben, Wahlrecht, Branchenausnahme, untergeordnete Bedeutung und Ausnahmefall sind Belege." "308-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_308_other_version.findings308) in_308_other_version.atTime.tick?

def in_308a_full : Currency := ex308a
def case_308a_full : PackageCase := mkCase "Geprüft ist die Währungsumrechnung nach § 308a; die Umrechnung mit Stichtags-, historischem und Durchschnittskurs, die Umrechnungsdifferenz und die Auflösung beim Ausscheiden werden gerechnet." "308a-full" "Bilanzposten sind zum Stichtagskurs, das Eigenkapital zum historischen Kurs und das Jahresergebnis zum Durchschnittskurs umgerechnet; die Differenz beträgt 550." (in_308a_full.findings308a) in_308a_full.atTime.tick?
def in_308a_equity_at_the_closing_rate : Currency := ({ ex308a with lines := [lnA, lnF, { lnE with euro := 4500 }, lnR], diffShown := 50 } : Currency)
def case_308a_equity_at_the_closing_rate : PackageCase := mkCase "Geprüft ist die Währungsumrechnung nach § 308a; die Umrechnung mit Stichtags-, historischem und Durchschnittskurs, die Umrechnungsdifferenz und die Auflösung beim Ausscheiden werden gerechnet." "308a-equity-at-the-closing-rate" "Das Eigenkapital ist zum Stichtagskurs umgerechnet." (in_308a_equity_at_the_closing_rate.findings308a) in_308a_equity_at_the_closing_rate.atTime.tick?
def in_308a_asset_at_the_historical_rate : Currency := ({ ex308a with lines := [{ lnA with euro := 8000 }, lnF, lnE, lnR], diffShown := -450 } : Currency)
def case_308a_asset_at_the_historical_rate : PackageCase := mkCase "Geprüft ist die Währungsumrechnung nach § 308a; die Umrechnung mit Stichtags-, historischem und Durchschnittskurs, die Umrechnungsdifferenz und die Auflösung beim Ausscheiden werden gerechnet." "308a-asset-at-the-historical-rate" "Ein Aktivposten ist zum historischen Kurs umgerechnet." (in_308a_asset_at_the_historical_rate.findings308a) in_308a_asset_at_the_historical_rate.atTime.tick?
def in_308a_result_at_the_closing_rate : Currency := ({ ex308a with lines := [lnA, lnF, lnE, { lnR with euro := 900 }], diffShown := 500 } : Currency)
def case_308a_result_at_the_closing_rate : PackageCase := mkCase "Geprüft ist die Währungsumrechnung nach § 308a; die Umrechnung mit Stichtags-, historischem und Durchschnittskurs, die Umrechnungsdifferenz und die Auflösung beim Ausscheiden werden gerechnet." "308a-result-at-the-closing-rate" "Das Jahresergebnis ist zum Stichtagskurs umgerechnet." (in_308a_result_at_the_closing_rate.findings308a) in_308a_result_at_the_closing_rate.atTime.tick?
def in_308a_difference_wrong : Currency := ({ ex308a with diffShown := 500 } : Currency)
def case_308a_difference_wrong : PackageCase := mkCase "Geprüft ist die Währungsumrechnung nach § 308a; die Umrechnung mit Stichtags-, historischem und Durchschnittskurs, die Umrechnungsdifferenz und die Auflösung beim Ausscheiden werden gerechnet." "308a-difference-wrong" "Die ausgewiesene Umrechnungsdifferenz weicht von der gerechneten ab." (in_308a_difference_wrong.findings308a) in_308a_difference_wrong.atTime.tick?
def in_308a_difference_not_in_equity : Currency := ({ ex308a with diffInEquity := false } : Currency)
def case_308a_difference_not_in_equity : PackageCase := mkCase "Geprüft ist die Währungsumrechnung nach § 308a; die Umrechnung mit Stichtags-, historischem und Durchschnittskurs, die Umrechnungsdifferenz und die Auflösung beim Ausscheiden werden gerechnet." "308a-difference-not-in-equity" "Die Umrechnungsdifferenz steht nicht im Konzerneigenkapital." (in_308a_difference_not_in_equity.findings308a) in_308a_difference_not_in_equity.atTime.tick?
def in_308a_partial_disposal : Currency := ({ ex308a with disposalPercent := 40, released := 220, releasedThroughProfit := true } : Currency)
def case_308a_partial_disposal : PackageCase := mkCase "Geprüft ist die Währungsumrechnung nach § 308a; die Umrechnung mit Stichtags-, historischem und Durchschnittskurs, die Umrechnungsdifferenz und die Auflösung beim Ausscheiden werden gerechnet." "308a-partial-disposal" "Das Tochterunternehmen scheidet zu 40 vom Hundert aus; 220 sind erfolgswirksam aufgelöst." (in_308a_partial_disposal.findings308a) in_308a_partial_disposal.atTime.tick?
def in_308a_complete_disposal : Currency := ({ ex308a with disposalPercent := 100, released := 550, releasedThroughProfit := true } : Currency)
def case_308a_complete_disposal : PackageCase := mkCase "Geprüft ist die Währungsumrechnung nach § 308a; die Umrechnung mit Stichtags-, historischem und Durchschnittskurs, die Umrechnungsdifferenz und die Auflösung beim Ausscheiden werden gerechnet." "308a-complete-disposal" "Das Tochterunternehmen scheidet vollständig aus; 550 sind erfolgswirksam aufgelöst." (in_308a_complete_disposal.findings308a) in_308a_complete_disposal.atTime.tick?
def in_308a_release_not_through_profit : Currency := ({ ex308a with disposalPercent := 40, released := 220, releasedThroughProfit := false } : Currency)
def case_308a_release_not_through_profit : PackageCase := mkCase "Geprüft ist die Währungsumrechnung nach § 308a; die Umrechnung mit Stichtags-, historischem und Durchschnittskurs, die Umrechnungsdifferenz und die Auflösung beim Ausscheiden werden gerechnet." "308a-release-not-through-profit" "Die Auflösung erfolgt nicht erfolgswirksam." (in_308a_release_not_through_profit.findings308a) in_308a_release_not_through_profit.atTime.tick?
def in_308a_release_too_low : Currency := ({ ex308a with disposalPercent := 40, released := 200, releasedThroughProfit := true } : Currency)
def case_308a_release_too_low : PackageCase := mkCase "Geprüft ist die Währungsumrechnung nach § 308a; die Umrechnung mit Stichtags-, historischem und Durchschnittskurs, die Umrechnungsdifferenz und die Auflösung beim Ausscheiden werden gerechnet." "308a-release-too-low" "Aufgelöst ist weniger als der entsprechende Anteil." (in_308a_release_too_low.findings308a) in_308a_release_too_low.atTime.tick?
def in_308a_other_version : Currency := ({ ex308a with pinnedVersionApplies := .no } : Currency)
def case_308a_other_version : PackageCase := mkCase "Geprüft ist die Währungsumrechnung nach § 308a; die Umrechnung mit Stichtags-, historischem und Durchschnittskurs, die Umrechnungsdifferenz und die Auflösung beim Ausscheiden werden gerechnet." "308a-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_308a_other_version.findings308a) in_308a_other_version.atTime.tick?

def in_309_full : Diff := ex309
def case_309_full : PackageCase := mkCase "Geprüft ist die Behandlung des Unterschiedsbetrags nach § 309; die planmäßige Abschreibung wird gerechnet, die Übereinstimmung der Auflösung mit den Grundsätzen ist Beleg." "309-full" "Der Geschäftswert von 280 ist über fünf Jahre mit 56 abgeschrieben; vom passiven Unterschiedsbetrag sind 40 aufgelöst." (in_309_full.findings309) in_309_full.atTime.tick?
def in_309_useful_life_not_estimable : Diff := ({ ex309 with life := none, amortisation := 28 } : Diff)
def case_309_useful_life_not_estimable : PackageCase := mkCase "Geprüft ist die Behandlung des Unterschiedsbetrags nach § 309; die planmäßige Abschreibung wird gerechnet, die Übereinstimmung der Auflösung mit den Grundsätzen ist Beleg." "309-useful-life-not-estimable" "Die Nutzungsdauer ist nicht verlässlich zu schätzen; abgeschrieben ist über zehn Jahre." (in_309_useful_life_not_estimable.findings309) in_309_useful_life_not_estimable.atTime.tick?
def in_309_ten_years_not_applied : Diff := ({ ex309 with life := none, amortisation := 56 } : Diff)
def case_309_ten_years_not_applied : PackageCase := mkCase "Geprüft ist die Behandlung des Unterschiedsbetrags nach § 309; die planmäßige Abschreibung wird gerechnet, die Übereinstimmung der Auflösung mit den Grundsätzen ist Beleg." "309-ten-years-not-applied" "Die Nutzungsdauer ist nicht verlässlich zu schätzen; es ist über fünf Jahre abgeschrieben." (in_309_ten_years_not_applied.findings309) in_309_ten_years_not_applied.atTime.tick?
def in_309_zero_useful_life : Diff := ({ ex309 with life := some 0, amortisation := 0 } : Diff)
def case_309_zero_useful_life : PackageCase := mkCase "Geprüft ist die Behandlung des Unterschiedsbetrags nach § 309; die planmäßige Abschreibung wird gerechnet, die Übereinstimmung der Auflösung mit den Grundsätzen ist Beleg." "309-zero-useful-life" "Eine Nutzungsdauer von null Jahren ist angesetzt." (in_309_zero_useful_life.findings309) in_309_zero_useful_life.atTime.tick?
def in_309_amortisation_wrong : Diff := ({ ex309 with amortisation := 60 } : Diff)
def case_309_amortisation_wrong : PackageCase := mkCase "Geprüft ist die Behandlung des Unterschiedsbetrags nach § 309; die planmäßige Abschreibung wird gerechnet, die Übereinstimmung der Auflösung mit den Grundsätzen ist Beleg." "309-amortisation-wrong" "Die Abschreibung weicht vom Planwert ab." (in_309_amortisation_wrong.findings309) in_309_amortisation_wrong.atTime.tick?
def in_309_no_goodwill : Diff := ({ ex309 with goodwill := 0, amortisation := 0 } : Diff)
def case_309_no_goodwill : PackageCase := mkCase "Geprüft ist die Behandlung des Unterschiedsbetrags nach § 309; die planmäßige Abschreibung wird gerechnet, die Übereinstimmung der Auflösung mit den Grundsätzen ist Beleg." "309-no-goodwill" "Es besteht kein Geschäfts- oder Firmenwert." (in_309_no_goodwill.findings309) in_309_no_goodwill.atTime.tick?
def in_309_release_not_in_line_with_the_principles : Diff := ({ ex309 with conforms := .no } : Diff)
def case_309_release_not_in_line_with_the_principles : PackageCase := mkCase "Geprüft ist die Behandlung des Unterschiedsbetrags nach § 309; die planmäßige Abschreibung wird gerechnet, die Übereinstimmung der Auflösung mit den Grundsätzen ist Beleg." "309-release-not-in-line-with-the-principles" "Die Auflösung entspricht nicht den Grundsätzen der §§ 297 und 298." (in_309_release_not_in_line_with_the_principles.findings309) in_309_release_not_in_line_with_the_principles.atTime.tick?
def in_309_release_unknown : Diff := ({ ex309 with conforms := .unknown } : Diff)
def case_309_release_unknown : PackageCase := mkCase "Geprüft ist die Behandlung des Unterschiedsbetrags nach § 309; die planmäßige Abschreibung wird gerechnet, die Übereinstimmung der Auflösung mit den Grundsätzen ist Beleg." "309-release-unknown" "Ob die Auflösung den Grundsätzen entspricht, ist nicht festgestellt." (in_309_release_unknown.findings309) in_309_release_unknown.atTime.tick?
def in_309_release_exceeds_the_difference : Diff := ({ ex309 with released := 130 } : Diff)
def case_309_release_exceeds_the_difference : PackageCase := mkCase "Geprüft ist die Behandlung des Unterschiedsbetrags nach § 309; die planmäßige Abschreibung wird gerechnet, die Übereinstimmung der Auflösung mit den Grundsätzen ist Beleg." "309-release-exceeds-the-difference" "Aufgelöst ist mehr als der passive Unterschiedsbetrag." (in_309_release_exceeds_the_difference.findings309) in_309_release_exceeds_the_difference.atTime.tick?
def in_309_release_not_through_profit : Diff := ({ ex309 with throughProfit := false } : Diff)
def case_309_release_not_through_profit : PackageCase := mkCase "Geprüft ist die Behandlung des Unterschiedsbetrags nach § 309; die planmäßige Abschreibung wird gerechnet, die Übereinstimmung der Auflösung mit den Grundsätzen ist Beleg." "309-release-not-through-profit" "Die Auflösung ist nicht ergebniswirksam." (in_309_release_not_through_profit.findings309) in_309_release_not_through_profit.atTime.tick?
def in_309_release_in_full : Diff := ({ ex309 with released := 120 } : Diff)
def case_309_release_in_full : PackageCase := mkCase "Geprüft ist die Behandlung des Unterschiedsbetrags nach § 309; die planmäßige Abschreibung wird gerechnet, die Übereinstimmung der Auflösung mit den Grundsätzen ist Beleg." "309-release-in-full" "Der passive Unterschiedsbetrag ist vollständig aufgelöst." (in_309_release_in_full.findings309) in_309_release_in_full.atTime.tick?
def in_309_no_negative_difference : Diff := ({ ex309 with negativeDiff := 0, released := 0 } : Diff)
def case_309_no_negative_difference : PackageCase := mkCase "Geprüft ist die Behandlung des Unterschiedsbetrags nach § 309; die planmäßige Abschreibung wird gerechnet, die Übereinstimmung der Auflösung mit den Grundsätzen ist Beleg." "309-no-negative-difference" "Es besteht kein passiver Unterschiedsbetrag." (in_309_no_negative_difference.findings309) in_309_no_negative_difference.atTime.tick?
def in_309_other_version : Diff := ({ ex309 with pinnedVersionApplies := .no } : Diff)
def case_309_other_version : PackageCase := mkCase "Geprüft ist die Behandlung des Unterschiedsbetrags nach § 309; die planmäßige Abschreibung wird gerechnet, die Übereinstimmung der Auflösung mit den Grundsätzen ist Beleg." "309-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_309_other_version.findings309) in_309_other_version.atTime.tick?

def in_310_full : Joint := ex310
def case_310_full : PackageCase := mkCase "Geprüft ist die anteilmäßige Konsolidierung nach § 310; der einbezogene Anteil wird gerechnet, das gemeinsame Führen ist Beleg." "310-full" "Ein gemeinsam geführtes Unternehmen ist zu 50 vom Hundert einbezogen; die genannten Vorschriften sind angewandt." (in_310_full.findings310) in_310_full.atTime.tick?
def in_310_not_jointly_run : Joint := ({ ex310 with joint := .no } : Joint)
def case_310_not_jointly_run : PackageCase := mkCase "Geprüft ist die anteilmäßige Konsolidierung nach § 310; der einbezogene Anteil wird gerechnet, das gemeinsame Führen ist Beleg." "310-not-jointly-run" "Das Unternehmen wird nicht gemeinsam geführt." (in_310_not_jointly_run.findings310) in_310_not_jointly_run.atTime.tick?
def in_310_jointly_run_unknown : Joint := ({ ex310 with joint := .unknown } : Joint)
def case_310_jointly_run_unknown : PackageCase := mkCase "Geprüft ist die anteilmäßige Konsolidierung nach § 310; der einbezogene Anteil wird gerechnet, das gemeinsame Führen ist Beleg." "310-jointly-run-unknown" "Ob das Unternehmen gemeinsam geführt wird, ist nicht festgestellt." (in_310_jointly_run_unknown.findings310) in_310_jointly_run_unknown.atTime.tick?
def in_310_no_outside_partner : Joint := ({ ex310 with partners := 0 } : Joint)
def case_310_no_outside_partner : PackageCase := mkCase "Geprüft ist die anteilmäßige Konsolidierung nach § 310; der einbezogene Anteil wird gerechnet, das gemeinsame Führen ist Beleg." "310-no-outside-partner" "Es gibt keinen nicht einbezogenen Mitgesellschafter." (in_310_no_outside_partner.findings310) in_310_no_outside_partner.atTime.tick?
def in_310_share_wrong : Joint := ({ ex310 with includedAssets := 2000 } : Joint)
def case_310_share_wrong : PackageCase := mkCase "Geprüft ist die anteilmäßige Konsolidierung nach § 310; der einbezogene Anteil wird gerechnet, das gemeinsame Führen ist Beleg." "310-share-wrong" "Einbezogen sind die Posten voll statt nach dem Kapitalanteil." (in_310_share_wrong.findings310) in_310_share_wrong.atTime.tick?
def in_310_not_included : Joint := ({ ex310 with included := false, includedAssets := 0, applied := [] } : Joint)
def case_310_not_included : PackageCase := mkCase "Geprüft ist die anteilmäßige Konsolidierung nach § 310; der einbezogene Anteil wird gerechnet, das gemeinsame Führen ist Beleg." "310-not-included" "Das Unternehmen wird nicht anteilmäßig einbezogen." (in_310_not_included.findings310) in_310_not_included.atTime.tick?
def in_310_rule_missing : Joint := ({ ex310 with applied := requiredRefs.filter (· != "309") } : Joint)
def case_310_rule_missing : PackageCase := mkCase "Geprüft ist die anteilmäßige Konsolidierung nach § 310; der einbezogene Anteil wird gerechnet, das gemeinsame Führen ist Beleg." "310-rule-missing" "§ 309 ist auf die anteilmäßige Konsolidierung nicht angewandt." (in_310_rule_missing.findings310) in_310_rule_missing.atTime.tick?
def in_310_paragraph_308a_missing : Joint := ({ ex310 with applied := requiredRefs.filter (· != "308a") } : Joint)
def case_310_paragraph_308a_missing : PackageCase := mkCase "Geprüft ist die anteilmäßige Konsolidierung nach § 310; der einbezogene Anteil wird gerechnet, das gemeinsame Führen ist Beleg." "310-paragraph-308a-missing" "§ 308a ist nicht angewandt." (in_310_paragraph_308a_missing.findings310) in_310_paragraph_308a_missing.atTime.tick?
def in_310_additional_paragraph_307_listed : Joint := ({ ex310 with applied := requiredRefs ++ ["307"] } : Joint)
def case_310_additional_paragraph_307_listed : PackageCase := mkCase "Geprüft ist die anteilmäßige Konsolidierung nach § 310; der einbezogene Anteil wird gerechnet, das gemeinsame Führen ist Beleg." "310-additional-paragraph-307-listed" "Zusätzlich ist § 307 angewandt." (in_310_additional_paragraph_307_listed.findings310) in_310_additional_paragraph_307_listed.atTime.tick?
def in_310_other_version : Joint := ({ ex310 with pinnedVersionApplies := .no } : Joint)
def case_310_other_version : PackageCase := mkCase "Geprüft ist die anteilmäßige Konsolidierung nach § 310; der einbezogene Anteil wird gerechnet, das gemeinsame Führen ist Beleg." "310-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_310_other_version.findings310) in_310_other_version.atTime.tick?

def cases : List PackageCase := [
  case_301_full,
  case_301_offset_below_the_equity_share,
  case_301_equity_not_at_fair_value,
  case_301_provisions_unknown,
  case_301_deferred_taxes_not_measured_by_their_rule,
  case_301_date_of_inclusion_without_ground,
  case_301_provisional_values_adjusted_in_time,
  case_301_provisional_values_adjusted_one_day_late,
  case_301_provisional_values_not_adjusted,
  case_301_first_group_accounts,
  case_301_first_group_accounts_subsidiary_of_this_year,
  case_301_first_inclusion_after_a_waiver,
  case_301_exception_with_note,
  case_301_exception_not_reasoned,
  case_301_exception_unknown,
  case_301_negative_difference,
  case_301_goodwill_shown_too_low,
  case_301_no_difference,
  case_301_change_explained,
  case_301_change_not_explained,
  case_301_change_unknown,
  case_301_item_not_explained,
  case_301_parent_shares_without_nominal_value,
  case_301_parent_shares_deducted_wrongly,
  case_301_parent_shares_not_in_the_pre_column,
  case_301_no_parent_shares,
  case_301_other_version,
  case_303_full,
  case_303_provision_left_in,
  case_303_left_in_of_minor_importance,
  case_303_minor_importance_unknown,
  case_303_only_items_with_third_parties,
  case_303_accrual_eliminated,
  case_303_other_version,
  case_304_full,
  case_304_carried_at_the_supply_price,
  case_304_interim_profit_eliminated_in_part,
  case_304_interim_loss,
  case_304_kept_of_minor_importance,
  case_304_minor_importance_unknown,
  case_304_no_intragroup_supplies,
  case_304_other_version,
  case_305_full,
  case_305_revenue_set_off_without_capitalised_parts,
  case_305_expenses_not_set_off,
  case_305_capitalised_parts_exceed_the_revenue,
  case_305_other_income_set_off_in_full,
  case_305_left_out_of_minor_importance,
  case_305_minor_importance_unknown,
  case_305_no_intragroup_revenue,
  case_305_other_version,
  case_306_full,
  case_306_shown_gross,
  case_306_gross_not_matching,
  case_306_net_amount_wrong,
  case_306_net_not_offset_although_netted,
  case_306_temporary_difference_does_not_reverse,
  case_306_reversal_unknown,
  case_306_initial_difference_recognised,
  case_306_no_initial_difference,
  case_306_outside_basis_recognised,
  case_306_paragraph_274_not_applied,
  case_306_paragraph_274_unknown,
  case_306_items_combined,
  case_306_no_items_of_paragraph_274,
  case_306_other_version,
  case_307_full,
  case_307_wholly_owned,
  case_307_equity_share_wrong,
  case_307_not_shown_within_equity,
  case_307_result_share_wrong,
  case_307_loss_share,
  case_307_not_shown_after_the_result,
  case_307_other_version,
  case_308_full,
  case_308_item_not_revalued,
  case_308_option_not_permitted,
  case_308_option_unknown,
  case_308_departure_stated_and_reasoned,
  case_308_departure_not_reasoned,
  case_308_sector_value_kept_with_note,
  case_308_sector_value_kept_without_note,
  case_308_sector_basis_unknown,
  case_308_minor_importance,
  case_308_minor_importance_unknown,
  case_308_exceptional_departure_reasoned,
  case_308_exceptional_departure_not_stated,
  case_308_all_values_alike,
  case_308_other_version,
  case_308a_full,
  case_308a_equity_at_the_closing_rate,
  case_308a_asset_at_the_historical_rate,
  case_308a_result_at_the_closing_rate,
  case_308a_difference_wrong,
  case_308a_difference_not_in_equity,
  case_308a_partial_disposal,
  case_308a_complete_disposal,
  case_308a_release_not_through_profit,
  case_308a_release_too_low,
  case_308a_other_version,
  case_309_full,
  case_309_useful_life_not_estimable,
  case_309_ten_years_not_applied,
  case_309_zero_useful_life,
  case_309_amortisation_wrong,
  case_309_no_goodwill,
  case_309_release_not_in_line_with_the_principles,
  case_309_release_unknown,
  case_309_release_exceeds_the_difference,
  case_309_release_not_through_profit,
  case_309_release_in_full,
  case_309_no_negative_difference,
  case_309_other_version,
  case_310_full,
  case_310_not_jointly_run,
  case_310_jointly_run_unknown,
  case_310_no_outside_partner,
  case_310_share_wrong,
  case_310_not_included,
  case_310_rule_missing,
  case_310_paragraph_308a_missing,
  case_310_additional_paragraph_307_listed,
  case_310_other_version]

/-! #### Nachweise -/

theorem capital_consolidation_sets_off_the_equity_share_at_the_right_date_and_shows_the_difference :
    (in_301_full.rule_301_1_1.established &&
    in_301_full.rule_301_1_2.established &&
    in_301_full.rule_301_1_3.established &&
    in_301_full.rule_301_2_1.established &&
    in_301_full.rule_301_2_2.established false &&
    in_301_full.rule_301_2_3.established false &&
    in_301_full.rule_301_2_4.established false &&
    in_301_full.rule_301_2_5.established false &&
    in_301_full.rule_301_3_1.established &&
    in_301_full.rule_301_3_2.established &&
    in_301_full.rule_301_4_1.established &&
    in_301_offset_below_the_equity_share.rule_301_1_1.established false &&
    in_301_equity_not_at_fair_value.rule_301_1_2.established false &&
    !(in_301_provisions_unknown.rule_301_1_3.established) &&
    in_301_deferred_taxes_not_measured_by_their_rule.rule_301_1_3.established false &&
    in_301_date_of_inclusion_without_ground.rule_301_2_1.established false &&
    in_301_provisional_values_adjusted_in_time.rule_301_2_2.established &&
    in_301_provisional_values_adjusted_one_day_late.rule_301_2_2.established false &&
    in_301_provisional_values_not_adjusted.rule_301_2_2.established false &&
    in_301_first_group_accounts.rule_301_2_3.established &&
    in_301_first_group_accounts.rule_301_2_1.established false &&
    in_301_first_group_accounts_subsidiary_of_this_year.rule_301_2_3.established false &&
    in_301_first_group_accounts_subsidiary_of_this_year.rule_301_2_1.established &&
    in_301_first_inclusion_after_a_waiver.rule_301_2_4.established &&
    in_301_first_inclusion_after_a_waiver.rule_301_2_3.established false &&
    in_301_exception_with_note.rule_301_2_5.established &&
    in_301_exception_with_note.rule_301_2_3.established &&
    in_301_exception_with_note.rule_301_2_1.established &&
    in_301_exception_not_reasoned.rule_301_2_5.established false &&
    in_301_exception_not_reasoned.rule_301_2_3.established false &&
    !(in_301_exception_unknown.rule_301_2_5.established) &&
    in_301_negative_difference.rule_301_3_1.established &&
    in_301_goodwill_shown_too_low.rule_301_3_1.established false &&
    in_301_no_difference.rule_301_3_1.established &&
    in_301_no_difference.rule_301_3_2.established false &&
    in_301_change_explained.rule_301_3_2.established &&
    in_301_change_not_explained.rule_301_3_2.established false &&
    !(in_301_change_unknown.rule_301_3_2.established) &&
    in_301_item_not_explained.rule_301_3_2.established false &&
    in_301_parent_shares_without_nominal_value.rule_301_4_1.established &&
    in_301_parent_shares_deducted_wrongly.rule_301_4_1.established false &&
    in_301_parent_shares_not_in_the_pre_column.rule_301_4_1.established false &&
    in_301_no_parent_shares.rule_301_4_1.established false &&
    in_301_other_version.rule_301_1_1.established false) = true := by
  decide +kernel

theorem intragroup_items_are_left_out_unless_of_minor_importance :
    (in_303_full.rule_303_1_1.established &&
    in_303_full.rule_303_2_1.established false &&
    in_303_provision_left_in.rule_303_1_1.established false &&
    in_303_provision_left_in.rule_303_2_1.established false &&
    in_303_left_in_of_minor_importance.rule_303_1_1.established &&
    in_303_left_in_of_minor_importance.rule_303_2_1.established &&
    !(in_303_minor_importance_unknown.rule_303_1_1.established) &&
    in_303_only_items_with_third_parties.rule_303_1_1.established false &&
    in_303_accrual_eliminated.rule_303_1_1.established &&
    in_303_other_version.rule_303_1_1.established false) = true := by
  decide +kernel

theorem interim_results_are_eliminated_to_the_single_entity_value_unless_of_minor_importance :
    (in_304_full.rule_304_1_1.established &&
    in_304_full.rule_304_2_1.established false &&
    in_304_carried_at_the_supply_price.rule_304_1_1.established false &&
    in_304_interim_profit_eliminated_in_part.rule_304_1_1.established false &&
    in_304_interim_loss.rule_304_1_1.established &&
    in_304_kept_of_minor_importance.rule_304_1_1.established &&
    in_304_kept_of_minor_importance.rule_304_2_1.established &&
    !(in_304_minor_importance_unknown.rule_304_1_1.established) &&
    in_304_no_intragroup_supplies.rule_304_1_1.established false &&
    in_304_other_version.rule_304_1_1.established false) = true := by
  decide +kernel

theorem intragroup_income_is_set_off_against_expenses_less_capitalised_parts_unless_of_minor_importance :
    (in_305_full.rule_305_1_1.established &&
    in_305_full.rule_305_1_1_1.established &&
    in_305_full.rule_305_1_1_2.established &&
    in_305_full.rule_305_2_1.established false &&
    in_305_revenue_set_off_without_capitalised_parts.rule_305_1_1_1.established false &&
    in_305_revenue_set_off_without_capitalised_parts.rule_305_1_1.established false &&
    in_305_expenses_not_set_off.rule_305_1_1_1.established false &&
    in_305_capitalised_parts_exceed_the_revenue.rule_305_1_1_1.established false &&
    in_305_other_income_set_off_in_full.rule_305_1_1_2.established false &&
    in_305_other_income_set_off_in_full.rule_305_1_1_1.established &&
    in_305_other_income_set_off_in_full.rule_305_1_1.established false &&
    in_305_left_out_of_minor_importance.rule_305_1_1.established &&
    in_305_left_out_of_minor_importance.rule_305_2_1.established &&
    !(in_305_minor_importance_unknown.rule_305_1_1.established) &&
    in_305_no_intragroup_revenue.rule_305_1_1_1.established false &&
    in_305_other_version.rule_305_1_1.established false) = true := by
  decide +kernel

theorem deferred_taxes_arise_from_the_net_burden_not_from_the_initial_difference_or_outside_basis :
    (in_306_full.rule_306_1.established &&
    in_306_full.rule_306_2.established false &&
    in_306_full.rule_306_3.established &&
    in_306_full.rule_306_4.established &&
    in_306_full.rule_306_5.established &&
    in_306_full.rule_306_6.established false &&
    in_306_shown_gross.rule_306_2.established &&
    in_306_shown_gross.rule_306_1.established &&
    in_306_gross_not_matching.rule_306_2.established false &&
    in_306_gross_not_matching.rule_306_1.established &&
    in_306_net_amount_wrong.rule_306_1.established false &&
    in_306_net_not_offset_although_netted.rule_306_1.established false &&
    in_306_temporary_difference_does_not_reverse.rule_306_1.established &&
    !(in_306_reversal_unknown.rule_306_1.established) &&
    in_306_initial_difference_recognised.rule_306_3.established false &&
    in_306_no_initial_difference.rule_306_3.established false &&
    in_306_outside_basis_recognised.rule_306_4.established false &&
    in_306_paragraph_274_not_applied.rule_306_5.established false &&
    !(in_306_paragraph_274_unknown.rule_306_5.established) &&
    in_306_items_combined.rule_306_6.established &&
    in_306_no_items_of_paragraph_274.rule_306_6.established false &&
    in_306_other_version.rule_306_1.established false) = true := by
  decide +kernel

theorem other_shareholders_items_follow_their_share_of_equity_and_result :
    (in_307_full.rule_307_1_1.established &&
    in_307_full.rule_307_2_1.established &&
    in_307_wholly_owned.rule_307_1_1.established false &&
    in_307_wholly_owned.rule_307_2_1.established false &&
    in_307_equity_share_wrong.rule_307_1_1.established false &&
    in_307_not_shown_within_equity.rule_307_1_1.established false &&
    in_307_result_share_wrong.rule_307_2_1.established false &&
    in_307_loss_share.rule_307_2_1.established &&
    in_307_not_shown_after_the_result.rule_307_2_1.established false &&
    in_307_other_version.rule_307_1_1.established false) = true := by
  decide +kernel

theorem uniform_valuation_revalues_differing_items_and_allows_only_noted_departures :
    (in_308_full.rule_308_1_1.established &&
    in_308_full.rule_308_1_2.established &&
    in_308_full.rule_308_1_3.established &&
    in_308_full.rule_308_2_1.established &&
    in_308_full.rule_308_2_2.established false &&
    in_308_full.rule_308_2_3.established false &&
    in_308_full.rule_308_2_4.established false &&
    in_308_item_not_revalued.rule_308_1_1.established false &&
    in_308_item_not_revalued.rule_308_2_1.established false &&
    in_308_option_not_permitted.rule_308_1_2.established false &&
    !(in_308_option_unknown.rule_308_1_2.established) &&
    in_308_departure_stated_and_reasoned.rule_308_1_3.established &&
    in_308_departure_not_reasoned.rule_308_1_3.established false &&
    in_308_sector_value_kept_with_note.rule_308_2_2.established &&
    in_308_sector_value_kept_with_note.rule_308_1_1.established &&
    in_308_sector_value_kept_with_note.rule_308_2_1.established &&
    in_308_sector_value_kept_without_note.rule_308_2_2.established false &&
    in_308_sector_value_kept_without_note.rule_308_1_1.established false &&
    !(in_308_sector_basis_unknown.rule_308_2_2.established) &&
    in_308_minor_importance.rule_308_2_3.established &&
    in_308_minor_importance.rule_308_1_1.established &&
    !(in_308_minor_importance_unknown.rule_308_2_3.established) &&
    !(in_308_minor_importance_unknown.rule_308_1_1.established) &&
    in_308_exceptional_departure_reasoned.rule_308_2_4.established &&
    in_308_exceptional_departure_reasoned.rule_308_1_1.established &&
    in_308_exceptional_departure_not_stated.rule_308_2_4.established false &&
    in_308_all_values_alike.rule_308_2_1.established false &&
    in_308_all_values_alike.rule_308_1_1.established &&
    in_308_other_version.rule_308_1_1.established false) = true := by
  decide +kernel

theorem currency_translation_uses_closing_historical_and_average_rates_and_releases_the_difference_on_disposal :
    (in_308a_full.rule_308a_1.established &&
    in_308a_full.rule_308a_2.established &&
    in_308a_full.rule_308a_3.established &&
    in_308a_full.rule_308a_4.established false &&
    in_308a_equity_at_the_closing_rate.rule_308a_1.established false &&
    in_308a_asset_at_the_historical_rate.rule_308a_1.established false &&
    in_308a_result_at_the_closing_rate.rule_308a_2.established false &&
    in_308a_difference_wrong.rule_308a_3.established false &&
    in_308a_difference_not_in_equity.rule_308a_3.established false &&
    in_308a_partial_disposal.rule_308a_4.established &&
    in_308a_complete_disposal.rule_308a_4.established &&
    in_308a_release_not_through_profit.rule_308a_4.established false &&
    in_308a_release_too_low.rule_308a_4.established false &&
    in_308a_other_version.rule_308a_1.established false) = true := by
  decide +kernel

theorem goodwill_is_amortised_over_its_life_or_ten_years_and_a_negative_difference_released_within_its_amount :
    (in_309_full.rule_309_1_1.established &&
    in_309_full.rule_309_2_1.established &&
    in_309_useful_life_not_estimable.rule_309_1_1.established &&
    in_309_ten_years_not_applied.rule_309_1_1.established false &&
    in_309_zero_useful_life.rule_309_1_1.established false &&
    in_309_amortisation_wrong.rule_309_1_1.established false &&
    in_309_no_goodwill.rule_309_1_1.established false &&
    in_309_release_not_in_line_with_the_principles.rule_309_2_1.established false &&
    !(in_309_release_unknown.rule_309_2_1.established) &&
    in_309_release_exceeds_the_difference.rule_309_2_1.established false &&
    in_309_release_not_through_profit.rule_309_2_1.established false &&
    in_309_release_in_full.rule_309_2_1.established &&
    in_309_no_negative_difference.rule_309_2_1.established false &&
    in_309_other_version.rule_309_1_1.established false) = true := by
  decide +kernel

theorem proportionate_consolidation_needs_joint_management_the_capital_share_and_the_listed_rules :
    (in_310_full.rule_310_1_1.established &&
    in_310_full.rule_310_2_1.established &&
    in_310_not_jointly_run.rule_310_1_1.established false &&
    !(in_310_jointly_run_unknown.rule_310_1_1.established) &&
    in_310_no_outside_partner.rule_310_1_1.established false &&
    in_310_share_wrong.rule_310_1_1.established false &&
    in_310_not_included.rule_310_1_1.established &&
    in_310_not_included.rule_310_2_1.established false &&
    in_310_rule_missing.rule_310_2_1.established false &&
    in_310_paragraph_308a_missing.rule_310_2_1.established false &&
    in_310_additional_paragraph_307_listed.rule_310_2_1.established &&
    in_310_other_version.rule_310_1_1.established false) = true := by
  decide +kernel

end Examples

def package : Package :=
  ⟨"group-consolidation", "Konzernabschluss: Kapitalkonsolidierung, Schuldenkonsolidierung, Zwischenergebnisse, Aufwands- und Ertragskonsolidierung, latente Steuern, nicht beherrschende Anteile, einheitliche Bewertung, Währungsumrechnung, Unterschiedsbetrag und anteilmäßige Konsolidierung nach §§ 301 bis 310 HGB", Examples.cases⟩

end GermanLegalLean.HGB.GroupConsolidation
