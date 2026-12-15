import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.HGB.SustainabilityAndGroupScope

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)

abbrev Day := BGB.Deadlines.Date

/-! ### Quellen -/

abbrev src_289b_1_1 := "hgb.289b.1.1.report-extended-by-non-financial-statement"
abbrev src_289b_1_1_1 := "hgb.289b.1.1.1.large-by-paragraph-267-3-sentence-1"
abbrev src_289b_1_1_2 := "hgb.289b.1.1.2.capital-market-oriented"
abbrev src_289b_1_1_3 := "hgb.289b.1.1.3.more-than-500-employees"
abbrev src_289b_1_2 := "hgb.289b.1.2.two-year-rule-and-average-employees-apply"
abbrev src_289b_1_3 := "hgb.289b.1.3.reference-only-if-own-section"
abbrev src_289b_2_1 := "hgb.289b.2.1.exempt-if-included-in-parent-group-report"
abbrev src_289b_2_2 := "hgb.289b.2.2.exempt-if-parent-publishes-separate-group-report"
abbrev src_289b_2_3 := "hgb.289b.2.3.exemption-explained-in-the-management-report"
abbrev src_289b_3_1 := "hgb.289b.3.1.exempt-by-separate-report"
abbrev src_289b_3_1_1 := "hgb.289b.3.1.1.separate-report-meets-paragraph-289c"
abbrev src_289b_3_1_2 := "hgb.289b.3.1.2.separate-report-made-public"
abbrev src_289b_3_1_2_a := "hgb.289b.3.1.2.a.disclosed-with-the-management-report"
abbrev src_289b_3_1_2_b := "hgb.289b.3.1.2.b.published-on-website-within-four-months-for-ten-years"
abbrev src_289b_4_1 := "hgb.289b.4.1.review-result-published-alike"
abbrev src_289c_1_1 := "hgb.289c.1.1.business-model-described-briefly"
abbrev src_289c_2_1 := "hgb.289c.2.1.statement-covers-the-five-aspects"
abbrev src_289c_2_1_1 := "hgb.289c.2.1.1.environmental-matters-covered"
abbrev src_289c_2_1_2 := "hgb.289c.2.1.2.employee-matters-covered"
abbrev src_289c_2_1_3 := "hgb.289c.2.1.3.social-matters-covered"
abbrev src_289c_2_1_4 := "hgb.289c.2.1.4.respect-for-human-rights-covered"
abbrev src_289c_2_1_5 := "hgb.289c.2.1.5.fight-against-corruption-and-bribery-covered"
abbrev src_289c_3_1 := "hgb.289c.3.1.details-needed-for-understanding-per-aspect"
abbrev src_289c_3_1_1 := "hgb.289c.3.1.1.concepts-pursued-described"
abbrev src_289c_3_1_2 := "hgb.289c.3.1.2.results-of-the-concepts"
abbrev src_289c_3_1_3 := "hgb.289c.3.1.3.material-risks-of-own-activity"
abbrev src_289c_3_1_4 := "hgb.289c.3.1.4.material-risks-of-business-relations"
abbrev src_289c_3_1_5 := "hgb.289c.3.1.5.most-significant-non-financial-indicators"
abbrev src_289c_3_1_6 := "hgb.289c.3.1.6.references-to-annual-accounts-amounts"
abbrev src_289c_4_1 := "hgb.289c.4.1.no-concept-explained-clearly-and-with-reasons"
abbrev src_289d_x_1 := "hgb.289d.1.frameworks-may-be-used"
abbrev src_289d_x_2 := "hgb.289d.2.statement-says-whether-and-which-framework"
abbrev src_289e_1_1 := "hgb.289e.1.1.omission-for-future-developments-and-negotiations"
abbrev src_289e_1_1_1 := "hgb.289e.1.1.1.reasonable-judgement-of-serious-disadvantage"
abbrev src_289e_1_1_2 := "hgb.289e.1.1.2.omission-does-not-prevent-balanced-understanding"
abbrev src_289e_2_1 := "hgb.289e.2.1.omitted-details-included-in-the-next-statement"
abbrev src_289f_1_1 := "hgb.289f.1.1.governance-statement-in-a-separate-section"
abbrev src_289f_1_2 := "hgb.289f.1.2.statement-may-be-published-on-the-website"
abbrev src_289f_1_3 := "hgb.289f.1.3.reference-to-the-website-in-the-management-report"
abbrev src_289f_2_1 := "hgb.289f.2.1.statement-contents"
abbrev src_289f_2_1_1 := "hgb.289f.2.1.1.declaration-under-paragraph-161-aktg"
abbrev src_289f_2_1_1a := "hgb.289f.2.1.1a.reference-to-remuneration-report-website"
abbrev src_289f_2_1_2 := "hgb.289f.2.1.2.governance-practices-beyond-the-law"
abbrev src_289f_2_1_3 := "hgb.289f.2.1.3.working-methods-of-the-boards"
abbrev src_289f_2_1_4 := "hgb.289f.2.1.4.targets-for-the-share-of-women"
abbrev src_289f_2_1_5 := "hgb.289f.2.1.5.minimum-share-on-the-supervisory-board"
abbrev src_289f_2_1_5a := "hgb.289f.2.1.5a.minimum-share-on-the-management-board"
abbrev src_289f_2_1_6 := "hgb.289f.2.1.6.diversity-concept"
abbrev src_289f_3_1 := "hgb.289f.3.1.listed-partnership-limited-by-shares"
abbrev src_289f_4_1 := "hgb.289f.4.1.other-companies-with-target-duties"
abbrev src_289f_4_3 := "hgb.289f.4.3.no-management-report-then-website-or-disclosure"
abbrev src_289f_5_1 := "hgb.289f.5.1.no-diversity-concept-explained"
abbrev src_290_1_1 := "hgb.290.1.1.group-accounts-in-the-first-five-months"
abbrev src_290_1_2 := "hgb.290.1.2.capital-market-companies-within-four-months"
abbrev src_290_2_1_1 := "hgb.290.2.1.1.majority-of-voting-rights"
abbrev src_290_2_1_2 := "hgb.290.2.1.2.right-to-appoint-the-majority-of-the-board"
abbrev src_290_2_1_3 := "hgb.290.2.1.3.control-agreement-or-articles"
abbrev src_290_2_1_4 := "hgb.290.2.1.4.special-purpose-entity"
abbrev src_290_5_1 := "hgb.290.5.1.exempt-if-all-subsidiaries-may-be-left-out"
abbrev src_291_1_1 := "hgb.291.1.1.exempt-by-the-parents-group-accounts"
abbrev src_291_1_2 := "hgb.291.1.2.any-enterprise-may-exempt"
abbrev src_291_2_1_1 := "hgb.291.2.1.1.included-in-the-exempting-accounts"
abbrev src_291_2_1_2 := "hgb.291.2.1.2.exempting-accounts-compliant-and-audited"
abbrev src_291_2_1_3 := "hgb.291.2.1.3.exempting-report-compliant-and-audited"
abbrev src_291_2_1_4 := "hgb.291.2.1.4.annex-states-parent-exemption-and-methods"
abbrev src_291_3_1 := "hgb.291.3.1.exemption-not-blocked"
abbrev src_291_3_1_1 := "hgb.291.3.1.1.organised-market-blocks"
abbrev src_291_3_1_2 := "hgb.291.3.1.2.minority-request-blocks"
abbrev src_293_1_1 := "hgb.293.1.1.exempt-for-small-groups"
abbrev src_293_1_1_1 := "hgb.293.1.1.1.gross-method-two-of-three-at-two-year-ends"
abbrev src_293_1_1_2 := "hgb.293.1.1.2.net-method-two-of-three-at-two-year-ends"
abbrev src_293_1_2 := "hgb.293.1.2.average-employees-as-in-paragraph-267-5"
abbrev src_293_2_1 := "hgb.293.2.1.balance-sheet-total-as-in-paragraph-267-4a"
abbrev src_293_4_1 := "hgb.293.4.1.exempt-if-only-one-year-end-meets-the-test"
abbrev src_293_4_2 := "hgb.293.4.2.formation-and-conversion-as-in-paragraph-267-4"
abbrev src_293_5_1 := "hgb.293.5.1.capital-market-and-regulated-sectors-excluded"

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

def Ctx.base (c : Ctx) (source : String) : Guard := .all [
  .check "Der Gegenstand der Prüfung ist bezeichnet" (!c.name.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" c.pinnedVersionApplies [source]]

def Ctx.scope (c : Ctx) (source : String) : Guard := .all [
  c.base source,
  .fact "Es handelt sich um eine Kapitalgesellschaft" c.capitalCompany [source]]

private def notAfter (a b : Day) : Bool := compare a b != .gt

/-- Letzter Tag der ersten `n` Monate nach dem Abschlussstichtag. -/
def monthsAfter (stichtag : Day) (n : Nat) : Day := ((stichtag.addDays 1).addMonthsClip (.ofNat n)).subDays 1

/-- Letzter Tag, der `n` Monate vor dem Ablauf des am Stichtag endenden Geschäftsjahrs liegt. -/
def monthsBefore (stichtag : Day) (n : Nat) : Day := ((stichtag.addDays 1).subMonthsClip (.ofNat n)).subDays 1

inductive Lang where
  | de | en | other
  deriving BEq, DecidableEq

/-- Beschäftigte an einem Zählstichtag; Auszubildende sind in `total` enthalten. -/
structure Headcount where
  total : Nat
  apprentices : Nat := 0

def Headcount.counted (h : Headcount) : Nat := h.total - h.apprentices

/-- Zahlen eines Unternehmens zu einem Abschlussstichtag, Beträge in Euro. -/
structure Figures where
  fixedAssets : Nat := 0
  currentAssets : Nat := 0
  prepaidExpenses : Nat := 0
  deferredTaxAssets : Nat := 0
  pensionSurplus : Nat := 0
  /-- Auf der Aktivseite ausgewiesener Fehlbetrag (§ 268 Absatz 3); er gehört nicht zur Bilanzsumme. -/
  deficit : Nat := 0
  revenue : Nat := 0
  /-- Beschäftigte am 31. März, 30. Juni, 30. September und 31. Dezember. -/
  quarters : List Headcount := []
  /-- Von der Gesellschaft angesetzte Bilanzsumme. -/
  claimedBalance : Option Nat := none
  /-- Von der Gesellschaft angesetzte Summe der vier Beschäftigtenzahlen. -/
  claimedStaff : Option Nat := none

/-- Bilanzsumme: die Posten A bis E des § 266 Absatz 2 (§ 267 Absatz 4a), ohne Fehlbetrag. -/
def Figures.balanceSum (f : Figures) : Nat :=
  f.fixedAssets + f.currentAssets + f.prepaidExpenses + f.deferredTaxAssets + f.pensionSurplus

/-- Summe der vier Beschäftigtenzahlen ohne Auszubildende; ihr vierter Teil ist die durchschnittliche Arbeitnehmerzahl (§ 267 Absatz 5). -/
def Figures.staffSum (f : Figures) : Nat := (f.quarters.map Headcount.counted).sum

def Figures.fourDates (f : Figures) : Bool := f.quarters.length == 4

def Figures.honest (f : Figures) : Figures := { f with claimedBalance := some f.balanceSum, claimedStaff := some f.staffSum }

/-- Zahl der überschrittenen Merkmale, gerechnet über alle Unternehmen der Liste zusammen. Die Durchschnittszahl liegt über
    der Grenze, wenn die Summe das Vierfache übersteigt. -/
def Figures.overAll (fs : List Figures) (balance revenue staff : Nat) : Nat :=
  (if balance < (fs.map Figures.balanceSum).sum then 1 else 0) + (if revenue < (fs.map Figures.revenue).sum then 1 else 0) +
  (if 4 * staff < (fs.map Figures.staffSum).sum then 1 else 0)

/-- Große Kapitalgesellschaft nach § 267 Absatz 3 Satz 1: mindestens zwei der Merkmale des Absatzes 2 überschritten. -/
def Figures.large (f : Figures) : Bool := 2 ≤ Figures.overAll [f] 25000000 50000000 250

/-- Mehr als 500 Arbeitnehmer im Jahresdurchschnitt. -/
def Figures.above500 (f : Figures) : Bool := 4 * 500 < f.staffSum

/-- Die Zahlen zweier Stichtage und der Anlass einer Ausnahme vom Zwei-Jahres-Grundsatz (§ 267 Absatz 4). -/
structure Sizing where
  current : Figures := {}
  prior : Option Figures := none
  /-- Umwandlung oder Neugründung; der Stichtag ist der erste danach. -/
  formation : Evidence := .unknown

/-- Das Merkmal liegt an den Stichtagen zweier aufeinanderfolgender Geschäftsjahre vor (§ 267 Absatz 4 Satz 1) oder, bei Umwandlung
    oder Neugründung, schon am ersten Stichtag danach (Satz 2). -/
def Sizing.twice (z : Sizing) (src label : String) (p : Figures → Bool) : Guard := .any [
  .all [.fact "Es liegt eine Umwandlung oder Neugründung vor und der Stichtag ist der erste danach" z.formation [src],
        .check label (p z.current)],
  .all [.check "Die Zahlen des vorhergehenden Abschlussstichtags liegen vor" z.prior.isSome,
        .check label (p z.current), .check (label ++ " (vorhergehender Stichtag)") (z.prior.any p)]]

def Sizing.large (z : Sizing) (src : String) : Guard :=
  z.twice src "Die Kapitalgesellschaft überschreitet mindestens zwei der drei Merkmale des § 267 Absatz 2" Figures.large

/-! ### §§ 289b bis 289e: nichtfinanzielle Erklärung -/

/-- Eingaben zur Pflicht und zu den Befreiungen des § 289b. -/
structure Nf extends Ctx where
  size : Sizing := {}
  /-- Die Gesellschaft nimmt durch ausgegebene Wertpapiere einen organisierten Markt in Anspruch. -/
  organisedMarket : Evidence := .unknown
  /-- Die Zulassung ausgegebener Wertpapiere zum Handel an einem organisierten Markt ist beantragt. -/
  admissionApplied : Evidence := .unknown
  stichtag : Day := date("2025-12-31")
  /-- Der Lagebericht ist um eine nichtfinanzielle Erklärung erweitert. -/
  declaredInReport : Bool := false
  referencesElsewhere : Bool := false
  ownSection : Bool := false
  inParentGroupReport : Evidence := .unknown
  groupReportCompliant : Evidence := .unknown
  separateGroupReportPublic : Evidence := .unknown
  parentNamed : Bool := false
  locationStated : Bool := false
  language : Option Lang := none
  separateReport : Evidence := .unknown
  separateMeetsContent : Evidence := .unknown
  withManagementReport : Evidence := .unknown
  websiteOn : Option Day := none
  websiteUntil : Option Day := none
  managementReportRefersToSite : Bool := false
  reviewed : Evidence := .unknown
  reviewPublishedAlike : Bool := false

def Nf.market (a : Nf) (src : String) : Guard := .any [
  .fact "Die Gesellschaft nimmt durch ausgegebene Wertpapiere einen organisierten Markt in Anspruch" a.organisedMarket [src],
  .fact "Die Zulassung ausgegebener Wertpapiere zum Handel an einem organisierten Markt ist beantragt" a.admissionApplied [src]]

def Nf.staff (a : Nf) (src : String) : Guard := .all [
  .check "Die Arbeitnehmerzahl ist aus den vier Zählstichtagen ermittelt" a.size.current.fourDates,
  a.size.twice src "Im Jahresdurchschnitt sind mehr als 500 Arbeitnehmer beschäftigt" Figures.above500]

/-- Die Merkmale des Absatzes 1 Satz 1 Nummer 1 bis 3. -/
def Nf.core (a : Nf) (src : String) : Guard := .all [a.size.large src, a.market src, a.staff src]

def Nf.siteInTime (a : Nf) : Bool :=
  match a.websiteOn with
  | some d => notAfter d (monthsAfter a.stichtag 4)
  | none => false

def Nf.siteTenYears (a : Nf) : Bool :=
  match a.websiteOn, a.websiteUntil with
  | some d, some u => notAfter ((d.addYearsClip (Int.ofNat 10)).subDays 1) u
  | _, _ => false

def Nf.separate (a : Nf) (src : String) : Guard := .all [
  a.core src,
  .fact "Die Kapitalgesellschaft erstellt für dasselbe Geschäftsjahr einen gesonderten nichtfinanziellen Bericht außerhalb des Lageberichts" a.separateReport [src]]

def Nf.parentIncluded (a : Nf) (src : String) : Guard := .all [
  a.core src,
  .fact "Die Kapitalgesellschaft ist in den Konzernlagebericht eines Mutterunternehmens einbezogen" a.inParentGroupReport [src]]

def Nf.rule_289b_1_1_1 (a : Nf) : Guard := .all [a.scope src_289b_1_1_1, a.size.large src_289b_1_1_1]

def Nf.rule_289b_1_1_2 (a : Nf) : Guard := .all [a.scope src_289b_1_1_2, a.market src_289b_1_1_2]

def Nf.rule_289b_1_1_3 (a : Nf) : Guard := .all [a.scope src_289b_1_1_3, a.staff src_289b_1_1_3]

def Nf.rule_289b_1_2 (a : Nf) : Guard := .all [
  a.scope src_289b_1_2,
  .check "Die Arbeitnehmerzahl ist aus den vier Zählstichtagen ermittelt" a.size.current.fourDates,
  .any [.fact "Es liegt eine Umwandlung oder Neugründung vor und der Stichtag ist der erste danach" a.size.formation [src_289b_1_2],
        .check "Die Zahlen des vorhergehenden Abschlussstichtags liegen vor" a.size.prior.isSome]]

def Nf.rule_289b_1_3 (a : Nf) : Guard := .all [
  a.scope src_289b_1_3,
  .any [.check "Es wird nicht auf Angaben an anderer Stelle des Lageberichts verwiesen" (!a.referencesElsewhere),
        .check "Die nichtfinanzielle Erklärung bildet einen besonderen Abschnitt des Lageberichts" a.ownSection]]

def Nf.rule_289b_2_1 (a : Nf) : Guard := .all [
  a.scope src_289b_2_1, a.parentIncluded src_289b_2_1,
  .fact "Der Konzernlagebericht ist im Einklang mit der Richtlinie 2013/34/EU nach dem Recht der Union oder des EWR aufgestellt und enthält eine nichtfinanzielle Konzernerklärung" a.groupReportCompliant [src_289b_2_1]]

def Nf.rule_289b_2_2 (a : Nf) : Guard := .all [
  a.scope src_289b_2_2, a.parentIncluded src_289b_2_2,
  .fact "Das Mutterunternehmen erstellt einen gesonderten nichtfinanziellen Konzernbericht und macht ihn öffentlich zugänglich" a.separateGroupReportPublic [src_289b_2_2]]

def Nf.rule_289b_2_3 (a : Nf) : Guard := .all [
  a.scope src_289b_2_3,
  .any [.neg (.any [a.rule_289b_2_1, a.rule_289b_2_2]),
        .all [.check "Das Mutterunternehmen ist genannt" a.parentNamed,
              .check "Es ist angegeben, wo der Bericht offengelegt oder veröffentlicht ist" a.locationStated,
              .check "Der Bericht liegt in deutscher oder englischer Sprache vor" (a.language == some .de || a.language == some .en)]]]

def Nf.rule_289b_3_1_1 (a : Nf) : Guard := .all [
  a.scope src_289b_3_1_1, a.separate src_289b_3_1_1,
  .fact "Der gesonderte Bericht erfüllt zumindest die inhaltlichen Vorgaben nach § 289c" a.separateMeetsContent [src_289b_3_1_1]]

def Nf.rule_289b_3_1_2_a (a : Nf) : Guard := .all [
  a.scope src_289b_3_1_2_a, a.separate src_289b_3_1_2_a,
  .fact "Der gesonderte Bericht wird zusammen mit dem Lagebericht nach § 325 offengelegt" a.withManagementReport [src_289b_3_1_2_a]]

def Nf.rule_289b_3_1_2_b (a : Nf) : Guard := .all [
  a.scope src_289b_3_1_2_b, a.separate src_289b_3_1_2_b,
  .check "Der Bericht ist spätestens vier Monate nach dem Abschlussstichtag auf der Internetseite veröffentlicht" a.siteInTime,
  .check "Der Bericht bleibt mindestens zehn Jahre veröffentlicht" a.siteTenYears,
  .check "Der Lagebericht nimmt unter Angabe der Internetseite auf die Veröffentlichung Bezug" a.managementReportRefersToSite]

def Nf.rule_289b_3_1_2 (a : Nf) : Guard := .all [
  a.scope src_289b_3_1_2, a.separate src_289b_3_1_2, .any [a.rule_289b_3_1_2_a, a.rule_289b_3_1_2_b]]

def Nf.rule_289b_3_1 (a : Nf) : Guard := .all [
  a.scope src_289b_3_1, a.separate src_289b_3_1, a.rule_289b_3_1_1, a.rule_289b_3_1_2]

def Nf.rule_289b_4_1 (a : Nf) : Guard := .all [
  a.scope src_289b_4_1,
  .any [.deny (.fact "Die Erklärung oder der Bericht ist inhaltlich überprüft worden" a.reviewed [src_289b_4_1]),
        .check "Die Beurteilung des Prüfungsergebnisses ist in gleicher Weise öffentlich zugänglich gemacht" a.reviewPublishedAlike]]

def Nf.rule_289b_1_1 (a : Nf) : Guard := .all [
  a.scope src_289b_1_1,
  .any [.neg (a.core src_289b_1_1),
        .check "Der Lagebericht ist um eine nichtfinanzielle Erklärung erweitert" a.declaredInReport,
        a.rule_289b_2_1, a.rule_289b_2_2, a.rule_289b_3_1]]

inductive Aspect where
  | environment | employees | social | humanRights | corruption
  deriving BEq, DecidableEq

def Aspect.all : List Aspect := [.environment, .employees, .social, .humanRights, .corruption]

/-- Angaben der Erklärung zu einem der fünf Aspekte des § 289c Absatz 2. -/
structure AspectReport where
  aspect : Aspect
  /-- Die Erklärung bezieht sich auf den Aspekt. -/
  covered : Bool := false
  /-- Angaben zu dem Aspekt sind für das Verständnis des Geschäftsverlaufs, des Ergebnisses, der Lage und der Auswirkungen erforderlich. -/
  needed : Evidence := .unknown
  /-- Die Gesellschaft verfolgt zu dem Aspekt ein Konzept. -/
  concept : Evidence := .unknown
  conceptDescribed : Bool := false
  resultsGiven : Bool := false
  /-- Das Fehlen eines Konzepts ist klar und begründet erläutert. -/
  noConceptExplained : Bool := false

inductive Framework where
  | national | european | international
  deriving BEq, DecidableEq

/-- Eingaben zum Inhalt der Erklärung (§§ 289c bis 289e). -/
structure Content extends Ctx where
  modelDescribed : Bool := false
  aspects : List AspectReport := []
  riskOwn : Evidence := .unknown
  riskOwnGiven : Bool := false
  riskBiz : Evidence := .unknown
  /-- Die Angaben zu Geschäftsbeziehungen sind von Bedeutung und die Berichterstattung ist verhältnismäßig. -/
  riskBizRelevant : Evidence := .unknown
  riskBizGiven : Bool := false
  kpiRelevant : Evidence := .unknown
  kpiGiven : Bool := false
  amountsNeeded : Evidence := .unknown
  amountsGiven : Bool := false
  frameworkStated : Bool := false
  frameworkUsed : Bool := false
  frameworkKind : Option Framework := none
  frameworkNamed : Bool := false
  noFrameworkReason : Bool := false
  /-- Von der Ausnahme des § 289e Absatz 1 wird Gebrauch gemacht. -/
  omitted : Bool := false
  /-- Weggelassen werden Angaben zu künftigen Entwicklungen oder Belangen, über die Verhandlungen geführt werden. -/
  omissionKindOk : Bool := false
  disadvantage : Evidence := .unknown
  understandingKept : Evidence := .unknown
  reasonsCeased : Evidence := .unknown
  includedInNext : Bool := false

def Content.aspect? (a : Content) (x : Aspect) : Option AspectReport := a.aspects.find? (·.aspect == x)

def Content.listed (a : Content) : Bool := Aspect.all.all fun x => (a.aspect? x).isSome

def Content.covers (a : Content) (x : Aspect) : Bool := (a.aspect? x).any (·.covered)

/-- Je Aspekt dieselbe Bedingung; alle fünf Aspekte müssen geführt sein. -/
def Content.each (a : Content) (f : AspectReport → Guard) : Guard :=
  .all [.check "Alle fünf Aspekte des § 289c Absatz 2 sind geführt" a.listed, .all (a.aspects.map f)]

def Content.g1 (a : Content) (src : String) : Guard := a.each fun r => .any [
  .neg (.fact "Angaben zu dem Aspekt sind für das Verständnis erforderlich" r.needed [src]),
  .deny (.fact "Die Gesellschaft verfolgt zu dem Aspekt ein Konzept" r.concept [src]),
  .check "Die verfolgten Konzepte sind beschrieben" r.conceptDescribed]

def Content.g2 (a : Content) (src : String) : Guard := a.each fun r => .any [
  .neg (.fact "Angaben zu dem Aspekt sind für das Verständnis erforderlich" r.needed [src]),
  .deny (.fact "Die Gesellschaft verfolgt zu dem Aspekt ein Konzept" r.concept [src]),
  .check "Die Ergebnisse der Konzepte sind angegeben" r.resultsGiven]

def Content.g3 (a : Content) (src : String) : Guard := .any [
  .neg (.fact "Es bestehen wesentliche Risiken der eigenen Geschäftstätigkeit mit sehr wahrscheinlich schwerwiegenden negativen Auswirkungen" a.riskOwn [src]),
  .check "Die Risiken und ihre Handhabung sind angegeben" a.riskOwnGiven]

def Content.g4 (a : Content) (src : String) : Guard := .any [
  .neg (.fact "Es bestehen wesentliche Risiken der Geschäftsbeziehungen, Produkte und Dienstleistungen mit sehr wahrscheinlich schwerwiegenden negativen Auswirkungen" a.riskBiz [src]),
  .neg (.fact "Die Angaben sind von Bedeutung und die Berichterstattung ist verhältnismäßig" a.riskBizRelevant [src]),
  .check "Die Risiken und ihre Handhabung sind angegeben" a.riskBizGiven]

def Content.g5 (a : Content) (src : String) : Guard := .any [
  .neg (.fact "Es gibt nichtfinanzielle Leistungsindikatoren, die für die Geschäftstätigkeit von Bedeutung sind" a.kpiRelevant [src]),
  .check "Die bedeutsamsten Leistungsindikatoren sind angegeben" a.kpiGiven]

def Content.g6 (a : Content) (src : String) : Guard := .any [
  .neg (.fact "Hinweise auf Beträge im Jahresabschluss sind für das Verständnis erforderlich" a.amountsNeeded [src]),
  .check "Die Hinweise und Erläuterungen sind gegeben" a.amountsGiven]

def Content.rule_289c_1_1 (a : Content) : Guard := .all [
  a.scope src_289c_1_1, .check "Das Geschäftsmodell ist kurz beschrieben" a.modelDescribed]

def Content.rule_289c_2_1 (a : Content) : Guard := .all [
  a.scope src_289c_2_1, .check "Alle fünf Aspekte sind behandelt" (Aspect.all.all a.covers)]

def Content.rule_289c_2_1_1 (a : Content) : Guard := .all [a.scope src_289c_2_1_1, .check "Umweltbelange sind behandelt" (a.covers .environment)]
def Content.rule_289c_2_1_2 (a : Content) : Guard := .all [a.scope src_289c_2_1_2, .check "Arbeitnehmerbelange sind behandelt" (a.covers .employees)]
def Content.rule_289c_2_1_3 (a : Content) : Guard := .all [a.scope src_289c_2_1_3, .check "Sozialbelange sind behandelt" (a.covers .social)]
def Content.rule_289c_2_1_4 (a : Content) : Guard := .all [a.scope src_289c_2_1_4, .check "Die Achtung der Menschenrechte ist behandelt" (a.covers .humanRights)]
def Content.rule_289c_2_1_5 (a : Content) : Guard := .all [a.scope src_289c_2_1_5, .check "Die Bekämpfung von Korruption und Bestechung ist behandelt" (a.covers .corruption)]

def Content.rule_289c_3_1_1 (a : Content) : Guard := .all [a.scope src_289c_3_1_1, a.g1 src_289c_3_1_1]
def Content.rule_289c_3_1_2 (a : Content) : Guard := .all [a.scope src_289c_3_1_2, a.g2 src_289c_3_1_2]
def Content.rule_289c_3_1_3 (a : Content) : Guard := .all [a.scope src_289c_3_1_3, a.g3 src_289c_3_1_3]
def Content.rule_289c_3_1_4 (a : Content) : Guard := .all [a.scope src_289c_3_1_4, a.g4 src_289c_3_1_4]
def Content.rule_289c_3_1_5 (a : Content) : Guard := .all [a.scope src_289c_3_1_5, a.g5 src_289c_3_1_5]
def Content.rule_289c_3_1_6 (a : Content) : Guard := .all [a.scope src_289c_3_1_6, a.g6 src_289c_3_1_6]

def Content.rule_289c_3_1 (a : Content) : Guard := .all [
  a.scope src_289c_3_1, a.g1 src_289c_3_1, a.g2 src_289c_3_1, a.g3 src_289c_3_1, a.g4 src_289c_3_1, a.g5 src_289c_3_1, a.g6 src_289c_3_1]

def Content.rule_289c_4_1 (a : Content) : Guard := .all [
  a.scope src_289c_4_1,
  a.each fun r => .any [
    .fact "Die Gesellschaft verfolgt zu dem Aspekt ein Konzept" r.concept [src_289c_4_1],
    .all [.deny (.fact "Die Gesellschaft verfolgt zu dem Aspekt ein Konzept" r.concept [src_289c_4_1]),
          .check "Das Fehlen eines Konzepts ist klar und begründet erläutert" r.noConceptExplained]]]

def Content.rule_289d_x_1 (a : Content) : Guard := .all [
  a.scope src_289d_x_1,
  .any [.check "Es ist kein Rahmenwerk genutzt worden" (!a.frameworkUsed),
        .check "Das genutzte Rahmenwerk ist ein nationales, europäisches oder internationales" a.frameworkKind.isSome]]

def Content.rule_289d_x_2 (a : Content) : Guard := .all [
  a.scope src_289d_x_2,
  .check "Die Erklärung gibt an, ob ein Rahmenwerk genutzt wurde" a.frameworkStated,
  .any [.all [.check "Ein Rahmenwerk wurde genutzt" a.frameworkUsed, .check "Das genutzte Rahmenwerk ist benannt" a.frameworkNamed],
        .all [.check "Es wurde kein Rahmenwerk genutzt" (!a.frameworkUsed), .check "Es ist angegeben, warum kein Rahmenwerk genutzt wurde" a.noFrameworkReason]]]

def Content.rule_289e_1_1_1 (a : Content) : Guard := .all [
  a.scope src_289e_1_1_1,
  .any [.check "Es werden keine Angaben weggelassen" (!a.omitted),
        .fact "Die Angaben sind nach vernünftiger kaufmännischer Beurteilung der Mitglieder des vertretungsberechtigten Organs geeignet, der Kapitalgesellschaft einen erheblichen Nachteil zuzufügen" a.disadvantage [src_289e_1_1_1]]]

def Content.rule_289e_1_1_2 (a : Content) : Guard := .all [
  a.scope src_289e_1_1_2,
  .any [.check "Es werden keine Angaben weggelassen" (!a.omitted),
        .fact "Das Weglassen verhindert ein den tatsächlichen Verhältnissen entsprechendes und ausgewogenes Verständnis nicht" a.understandingKept [src_289e_1_1_2]]]

def Content.rule_289e_1_1 (a : Content) : Guard := .all [
  a.scope src_289e_1_1,
  .any [.check "Es werden keine Angaben weggelassen" (!a.omitted),
        .all [.check "Weggelassen werden nur Angaben zu künftigen Entwicklungen oder Belangen, über die Verhandlungen geführt werden" a.omissionKindOk,
              a.rule_289e_1_1_1, a.rule_289e_1_1_2]]]

def Content.rule_289e_2_1 (a : Content) : Guard := .all [
  a.scope src_289e_2_1,
  .any [.check "Von der Ausnahme des Absatzes 1 wird kein Gebrauch gemacht" (!a.omitted),
        .deny (.fact "Die Gründe für die Nichtaufnahme sind nach der Veröffentlichung entfallen" a.reasonsCeased [src_289e_2_1]),
        .check "Die Angaben sind in die folgende Erklärung aufgenommen" a.includedInNext]]

/-! ### § 289f: Erklärung zur Unternehmensführung -/

structure Gov extends Ctx where
  stockCompany : Evidence := .unknown
  listed : Evidence := .unknown
  onlyOtherSecurities : Evidence := .unknown
  mtfOwnInitiative : Evidence := .unknown
  kgaaListed : Evidence := .unknown
  /-- Pflicht zur Festlegung von Zielgrößen für den Frauenanteil (§ 76 Absatz 4, § 111 Absatz 5 AktG; § 36, § 52 Absatz 2 GmbHG). -/
  targetsDuty : Evidence := .unknown
  boardQuota : Evidence := .unknown
  executiveQuota : Evidence := .unknown
  reportDue : Evidence := .unknown
  size : Sizing := {}
  diversityConcept : Evidence := .unknown
  declInReport : Bool := false
  separateSection : Bool := false
  onWebsite : Bool := false
  websitePublic : Bool := false
  referenceWithUrl : Bool := false
  disclosedReport : Bool := false
  /-- Schlüssel der in der Erklärung enthaltenen Angaben („1“, „1a“, „2“ bis „6“, „4“ für die Festlegungen). -/
  given : List String := []
  diversityExplained : Bool := false

def Gov.abs1 (a : Gov) (src : String) : Guard := .all [
  .fact "Die Gesellschaft ist eine Aktiengesellschaft" a.stockCompany [src],
  .any [.fact "Die Aktiengesellschaft ist börsennotiert" a.listed [src],
        .all [.fact "Die Aktiengesellschaft hat ausschließlich andere Wertpapiere als Aktien zum Handel an einem organisierten Markt ausgegeben" a.onlyOtherSecurities [src],
              .fact "Die Aktien werden auf eigene Veranlassung über ein multilaterales Handelssystem gehandelt" a.mtfOwnInitiative [src]]]]

/-- Die Gesellschaft ist nach Absatz 1 oder Absatz 3 zur Erklärung verpflichtet. -/
def Gov.gate (a : Gov) (src : String) : Guard := .any [
  a.abs1 src, .fact "Die Gesellschaft ist eine börsennotierte Kommanditgesellschaft auf Aktien" a.kgaaListed [src]]

def Gov.large (a : Gov) (src : String) : Guard :=
  a.size.twice src "Die Gesellschaft ist an zwei Stichtagen eine große Kapitalgesellschaft nach § 267 Absatz 3 Satz 1" Figures.large

def Gov.placed (a : Gov) : Guard := .any [
  .all [.check "Die Erklärung steht im Lagebericht" a.declInReport, .check "Sie bildet dort einen gesonderten Abschnitt" a.separateSection],
  .all [.check "Die Erklärung ist auf der Internetseite öffentlich zugänglich" (a.onWebsite && a.websitePublic),
        .check "Der Lagebericht bezieht sich unter Angabe der Internetseite darauf" a.referenceWithUrl]]

def Gov.has (a : Gov) (k : String) : Bool := a.given.contains k

def Gov.rule_289f_1_1 (a : Gov) : Guard := .all [
  a.scope src_289f_1_1, .any [.neg (a.abs1 src_289f_1_1), a.placed]]

def Gov.rule_289f_1_2 (a : Gov) : Guard := .all [
  a.scope src_289f_1_2,
  .any [.check "Die Erklärung wird nicht im Internet veröffentlicht" (!a.onWebsite), .check "Die Internetseite ist öffentlich zugänglich" a.websitePublic]]

def Gov.rule_289f_1_3 (a : Gov) : Guard := .all [
  a.scope src_289f_1_3,
  .any [.check "Die Erklärung wird nicht im Internet veröffentlicht" (!a.onWebsite),
        .check "Der Lagebericht enthält eine Bezugnahme mit der Angabe der Internetseite" a.referenceWithUrl]]

/-- Pflichtangabe des Absatzes 2: Sie ist nicht veranlasst oder steht in der Erklärung. -/
def Gov.item (a : Gov) (src key : String) (triggers : List Guard) : Guard := .all [
  a.scope src,
  .any ([.neg (a.gate src)] ++ triggers ++ [.check s!"Die Angabe {key} steht in der Erklärung" (a.has key)])]

def Gov.rule_289f_2_1_1 (a : Gov) : Guard := a.item src_289f_2_1_1 "1" []
def Gov.rule_289f_2_1_1a (a : Gov) : Guard := a.item src_289f_2_1_1a "1a" []
def Gov.rule_289f_2_1_2 (a : Gov) : Guard := a.item src_289f_2_1_2 "2" []
def Gov.rule_289f_2_1_3 (a : Gov) : Guard := a.item src_289f_2_1_3 "3" []
def Gov.rule_289f_2_1_4 (a : Gov) : Guard := a.item src_289f_2_1_4 "4"
  [.neg (.fact "Die Gesellschaft ist verpflichtet, Zielgrößen für den Frauenanteil und Fristen festzulegen" a.targetsDuty [src_289f_2_1_4])]
def Gov.rule_289f_2_1_5 (a : Gov) : Guard := a.item src_289f_2_1_5 "5"
  [.neg (.fact "Die Gesellschaft hat bei der Besetzung des Aufsichtsrats einen Mindestanteil an Frauen und Männern einzuhalten" a.boardQuota [src_289f_2_1_5])]
def Gov.rule_289f_2_1_5a (a : Gov) : Guard := a.item src_289f_2_1_5a "5a"
  [.neg (.fact "Die Gesellschaft hat mindestens eine Frau und einen Mann als Vorstandsmitglied zu bestellen" a.executiveQuota [src_289f_2_1_5a])]
def Gov.rule_289f_2_1_6 (a : Gov) : Guard := a.item src_289f_2_1_6 "6"
  [.neg (a.large src_289f_2_1_6), .deny (.fact "Die Gesellschaft verfolgt ein Diversitätskonzept" a.diversityConcept [src_289f_2_1_6])]

def Gov.rule_289f_2_1 (a : Gov) : Guard := .all [
  a.scope src_289f_2_1, a.rule_289f_2_1_1, a.rule_289f_2_1_1a, a.rule_289f_2_1_2, a.rule_289f_2_1_3, a.rule_289f_2_1_4,
  a.rule_289f_2_1_5, a.rule_289f_2_1_5a, a.rule_289f_2_1_6]

def Gov.rule_289f_3_1 (a : Gov) : Guard := .all [
  a.scope src_289f_3_1,
  .any [.neg (.fact "Die Gesellschaft ist eine börsennotierte Kommanditgesellschaft auf Aktien" a.kgaaListed [src_289f_3_1]), a.placed]]

/-- Andere Kapitalgesellschaften mit Pflicht zur Festlegung von Zielgrößen. -/
def Gov.other (a : Gov) (src : String) : Guard := .all [
  .neg (a.gate src),
  .fact "Die Gesellschaft ist verpflichtet, Zielgrößen für den Frauenanteil und Fristen festzulegen" a.targetsDuty [src]]

def Gov.rule_289f_4_1 (a : Gov) : Guard := .all [
  a.scope src_289f_4_1,
  .any [.neg (.all [a.other src_289f_4_1, .fact "Die Gesellschaft hat einen Lagebericht aufzustellen" a.reportDue [src_289f_4_1]]),
        .all [a.placed, .check "Die Festlegungen und Begründungen stehen in der Erklärung" (a.has "4")]]]

def Gov.rule_289f_4_3 (a : Gov) : Guard := .all [
  a.scope src_289f_4_3,
  .any [.neg (.all [a.other src_289f_4_3, .deny (.fact "Die Gesellschaft hat einen Lagebericht aufzustellen" a.reportDue [src_289f_4_3])]),
        .all [.check "Die Erklärung ist auf der Internetseite veröffentlicht" (a.onWebsite && a.websitePublic),
              .check "Die Festlegungen und Begründungen stehen in der Erklärung" (a.has "4")],
        .all [.check "Ein Lagebericht mit der Erklärung ist offengelegt" a.disclosedReport,
              .check "Die Festlegungen und Begründungen stehen in der Erklärung" (a.has "4")]]]

def Gov.rule_289f_5_1 (a : Gov) : Guard := .all [
  a.scope src_289f_5_1,
  .any [.neg (a.gate src_289f_5_1), .neg (a.large src_289f_5_1),
        .fact "Die Gesellschaft verfolgt ein Diversitätskonzept" a.diversityConcept [src_289f_5_1],
        .check "Das Fehlen eines Diversitätskonzepts ist in der Erklärung erläutert" a.diversityExplained]]

/-! ### §§ 290, 291, 293: Pflicht zum Konzernabschluss und Befreiungen -/

/-- Stimmrechte nach § 290 Absatz 2 bis 4. -/
structure Votes where
  /-- Gesamtzahl aller Stimmrechte. -/
  total : Nat := 0
  /-- Stimmrechte aus eigenen Anteilen des Tochterunternehmens, seiner Tochterunternehmen oder Dritter für deren Rechnung (Absatz 4 Satz 2). -/
  treasury : Nat := 0
  /-- Stimmrechte aus den dem Mutterunternehmen gehörenden Anteilen. -/
  own : Nat := 0
  /-- Rechte anderer Tochterunternehmen und für Rechnung des Mutterunternehmens Handelnder (Absatz 3 Satz 1). -/
  subsidiary : Nat := 0
  /-- Rechte aufgrund einer Vereinbarung mit anderen Gesellschaftern (Absatz 3 Satz 2). -/
  agreement : Nat := 0
  /-- Rechte aus Anteilen, die für Rechnung eines anderen gehalten werden (Absatz 3 Satz 3 Nummer 1). -/
  forOthers : Nat := 0
  /-- Rechte aus als Sicherheit gehaltenen Anteilen (Absatz 3 Satz 3 Nummer 2). -/
  security : Nat := 0

/-- Dem Mutterunternehmen zustehende Stimmrechte nach Zurechnung, Hinzurechnung und Abzug. -/
def Votes.attributed (v : Votes) : Nat := (v.own + v.subsidiary + v.agreement) - (v.forOthers + v.security)

/-- Mehrheit: mehr als die Hälfte der Gesamtzahl abzüglich der Stimmrechte aus eigenen Anteilen. -/
def Votes.majority (v : Votes) : Bool := 0 < v.total - v.treasury && (v.total - v.treasury) < 2 * v.attributed

inductive Form where
  | ag | kgaa | gmbh | other
  deriving BEq, DecidableEq

structure Grp extends Ctx where
  stichtag : Day := date("2025-12-31")
  domesticSeat : Evidence := .unknown
  controlPossible : Evidence := .unknown
  votes : Votes := {}
  appointRight : Evidence := .unknown
  isShareholder : Evidence := .unknown
  controlContract : Evidence := .unknown
  spvRisks : Evidence := .unknown
  spvPurpose : Evidence := .unknown
  /-- Kapitalgesellschaft im Sinn des § 325 Absatz 4 Satz 1. -/
  capitalMarket325 : Evidence := .unknown
  /-- Tag, an dem Konzernabschluss und Konzernlagebericht aufgestellt waren. -/
  preparedOn : Option Day := none
  onlyExcludable296 : Evidence := .unknown
  parentInEea : Evidence := .unknown
  exemptingDisclosed : Evidence := .unknown
  exemptingLanguage : Option Lang := none
  includedInExempting : Evidence := .unknown
  exemptingStatementsOk : Evidence := .unknown
  exemptingReportOk : Evidence := .unknown
  annexName : Bool := false
  annexHint : Bool := false
  annexMethods : Bool := false
  exemptingWouldBeObliged : Evidence := .unknown
  marketUsed : Evidence := .unknown
  form : Form := .other
  /-- Anteil der Gesellschafter, die die Aufstellung beantragt haben, in vom Hundert. -/
  requestPercent : Nat := 0
  requestedOn : Option Day := none
  /-- Mutterunternehmen und einzubeziehende Tochterunternehmen am Abschlussstichtag, am vorhergehenden Stichtag. -/
  gross : List Figures := []
  grossPrior : List Figures := []
  /-- Zahlen eines aufzustellenden Konzernabschlusses am Abschlussstichtag, am vorhergehenden Stichtag. -/
  net : Option Figures := none
  netPrior : Option Figures := none
  priorExempt : Evidence := .unknown
  formation : Evidence := .unknown
  groupMarket : Evidence := .unknown
  specialSector : Evidence := .unknown

def Grp.timely (a : Grp) (months : Nat) : Bool :=
  match a.preparedOn with
  | some d => notAfter d (monthsAfter a.stichtag months)
  | none => false

def Grp.rule_290_2_1_1 (a : Grp) : Guard := .all [
  a.base src_290_2_1_1,
  .check "Dem Mutterunternehmen steht nach Zurechnung und Abzug die Mehrheit der Stimmrechte zu" a.votes.majority]

def Grp.rule_290_2_1_2 (a : Grp) : Guard := .all [
  a.base src_290_2_1_2,
  .fact "Dem Mutterunternehmen steht das Recht zu, die Mehrheit der Organmitglieder zu bestellen oder abzuberufen" a.appointRight [src_290_2_1_2],
  .fact "Das Mutterunternehmen ist gleichzeitig Gesellschafter" a.isShareholder [src_290_2_1_2]]

def Grp.rule_290_2_1_3 (a : Grp) : Guard := .all [
  a.base src_290_2_1_3,
  .fact "Dem Mutterunternehmen steht aufgrund eines Beherrschungsvertrags oder einer Satzungsbestimmung das Recht zu, die Finanz- und Geschäftspolitik zu bestimmen" a.controlContract [src_290_2_1_3]]

def Grp.rule_290_2_1_4 (a : Grp) : Guard := .all [
  a.base src_290_2_1_4,
  .fact "Das Mutterunternehmen trägt bei wirtschaftlicher Betrachtung die Mehrheit der Risiken und Chancen" a.spvRisks [src_290_2_1_4],
  .fact "Das Unternehmen dient der Erreichung eines eng begrenzten und genau definierten Ziels des Mutterunternehmens" a.spvPurpose [src_290_2_1_4]]

def Grp.control (a : Grp) (src : String) : Guard := .any [
  .fact "Das Mutterunternehmen kann auf ein anderes Unternehmen beherrschenden Einfluss ausüben" a.controlPossible [src],
  a.rule_290_2_1_1, a.rule_290_2_1_2, a.rule_290_2_1_3, a.rule_290_2_1_4]

def Grp.rule_290_5_1 (a : Grp) : Guard := .all [
  a.base src_290_5_1,
  .fact "Das Mutterunternehmen hat nur Tochterunternehmen, die gemäß § 296 nicht einbezogen zu werden brauchen" a.onlyExcludable296 [src_290_5_1]]

-- § 291
def Grp.rule_291_2_1_1 (a : Grp) : Guard := .all [
  a.base src_291_2_1_1,
  .fact "Das zu befreiende Mutterunternehmen und seine Tochterunternehmen sind in den befreienden Konzernabschluss einbezogen worden" a.includedInExempting [src_291_2_1_1]]

def Grp.rule_291_2_1_2 (a : Grp) : Guard := .all [
  a.base src_291_2_1_2,
  .fact "Der befreiende Konzernabschluss ist im Einklang mit der Richtlinie 2013/34/EU oder den in § 315e Absatz 1 bezeichneten Standards aufgestellt und im Einklang mit der Richtlinie 2006/43/EG geprüft" a.exemptingStatementsOk [src_291_2_1_2]]

def Grp.rule_291_2_1_3 (a : Grp) : Guard := .all [
  a.base src_291_2_1_3,
  .fact "Der befreiende Konzernlagebericht ist im Einklang mit der Richtlinie 2013/34/EU aufgestellt und im Einklang mit der Richtlinie 2006/43/EG geprüft" a.exemptingReportOk [src_291_2_1_3]]

def Grp.rule_291_2_1_4 (a : Grp) : Guard := .all [
  a.base src_291_2_1_4,
  .check "Der Anhang nennt Name und Sitz des Mutterunternehmens" a.annexName,
  .check "Der Anhang weist auf die Befreiung hin" a.annexHint,
  .check "Der Anhang erläutert die abweichend angewandten Bilanzierungs-, Bewertungs- und Konsolidierungsmethoden" a.annexMethods]

def Grp.minorityShare (a : Grp) : Bool :=
  match a.form with
  | .ag | .kgaa => 10 ≤ a.requestPercent
  | .gmbh => 20 ≤ a.requestPercent
  | .other => false

def Grp.requestInTime (a : Grp) : Bool :=
  match a.requestedOn with
  | some d => notAfter d (monthsBefore a.stichtag 6)
  | none => false

def Grp.minority (a : Grp) : Guard := .all [
  .check "Die antragstellenden Gesellschafter halten mindestens den nach der Rechtsform maßgeblichen Anteil" a.minorityShare,
  .check "Der Antrag ist spätestens sechs Monate vor Ablauf des Konzerngeschäftsjahrs gestellt" a.requestInTime]

def Grp.rule_291_3_1_1 (a : Grp) : Guard := .all [
  a.base src_291_3_1_1,
  .fact "Das zu befreiende Mutterunternehmen nimmt durch ausgegebene Wertpapiere einen organisierten Markt in Anspruch" a.marketUsed [src_291_3_1_1]]

def Grp.rule_291_3_1_2 (a : Grp) : Guard := .all [a.base src_291_3_1_2, a.minority]

def Grp.rule_291_3_1 (a : Grp) : Guard := .all [
  a.base src_291_3_1,
  .neg (.fact "Das zu befreiende Mutterunternehmen nimmt durch ausgegebene Wertpapiere einen organisierten Markt in Anspruch" a.marketUsed [src_291_3_1]),
  .neg a.minority]

def Grp.rule_291_1_2 (a : Grp) : Guard := .all [
  a.base src_291_1_2,
  .fact "Das aufstellende Unternehmen wäre als Kapitalgesellschaft mit Sitz in der Union oder im EWR zur Aufstellung eines Konzernabschlusses unter Einbeziehung des zu befreienden Mutterunternehmens verpflichtet" a.exemptingWouldBeObliged [src_291_1_2]]

def Grp.rule_291_1_1 (a : Grp) : Guard := .all [
  a.base src_291_1_1,
  .fact "Das Mutterunternehmen ist zugleich Tochterunternehmen eines Mutterunternehmens mit Sitz in der Union oder im EWR" a.parentInEea [src_291_1_1],
  .fact "Der befreiende Konzernabschluss und Konzernlagebericht samt Bestätigungsvermerk sind offengelegt" a.exemptingDisclosed [src_291_1_1],
  .check "Die Offenlegung erfolgt in deutscher oder englischer Sprache" (a.exemptingLanguage == some .de || a.exemptingLanguage == some .en),
  a.rule_291_2_1_1, a.rule_291_2_1_2, a.rule_291_2_1_3, a.rule_291_2_1_4, a.rule_291_1_2, a.rule_291_3_1]

-- § 293
def Grp.grossAt (fs : List Figures) : Bool := !fs.isEmpty && Figures.overAll fs 30000000 60000000 250 ≤ 1

def Grp.netAt (f : Option Figures) : Bool := f.any fun x => Figures.overAll [x] 25000000 50000000 250 ≤ 1

def Grp.allFigures (a : Grp) : List Figures := a.gross ++ a.grossPrior ++ a.net.toList ++ a.netPrior.toList

def Grp.datesOk (a : Grp) : Bool := a.allFigures.all Figures.fourDates

def Grp.grossBoth (a : Grp) : Bool := Grp.grossAt a.gross && Grp.grossAt a.grossPrior
def Grp.netBoth (a : Grp) : Bool := Grp.netAt a.net && Grp.netAt a.netPrior

def Grp.grossOne (a : Grp) : Bool := !a.gross.isEmpty && !a.grossPrior.isEmpty && Grp.grossAt a.gross != Grp.grossAt a.grossPrior
def Grp.netOne (a : Grp) : Bool := a.net.isSome && a.netPrior.isSome && Grp.netAt a.net != Grp.netAt a.netPrior

def Grp.blocked (a : Grp) (src : String) : Guard := .any [
  .fact "Das Mutterunternehmen oder ein einbezogenes Tochterunternehmen ist kapitalmarktorientiert im Sinn des § 264d" a.groupMarket [src],
  .fact "Das Mutterunternehmen oder ein einbezogenes Tochterunternehmen unterliegt den Vorschriften des Ersten oder Zweiten Unterabschnitts des Vierten Abschnitts" a.specialSector [src]]

def Grp.rule_293_5_1 (a : Grp) : Guard := .all [a.base src_293_5_1, a.blocked src_293_5_1]

def Grp.rule_293_1_1_1 (a : Grp) : Guard := .all [
  a.base src_293_1_1_1,
  .check "Die Arbeitnehmerzahlen sind aus den vier Zählstichtagen ermittelt" a.datesOk,
  .check "Mindestens zwei der drei Merkmale (30 000 000 Euro Bilanzsumme, 60 000 000 Euro Umsatzerlöse, 250 Arbeitnehmer) treffen nach der Summe aller Unternehmen an beiden Stichtagen zu" a.grossBoth]

def Grp.rule_293_1_1_2 (a : Grp) : Guard := .all [
  a.base src_293_1_1_2,
  .check "Die Arbeitnehmerzahlen sind aus den vier Zählstichtagen ermittelt" a.datesOk,
  .check "Mindestens zwei der drei Merkmale (25 000 000 Euro Bilanzsumme, 50 000 000 Euro Umsatzerlöse, 250 Arbeitnehmer) treffen im Konzernabschluss an beiden Stichtagen zu" a.netBoth]

def Grp.rule_293_1_1 (a : Grp) : Guard := .all [
  a.base src_293_1_1, .any [a.rule_293_1_1_1, a.rule_293_1_1_2], .neg (a.blocked src_293_1_1)]

def Grp.rule_293_1_2 (a : Grp) : Guard := .all [
  a.base src_293_1_2,
  .check "Die Arbeitnehmerzahlen sind aus den vier Zählstichtagen ermittelt" a.datesOk,
  .check "Die angesetzten Zahlen sind die Summe der vier Beschäftigtenzahlen ohne Auszubildende" (a.allFigures.all fun f => f.claimedStaff == some f.staffSum)]

def Grp.rule_293_2_1 (a : Grp) : Guard := .all [
  a.base src_293_2_1,
  .check "Die angesetzten Bilanzsummen sind die Summe der Posten A bis E ohne Fehlbetrag" (a.allFigures.all fun f => f.claimedBalance == some f.balanceSum)]

def Grp.rule_293_4_1 (a : Grp) : Guard := .all [
  a.base src_293_4_1,
  .check "Die Voraussetzungen des Absatzes 1 sind nur an einem der beiden Abschlussstichtage erfüllt" (a.grossOne || a.netOne),
  .fact "Das Mutterunternehmen war am vorhergehenden Abschlussstichtag von der Pflicht befreit" a.priorExempt [src_293_4_1],
  .neg (a.blocked src_293_4_1)]

def Grp.rule_293_4_2 (a : Grp) : Guard := .all [
  a.base src_293_4_2,
  .fact "Es liegt eine Umwandlung oder Neugründung vor und der Stichtag ist der erste danach" a.formation [src_293_4_2],
  .check "Die Arbeitnehmerzahlen sind aus den vier Zählstichtagen ermittelt" a.datesOk,
  .check "Die Voraussetzungen des Absatzes 1 liegen am ersten Abschlussstichtag vor" (Grp.grossAt a.gross || Grp.netAt a.net),
  .neg (a.blocked src_293_4_2)]

/-- Befreiungen von der Pflicht zur Aufstellung (§ 290 Absatz 5, §§ 291, 293). -/
def Grp.exempt (a : Grp) : Guard := .any [
  a.rule_290_5_1, a.rule_291_1_1, a.rule_293_1_1, a.rule_293_4_1, a.rule_293_4_2]

/-- Die Aufstellungspflicht nach § 290 Absatz 1 besteht. -/
def Grp.due (a : Grp) (src : String) : Guard := .all [
  .fact "Es handelt sich um eine Kapitalgesellschaft" a.capitalCompany [src],
  .fact "Das Mutterunternehmen hat seinen Sitz im Inland" a.domesticSeat [src],
  a.control src, .neg a.exempt]

def Grp.rule_290_1_1 (a : Grp) : Guard := .all [
  a.base src_290_1_1,
  .any [.neg (a.due src_290_1_1),
        .all [.check "Konzernabschluss und Konzernlagebericht sind aufgestellt" a.preparedOn.isSome,
              .check "Sie sind in den ersten fünf Monaten nach dem Stichtag aufgestellt" (a.timely 5)]]]

def Grp.rule_290_1_2 (a : Grp) : Guard := .all [
  a.base src_290_1_2,
  .any [.neg (.fact "Die Gesellschaft ist eine Kapitalgesellschaft im Sinn des § 325 Absatz 4 Satz 1" a.capitalMarket325 [src_290_1_2]),
        .neg (a.due src_290_1_2),
        .all [.check "Konzernabschluss und Konzernlagebericht sind aufgestellt" a.preparedOn.isSome,
              .check "Sie sind in den ersten vier Monaten nach dem Stichtag aufgestellt" (a.timely 4)]]]

/-! ### Findings -/

def Nf.findings289b (a : Nf) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "report-extended-by-non-financial-statement" [src_289b_1_1] "Der Lagebericht ist um die nichtfinanzielle Erklärung erweitert, oder die Pflicht besteht nicht oder ist befreit" a.rule_289b_1_1,
   b "large-by-paragraph-267-3-sentence-1" [src_289b_1_1_1] "Die Kapitalgesellschaft erfüllt an zwei aufeinanderfolgenden Stichtagen die Merkmale des § 267 Absatz 3 Satz 1" a.rule_289b_1_1_1,
   b "capital-market-oriented" [src_289b_1_1_2] "Die Kapitalgesellschaft ist kapitalmarktorientiert" a.rule_289b_1_1_2,
   b "more-than-500-employees" [src_289b_1_1_3] "Die Kapitalgesellschaft hat im Jahresdurchschnitt mehr als 500 Arbeitnehmer beschäftigt" a.rule_289b_1_1_3,
   b "two-year-rule-and-average-employees-apply" [src_289b_1_2] "Die Merkmale sind nach zwei Stichtagen und dem Durchschnitt der vier Zählstichtage geprüft" a.rule_289b_1_2,
   b "reference-only-if-own-section" [src_289b_1_3] "Auf Angaben an anderer Stelle des Lageberichts wird nur verwiesen, wenn die Erklärung einen besonderen Abschnitt bildet" a.rule_289b_1_3,
   b "exempt-if-included-in-parent-group-report" [src_289b_2_1] "Die Kapitalgesellschaft ist durch den Konzernlagebericht ihres Mutterunternehmens befreit" a.rule_289b_2_1,
   b "exempt-if-parent-publishes-separate-group-report" [src_289b_2_2] "Die Kapitalgesellschaft ist durch den öffentlich zugänglichen gesonderten Konzernbericht ihres Mutterunternehmens befreit" a.rule_289b_2_2,
   b "exemption-explained-in-the-management-report" [src_289b_2_3] "Die Befreiung ist im Lagebericht mit Mutterunternehmen, Fundstelle und Sprache erläutert, oder sie besteht nicht" a.rule_289b_2_3,
   b "exempt-by-separate-report" [src_289b_3_1] "Die Kapitalgesellschaft ist durch einen gesonderten nichtfinanziellen Bericht befreit" a.rule_289b_3_1,
   b "separate-report-meets-paragraph-289c" [src_289b_3_1_1] "Der gesonderte Bericht erfüllt die inhaltlichen Vorgaben des § 289c" a.rule_289b_3_1_1,
   b "separate-report-made-public" [src_289b_3_1_2] "Der gesonderte Bericht ist durch Offenlegung oder Veröffentlichung öffentlich zugänglich" a.rule_289b_3_1_2,
   b "disclosed-with-the-management-report" [src_289b_3_1_2_a] "Der gesonderte Bericht ist zusammen mit dem Lagebericht offengelegt" a.rule_289b_3_1_2_a,
   b "published-on-website-within-four-months-for-ten-years" [src_289b_3_1_2_b] "Der gesonderte Bericht ist fristgerecht, zehn Jahre lang und mit Bezugnahme im Lagebericht im Internet veröffentlicht" a.rule_289b_3_1_2_b,
   b "review-result-published-alike" [src_289b_4_1] "Die Beurteilung des Prüfungsergebnisses ist in gleicher Weise zugänglich gemacht, oder es gab keine inhaltliche Überprüfung" a.rule_289b_4_1]

def Content.findings289c (a : Content) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "business-model-described-briefly" [src_289c_1_1] "Das Geschäftsmodell ist kurz beschrieben" a.rule_289c_1_1,
   b "statement-covers-the-five-aspects" [src_289c_2_1] "Die Erklärung bezieht sich auf alle fünf Aspekte" a.rule_289c_2_1,
   b "environmental-matters-covered" [src_289c_2_1_1] "Die Erklärung bezieht sich auf Umweltbelange" a.rule_289c_2_1_1,
   b "employee-matters-covered" [src_289c_2_1_2] "Die Erklärung bezieht sich auf Arbeitnehmerbelange" a.rule_289c_2_1_2,
   b "social-matters-covered" [src_289c_2_1_3] "Die Erklärung bezieht sich auf Sozialbelange" a.rule_289c_2_1_3,
   b "respect-for-human-rights-covered" [src_289c_2_1_4] "Die Erklärung bezieht sich auf die Achtung der Menschenrechte" a.rule_289c_2_1_4,
   b "fight-against-corruption-and-bribery-covered" [src_289c_2_1_5] "Die Erklärung bezieht sich auf die Bekämpfung von Korruption und Bestechung" a.rule_289c_2_1_5,
   b "details-needed-for-understanding-per-aspect" [src_289c_3_1] "Zu jedem Aspekt sind die für das Verständnis erforderlichen Angaben gemacht" a.rule_289c_3_1,
   b "concepts-pursued-described" [src_289c_3_1_1] "Die verfolgten Konzepte sind beschrieben" a.rule_289c_3_1_1,
   b "results-of-the-concepts" [src_289c_3_1_2] "Die Ergebnisse der Konzepte sind angegeben" a.rule_289c_3_1_2,
   b "material-risks-of-own-activity" [src_289c_3_1_3] "Die wesentlichen Risiken der eigenen Geschäftstätigkeit sind angegeben" a.rule_289c_3_1_3,
   b "material-risks-of-business-relations" [src_289c_3_1_4] "Die wesentlichen Risiken der Geschäftsbeziehungen sind angegeben, soweit bedeutsam und verhältnismäßig" a.rule_289c_3_1_4,
   b "most-significant-non-financial-indicators" [src_289c_3_1_5] "Die bedeutsamsten nichtfinanziellen Leistungsindikatoren sind angegeben" a.rule_289c_3_1_5,
   b "references-to-annual-accounts-amounts" [src_289c_3_1_6] "Hinweise auf Beträge im Jahresabschluss sind gegeben, soweit erforderlich" a.rule_289c_3_1_6,
   b "no-concept-explained-clearly-and-with-reasons" [src_289c_4_1] "Wo kein Konzept verfolgt wird, ist dies klar und begründet erläutert" a.rule_289c_4_1]

def Content.findings289d (a : Content) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "frameworks-may-be-used" [src_289d_x_1] "Ein genutztes Rahmenwerk ist ein nationales, europäisches oder internationales" a.rule_289d_x_1,
   b "statement-says-whether-and-which-framework" [src_289d_x_2] "Die Erklärung gibt an, ob, welches Rahmenwerk oder warum keines genutzt wurde" a.rule_289d_x_2]

def Content.findings289e (a : Content) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "omission-for-future-developments-and-negotiations" [src_289e_1_1] "Es wird nichts weggelassen, oder das Weglassen ist nach Nummer 1 und 2 zulässig" a.rule_289e_1_1,
   b "reasonable-judgement-of-serious-disadvantage" [src_289e_1_1_1] "Die weggelassenen Angaben sind nach kaufmännischer Beurteilung geeignet, der Gesellschaft erheblich zu schaden" a.rule_289e_1_1_1,
   b "omission-does-not-prevent-balanced-understanding" [src_289e_1_1_2] "Das Weglassen verhindert ein ausgewogenes Verständnis nicht" a.rule_289e_1_1_2,
   b "omitted-details-included-in-the-next-statement" [src_289e_2_1] "Entfallene Gründe führen zur Aufnahme der Angaben in die folgende Erklärung" a.rule_289e_2_1]

def Gov.findings289f (a : Gov) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "governance-statement-in-a-separate-section" [src_289f_1_1] "Die Erklärung zur Unternehmensführung ist platziert, oder die Gesellschaft ist nicht verpflichtet" a.rule_289f_1_1,
   b "statement-may-be-published-on-the-website" [src_289f_1_2] "Eine Veröffentlichung im Internet ist öffentlich zugänglich" a.rule_289f_1_2,
   b "reference-to-the-website-in-the-management-report" [src_289f_1_3] "Bei Veröffentlichung im Internet enthält der Lagebericht eine Bezugnahme mit der Internetseite" a.rule_289f_1_3,
   b "statement-contents" [src_289f_2_1] "Die Erklärung enthält alle Angaben des Absatzes 2" a.rule_289f_2_1,
   b "declaration-under-paragraph-161-aktg" [src_289f_2_1_1] "Die Erklärung nach § 161 des Aktiengesetzes" a.rule_289f_2_1_1,
   b "reference-to-remuneration-report-website" [src_289f_2_1_1a] "Die Bezugnahme auf die Internetseite mit Vergütungsbericht und Vergütungssystem" a.rule_289f_2_1_1a,
   b "governance-practices-beyond-the-law" [src_289f_2_1_2] "Die Angaben zu Unternehmensführungspraktiken" a.rule_289f_2_1_2,
   b "working-methods-of-the-boards" [src_289f_2_1_3] "Die Beschreibung der Arbeitsweise von Vorstand und Aufsichtsrat" a.rule_289f_2_1_3,
   b "targets-for-the-share-of-women" [src_289f_2_1_4] "Die Festlegungen zum Frauenanteil, soweit eine Pflicht besteht" a.rule_289f_2_1_4,
   b "minimum-share-on-the-supervisory-board" [src_289f_2_1_5] "Die Angabe zum Mindestanteil im Aufsichtsrat, soweit eine Pflicht besteht" a.rule_289f_2_1_5,
   b "minimum-share-on-the-management-board" [src_289f_2_1_5a] "Die Angabe zur Besetzung des Vorstands, soweit eine Pflicht besteht" a.rule_289f_2_1_5a,
   b "diversity-concept" [src_289f_2_1_6] "Die Beschreibung des Diversitätskonzepts bei großen Gesellschaften" a.rule_289f_2_1_6,
   b "listed-partnership-limited-by-shares" [src_289f_3_1] "Die börsennotierte Kommanditgesellschaft auf Aktien hat die Erklärung platziert, oder sie ist nicht verpflichtet" a.rule_289f_3_1,
   b "other-companies-with-target-duties" [src_289f_4_1] "Andere Kapitalgesellschaften mit Zielgrößenpflicht haben die Erklärung im Lagebericht platziert und die Festlegungen angegeben" a.rule_289f_4_1,
   b "no-management-report-then-website-or-disclosure" [src_289f_4_3] "Ohne Lagebericht ist die Erklärung im Internet veröffentlicht oder mit einem Lagebericht offengelegt" a.rule_289f_4_3,
   b "no-diversity-concept-explained" [src_289f_5_1] "Wird kein Diversitätskonzept verfolgt, ist dies erläutert" a.rule_289f_5_1]

def Grp.findings290 (a : Grp) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "group-accounts-in-the-first-five-months" [src_290_1_1] "Konzernabschluss und Konzernlagebericht sind innerhalb von fünf Monaten aufgestellt, oder die Pflicht besteht nicht" a.rule_290_1_1,
   b "capital-market-companies-within-four-months" [src_290_1_2] "Die Gesellschaft im Sinn des § 325 Absatz 4 Satz 1 hat innerhalb von vier Monaten aufgestellt, oder die Pflicht besteht nicht" a.rule_290_1_2,
   b "majority-of-voting-rights" [src_290_2_1_1] "Dem Mutterunternehmen steht nach Zurechnung und Abzug die Mehrheit der Stimmrechte zu" a.rule_290_2_1_1,
   b "right-to-appoint-the-majority-of-the-board" [src_290_2_1_2] "Das Mutterunternehmen kann als Gesellschafter die Mehrheit der Organmitglieder bestellen oder abberufen" a.rule_290_2_1_2,
   b "control-agreement-or-articles" [src_290_2_1_3] "Dem Mutterunternehmen steht ein Beherrschungsrecht zu" a.rule_290_2_1_3,
   b "special-purpose-entity" [src_290_2_1_4] "Das Mutterunternehmen trägt die Mehrheit der Risiken und Chancen einer Zweckgesellschaft" a.rule_290_2_1_4,
   b "exempt-if-all-subsidiaries-may-be-left-out" [src_290_5_1] "Das Mutterunternehmen hat nur Tochterunternehmen, die nach § 296 nicht einbezogen zu werden brauchen" a.rule_290_5_1]

def Grp.findings291 (a : Grp) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "exempt-by-the-parents-group-accounts" [src_291_1_1] "Das Mutterunternehmen ist durch den Konzernabschluss seines Mutterunternehmens befreit" a.rule_291_1_1,
   b "any-enterprise-may-exempt" [src_291_1_2] "Das aufstellende Unternehmen wäre als Kapitalgesellschaft mit Sitz in der Union oder im EWR zur Aufstellung verpflichtet" a.rule_291_1_2,
   b "included-in-the-exempting-accounts" [src_291_2_1_1] "Das zu befreiende Mutterunternehmen und seine Tochterunternehmen sind einbezogen" a.rule_291_2_1_1,
   b "exempting-accounts-compliant-and-audited" [src_291_2_1_2] "Der befreiende Konzernabschluss ist richtlinienkonform aufgestellt und geprüft" a.rule_291_2_1_2,
   b "exempting-report-compliant-and-audited" [src_291_2_1_3] "Der befreiende Konzernlagebericht ist richtlinienkonform aufgestellt und geprüft" a.rule_291_2_1_3,
   b "annex-states-parent-exemption-and-methods" [src_291_2_1_4] "Der Anhang nennt das Mutterunternehmen, weist auf die Befreiung hin und erläutert abweichende Methoden" a.rule_291_2_1_4,
   b "exemption-not-blocked" [src_291_3_1] "Die Befreiung ist weder durch einen organisierten Markt noch durch einen Minderheitsantrag ausgeschlossen" a.rule_291_3_1,
   b "organised-market-blocks" [src_291_3_1_1] "Das zu befreiende Mutterunternehmen nimmt einen organisierten Markt in Anspruch (Ausschlussgrund)" a.rule_291_3_1_1,
   b "minority-request-blocks" [src_291_3_1_2] "Gesellschafter mit ausreichendem Anteil haben rechtzeitig die Aufstellung beantragt (Ausschlussgrund)" a.rule_291_3_1_2]

def Grp.findings293 (a : Grp) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "exempt-for-small-groups" [src_293_1_1] "Das Mutterunternehmen ist wegen der Größe des Konzerns befreit und die Sperre des Absatzes 5 greift nicht" a.rule_293_1_1,
   b "gross-method-two-of-three-at-two-year-ends" [src_293_1_1_1] "Nach der Bruttomethode treffen an zwei Stichtagen mindestens zwei der drei Merkmale zu" a.rule_293_1_1_1,
   b "net-method-two-of-three-at-two-year-ends" [src_293_1_1_2] "Nach der Nettomethode treffen an zwei Stichtagen mindestens zwei der drei Merkmale zu" a.rule_293_1_1_2,
   b "average-employees-as-in-paragraph-267-5" [src_293_1_2] "Die Arbeitnehmerzahl ist aus den vier Zählstichtagen ohne Auszubildende ermittelt" a.rule_293_1_2,
   b "balance-sheet-total-as-in-paragraph-267-4a" [src_293_2_1] "Die Bilanzsumme ist aus den Posten A bis E ohne Fehlbetrag ermittelt" a.rule_293_2_1,
   b "exempt-if-only-one-year-end-meets-the-test" [src_293_4_1] "Das Mutterunternehmen bleibt befreit, weil es am Vorjahresstichtag befreit war" a.rule_293_4_1,
   b "formation-and-conversion-as-in-paragraph-267-4" [src_293_4_2] "Bei Neugründung oder Umwandlung genügt der erste Stichtag" a.rule_293_4_2,
   b "capital-market-and-regulated-sectors-excluded" [src_293_5_1] "Die Sperre greift: Ein Unternehmen ist kapitalmarktorientiert oder unterliegt den Vorschriften des Vierten Abschnitts" a.rule_293_5_1]


namespace Examples

def evaluation : Moment := ⟨date("2026-12-13"), 0⟩

def ctx : Ctx :=
  { name := "Erklärungen und Konzernabschluss 2025", atTime := evaluation, pinnedVersionApplies := .yes, capitalCompany := .yes }

def staff (n : Nat) : List Headcount := [⟨n, 0⟩, ⟨n, 0⟩, ⟨n, 0⟩, ⟨n, 0⟩]

def staffApp (n a : Nat) : List Headcount := [⟨n, a⟩, ⟨n, a⟩, ⟨n, a⟩, ⟨n, a⟩]

/-- 30 000 000 Euro Bilanzsumme, 60 000 000 Euro Umsatzerlöse, 600 Arbeitnehmer: über den Grenzen des § 267 Absatz 2. -/
def big : Figures :=
  ({ fixedAssets := 20000000, currentAssets := 10000000, revenue := 60000000, quarters := staff 600 } : Figures).honest

def little : Figures :=
  ({ fixedAssets := 2000000, currentAssets := 1000000, revenue := 5000000, quarters := staff 40 } : Figures).honest

def mother : Figures :=
  ({ fixedAssets := 20000000, currentAssets := 5000000, revenue := 50000000, quarters := staff 400 } : Figures).honest

def daughter : Figures :=
  ({ fixedAssets := 15000000, revenue := 40000000, quarters := staff 300 } : Figures).honest

def smallMother : Figures :=
  ({ fixedAssets := 8000000, currentAssets := 2000000, revenue := 20000000, quarters := staff 100 } : Figures).honest

def smallDaughter : Figures :=
  ({ fixedAssets := 5000000, revenue := 15000000, quarters := staff 80 } : Figures).honest

def netSmall : Figures :=
  ({ fixedAssets := 10000000, currentAssets := 2000000, revenue := 30000000, quarters := staff 150 } : Figures).honest

def asp (x : Aspect) : AspectReport :=
  { aspect := x, covered := true, needed := .yes, concept := .yes, conceptDescribed := true, resultsGiven := true }

/-- Alle fünf Aspekte, einer davon abgewandelt. -/
def tweak (x : Aspect) (f : AspectReport → AspectReport) : List AspectReport :=
  Aspect.all.map fun y => if y == x then f (asp y) else asp y

/-- Große, kapitalmarktorientierte Gesellschaft mit 600 Arbeitnehmern an zwei Stichtagen; Erklärung im Lagebericht. -/
def nf : Nf :=
  { ctx with
    size := { current := big, prior := some big }, organisedMarket := .yes, admissionApplied := .no,
    stichtag := date("2025-12-31"), declaredInReport := true, ownSection := true, reviewed := .no }

def ct : Content :=
  { ctx with
    modelDescribed := true, aspects := Aspect.all.map asp, riskOwn := .yes, riskOwnGiven := true, riskBiz := .yes,
    riskBizRelevant := .yes, riskBizGiven := true, kpiRelevant := .yes, kpiGiven := true, amountsNeeded := .yes, amountsGiven := true,
    frameworkStated := true, frameworkUsed := true, frameworkKind := some .international, frameworkNamed := true }

def gv : Gov :=
  { ctx with
    stockCompany := .yes, listed := .yes, onlyOtherSecurities := .unknown, mtfOwnInitiative := .unknown, kgaaListed := .no,
    targetsDuty := .yes, boardQuota := .yes, executiveQuota := .yes, reportDue := .yes,
    size := { current := big, prior := some big }, diversityConcept := .yes, declInReport := true, separateSection := true,
    given := ["1", "1a", "2", "3", "4", "5", "5a", "6"] }

/-- Mutterunternehmen mit Mehrheit der Stimmrechte; zu groß für jede Befreiung. -/
def gr : Grp :=
  { ctx with
    stichtag := date("2025-12-31"), domesticSeat := .yes, controlPossible := .unknown, votes := { total := 100, own := 60 },
    appointRight := .no, isShareholder := .no, controlContract := .no, spvRisks := .no, spvPurpose := .no, capitalMarket325 := .no,
    preparedOn := some date("2026-04-30"), onlyExcludable296 := .no, parentInEea := .no, marketUsed := .no,
    gross := [mother, daughter], grossPrior := [mother, daughter], net := some big, netPrior := some big,
    priorExempt := .no, formation := .no, groupMarket := .no, specialSector := .no }

def gx : Grp :=
  { gr with
    parentInEea := .yes, exemptingDisclosed := .yes, exemptingLanguage := some .en, includedInExempting := .yes,
    exemptingStatementsOk := .yes, exemptingReportOk := .yes, annexName := true, annexHint := true, annexMethods := true,
    exemptingWouldBeObliged := .yes, form := .gmbh }

def gs : Grp :=
  { gr with gross := [smallMother, smallDaughter], grossPrior := [smallMother, smallDaughter], net := some netSmall, netPrior := some netSmall }


private def mkCase (note id description : String) (findings : List (Branch String)) (t : Option Tick) : PackageCase :=
  ⟨"hgb-sustainability-group-" ++ id, description, findings, t, [], [note]⟩

def in_289b_full : Nf := nf
def case_289b_full : PackageCase := mkCase "Geprüft sind Pflicht und Befreiungen des § 289b; Größe und Arbeitnehmerzahl werden aus Zahlen zweier Stichtage gerechnet, Kapitalmarktorientierung, Einbeziehung in Konzernberichte und Überprüfung sind Belege, die Frist der Veröffentlichung im Internet wird aus Tagen gerechnet." "289b-full" "Die große, kapitalmarktorientierte Gesellschaft mit über 500 Arbeitnehmern hat die Erklärung im Lagebericht." (in_289b_full.findings289b) in_289b_full.atTime.tick?
def in_289b_not_declared : Nf := ({ nf with declaredInReport := false } : Nf)
def case_289b_not_declared : PackageCase := mkCase "Geprüft sind Pflicht und Befreiungen des § 289b; Größe und Arbeitnehmerzahl werden aus Zahlen zweier Stichtage gerechnet, Kapitalmarktorientierung, Einbeziehung in Konzernberichte und Überprüfung sind Belege, die Frist der Veröffentlichung im Internet wird aus Tagen gerechnet." "289b-not-declared" "Die Pflicht besteht, der Lagebericht enthält keine Erklärung." (in_289b_not_declared.findings289b) in_289b_not_declared.atTime.tick?
def in_289b_small_company : Nf := ({ nf with size := { current := little, prior := some little }, declaredInReport := false } : Nf)
def case_289b_small_company : PackageCase := mkCase "Geprüft sind Pflicht und Befreiungen des § 289b; Größe und Arbeitnehmerzahl werden aus Zahlen zweier Stichtage gerechnet, Kapitalmarktorientierung, Einbeziehung in Konzernberichte und Überprüfung sind Belege, die Frist der Veröffentlichung im Internet wird aus Tagen gerechnet." "289b-small-company" "Die Gesellschaft ist klein, eine Erklärung fehlt." (in_289b_small_company.findings289b) in_289b_small_company.atTime.tick?
def in_289b_not_capital_market : Nf := ({ nf with organisedMarket := .no, admissionApplied := .no, declaredInReport := false } : Nf)
def case_289b_not_capital_market : PackageCase := mkCase "Geprüft sind Pflicht und Befreiungen des § 289b; Größe und Arbeitnehmerzahl werden aus Zahlen zweier Stichtage gerechnet, Kapitalmarktorientierung, Einbeziehung in Konzernberichte und Überprüfung sind Belege, die Frist der Veröffentlichung im Internet wird aus Tagen gerechnet." "289b-not-capital-market" "Die Gesellschaft nimmt keinen organisierten Markt in Anspruch und hat keine Zulassung beantragt." (in_289b_not_capital_market.findings289b) in_289b_not_capital_market.atTime.tick?
def in_289b_admission_applied : Nf := ({ nf with organisedMarket := .no, admissionApplied := .yes } : Nf)
def case_289b_admission_applied : PackageCase := mkCase "Geprüft sind Pflicht und Befreiungen des § 289b; Größe und Arbeitnehmerzahl werden aus Zahlen zweier Stichtage gerechnet, Kapitalmarktorientierung, Einbeziehung in Konzernberichte und Überprüfung sind Belege, die Frist der Veröffentlichung im Internet wird aus Tagen gerechnet." "289b-admission-applied" "Die Zulassung zum organisierten Markt ist beantragt; das genügt für die Kapitalmarktorientierung." (in_289b_admission_applied.findings289b) in_289b_admission_applied.atTime.tick?
def in_289b_exactly_500_employees : Nf := ({ nf with size := { current := { big with quarters := staff 500 }, prior := some { big with quarters := staff 500 } }, declaredInReport := false } : Nf)
def case_289b_exactly_500_employees : PackageCase := mkCase "Geprüft sind Pflicht und Befreiungen des § 289b; Größe und Arbeitnehmerzahl werden aus Zahlen zweier Stichtage gerechnet, Kapitalmarktorientierung, Einbeziehung in Konzernberichte und Überprüfung sind Belege, die Frist der Veröffentlichung im Internet wird aus Tagen gerechnet." "289b-exactly-500-employees" "Im Jahresdurchschnitt sind genau 500 Arbeitnehmer beschäftigt; mehr als 500 sind es nicht." (in_289b_exactly_500_employees.findings289b) in_289b_exactly_500_employees.atTime.tick?
def in_289b_apprentices_not_counted : Nf := ({ nf with size := { current := { big with quarters := staffApp 600 150 }, prior := some { big with quarters := staffApp 600 150 } }, declaredInReport := false } : Nf)
def case_289b_apprentices_not_counted : PackageCase := mkCase "Geprüft sind Pflicht und Befreiungen des § 289b; Größe und Arbeitnehmerzahl werden aus Zahlen zweier Stichtage gerechnet, Kapitalmarktorientierung, Einbeziehung in Konzernberichte und Überprüfung sind Belege, die Frist der Veröffentlichung im Internet wird aus Tagen gerechnet." "289b-apprentices-not-counted" "600 Beschäftigte, davon 150 Auszubildende je Stichtag: 450 Arbeitnehmer." (in_289b_apprentices_not_counted.findings289b) in_289b_apprentices_not_counted.atTime.tick?
def in_289b_only_current_year : Nf := ({ nf with size := { current := big, prior := some little, formation := .no }, declaredInReport := false } : Nf)
def case_289b_only_current_year : PackageCase := mkCase "Geprüft sind Pflicht und Befreiungen des § 289b; Größe und Arbeitnehmerzahl werden aus Zahlen zweier Stichtage gerechnet, Kapitalmarktorientierung, Einbeziehung in Konzernberichte und Überprüfung sind Belege, die Frist der Veröffentlichung im Internet wird aus Tagen gerechnet." "289b-only-current-year" "Die Merkmale liegen nur am letzten Stichtag vor, im Vorjahr war die Gesellschaft klein." (in_289b_only_current_year.findings289b) in_289b_only_current_year.atTime.tick?
def in_289b_first_year_after_formation : Nf := ({ nf with size := { current := big, prior := none, formation := .yes } } : Nf)
def case_289b_first_year_after_formation : PackageCase := mkCase "Geprüft sind Pflicht und Befreiungen des § 289b; Größe und Arbeitnehmerzahl werden aus Zahlen zweier Stichtage gerechnet, Kapitalmarktorientierung, Einbeziehung in Konzernberichte und Überprüfung sind Belege, die Frist der Veröffentlichung im Internet wird aus Tagen gerechnet." "289b-first-year-after-formation" "Neugründung: Am ersten Stichtag genügt das Vorliegen der Merkmale." (in_289b_first_year_after_formation.findings289b) in_289b_first_year_after_formation.atTime.tick?
def in_289b_figures_of_prior_year_missing : Nf := ({ nf with size := { current := big, prior := none }, declaredInReport := false } : Nf)
def case_289b_figures_of_prior_year_missing : PackageCase := mkCase "Geprüft sind Pflicht und Befreiungen des § 289b; Größe und Arbeitnehmerzahl werden aus Zahlen zweier Stichtage gerechnet, Kapitalmarktorientierung, Einbeziehung in Konzernberichte und Überprüfung sind Belege, die Frist der Veröffentlichung im Internet wird aus Tagen gerechnet." "289b-figures-of-prior-year-missing" "Die Zahlen des Vorjahres fehlen und eine Neugründung ist nicht festgestellt." (in_289b_figures_of_prior_year_missing.findings289b) in_289b_figures_of_prior_year_missing.atTime.tick?
def in_289b_reference_without_own_section : Nf := ({ nf with referencesElsewhere := true, ownSection := false } : Nf)
def case_289b_reference_without_own_section : PackageCase := mkCase "Geprüft sind Pflicht und Befreiungen des § 289b; Größe und Arbeitnehmerzahl werden aus Zahlen zweier Stichtage gerechnet, Kapitalmarktorientierung, Einbeziehung in Konzernberichte und Überprüfung sind Belege, die Frist der Veröffentlichung im Internet wird aus Tagen gerechnet." "289b-reference-without-own-section" "Die Erklärung verweist auf Angaben im Lagebericht und bildet keinen besonderen Abschnitt." (in_289b_reference_without_own_section.findings289b) in_289b_reference_without_own_section.atTime.tick?
def in_289b_reference_in_own_section : Nf := ({ nf with referencesElsewhere := true, ownSection := true } : Nf)
def case_289b_reference_in_own_section : PackageCase := mkCase "Geprüft sind Pflicht und Befreiungen des § 289b; Größe und Arbeitnehmerzahl werden aus Zahlen zweier Stichtage gerechnet, Kapitalmarktorientierung, Einbeziehung in Konzernberichte und Überprüfung sind Belege, die Frist der Veröffentlichung im Internet wird aus Tagen gerechnet." "289b-reference-in-own-section" "Die Erklärung bildet einen besonderen Abschnitt und verweist auf Angaben im Lagebericht." (in_289b_reference_in_own_section.findings289b) in_289b_reference_in_own_section.atTime.tick?
def in_289b_parent_group_report : Nf := ({ nf with declaredInReport := false, inParentGroupReport := .yes, groupReportCompliant := .yes, parentNamed := true, locationStated := true, language := some .en } : Nf)
def case_289b_parent_group_report : PackageCase := mkCase "Geprüft sind Pflicht und Befreiungen des § 289b; Größe und Arbeitnehmerzahl werden aus Zahlen zweier Stichtage gerechnet, Kapitalmarktorientierung, Einbeziehung in Konzernberichte und Überprüfung sind Belege, die Frist der Veröffentlichung im Internet wird aus Tagen gerechnet." "289b-parent-group-report" "Die Gesellschaft ist in einen richtlinienkonformen Konzernlagebericht mit Konzernerklärung einbezogen und erläutert dies." (in_289b_parent_group_report.findings289b) in_289b_parent_group_report.atTime.tick?
def in_289b_parent_group_report_unexplained : Nf := ({ nf with declaredInReport := false, inParentGroupReport := .yes, groupReportCompliant := .yes, parentNamed := false, locationStated := true, language := some .de } : Nf)
def case_289b_parent_group_report_unexplained : PackageCase := mkCase "Geprüft sind Pflicht und Befreiungen des § 289b; Größe und Arbeitnehmerzahl werden aus Zahlen zweier Stichtage gerechnet, Kapitalmarktorientierung, Einbeziehung in Konzernberichte und Überprüfung sind Belege, die Frist der Veröffentlichung im Internet wird aus Tagen gerechnet." "289b-parent-group-report-unexplained" "Die Befreiung besteht, der Lagebericht nennt das Mutterunternehmen nicht." (in_289b_parent_group_report_unexplained.findings289b) in_289b_parent_group_report_unexplained.atTime.tick?
def in_289b_parent_group_report_wrong_language : Nf := ({ nf with declaredInReport := false, inParentGroupReport := .yes, groupReportCompliant := .yes, parentNamed := true, locationStated := true, language := some .other } : Nf)
def case_289b_parent_group_report_wrong_language : PackageCase := mkCase "Geprüft sind Pflicht und Befreiungen des § 289b; Größe und Arbeitnehmerzahl werden aus Zahlen zweier Stichtage gerechnet, Kapitalmarktorientierung, Einbeziehung in Konzernberichte und Überprüfung sind Belege, die Frist der Veröffentlichung im Internet wird aus Tagen gerechnet." "289b-parent-group-report-wrong-language" "Die Befreiung besteht, der Bericht liegt weder in deutscher noch in englischer Sprache vor." (in_289b_parent_group_report_wrong_language.findings289b) in_289b_parent_group_report_wrong_language.atTime.tick?
def in_289b_parent_group_report_not_compliant : Nf := ({ nf with declaredInReport := false, inParentGroupReport := .yes, groupReportCompliant := .no } : Nf)
def case_289b_parent_group_report_not_compliant : PackageCase := mkCase "Geprüft sind Pflicht und Befreiungen des § 289b; Größe und Arbeitnehmerzahl werden aus Zahlen zweier Stichtage gerechnet, Kapitalmarktorientierung, Einbeziehung in Konzernberichte und Überprüfung sind Belege, die Frist der Veröffentlichung im Internet wird aus Tagen gerechnet." "289b-parent-group-report-not-compliant" "Der Konzernlagebericht entspricht nicht der Richtlinie oder enthält keine Konzernerklärung." (in_289b_parent_group_report_not_compliant.findings289b) in_289b_parent_group_report_not_compliant.atTime.tick?
def in_289b_not_included_in_a_group_report : Nf := ({ nf with declaredInReport := false, inParentGroupReport := .no, groupReportCompliant := .yes } : Nf)
def case_289b_not_included_in_a_group_report : PackageCase := mkCase "Geprüft sind Pflicht und Befreiungen des § 289b; Größe und Arbeitnehmerzahl werden aus Zahlen zweier Stichtage gerechnet, Kapitalmarktorientierung, Einbeziehung in Konzernberichte und Überprüfung sind Belege, die Frist der Veröffentlichung im Internet wird aus Tagen gerechnet." "289b-not-included-in-a-group-report" "Die Gesellschaft ist in keinen Konzernlagebericht einbezogen." (in_289b_not_included_in_a_group_report.findings289b) in_289b_not_included_in_a_group_report.atTime.tick?
def in_289b_parent_separate_group_report : Nf := ({ nf with declaredInReport := false, inParentGroupReport := .yes, groupReportCompliant := .no, separateGroupReportPublic := .yes, parentNamed := true, locationStated := true, language := some .en } : Nf)
def case_289b_parent_separate_group_report : PackageCase := mkCase "Geprüft sind Pflicht und Befreiungen des § 289b; Größe und Arbeitnehmerzahl werden aus Zahlen zweier Stichtage gerechnet, Kapitalmarktorientierung, Einbeziehung in Konzernberichte und Überprüfung sind Belege, die Frist der Veröffentlichung im Internet wird aus Tagen gerechnet." "289b-parent-separate-group-report" "Das Mutterunternehmen erstellt einen gesonderten Konzernbericht und macht ihn öffentlich zugänglich." (in_289b_parent_separate_group_report.findings289b) in_289b_parent_separate_group_report.atTime.tick?
def in_289b_separate_report_with_management_report : Nf := ({ nf with declaredInReport := false, separateReport := .yes, separateMeetsContent := .yes, withManagementReport := .yes } : Nf)
def case_289b_separate_report_with_management_report : PackageCase := mkCase "Geprüft sind Pflicht und Befreiungen des § 289b; Größe und Arbeitnehmerzahl werden aus Zahlen zweier Stichtage gerechnet, Kapitalmarktorientierung, Einbeziehung in Konzernberichte und Überprüfung sind Belege, die Frist der Veröffentlichung im Internet wird aus Tagen gerechnet." "289b-separate-report-with-management-report" "Die Gesellschaft legt einen gesonderten Bericht zusammen mit dem Lagebericht offen." (in_289b_separate_report_with_management_report.findings289b) in_289b_separate_report_with_management_report.atTime.tick?
def in_289b_separate_report_on_website : Nf := ({ nf with declaredInReport := false, separateReport := .yes, separateMeetsContent := .yes, withManagementReport := .no, websiteOn := some date("2026-04-30"), websiteUntil := some date("2036-04-29"), managementReportRefersToSite := true } : Nf)
def case_289b_separate_report_on_website : PackageCase := mkCase "Geprüft sind Pflicht und Befreiungen des § 289b; Größe und Arbeitnehmerzahl werden aus Zahlen zweier Stichtage gerechnet, Kapitalmarktorientierung, Einbeziehung in Konzernberichte und Überprüfung sind Belege, die Frist der Veröffentlichung im Internet wird aus Tagen gerechnet." "289b-separate-report-on-website" "Der gesonderte Bericht steht am letzten Tag der Frist im Internet, zehn Jahre lang, mit Bezugnahme im Lagebericht." (in_289b_separate_report_on_website.findings289b) in_289b_separate_report_on_website.atTime.tick?
def in_289b_website_one_day_late : Nf := ({ nf with declaredInReport := false, separateReport := .yes, separateMeetsContent := .yes, withManagementReport := .no, websiteOn := some date("2026-05-01"), websiteUntil := some date("2036-04-30"), managementReportRefersToSite := true } : Nf)
def case_289b_website_one_day_late : PackageCase := mkCase "Geprüft sind Pflicht und Befreiungen des § 289b; Größe und Arbeitnehmerzahl werden aus Zahlen zweier Stichtage gerechnet, Kapitalmarktorientierung, Einbeziehung in Konzernberichte und Überprüfung sind Belege, die Frist der Veröffentlichung im Internet wird aus Tagen gerechnet." "289b-website-one-day-late" "Der gesonderte Bericht ist einen Tag zu spät veröffentlicht." (in_289b_website_one_day_late.findings289b) in_289b_website_one_day_late.atTime.tick?
def in_289b_website_retention_one_day_short : Nf := ({ nf with declaredInReport := false, separateReport := .yes, separateMeetsContent := .yes, withManagementReport := .no, websiteOn := some date("2026-04-30"), websiteUntil := some date("2036-04-28"), managementReportRefersToSite := true } : Nf)
def case_289b_website_retention_one_day_short : PackageCase := mkCase "Geprüft sind Pflicht und Befreiungen des § 289b; Größe und Arbeitnehmerzahl werden aus Zahlen zweier Stichtage gerechnet, Kapitalmarktorientierung, Einbeziehung in Konzernberichte und Überprüfung sind Belege, die Frist der Veröffentlichung im Internet wird aus Tagen gerechnet." "289b-website-retention-one-day-short" "Der gesonderte Bericht bleibt einen Tag weniger als zehn Jahre im Internet." (in_289b_website_retention_one_day_short.findings289b) in_289b_website_retention_one_day_short.atTime.tick?
def in_289b_website_without_reference : Nf := ({ nf with declaredInReport := false, separateReport := .yes, separateMeetsContent := .yes, withManagementReport := .no, websiteOn := some date("2026-04-30"), websiteUntil := some date("2036-04-29"), managementReportRefersToSite := false } : Nf)
def case_289b_website_without_reference : PackageCase := mkCase "Geprüft sind Pflicht und Befreiungen des § 289b; Größe und Arbeitnehmerzahl werden aus Zahlen zweier Stichtage gerechnet, Kapitalmarktorientierung, Einbeziehung in Konzernberichte und Überprüfung sind Belege, die Frist der Veröffentlichung im Internet wird aus Tagen gerechnet." "289b-website-without-reference" "Der Lagebericht nimmt auf die Veröffentlichung im Internet nicht Bezug." (in_289b_website_without_reference.findings289b) in_289b_website_without_reference.atTime.tick?
def in_289b_separate_report_content_lacking : Nf := ({ nf with declaredInReport := false, separateReport := .yes, separateMeetsContent := .no, withManagementReport := .yes } : Nf)
def case_289b_separate_report_content_lacking : PackageCase := mkCase "Geprüft sind Pflicht und Befreiungen des § 289b; Größe und Arbeitnehmerzahl werden aus Zahlen zweier Stichtage gerechnet, Kapitalmarktorientierung, Einbeziehung in Konzernberichte und Überprüfung sind Belege, die Frist der Veröffentlichung im Internet wird aus Tagen gerechnet." "289b-separate-report-content-lacking" "Der gesonderte Bericht erfüllt die Vorgaben des § 289c nicht." (in_289b_separate_report_content_lacking.findings289b) in_289b_separate_report_content_lacking.atTime.tick?
def in_289b_separate_report_not_public : Nf := ({ nf with declaredInReport := false, separateReport := .yes, separateMeetsContent := .yes, withManagementReport := .no } : Nf)
def case_289b_separate_report_not_public : PackageCase := mkCase "Geprüft sind Pflicht und Befreiungen des § 289b; Größe und Arbeitnehmerzahl werden aus Zahlen zweier Stichtage gerechnet, Kapitalmarktorientierung, Einbeziehung in Konzernberichte und Überprüfung sind Belege, die Frist der Veröffentlichung im Internet wird aus Tagen gerechnet." "289b-separate-report-not-public" "Der gesonderte Bericht ist weder offengelegt noch im Internet veröffentlicht." (in_289b_separate_report_not_public.findings289b) in_289b_separate_report_not_public.atTime.tick?
def in_289b_review_published : Nf := ({ nf with reviewed := .yes, reviewPublishedAlike := true } : Nf)
def case_289b_review_published : PackageCase := mkCase "Geprüft sind Pflicht und Befreiungen des § 289b; Größe und Arbeitnehmerzahl werden aus Zahlen zweier Stichtage gerechnet, Kapitalmarktorientierung, Einbeziehung in Konzernberichte und Überprüfung sind Belege, die Frist der Veröffentlichung im Internet wird aus Tagen gerechnet." "289b-review-published" "Die Erklärung ist inhaltlich überprüft, die Beurteilung ist in gleicher Weise zugänglich." (in_289b_review_published.findings289b) in_289b_review_published.atTime.tick?
def in_289b_review_not_published : Nf := ({ nf with reviewed := .yes, reviewPublishedAlike := false } : Nf)
def case_289b_review_not_published : PackageCase := mkCase "Geprüft sind Pflicht und Befreiungen des § 289b; Größe und Arbeitnehmerzahl werden aus Zahlen zweier Stichtage gerechnet, Kapitalmarktorientierung, Einbeziehung in Konzernberichte und Überprüfung sind Belege, die Frist der Veröffentlichung im Internet wird aus Tagen gerechnet." "289b-review-not-published" "Die Erklärung ist inhaltlich überprüft, die Beurteilung ist nicht zugänglich." (in_289b_review_not_published.findings289b) in_289b_review_not_published.atTime.tick?
def in_289b_not_corporation : Nf := ({ nf with capitalCompany := .no } : Nf)
def case_289b_not_corporation : PackageCase := mkCase "Geprüft sind Pflicht und Befreiungen des § 289b; Größe und Arbeitnehmerzahl werden aus Zahlen zweier Stichtage gerechnet, Kapitalmarktorientierung, Einbeziehung in Konzernberichte und Überprüfung sind Belege, die Frist der Veröffentlichung im Internet wird aus Tagen gerechnet." "289b-not-corporation" "Die Gesellschaft ist keine Kapitalgesellschaft." (in_289b_not_corporation.findings289b) in_289b_not_corporation.atTime.tick?
def in_289b_other_version : Nf := ({ nf with pinnedVersionApplies := .no } : Nf)
def case_289b_other_version : PackageCase := mkCase "Geprüft sind Pflicht und Befreiungen des § 289b; Größe und Arbeitnehmerzahl werden aus Zahlen zweier Stichtage gerechnet, Kapitalmarktorientierung, Einbeziehung in Konzernberichte und Überprüfung sind Belege, die Frist der Veröffentlichung im Internet wird aus Tagen gerechnet." "289b-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_289b_other_version.findings289b) in_289b_other_version.atTime.tick?

def in_289c_full : Content := ct
def case_289c_full : PackageCase := mkCase "Geprüft ist der Inhalt der nichtfinanziellen Erklärung nach § 289c; ob Angaben erforderlich sind und ob ein Konzept verfolgt wird, sind Belege je Aspekt, das Vorhandensein der Angaben ist Eingabe." "289c-full" "Die Erklärung beschreibt das Geschäftsmodell, behandelt alle Aspekte und macht alle Angaben." (in_289c_full.findings289c) in_289c_full.atTime.tick?
def in_289c_model_missing : Content := ({ ct with modelDescribed := false } : Content)
def case_289c_model_missing : PackageCase := mkCase "Geprüft ist der Inhalt der nichtfinanziellen Erklärung nach § 289c; ob Angaben erforderlich sind und ob ein Konzept verfolgt wird, sind Belege je Aspekt, das Vorhandensein der Angaben ist Eingabe." "289c-model-missing" "Das Geschäftsmodell ist nicht beschrieben." (in_289c_model_missing.findings289c) in_289c_model_missing.atTime.tick?
def in_289c_aspect_not_covered : Content := ({ ct with aspects := tweak .corruption fun r => { r with covered := false } } : Content)
def case_289c_aspect_not_covered : PackageCase := mkCase "Geprüft ist der Inhalt der nichtfinanziellen Erklärung nach § 289c; ob Angaben erforderlich sind und ob ein Konzept verfolgt wird, sind Belege je Aspekt, das Vorhandensein der Angaben ist Eingabe." "289c-aspect-not-covered" "Die Erklärung bezieht sich nicht auf die Bekämpfung von Korruption und Bestechung." (in_289c_aspect_not_covered.findings289c) in_289c_aspect_not_covered.atTime.tick?
def in_289c_aspects_incomplete : Content := ({ ct with aspects := (Aspect.all.take 4).map asp } : Content)
def case_289c_aspects_incomplete : PackageCase := mkCase "Geprüft ist der Inhalt der nichtfinanziellen Erklärung nach § 289c; ob Angaben erforderlich sind und ob ein Konzept verfolgt wird, sind Belege je Aspekt, das Vorhandensein der Angaben ist Eingabe." "289c-aspects-incomplete" "Es sind nur vier Aspekte geführt." (in_289c_aspects_incomplete.findings289c) in_289c_aspects_incomplete.atTime.tick?
def in_289c_concept_not_described : Content := ({ ct with aspects := tweak .environment fun r => { r with conceptDescribed := false } } : Content)
def case_289c_concept_not_described : PackageCase := mkCase "Geprüft ist der Inhalt der nichtfinanziellen Erklärung nach § 289c; ob Angaben erforderlich sind und ob ein Konzept verfolgt wird, sind Belege je Aspekt, das Vorhandensein der Angaben ist Eingabe." "289c-concept-not-described" "Das Umweltkonzept ist nicht beschrieben." (in_289c_concept_not_described.findings289c) in_289c_concept_not_described.atTime.tick?
def in_289c_results_missing : Content := ({ ct with aspects := tweak .employees fun r => { r with resultsGiven := false } } : Content)
def case_289c_results_missing : PackageCase := mkCase "Geprüft ist der Inhalt der nichtfinanziellen Erklärung nach § 289c; ob Angaben erforderlich sind und ob ein Konzept verfolgt wird, sind Belege je Aspekt, das Vorhandensein der Angaben ist Eingabe." "289c-results-missing" "Die Ergebnisse des Arbeitnehmerkonzepts fehlen." (in_289c_results_missing.findings289c) in_289c_results_missing.atTime.tick?
def in_289c_no_concept_explained : Content := ({ ct with aspects := tweak .social fun r => { r with concept := .no, conceptDescribed := false, resultsGiven := false, noConceptExplained := true } } : Content)
def case_289c_no_concept_explained : PackageCase := mkCase "Geprüft ist der Inhalt der nichtfinanziellen Erklärung nach § 289c; ob Angaben erforderlich sind und ob ein Konzept verfolgt wird, sind Belege je Aspekt, das Vorhandensein der Angaben ist Eingabe." "289c-no-concept-explained" "Zu den Sozialbelangen wird kein Konzept verfolgt; dies ist klar und begründet erläutert." (in_289c_no_concept_explained.findings289c) in_289c_no_concept_explained.atTime.tick?
def in_289c_no_concept_unexplained : Content := ({ ct with aspects := tweak .social fun r => { r with concept := .no, conceptDescribed := false, resultsGiven := false, noConceptExplained := false } } : Content)
def case_289c_no_concept_unexplained : PackageCase := mkCase "Geprüft ist der Inhalt der nichtfinanziellen Erklärung nach § 289c; ob Angaben erforderlich sind und ob ein Konzept verfolgt wird, sind Belege je Aspekt, das Vorhandensein der Angaben ist Eingabe." "289c-no-concept-unexplained" "Zu den Sozialbelangen wird kein Konzept verfolgt, eine Erläuterung fehlt." (in_289c_no_concept_unexplained.findings289c) in_289c_no_concept_unexplained.atTime.tick?
def in_289c_concept_unknown : Content := ({ ct with aspects := tweak .humanRights fun r => { r with concept := .unknown, conceptDescribed := false, resultsGiven := false } } : Content)
def case_289c_concept_unknown : PackageCase := mkCase "Geprüft ist der Inhalt der nichtfinanziellen Erklärung nach § 289c; ob Angaben erforderlich sind und ob ein Konzept verfolgt wird, sind Belege je Aspekt, das Vorhandensein der Angaben ist Eingabe." "289c-concept-unknown" "Ob zu den Menschenrechten ein Konzept verfolgt wird, ist nicht festgestellt; nichts ist beschrieben." (in_289c_concept_unknown.findings289c) in_289c_concept_unknown.atTime.tick?
def in_289c_details_not_needed : Content := ({ ct with aspects := tweak .humanRights fun r => { r with needed := .no, conceptDescribed := false, resultsGiven := false } } : Content)
def case_289c_details_not_needed : PackageCase := mkCase "Geprüft ist der Inhalt der nichtfinanziellen Erklärung nach § 289c; ob Angaben erforderlich sind und ob ein Konzept verfolgt wird, sind Belege je Aspekt, das Vorhandensein der Angaben ist Eingabe." "289c-details-not-needed" "Zu den Menschenrechten sind Angaben für das Verständnis nicht erforderlich." (in_289c_details_not_needed.findings289c) in_289c_details_not_needed.atTime.tick?
def in_289c_need_unknown : Content := ({ ct with aspects := tweak .humanRights fun r => { r with needed := .unknown, conceptDescribed := false, resultsGiven := false } } : Content)
def case_289c_need_unknown : PackageCase := mkCase "Geprüft ist der Inhalt der nichtfinanziellen Erklärung nach § 289c; ob Angaben erforderlich sind und ob ein Konzept verfolgt wird, sind Belege je Aspekt, das Vorhandensein der Angaben ist Eingabe." "289c-need-unknown" "Ob Angaben zu den Menschenrechten erforderlich sind, ist nicht festgestellt; nichts ist beschrieben." (in_289c_need_unknown.findings289c) in_289c_need_unknown.atTime.tick?
def in_289c_own_risks_missing : Content := ({ ct with riskOwnGiven := false } : Content)
def case_289c_own_risks_missing : PackageCase := mkCase "Geprüft ist der Inhalt der nichtfinanziellen Erklärung nach § 289c; ob Angaben erforderlich sind und ob ein Konzept verfolgt wird, sind Belege je Aspekt, das Vorhandensein der Angaben ist Eingabe." "289c-own-risks-missing" "Die wesentlichen Risiken der eigenen Geschäftstätigkeit fehlen." (in_289c_own_risks_missing.findings289c) in_289c_own_risks_missing.atTime.tick?
def in_289c_business_risks_missing : Content := ({ ct with riskBizGiven := false } : Content)
def case_289c_business_risks_missing : PackageCase := mkCase "Geprüft ist der Inhalt der nichtfinanziellen Erklärung nach § 289c; ob Angaben erforderlich sind und ob ein Konzept verfolgt wird, sind Belege je Aspekt, das Vorhandensein der Angaben ist Eingabe." "289c-business-risks-missing" "Die wesentlichen Risiken der Geschäftsbeziehungen fehlen." (in_289c_business_risks_missing.findings289c) in_289c_business_risks_missing.atTime.tick?
def in_289c_business_risks_disproportionate : Content := ({ ct with riskBizRelevant := .no, riskBizGiven := false } : Content)
def case_289c_business_risks_disproportionate : PackageCase := mkCase "Geprüft ist der Inhalt der nichtfinanziellen Erklärung nach § 289c; ob Angaben erforderlich sind und ob ein Konzept verfolgt wird, sind Belege je Aspekt, das Vorhandensein der Angaben ist Eingabe." "289c-business-risks-disproportionate" "Die Berichterstattung über Risiken der Geschäftsbeziehungen ist unverhältnismäßig." (in_289c_business_risks_disproportionate.findings289c) in_289c_business_risks_disproportionate.atTime.tick?
def in_289c_indicators_missing : Content := ({ ct with kpiGiven := false } : Content)
def case_289c_indicators_missing : PackageCase := mkCase "Geprüft ist der Inhalt der nichtfinanziellen Erklärung nach § 289c; ob Angaben erforderlich sind und ob ein Konzept verfolgt wird, sind Belege je Aspekt, das Vorhandensein der Angaben ist Eingabe." "289c-indicators-missing" "Die bedeutsamsten Leistungsindikatoren fehlen." (in_289c_indicators_missing.findings289c) in_289c_indicators_missing.atTime.tick?
def in_289c_amounts_missing : Content := ({ ct with amountsGiven := false } : Content)
def case_289c_amounts_missing : PackageCase := mkCase "Geprüft ist der Inhalt der nichtfinanziellen Erklärung nach § 289c; ob Angaben erforderlich sind und ob ein Konzept verfolgt wird, sind Belege je Aspekt, das Vorhandensein der Angaben ist Eingabe." "289c-amounts-missing" "Die erforderlichen Hinweise auf Beträge im Jahresabschluss fehlen." (in_289c_amounts_missing.findings289c) in_289c_amounts_missing.atTime.tick?
def in_289c_amounts_not_needed : Content := ({ ct with amountsNeeded := .no, amountsGiven := false } : Content)
def case_289c_amounts_not_needed : PackageCase := mkCase "Geprüft ist der Inhalt der nichtfinanziellen Erklärung nach § 289c; ob Angaben erforderlich sind und ob ein Konzept verfolgt wird, sind Belege je Aspekt, das Vorhandensein der Angaben ist Eingabe." "289c-amounts-not-needed" "Hinweise auf Beträge sind für das Verständnis nicht erforderlich." (in_289c_amounts_not_needed.findings289c) in_289c_amounts_not_needed.atTime.tick?
def in_289c_not_corporation : Content := ({ ct with capitalCompany := .no } : Content)
def case_289c_not_corporation : PackageCase := mkCase "Geprüft ist der Inhalt der nichtfinanziellen Erklärung nach § 289c; ob Angaben erforderlich sind und ob ein Konzept verfolgt wird, sind Belege je Aspekt, das Vorhandensein der Angaben ist Eingabe." "289c-not-corporation" "Die Gesellschaft ist keine Kapitalgesellschaft." (in_289c_not_corporation.findings289c) in_289c_not_corporation.atTime.tick?
def in_289c_other_version : Content := ({ ct with pinnedVersionApplies := .no } : Content)
def case_289c_other_version : PackageCase := mkCase "Geprüft ist der Inhalt der nichtfinanziellen Erklärung nach § 289c; ob Angaben erforderlich sind und ob ein Konzept verfolgt wird, sind Belege je Aspekt, das Vorhandensein der Angaben ist Eingabe." "289c-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_289c_other_version.findings289c) in_289c_other_version.atTime.tick?

def in_289d_full : Content := ct
def case_289d_full : PackageCase := mkCase "Geprüft sind Zulässigkeit und Angabe eines Rahmenwerks nach § 289d; die Nutzung und ihre Angabe sind Eingaben." "289d-full" "Ein internationales Rahmenwerk ist genutzt und benannt." (in_289d_full.findings289d) in_289d_full.atTime.tick?
def in_289d_national_framework : Content := ({ ct with frameworkKind := some .national } : Content)
def case_289d_national_framework : PackageCase := mkCase "Geprüft sind Zulässigkeit und Angabe eines Rahmenwerks nach § 289d; die Nutzung und ihre Angabe sind Eingaben." "289d-national-framework" "Ein nationales Rahmenwerk ist genutzt und benannt." (in_289d_national_framework.findings289d) in_289d_national_framework.atTime.tick?
def in_289d_use_not_stated : Content := ({ ct with frameworkStated := false } : Content)
def case_289d_use_not_stated : PackageCase := mkCase "Geprüft sind Zulässigkeit und Angabe eines Rahmenwerks nach § 289d; die Nutzung und ihre Angabe sind Eingaben." "289d-use-not-stated" "Die Erklärung sagt nicht, ob ein Rahmenwerk genutzt wurde." (in_289d_use_not_stated.findings289d) in_289d_use_not_stated.atTime.tick?
def in_289d_framework_not_named : Content := ({ ct with frameworkNamed := false } : Content)
def case_289d_framework_not_named : PackageCase := mkCase "Geprüft sind Zulässigkeit und Angabe eines Rahmenwerks nach § 289d; die Nutzung und ihre Angabe sind Eingaben." "289d-framework-not-named" "Ein Rahmenwerk ist genutzt, aber nicht benannt." (in_289d_framework_not_named.findings289d) in_289d_framework_not_named.atTime.tick?
def in_289d_unrecognised_framework : Content := ({ ct with frameworkKind := none } : Content)
def case_289d_unrecognised_framework : PackageCase := mkCase "Geprüft sind Zulässigkeit und Angabe eines Rahmenwerks nach § 289d; die Nutzung und ihre Angabe sind Eingaben." "289d-unrecognised-framework" "Das genutzte Rahmenwerk ist keiner der drei Arten zuzuordnen." (in_289d_unrecognised_framework.findings289d) in_289d_unrecognised_framework.atTime.tick?
def in_289d_no_framework_with_reason : Content := ({ ct with frameworkUsed := false, frameworkKind := none, frameworkNamed := false, noFrameworkReason := true } : Content)
def case_289d_no_framework_with_reason : PackageCase := mkCase "Geprüft sind Zulässigkeit und Angabe eines Rahmenwerks nach § 289d; die Nutzung und ihre Angabe sind Eingaben." "289d-no-framework-with-reason" "Es ist kein Rahmenwerk genutzt, der Grund ist angegeben." (in_289d_no_framework_with_reason.findings289d) in_289d_no_framework_with_reason.atTime.tick?
def in_289d_no_framework_without_reason : Content := ({ ct with frameworkUsed := false, frameworkKind := none, frameworkNamed := false, noFrameworkReason := false } : Content)
def case_289d_no_framework_without_reason : PackageCase := mkCase "Geprüft sind Zulässigkeit und Angabe eines Rahmenwerks nach § 289d; die Nutzung und ihre Angabe sind Eingaben." "289d-no-framework-without-reason" "Es ist kein Rahmenwerk genutzt, der Grund fehlt." (in_289d_no_framework_without_reason.findings289d) in_289d_no_framework_without_reason.atTime.tick?
def in_289d_not_corporation : Content := ({ ct with capitalCompany := .no } : Content)
def case_289d_not_corporation : PackageCase := mkCase "Geprüft sind Zulässigkeit und Angabe eines Rahmenwerks nach § 289d; die Nutzung und ihre Angabe sind Eingaben." "289d-not-corporation" "Die Gesellschaft ist keine Kapitalgesellschaft." (in_289d_not_corporation.findings289d) in_289d_not_corporation.atTime.tick?

def in_289e_nothing_omitted : Content := ct
def case_289e_nothing_omitted : PackageCase := mkCase "Geprüft ist das Weglassen nachteiliger Angaben nach § 289e; Nachteil, Verständnis und Entfallen der Gründe sind Belege." "289e-nothing-omitted" "Es wird nichts weggelassen." (in_289e_nothing_omitted.findings289e) in_289e_nothing_omitted.atTime.tick?
def in_289e_omitted_lawfully : Content := ({ ct with omitted := true, omissionKindOk := true, disadvantage := .yes, understandingKept := .yes, reasonsCeased := .no } : Content)
def case_289e_omitted_lawfully : PackageCase := mkCase "Geprüft ist das Weglassen nachteiliger Angaben nach § 289e; Nachteil, Verständnis und Entfallen der Gründe sind Belege." "289e-omitted-lawfully" "Angaben zu Verhandlungen sind weggelassen: erheblicher Nachteil, Verständnis nicht beeinträchtigt." (in_289e_omitted_lawfully.findings289e) in_289e_omitted_lawfully.atTime.tick?
def in_289e_no_serious_disadvantage : Content := ({ ct with omitted := true, omissionKindOk := true, disadvantage := .no, understandingKept := .yes, reasonsCeased := .no } : Content)
def case_289e_no_serious_disadvantage : PackageCase := mkCase "Geprüft ist das Weglassen nachteiliger Angaben nach § 289e; Nachteil, Verständnis und Entfallen der Gründe sind Belege." "289e-no-serious-disadvantage" "Das Weglassen bringt keinen erheblichen Nachteil." (in_289e_no_serious_disadvantage.findings289e) in_289e_no_serious_disadvantage.atTime.tick?
def in_289e_disadvantage_unknown : Content := ({ ct with omitted := true, omissionKindOk := true, disadvantage := .unknown, understandingKept := .yes, reasonsCeased := .no } : Content)
def case_289e_disadvantage_unknown : PackageCase := mkCase "Geprüft ist das Weglassen nachteiliger Angaben nach § 289e; Nachteil, Verständnis und Entfallen der Gründe sind Belege." "289e-disadvantage-unknown" "Ob ein erheblicher Nachteil droht, ist nicht festgestellt." (in_289e_disadvantage_unknown.findings289e) in_289e_disadvantage_unknown.atTime.tick?
def in_289e_understanding_prevented : Content := ({ ct with omitted := true, omissionKindOk := true, disadvantage := .yes, understandingKept := .no, reasonsCeased := .no } : Content)
def case_289e_understanding_prevented : PackageCase := mkCase "Geprüft ist das Weglassen nachteiliger Angaben nach § 289e; Nachteil, Verständnis und Entfallen der Gründe sind Belege." "289e-understanding-prevented" "Das Weglassen verhindert ein ausgewogenes Verständnis." (in_289e_understanding_prevented.findings289e) in_289e_understanding_prevented.atTime.tick?
def in_289e_other_kind_of_details : Content := ({ ct with omitted := true, omissionKindOk := false, disadvantage := .yes, understandingKept := .yes, reasonsCeased := .no } : Content)
def case_289e_other_kind_of_details : PackageCase := mkCase "Geprüft ist das Weglassen nachteiliger Angaben nach § 289e; Nachteil, Verständnis und Entfallen der Gründe sind Belege." "289e-other-kind-of-details" "Weggelassen sind Angaben, die weder künftige Entwicklungen noch Verhandlungen betreffen." (in_289e_other_kind_of_details.findings289e) in_289e_other_kind_of_details.atTime.tick?
def in_289e_reasons_ceased_not_included : Content := ({ ct with omitted := true, omissionKindOk := true, disadvantage := .yes, understandingKept := .yes, reasonsCeased := .yes, includedInNext := false } : Content)
def case_289e_reasons_ceased_not_included : PackageCase := mkCase "Geprüft ist das Weglassen nachteiliger Angaben nach § 289e; Nachteil, Verständnis und Entfallen der Gründe sind Belege." "289e-reasons-ceased-not-included" "Die Gründe sind nach der Veröffentlichung entfallen, die Angaben fehlen in der folgenden Erklärung." (in_289e_reasons_ceased_not_included.findings289e) in_289e_reasons_ceased_not_included.atTime.tick?
def in_289e_reasons_ceased_included : Content := ({ ct with omitted := true, omissionKindOk := true, disadvantage := .yes, understandingKept := .yes, reasonsCeased := .yes, includedInNext := true } : Content)
def case_289e_reasons_ceased_included : PackageCase := mkCase "Geprüft ist das Weglassen nachteiliger Angaben nach § 289e; Nachteil, Verständnis und Entfallen der Gründe sind Belege." "289e-reasons-ceased-included" "Die Gründe sind entfallen, die Angaben stehen in der folgenden Erklärung." (in_289e_reasons_ceased_included.findings289e) in_289e_reasons_ceased_included.atTime.tick?
def in_289e_reasons_unknown : Content := ({ ct with omitted := true, omissionKindOk := true, disadvantage := .yes, understandingKept := .yes, reasonsCeased := .unknown, includedInNext := false } : Content)
def case_289e_reasons_unknown : PackageCase := mkCase "Geprüft ist das Weglassen nachteiliger Angaben nach § 289e; Nachteil, Verständnis und Entfallen der Gründe sind Belege." "289e-reasons-unknown" "Ob die Gründe entfallen sind, ist nicht festgestellt." (in_289e_reasons_unknown.findings289e) in_289e_reasons_unknown.atTime.tick?

def in_289f_full : Gov := gv
def case_289f_full : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-full" "Die börsennotierte Aktiengesellschaft hat die Erklärung mit allen Angaben als gesonderten Abschnitt im Lagebericht." (in_289f_full.findings289f) in_289f_full.atTime.tick?
def in_289f_not_obliged : Gov := ({ gv with listed := .no, onlyOtherSecurities := .no, declInReport := false, given := [] } : Gov)
def case_289f_not_obliged : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-not-obliged" "Die Aktiengesellschaft ist weder börsennotiert noch Emittentin von Schuldtiteln mit Aktienhandel im Handelssystem." (in_289f_not_obliged.findings289f) in_289f_not_obliged.atTime.tick?
def in_289f_statement_missing : Gov := ({ gv with declInReport := false } : Gov)
def case_289f_statement_missing : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-statement-missing" "Der Lagebericht enthält keine Erklärung." (in_289f_statement_missing.findings289f) in_289f_statement_missing.atTime.tick?
def in_289f_no_separate_section : Gov := ({ gv with separateSection := false } : Gov)
def case_289f_no_separate_section : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-no-separate-section" "Die Erklärung bildet keinen gesonderten Abschnitt." (in_289f_no_separate_section.findings289f) in_289f_no_separate_section.atTime.tick?
def in_289f_website_with_reference : Gov := ({ gv with declInReport := false, separateSection := false, onWebsite := true, websitePublic := true, referenceWithUrl := true } : Gov)
def case_289f_website_with_reference : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-website-with-reference" "Die Erklärung steht im Internet, der Lagebericht verweist unter Angabe der Internetseite darauf." (in_289f_website_with_reference.findings289f) in_289f_website_with_reference.atTime.tick?
def in_289f_website_without_reference : Gov := ({ gv with declInReport := false, separateSection := false, onWebsite := true, websitePublic := true, referenceWithUrl := false } : Gov)
def case_289f_website_without_reference : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-website-without-reference" "Die Erklärung steht im Internet, der Lagebericht verweist nicht darauf." (in_289f_website_without_reference.findings289f) in_289f_website_without_reference.atTime.tick?
def in_289f_website_not_public : Gov := ({ gv with declInReport := false, separateSection := false, onWebsite := true, websitePublic := false, referenceWithUrl := true } : Gov)
def case_289f_website_not_public : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-website-not-public" "Die Erklärung wird im Internet nicht öffentlich zugänglich gemacht." (in_289f_website_not_public.findings289f) in_289f_website_not_public.atTime.tick?
def in_289f_debt_issuer_with_mtf_shares : Gov := ({ gv with listed := .no, onlyOtherSecurities := .yes, mtfOwnInitiative := .yes, declInReport := false } : Gov)
def case_289f_debt_issuer_with_mtf_shares : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-debt-issuer-with-mtf-shares" "Die Aktiengesellschaft hat nur andere Wertpapiere als Aktien am organisierten Markt, ihre Aktien werden auf eigene Veranlassung im Handelssystem gehandelt; keine Erklärung." (in_289f_debt_issuer_with_mtf_shares.findings289f) in_289f_debt_issuer_with_mtf_shares.atTime.tick?
def in_289f_debt_issuer_without_own_initiative : Gov := ({ gv with listed := .no, onlyOtherSecurities := .yes, mtfOwnInitiative := .no, declInReport := false, given := [] } : Gov)
def case_289f_debt_issuer_without_own_initiative : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-debt-issuer-without-own-initiative" "Die Aktien werden nicht auf eigene Veranlassung im Handelssystem gehandelt." (in_289f_debt_issuer_without_own_initiative.findings289f) in_289f_debt_issuer_without_own_initiative.atTime.tick?
def in_289f_declaration_under_161_missing : Gov := ({ gv with given := ["1a", "2", "3", "4", "5", "5a", "6"] } : Gov)
def case_289f_declaration_under_161_missing : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-declaration-under-161-missing" "Die Erklärung nach § 161 des Aktiengesetzes fehlt." (in_289f_declaration_under_161_missing.findings289f) in_289f_declaration_under_161_missing.atTime.tick?
def in_289f_remuneration_reference_missing : Gov := ({ gv with given := ["1", "2", "3", "4", "5", "5a", "6"] } : Gov)
def case_289f_remuneration_reference_missing : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-remuneration-reference-missing" "Die Bezugnahme auf die Internetseite mit dem Vergütungsbericht fehlt." (in_289f_remuneration_reference_missing.findings289f) in_289f_remuneration_reference_missing.atTime.tick?
def in_289f_practices_missing : Gov := ({ gv with given := ["1", "1a", "3", "4", "5", "5a", "6"] } : Gov)
def case_289f_practices_missing : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-practices-missing" "Die Angaben zu Unternehmensführungspraktiken fehlen." (in_289f_practices_missing.findings289f) in_289f_practices_missing.atTime.tick?
def in_289f_working_methods_missing : Gov := ({ gv with given := ["1", "1a", "2", "4", "5", "5a", "6"] } : Gov)
def case_289f_working_methods_missing : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-working-methods-missing" "Die Beschreibung der Arbeitsweise von Vorstand und Aufsichtsrat fehlt." (in_289f_working_methods_missing.findings289f) in_289f_working_methods_missing.atTime.tick?
def in_289f_targets_missing : Gov := ({ gv with given := ["1", "1a", "2", "3", "5", "5a", "6"] } : Gov)
def case_289f_targets_missing : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-targets-missing" "Die Festlegungen zum Frauenanteil fehlen, obwohl eine Pflicht besteht." (in_289f_targets_missing.findings289f) in_289f_targets_missing.atTime.tick?
def in_289f_targets_not_due : Gov := ({ gv with targetsDuty := .no, given := ["1", "1a", "2", "3", "5", "5a", "6"] } : Gov)
def case_289f_targets_not_due : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-targets-not-due" "Es besteht keine Pflicht zur Festlegung von Zielgrößen." (in_289f_targets_not_due.findings289f) in_289f_targets_not_due.atTime.tick?
def in_289f_board_quota_missing : Gov := ({ gv with given := ["1", "1a", "2", "3", "4", "5a", "6"] } : Gov)
def case_289f_board_quota_missing : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-board-quota-missing" "Die Angabe zum Mindestanteil im Aufsichtsrat fehlt." (in_289f_board_quota_missing.findings289f) in_289f_board_quota_missing.atTime.tick?
def in_289f_executive_quota_missing : Gov := ({ gv with given := ["1", "1a", "2", "3", "4", "5", "6"] } : Gov)
def case_289f_executive_quota_missing : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-executive-quota-missing" "Die Angabe zur Besetzung des Vorstands fehlt." (in_289f_executive_quota_missing.findings289f) in_289f_executive_quota_missing.atTime.tick?
def in_289f_diversity_missing : Gov := ({ gv with given := ["1", "1a", "2", "3", "4", "5", "5a"] } : Gov)
def case_289f_diversity_missing : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-diversity-missing" "Das Diversitätskonzept ist nicht beschrieben, obwohl die Gesellschaft eines verfolgt." (in_289f_diversity_missing.findings289f) in_289f_diversity_missing.atTime.tick?
def in_289f_no_diversity_concept_explained : Gov := ({ gv with diversityConcept := .no, diversityExplained := true, given := ["1", "1a", "2", "3", "4", "5", "5a"] } : Gov)
def case_289f_no_diversity_concept_explained : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-no-diversity-concept-explained" "Kein Diversitätskonzept wird verfolgt; dies ist erläutert." (in_289f_no_diversity_concept_explained.findings289f) in_289f_no_diversity_concept_explained.atTime.tick?
def in_289f_no_diversity_concept_unexplained : Gov := ({ gv with diversityConcept := .no, diversityExplained := false, given := ["1", "1a", "2", "3", "4", "5", "5a"] } : Gov)
def case_289f_no_diversity_concept_unexplained : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-no-diversity-concept-unexplained" "Kein Diversitätskonzept wird verfolgt, eine Erläuterung fehlt." (in_289f_no_diversity_concept_unexplained.findings289f) in_289f_no_diversity_concept_unexplained.atTime.tick?
def in_289f_small_company_needs_no_diversity_concept : Gov := ({ gv with size := { current := little, prior := some little }, given := ["1", "1a", "2", "3", "4", "5", "5a"] } : Gov)
def case_289f_small_company_needs_no_diversity_concept : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-small-company-needs-no-diversity-concept" "Die Gesellschaft ist nicht groß, das Diversitätskonzept fehlt." (in_289f_small_company_needs_no_diversity_concept.findings289f) in_289f_small_company_needs_no_diversity_concept.atTime.tick?
def in_289f_size_not_determined : Gov := ({ gv with size := { current := big, prior := none }, given := ["1", "1a", "2", "3", "4", "5", "5a"] } : Gov)
def case_289f_size_not_determined : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-size-not-determined" "Die Größe ist nicht festgestellt, das Diversitätskonzept fehlt." (in_289f_size_not_determined.findings289f) in_289f_size_not_determined.atTime.tick?
def in_289f_partnership_limited_by_shares : Gov := ({ gv with stockCompany := .no, listed := .no, onlyOtherSecurities := .no, kgaaListed := .yes } : Gov)
def case_289f_partnership_limited_by_shares : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-partnership-limited-by-shares" "Die börsennotierte Kommanditgesellschaft auf Aktien hat die Erklärung als gesonderten Abschnitt." (in_289f_partnership_limited_by_shares.findings289f) in_289f_partnership_limited_by_shares.atTime.tick?
def in_289f_partnership_limited_by_shares_without_statement : Gov := ({ gv with stockCompany := .no, listed := .no, onlyOtherSecurities := .no, kgaaListed := .yes, declInReport := false } : Gov)
def case_289f_partnership_limited_by_shares_without_statement : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-partnership-limited-by-shares-without-statement" "Die börsennotierte Kommanditgesellschaft auf Aktien hat keine Erklärung." (in_289f_partnership_limited_by_shares_without_statement.findings289f) in_289f_partnership_limited_by_shares_without_statement.atTime.tick?
def in_289f_other_company_with_targets : Gov := ({ gv with stockCompany := .no, listed := .no, onlyOtherSecurities := .no, given := ["4"] } : Gov)
def case_289f_other_company_with_targets : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-other-company-with-targets" "Eine GmbH mit Zielgrößenpflicht hat die Festlegungen als gesonderten Abschnitt im Lagebericht." (in_289f_other_company_with_targets.findings289f) in_289f_other_company_with_targets.atTime.tick?
def in_289f_other_company_statement_missing : Gov := ({ gv with stockCompany := .no, listed := .no, onlyOtherSecurities := .no, declInReport := false, given := ["4"] } : Gov)
def case_289f_other_company_statement_missing : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-other-company-statement-missing" "Eine GmbH mit Zielgrößenpflicht hat keine Erklärung im Lagebericht." (in_289f_other_company_statement_missing.findings289f) in_289f_other_company_statement_missing.atTime.tick?
def in_289f_other_company_without_report_on_website : Gov := ({ gv with stockCompany := .no, listed := .no, onlyOtherSecurities := .no, reportDue := .no, declInReport := false, onWebsite := true, websitePublic := true, given := ["4"] } : Gov)
def case_289f_other_company_without_report_on_website : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-other-company-without-report-on-website" "Eine GmbH ohne Lagebericht veröffentlicht die Erklärung im Internet." (in_289f_other_company_without_report_on_website.findings289f) in_289f_other_company_without_report_on_website.atTime.tick?
def in_289f_other_company_without_report_nothing : Gov := ({ gv with stockCompany := .no, listed := .no, onlyOtherSecurities := .no, reportDue := .no, declInReport := false, given := [] } : Gov)
def case_289f_other_company_without_report_nothing : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-other-company-without-report-nothing" "Eine GmbH ohne Lagebericht erstellt keine Erklärung." (in_289f_other_company_without_report_nothing.findings289f) in_289f_other_company_without_report_nothing.atTime.tick?
def in_289f_other_company_without_report_disclosed_report : Gov := ({ gv with stockCompany := .no, listed := .no, onlyOtherSecurities := .no, reportDue := .no, declInReport := false, disclosedReport := true, given := ["4"] } : Gov)
def case_289f_other_company_without_report_disclosed_report : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-other-company-without-report-disclosed-report" "Eine GmbH ohne Lagebericht legt einen Lagebericht mit der Erklärung offen." (in_289f_other_company_without_report_disclosed_report.findings289f) in_289f_other_company_without_report_disclosed_report.atTime.tick?
def in_289f_other_version : Gov := ({ gv with pinnedVersionApplies := .no } : Gov)
def case_289f_other_version : PackageCase := mkCase "Geprüft ist die Erklärung zur Unternehmensführung nach § 289f; Börsennotierung, Pflichten zu Zielgrößen und Mindestanteilen sind Belege, die Größe wird aus Zahlen zweier Stichtage gerechnet, das Vorhandensein der Angaben ist Eingabe." "289f-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_289f_other_version.findings289f) in_289f_other_version.atTime.tick?

def in_290_full : Grp := gr
def case_290_full : PackageCase := mkCase "Geprüft sind die Pflicht zur Aufstellung eines Konzernabschlusses nach § 290 und die Fristen; die Stimmrechtsmehrheit wird aus Zurechnung, Hinzurechnung, Abzug und eigenen Anteilen gerechnet, die Fristen aus Tagen, die übrigen Gründe beherrschenden Einflusses und die Befreiungen sind Belege." "290-full" "Das Mutterunternehmen mit Stimmrechtsmehrheit stellt am 30. April auf." (in_290_full.findings290) in_290_full.atTime.tick?
def in_290_late : Grp := ({ gr with preparedOn := some date("2026-06-01") } : Grp)
def case_290_late : PackageCase := mkCase "Geprüft sind die Pflicht zur Aufstellung eines Konzernabschlusses nach § 290 und die Fristen; die Stimmrechtsmehrheit wird aus Zurechnung, Hinzurechnung, Abzug und eigenen Anteilen gerechnet, die Fristen aus Tagen, die übrigen Gründe beherrschenden Einflusses und die Befreiungen sind Belege." "290-late" "Der Konzernabschluss ist erst am 1. Juni aufgestellt." (in_290_late.findings290) in_290_late.atTime.tick?
def in_290_last_day_of_five_months : Grp := ({ gr with preparedOn := some date("2026-05-31") } : Grp)
def case_290_last_day_of_five_months : PackageCase := mkCase "Geprüft sind die Pflicht zur Aufstellung eines Konzernabschlusses nach § 290 und die Fristen; die Stimmrechtsmehrheit wird aus Zurechnung, Hinzurechnung, Abzug und eigenen Anteilen gerechnet, die Fristen aus Tagen, die übrigen Gründe beherrschenden Einflusses und die Befreiungen sind Belege." "290-last-day-of-five-months" "Der Konzernabschluss ist am 31. Mai aufgestellt." (in_290_last_day_of_five_months.findings290) in_290_last_day_of_five_months.atTime.tick?
def in_290_not_prepared : Grp := ({ gr with preparedOn := none } : Grp)
def case_290_not_prepared : PackageCase := mkCase "Geprüft sind die Pflicht zur Aufstellung eines Konzernabschlusses nach § 290 und die Fristen; die Stimmrechtsmehrheit wird aus Zurechnung, Hinzurechnung, Abzug und eigenen Anteilen gerechnet, die Fristen aus Tagen, die übrigen Gründe beherrschenden Einflusses und die Befreiungen sind Belege." "290-not-prepared" "Konzernabschluss und Konzernlagebericht sind nicht aufgestellt." (in_290_not_prepared.findings290) in_290_not_prepared.atTime.tick?
def in_290_capital_market_four_months : Grp := ({ gr with capitalMarket325 := .yes } : Grp)
def case_290_capital_market_four_months : PackageCase := mkCase "Geprüft sind die Pflicht zur Aufstellung eines Konzernabschlusses nach § 290 und die Fristen; die Stimmrechtsmehrheit wird aus Zurechnung, Hinzurechnung, Abzug und eigenen Anteilen gerechnet, die Fristen aus Tagen, die übrigen Gründe beherrschenden Einflusses und die Befreiungen sind Belege." "290-capital-market-four-months" "Eine Gesellschaft im Sinn des § 325 Absatz 4 Satz 1 stellt am 30. April auf." (in_290_capital_market_four_months.findings290) in_290_capital_market_four_months.atTime.tick?
def in_290_capital_market_late : Grp := ({ gr with capitalMarket325 := .yes, preparedOn := some date("2026-05-02") } : Grp)
def case_290_capital_market_late : PackageCase := mkCase "Geprüft sind die Pflicht zur Aufstellung eines Konzernabschlusses nach § 290 und die Fristen; die Stimmrechtsmehrheit wird aus Zurechnung, Hinzurechnung, Abzug und eigenen Anteilen gerechnet, die Fristen aus Tagen, die übrigen Gründe beherrschenden Einflusses und die Befreiungen sind Belege." "290-capital-market-late" "Eine Gesellschaft im Sinn des § 325 Absatz 4 Satz 1 stellt am 2. Mai auf." (in_290_capital_market_late.findings290) in_290_capital_market_late.atTime.tick?
def in_290_no_control : Grp := ({ gr with votes := { total := 100, own := 50 }, preparedOn := none, controlPossible := .no, appointRight := .no, isShareholder := .no, controlContract := .no, spvRisks := .no, spvPurpose := .no } : Grp)
def case_290_no_control : PackageCase := mkCase "Geprüft sind die Pflicht zur Aufstellung eines Konzernabschlusses nach § 290 und die Fristen; die Stimmrechtsmehrheit wird aus Zurechnung, Hinzurechnung, Abzug und eigenen Anteilen gerechnet, die Fristen aus Tagen, die übrigen Gründe beherrschenden Einflusses und die Befreiungen sind Belege." "290-no-control" "Dem Mutterunternehmen steht keine Mehrheit zu und kein anderer Beherrschungsgrund liegt vor." (in_290_no_control.findings290) in_290_no_control.atTime.tick?
def in_290_agreement_adds_rights : Grp := ({ gr with votes := { total := 100, own := 40, agreement := 15 } } : Grp)
def case_290_agreement_adds_rights : PackageCase := mkCase "Geprüft sind die Pflicht zur Aufstellung eines Konzernabschlusses nach § 290 und die Fristen; die Stimmrechtsmehrheit wird aus Zurechnung, Hinzurechnung, Abzug und eigenen Anteilen gerechnet, die Fristen aus Tagen, die übrigen Gründe beherrschenden Einflusses und die Befreiungen sind Belege." "290-agreement-adds-rights" "40 eigene und 15 durch Vereinbarung zurechenbare Stimmen von 100." (in_290_agreement_adds_rights.findings290) in_290_agreement_adds_rights.atTime.tick?
def in_290_agreement_not_enough : Grp := ({ gr with votes := { total := 100, own := 40, agreement := 10 } } : Grp)
def case_290_agreement_not_enough : PackageCase := mkCase "Geprüft sind die Pflicht zur Aufstellung eines Konzernabschlusses nach § 290 und die Fristen; die Stimmrechtsmehrheit wird aus Zurechnung, Hinzurechnung, Abzug und eigenen Anteilen gerechnet, die Fristen aus Tagen, die übrigen Gründe beherrschenden Einflusses und die Befreiungen sind Belege." "290-agreement-not-enough" "40 eigene und 10 durch Vereinbarung zurechenbare Stimmen von 100." (in_290_agreement_not_enough.findings290) in_290_agreement_not_enough.atTime.tick?
def in_290_subsidiary_rights_counted : Grp := ({ gr with votes := { total := 100, own := 30, subsidiary := 25 } } : Grp)
def case_290_subsidiary_rights_counted : PackageCase := mkCase "Geprüft sind die Pflicht zur Aufstellung eines Konzernabschlusses nach § 290 und die Fristen; die Stimmrechtsmehrheit wird aus Zurechnung, Hinzurechnung, Abzug und eigenen Anteilen gerechnet, die Fristen aus Tagen, die übrigen Gründe beherrschenden Einflusses und die Befreiungen sind Belege." "290-subsidiary-rights-counted" "30 eigene und 25 Stimmen eines Tochterunternehmens von 100." (in_290_subsidiary_rights_counted.findings290) in_290_subsidiary_rights_counted.atTime.tick?
def in_290_rights_held_for_others_deducted : Grp := ({ gr with votes := { total := 100, own := 60, forOthers := 15 } } : Grp)
def case_290_rights_held_for_others_deducted : PackageCase := mkCase "Geprüft sind die Pflicht zur Aufstellung eines Konzernabschlusses nach § 290 und die Fristen; die Stimmrechtsmehrheit wird aus Zurechnung, Hinzurechnung, Abzug und eigenen Anteilen gerechnet, die Fristen aus Tagen, die übrigen Gründe beherrschenden Einflusses und die Befreiungen sind Belege." "290-rights-held-for-others-deducted" "60 eigene Stimmen, davon 15 für Rechnung eines anderen gehalten." (in_290_rights_held_for_others_deducted.findings290) in_290_rights_held_for_others_deducted.atTime.tick?
def in_290_rights_held_as_security_deducted : Grp := ({ gr with votes := { total := 100, own := 70, security := 25 } } : Grp)
def case_290_rights_held_as_security_deducted : PackageCase := mkCase "Geprüft sind die Pflicht zur Aufstellung eines Konzernabschlusses nach § 290 und die Fristen; die Stimmrechtsmehrheit wird aus Zurechnung, Hinzurechnung, Abzug und eigenen Anteilen gerechnet, die Fristen aus Tagen, die übrigen Gründe beherrschenden Einflusses und die Befreiungen sind Belege." "290-rights-held-as-security-deducted" "70 eigene Stimmen, davon 25 als Sicherheit gehalten und nach Weisung des Sicherungsgebers ausgeübt." (in_290_rights_held_as_security_deducted.findings290) in_290_rights_held_as_security_deducted.atTime.tick?
def in_290_treasury_shares_reduce_the_base : Grp := ({ gr with votes := { total := 100, treasury := 30, own := 36 } } : Grp)
def case_290_treasury_shares_reduce_the_base : PackageCase := mkCase "Geprüft sind die Pflicht zur Aufstellung eines Konzernabschlusses nach § 290 und die Fristen; die Stimmrechtsmehrheit wird aus Zurechnung, Hinzurechnung, Abzug und eigenen Anteilen gerechnet, die Fristen aus Tagen, die übrigen Gründe beherrschenden Einflusses und die Befreiungen sind Belege." "290-treasury-shares-reduce-the-base" "36 von 100 Stimmen, 30 Stimmen stammen aus eigenen Anteilen des Tochterunternehmens." (in_290_treasury_shares_reduce_the_base.findings290) in_290_treasury_shares_reduce_the_base.atTime.tick?
def in_290_treasury_shares_not_enough : Grp := ({ gr with votes := { total := 100, treasury := 30, own := 35 } } : Grp)
def case_290_treasury_shares_not_enough : PackageCase := mkCase "Geprüft sind die Pflicht zur Aufstellung eines Konzernabschlusses nach § 290 und die Fristen; die Stimmrechtsmehrheit wird aus Zurechnung, Hinzurechnung, Abzug und eigenen Anteilen gerechnet, die Fristen aus Tagen, die übrigen Gründe beherrschenden Einflusses und die Befreiungen sind Belege." "290-treasury-shares-not-enough" "30 von 100 Stimmen, 30 Stimmen stammen aus eigenen Anteilen; 30 sind nicht mehr als die Hälfte von 70." (in_290_treasury_shares_not_enough.findings290) in_290_treasury_shares_not_enough.atTime.tick?
def in_290_appointment_right : Grp := ({ gr with votes := { total := 100, own := 30 }, appointRight := .yes, isShareholder := .yes } : Grp)
def case_290_appointment_right : PackageCase := mkCase "Geprüft sind die Pflicht zur Aufstellung eines Konzernabschlusses nach § 290 und die Fristen; die Stimmrechtsmehrheit wird aus Zurechnung, Hinzurechnung, Abzug und eigenen Anteilen gerechnet, die Fristen aus Tagen, die übrigen Gründe beherrschenden Einflusses und die Befreiungen sind Belege." "290-appointment-right" "Das Mutterunternehmen kann als Gesellschafter die Mehrheit der Organmitglieder bestellen." (in_290_appointment_right.findings290) in_290_appointment_right.atTime.tick?
def in_290_appointment_right_without_membership : Grp := ({ gr with votes := { total := 100, own := 30 }, appointRight := .yes, isShareholder := .no, controlPossible := .no } : Grp)
def case_290_appointment_right_without_membership : PackageCase := mkCase "Geprüft sind die Pflicht zur Aufstellung eines Konzernabschlusses nach § 290 und die Fristen; die Stimmrechtsmehrheit wird aus Zurechnung, Hinzurechnung, Abzug und eigenen Anteilen gerechnet, die Fristen aus Tagen, die übrigen Gründe beherrschenden Einflusses und die Befreiungen sind Belege." "290-appointment-right-without-membership" "Das Bestellungsrecht steht einer Person zu, die nicht Gesellschafter ist." (in_290_appointment_right_without_membership.findings290) in_290_appointment_right_without_membership.atTime.tick?
def in_290_domination_agreement : Grp := ({ gr with votes := { total := 100, own := 30 }, controlContract := .yes } : Grp)
def case_290_domination_agreement : PackageCase := mkCase "Geprüft sind die Pflicht zur Aufstellung eines Konzernabschlusses nach § 290 und die Fristen; die Stimmrechtsmehrheit wird aus Zurechnung, Hinzurechnung, Abzug und eigenen Anteilen gerechnet, die Fristen aus Tagen, die übrigen Gründe beherrschenden Einflusses und die Befreiungen sind Belege." "290-domination-agreement" "Ein Beherrschungsvertrag besteht." (in_290_domination_agreement.findings290) in_290_domination_agreement.atTime.tick?
def in_290_special_purpose_entity : Grp := ({ gr with votes := { total := 100, own := 30 }, spvRisks := .yes, spvPurpose := .yes } : Grp)
def case_290_special_purpose_entity : PackageCase := mkCase "Geprüft sind die Pflicht zur Aufstellung eines Konzernabschlusses nach § 290 und die Fristen; die Stimmrechtsmehrheit wird aus Zurechnung, Hinzurechnung, Abzug und eigenen Anteilen gerechnet, die Fristen aus Tagen, die übrigen Gründe beherrschenden Einflusses und die Befreiungen sind Belege." "290-special-purpose-entity" "Das Mutterunternehmen trägt die Mehrheit der Risiken und Chancen einer Zweckgesellschaft." (in_290_special_purpose_entity.findings290) in_290_special_purpose_entity.atTime.tick?
def in_290_special_purpose_without_defined_goal : Grp := ({ gr with votes := { total := 100, own := 30 }, spvRisks := .yes, spvPurpose := .no } : Grp)
def case_290_special_purpose_without_defined_goal : PackageCase := mkCase "Geprüft sind die Pflicht zur Aufstellung eines Konzernabschlusses nach § 290 und die Fristen; die Stimmrechtsmehrheit wird aus Zurechnung, Hinzurechnung, Abzug und eigenen Anteilen gerechnet, die Fristen aus Tagen, die übrigen Gründe beherrschenden Einflusses und die Befreiungen sind Belege." "290-special-purpose-without-defined-goal" "Das Unternehmen dient keinem eng begrenzten, genau definierten Ziel." (in_290_special_purpose_without_defined_goal.findings290) in_290_special_purpose_without_defined_goal.atTime.tick?
def in_290_only_excludable_subsidiaries : Grp := ({ gr with onlyExcludable296 := .yes, preparedOn := none } : Grp)
def case_290_only_excludable_subsidiaries : PackageCase := mkCase "Geprüft sind die Pflicht zur Aufstellung eines Konzernabschlusses nach § 290 und die Fristen; die Stimmrechtsmehrheit wird aus Zurechnung, Hinzurechnung, Abzug und eigenen Anteilen gerechnet, die Fristen aus Tagen, die übrigen Gründe beherrschenden Einflusses und die Befreiungen sind Belege." "290-only-excludable-subsidiaries" "Alle Tochterunternehmen brauchen nach § 296 nicht einbezogen zu werden." (in_290_only_excludable_subsidiaries.findings290) in_290_only_excludable_subsidiaries.atTime.tick?
def in_290_foreign_seat : Grp := ({ gr with domesticSeat := .no, preparedOn := none } : Grp)
def case_290_foreign_seat : PackageCase := mkCase "Geprüft sind die Pflicht zur Aufstellung eines Konzernabschlusses nach § 290 und die Fristen; die Stimmrechtsmehrheit wird aus Zurechnung, Hinzurechnung, Abzug und eigenen Anteilen gerechnet, die Fristen aus Tagen, die übrigen Gründe beherrschenden Einflusses und die Befreiungen sind Belege." "290-foreign-seat" "Das Mutterunternehmen hat seinen Sitz im Ausland." (in_290_foreign_seat.findings290) in_290_foreign_seat.atTime.tick?
def in_290_not_a_corporation : Grp := ({ gr with capitalCompany := .no, preparedOn := none } : Grp)
def case_290_not_a_corporation : PackageCase := mkCase "Geprüft sind die Pflicht zur Aufstellung eines Konzernabschlusses nach § 290 und die Fristen; die Stimmrechtsmehrheit wird aus Zurechnung, Hinzurechnung, Abzug und eigenen Anteilen gerechnet, die Fristen aus Tagen, die übrigen Gründe beherrschenden Einflusses und die Befreiungen sind Belege." "290-not-a-corporation" "Das Mutterunternehmen ist keine Kapitalgesellschaft." (in_290_not_a_corporation.findings290) in_290_not_a_corporation.atTime.tick?
def in_290_exempt_by_group_size : Grp := ({ gs with preparedOn := none } : Grp)
def case_290_exempt_by_group_size : PackageCase := mkCase "Geprüft sind die Pflicht zur Aufstellung eines Konzernabschlusses nach § 290 und die Fristen; die Stimmrechtsmehrheit wird aus Zurechnung, Hinzurechnung, Abzug und eigenen Anteilen gerechnet, die Fristen aus Tagen, die übrigen Gründe beherrschenden Einflusses und die Befreiungen sind Belege." "290-exempt-by-group-size" "Der Konzern ist nach der Größe befreit, nichts ist aufgestellt." (in_290_exempt_by_group_size.findings290) in_290_exempt_by_group_size.atTime.tick?
def in_290_other_version : Grp := ({ gr with pinnedVersionApplies := .no } : Grp)
def case_290_other_version : PackageCase := mkCase "Geprüft sind die Pflicht zur Aufstellung eines Konzernabschlusses nach § 290 und die Fristen; die Stimmrechtsmehrheit wird aus Zurechnung, Hinzurechnung, Abzug und eigenen Anteilen gerechnet, die Fristen aus Tagen, die übrigen Gründe beherrschenden Einflusses und die Befreiungen sind Belege." "290-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_290_other_version.findings290) in_290_other_version.atTime.tick?

def in_291_full : Grp := gx
def case_291_full : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in der Union oder im EWR nach § 291; die Voraussetzungen sind Belege, Ausschlussgründe werden aus Anteil und Frist gerechnet." "291-full" "Der Konzernabschluss des Mutterunternehmens in der Union befreit, alle Voraussetzungen liegen vor." (in_291_full.findings291) in_291_full.atTime.tick?
def in_291_parent_outside_the_union : Grp := ({ gx with parentInEea := .no } : Grp)
def case_291_parent_outside_the_union : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in der Union oder im EWR nach § 291; die Voraussetzungen sind Belege, Ausschlussgründe werden aus Anteil und Frist gerechnet." "291-parent-outside-the-union" "Das übergeordnete Mutterunternehmen hat seinen Sitz nicht in der Union oder im EWR." (in_291_parent_outside_the_union.findings291) in_291_parent_outside_the_union.atTime.tick?
def in_291_not_disclosed : Grp := ({ gx with exemptingDisclosed := .no } : Grp)
def case_291_not_disclosed : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in der Union oder im EWR nach § 291; die Voraussetzungen sind Belege, Ausschlussgründe werden aus Anteil und Frist gerechnet." "291-not-disclosed" "Der befreiende Konzernabschluss ist nicht offengelegt." (in_291_not_disclosed.findings291) in_291_not_disclosed.atTime.tick?
def in_291_disclosed_in_another_language : Grp := ({ gx with exemptingLanguage := some .other } : Grp)
def case_291_disclosed_in_another_language : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in der Union oder im EWR nach § 291; die Voraussetzungen sind Belege, Ausschlussgründe werden aus Anteil und Frist gerechnet." "291-disclosed-in-another-language" "Die Offenlegung erfolgt weder auf Deutsch noch auf Englisch." (in_291_disclosed_in_another_language.findings291) in_291_disclosed_in_another_language.atTime.tick?
def in_291_not_included : Grp := ({ gx with includedInExempting := .no } : Grp)
def case_291_not_included : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in der Union oder im EWR nach § 291; die Voraussetzungen sind Belege, Ausschlussgründe werden aus Anteil und Frist gerechnet." "291-not-included" "Das zu befreiende Mutterunternehmen ist nicht einbezogen." (in_291_not_included.findings291) in_291_not_included.atTime.tick?
def in_291_accounts_not_compliant : Grp := ({ gx with exemptingStatementsOk := .no } : Grp)
def case_291_accounts_not_compliant : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in der Union oder im EWR nach § 291; die Voraussetzungen sind Belege, Ausschlussgründe werden aus Anteil und Frist gerechnet." "291-accounts-not-compliant" "Der befreiende Konzernabschluss ist nicht richtlinienkonform aufgestellt und geprüft." (in_291_accounts_not_compliant.findings291) in_291_accounts_not_compliant.atTime.tick?
def in_291_report_not_compliant : Grp := ({ gx with exemptingReportOk := .no } : Grp)
def case_291_report_not_compliant : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in der Union oder im EWR nach § 291; die Voraussetzungen sind Belege, Ausschlussgründe werden aus Anteil und Frist gerechnet." "291-report-not-compliant" "Der befreiende Konzernlagebericht ist nicht richtlinienkonform aufgestellt und geprüft." (in_291_report_not_compliant.findings291) in_291_report_not_compliant.atTime.tick?
def in_291_annex_lacks_the_parent : Grp := ({ gx with annexName := false } : Grp)
def case_291_annex_lacks_the_parent : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in der Union oder im EWR nach § 291; die Voraussetzungen sind Belege, Ausschlussgründe werden aus Anteil und Frist gerechnet." "291-annex-lacks-the-parent" "Der Anhang nennt das befreiende Mutterunternehmen nicht." (in_291_annex_lacks_the_parent.findings291) in_291_annex_lacks_the_parent.atTime.tick?
def in_291_annex_lacks_method_differences : Grp := ({ gx with annexMethods := false } : Grp)
def case_291_annex_lacks_method_differences : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in der Union oder im EWR nach § 291; die Voraussetzungen sind Belege, Ausschlussgründe werden aus Anteil und Frist gerechnet." "291-annex-lacks-method-differences" "Der Anhang erläutert die abweichenden Methoden nicht." (in_291_annex_lacks_method_differences.findings291) in_291_annex_lacks_method_differences.atTime.tick?
def in_291_preparer_would_not_be_obliged : Grp := ({ gx with exemptingWouldBeObliged := .no } : Grp)
def case_291_preparer_would_not_be_obliged : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in der Union oder im EWR nach § 291; die Voraussetzungen sind Belege, Ausschlussgründe werden aus Anteil und Frist gerechnet." "291-preparer-would-not-be-obliged" "Das aufstellende Unternehmen wäre nicht zur Aufstellung verpflichtet." (in_291_preparer_would_not_be_obliged.findings291) in_291_preparer_would_not_be_obliged.atTime.tick?
def in_291_organised_market : Grp := ({ gx with marketUsed := .yes } : Grp)
def case_291_organised_market : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in der Union oder im EWR nach § 291; die Voraussetzungen sind Belege, Ausschlussgründe werden aus Anteil und Frist gerechnet." "291-organised-market" "Das zu befreiende Mutterunternehmen nimmt einen organisierten Markt in Anspruch." (in_291_organised_market.findings291) in_291_organised_market.atTime.tick?
def in_291_organised_market_unknown : Grp := ({ gx with marketUsed := .unknown } : Grp)
def case_291_organised_market_unknown : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in der Union oder im EWR nach § 291; die Voraussetzungen sind Belege, Ausschlussgründe werden aus Anteil und Frist gerechnet." "291-organised-market-unknown" "Ob ein organisierter Markt in Anspruch genommen wird, ist nicht festgestellt." (in_291_organised_market_unknown.findings291) in_291_organised_market_unknown.atTime.tick?
def in_291_gmbh_minority_request_in_time : Grp := ({ gx with form := .gmbh, requestPercent := 20, requestedOn := some date("2025-06-30") } : Grp)
def case_291_gmbh_minority_request_in_time : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in der Union oder im EWR nach § 291; die Voraussetzungen sind Belege, Ausschlussgründe werden aus Anteil und Frist gerechnet." "291-gmbh-minority-request-in-time" "Gesellschafter mit 20 vom Hundert beantragen am 30. Juni die Aufstellung." (in_291_gmbh_minority_request_in_time.findings291) in_291_gmbh_minority_request_in_time.atTime.tick?
def in_291_minority_request_one_day_late : Grp := ({ gx with form := .gmbh, requestPercent := 20, requestedOn := some date("2025-07-01") } : Grp)
def case_291_minority_request_one_day_late : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in der Union oder im EWR nach § 291; die Voraussetzungen sind Belege, Ausschlussgründe werden aus Anteil und Frist gerechnet." "291-minority-request-one-day-late" "Der Antrag geht am 1. Juli ein." (in_291_minority_request_one_day_late.findings291) in_291_minority_request_one_day_late.atTime.tick?
def in_291_gmbh_share_below_twenty_percent : Grp := ({ gx with form := .gmbh, requestPercent := 19, requestedOn := some date("2025-06-30") } : Grp)
def case_291_gmbh_share_below_twenty_percent : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in der Union oder im EWR nach § 291; die Voraussetzungen sind Belege, Ausschlussgründe werden aus Anteil und Frist gerechnet." "291-gmbh-share-below-twenty-percent" "Die antragstellenden Gesellschafter halten 19 vom Hundert der Anteile einer Gesellschaft mit beschränkter Haftung." (in_291_gmbh_share_below_twenty_percent.findings291) in_291_gmbh_share_below_twenty_percent.atTime.tick?
def in_291_stock_company_ten_percent : Grp := ({ gx with form := .ag, requestPercent := 10, requestedOn := some date("2025-06-30") } : Grp)
def case_291_stock_company_ten_percent : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in der Union oder im EWR nach § 291; die Voraussetzungen sind Belege, Ausschlussgründe werden aus Anteil und Frist gerechnet." "291-stock-company-ten-percent" "Gesellschafter einer Aktiengesellschaft mit 10 vom Hundert beantragen am 30. Juni die Aufstellung." (in_291_stock_company_ten_percent.findings291) in_291_stock_company_ten_percent.atTime.tick?
def in_291_other_version : Grp := ({ gx with pinnedVersionApplies := .no } : Grp)
def case_291_other_version : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in der Union oder im EWR nach § 291; die Voraussetzungen sind Belege, Ausschlussgründe werden aus Anteil und Frist gerechnet." "291-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_291_other_version.findings291) in_291_other_version.atTime.tick?

def in_293_full : Grp := gs
def case_293_full : PackageCase := mkCase "Geprüft sind die größenabhängigen Befreiungen nach § 293; Bilanzsumme und Arbeitnehmerzahl werden aus den Posten und den vier Zählstichtagen gerechnet, Brutto- und Nettomethode jeweils an zwei Stichtagen, die Sperre nach Absatz 5 und die Befreiung im Vorjahr sind Belege." "293-full" "Brutto- und Nettomethode liefern an beiden Stichtagen die Befreiung." (in_293_full.findings293) in_293_full.atTime.tick?
def in_293_gross_method_only : Grp := ({ gs with net := none, netPrior := none } : Grp)
def case_293_gross_method_only : PackageCase := mkCase "Geprüft sind die größenabhängigen Befreiungen nach § 293; Bilanzsumme und Arbeitnehmerzahl werden aus den Posten und den vier Zählstichtagen gerechnet, Brutto- und Nettomethode jeweils an zwei Stichtagen, die Sperre nach Absatz 5 und die Befreiung im Vorjahr sind Belege." "293-gross-method-only" "Nur die Bruttomethode ist erfüllt, ein aufzustellender Konzernabschluss liegt nicht vor." (in_293_gross_method_only.findings293) in_293_gross_method_only.atTime.tick?
def in_293_net_method_only : Grp := ({ gs with gross := [mother, daughter], grossPrior := [mother, daughter] } : Grp)
def case_293_net_method_only : PackageCase := mkCase "Geprüft sind die größenabhängigen Befreiungen nach § 293; Bilanzsumme und Arbeitnehmerzahl werden aus den Posten und den vier Zählstichtagen gerechnet, Brutto- und Nettomethode jeweils an zwei Stichtagen, die Sperre nach Absatz 5 und die Befreiung im Vorjahr sind Belege." "293-net-method-only" "Nur die Nettomethode ist erfüllt, die Summen der Einzelunternehmen liegen darüber." (in_293_net_method_only.findings293) in_293_net_method_only.atTime.tick?
def in_293_neither_method : Grp := ({ gr with net := some big, netPrior := some big } : Grp)
def case_293_neither_method : PackageCase := mkCase "Geprüft sind die größenabhängigen Befreiungen nach § 293; Bilanzsumme und Arbeitnehmerzahl werden aus den Posten und den vier Zählstichtagen gerechnet, Brutto- und Nettomethode jeweils an zwei Stichtagen, die Sperre nach Absatz 5 und die Befreiung im Vorjahr sind Belege." "293-neither-method" "Weder Brutto- noch Nettomethode sind erfüllt." (in_293_neither_method.findings293) in_293_neither_method.atTime.tick?
def in_293_one_feature_over : Grp := ({ gs with gross := [{ smallMother with fixedAssets := 25000000, claimedBalance := some 27000000 }, smallDaughter], grossPrior := [smallMother, smallDaughter], net := none, netPrior := none } : Grp)
def case_293_one_feature_over : PackageCase := mkCase "Geprüft sind die größenabhängigen Befreiungen nach § 293; Bilanzsumme und Arbeitnehmerzahl werden aus den Posten und den vier Zählstichtagen gerechnet, Brutto- und Nettomethode jeweils an zwei Stichtagen, die Sperre nach Absatz 5 und die Befreiung im Vorjahr sind Belege." "293-one-feature-over" "Nur die Bilanzsumme liegt über der Grenze." (in_293_one_feature_over.findings293) in_293_one_feature_over.atTime.tick?
def in_293_two_features_over : Grp := ({ gs with gross := [{ smallMother with fixedAssets := 25000000, revenue := 50000000, claimedBalance := some 27000000 }, smallDaughter], grossPrior := [{ smallMother with fixedAssets := 25000000, revenue := 50000000, claimedBalance := some 27000000 }, smallDaughter], net := none, netPrior := none } : Grp)
def case_293_two_features_over : PackageCase := mkCase "Geprüft sind die größenabhängigen Befreiungen nach § 293; Bilanzsumme und Arbeitnehmerzahl werden aus den Posten und den vier Zählstichtagen gerechnet, Brutto- und Nettomethode jeweils an zwei Stichtagen, die Sperre nach Absatz 5 und die Befreiung im Vorjahr sind Belege." "293-two-features-over" "Bilanzsumme und Umsatzerlöse liegen über den Grenzen." (in_293_two_features_over.findings293) in_293_two_features_over.atTime.tick?
def in_293_limits_exactly_reached : Grp := ({ gs with gross := [({ fixedAssets := 20000000, revenue := 40000000, quarters := staff 125 } : Figures).honest, ({ fixedAssets := 10000000, revenue := 20000000, quarters := staff 125 } : Figures).honest], grossPrior := [({ fixedAssets := 20000000, revenue := 40000000, quarters := staff 125 } : Figures).honest, ({ fixedAssets := 10000000, revenue := 20000000, quarters := staff 125 } : Figures).honest], net := none, netPrior := none } : Grp)
def case_293_limits_exactly_reached : PackageCase := mkCase "Geprüft sind die größenabhängigen Befreiungen nach § 293; Bilanzsumme und Arbeitnehmerzahl werden aus den Posten und den vier Zählstichtagen gerechnet, Brutto- und Nettomethode jeweils an zwei Stichtagen, die Sperre nach Absatz 5 und die Befreiung im Vorjahr sind Belege." "293-limits-exactly-reached" "Summen genau 30 000 000 Euro, 60 000 000 Euro und 250 Arbeitnehmer: nicht überschritten." (in_293_limits_exactly_reached.findings293) in_293_limits_exactly_reached.atTime.tick?
def in_293_balance_sheet_and_staff_over : Grp := ({ gs with gross := [({ fixedAssets := 21000000, revenue := 40000000, quarters := staff 126 } : Figures).honest, ({ fixedAssets := 10000000, revenue := 20000000, quarters := staff 125 } : Figures).honest], grossPrior := [({ fixedAssets := 21000000, revenue := 40000000, quarters := staff 126 } : Figures).honest, ({ fixedAssets := 10000000, revenue := 20000000, quarters := staff 125 } : Figures).honest], net := none, netPrior := none } : Grp)
def case_293_balance_sheet_and_staff_over : PackageCase := mkCase "Geprüft sind die größenabhängigen Befreiungen nach § 293; Bilanzsumme und Arbeitnehmerzahl werden aus den Posten und den vier Zählstichtagen gerechnet, Brutto- und Nettomethode jeweils an zwei Stichtagen, die Sperre nach Absatz 5 und die Befreiung im Vorjahr sind Belege." "293-balance-sheet-and-staff-over" "Bilanzsumme 31 000 000 Euro und 251 Arbeitnehmer: zwei Merkmale überschritten." (in_293_balance_sheet_and_staff_over.findings293) in_293_balance_sheet_and_staff_over.atTime.tick?
def in_293_prior_year_over_previously_exempt : Grp := ({ gs with grossPrior := [mother, daughter], net := none, netPrior := none, priorExempt := .yes } : Grp)
def case_293_prior_year_over_previously_exempt : PackageCase := mkCase "Geprüft sind die größenabhängigen Befreiungen nach § 293; Bilanzsumme und Arbeitnehmerzahl werden aus den Posten und den vier Zählstichtagen gerechnet, Brutto- und Nettomethode jeweils an zwei Stichtagen, die Sperre nach Absatz 5 und die Befreiung im Vorjahr sind Belege." "293-prior-year-over-previously-exempt" "Am Vorjahresstichtag lagen die Merkmale nicht vor, die Gesellschaft war aber befreit." (in_293_prior_year_over_previously_exempt.findings293) in_293_prior_year_over_previously_exempt.atTime.tick?
def in_293_prior_year_over_previously_liable : Grp := ({ gs with grossPrior := [mother, daughter], net := none, netPrior := none, priorExempt := .no } : Grp)
def case_293_prior_year_over_previously_liable : PackageCase := mkCase "Geprüft sind die größenabhängigen Befreiungen nach § 293; Bilanzsumme und Arbeitnehmerzahl werden aus den Posten und den vier Zählstichtagen gerechnet, Brutto- und Nettomethode jeweils an zwei Stichtagen, die Sperre nach Absatz 5 und die Befreiung im Vorjahr sind Belege." "293-prior-year-over-previously-liable" "Am Vorjahresstichtag lagen die Merkmale nicht vor und die Gesellschaft war nicht befreit." (in_293_prior_year_over_previously_liable.findings293) in_293_prior_year_over_previously_liable.atTime.tick?
def in_293_prior_exemption_unknown : Grp := ({ gs with grossPrior := [mother, daughter], net := none, netPrior := none, priorExempt := .unknown } : Grp)
def case_293_prior_exemption_unknown : PackageCase := mkCase "Geprüft sind die größenabhängigen Befreiungen nach § 293; Bilanzsumme und Arbeitnehmerzahl werden aus den Posten und den vier Zählstichtagen gerechnet, Brutto- und Nettomethode jeweils an zwei Stichtagen, die Sperre nach Absatz 5 und die Befreiung im Vorjahr sind Belege." "293-prior-exemption-unknown" "Ob die Gesellschaft im Vorjahr befreit war, ist nicht festgestellt." (in_293_prior_exemption_unknown.findings293) in_293_prior_exemption_unknown.atTime.tick?
def in_293_first_year_after_formation : Grp := ({ gs with grossPrior := [], netPrior := none, formation := .yes } : Grp)
def case_293_first_year_after_formation : PackageCase := mkCase "Geprüft sind die größenabhängigen Befreiungen nach § 293; Bilanzsumme und Arbeitnehmerzahl werden aus den Posten und den vier Zählstichtagen gerechnet, Brutto- und Nettomethode jeweils an zwei Stichtagen, die Sperre nach Absatz 5 und die Befreiung im Vorjahr sind Belege." "293-first-year-after-formation" "Neugründung: Am ersten Stichtag liegen die Merkmale vor, Vorjahreszahlen gibt es nicht." (in_293_first_year_after_formation.findings293) in_293_first_year_after_formation.atTime.tick?
def in_293_capital_market_group : Grp := ({ gs with groupMarket := .yes } : Grp)
def case_293_capital_market_group : PackageCase := mkCase "Geprüft sind die größenabhängigen Befreiungen nach § 293; Bilanzsumme und Arbeitnehmerzahl werden aus den Posten und den vier Zählstichtagen gerechnet, Brutto- und Nettomethode jeweils an zwei Stichtagen, die Sperre nach Absatz 5 und die Befreiung im Vorjahr sind Belege." "293-capital-market-group" "Ein einbezogenes Tochterunternehmen ist kapitalmarktorientiert." (in_293_capital_market_group.findings293) in_293_capital_market_group.atTime.tick?
def in_293_regulated_sector : Grp := ({ gs with specialSector := .yes } : Grp)
def case_293_regulated_sector : PackageCase := mkCase "Geprüft sind die größenabhängigen Befreiungen nach § 293; Bilanzsumme und Arbeitnehmerzahl werden aus den Posten und den vier Zählstichtagen gerechnet, Brutto- und Nettomethode jeweils an zwei Stichtagen, die Sperre nach Absatz 5 und die Befreiung im Vorjahr sind Belege." "293-regulated-sector" "Das Mutterunternehmen unterliegt den Vorschriften des Vierten Abschnitts." (in_293_regulated_sector.findings293) in_293_regulated_sector.atTime.tick?
def in_293_sector_unknown : Grp := ({ gs with groupMarket := .unknown } : Grp)
def case_293_sector_unknown : PackageCase := mkCase "Geprüft sind die größenabhängigen Befreiungen nach § 293; Bilanzsumme und Arbeitnehmerzahl werden aus den Posten und den vier Zählstichtagen gerechnet, Brutto- und Nettomethode jeweils an zwei Stichtagen, die Sperre nach Absatz 5 und die Befreiung im Vorjahr sind Belege." "293-sector-unknown" "Ob eine Sperre nach Absatz 5 greift, ist nicht festgestellt." (in_293_sector_unknown.findings293) in_293_sector_unknown.atTime.tick?
def in_293_deficit_not_counted : Grp := ({ gs with gross := [{ smallMother with deficit := 10000000 }, smallDaughter], grossPrior := [smallMother, smallDaughter] } : Grp)
def case_293_deficit_not_counted : PackageCase := mkCase "Geprüft sind die größenabhängigen Befreiungen nach § 293; Bilanzsumme und Arbeitnehmerzahl werden aus den Posten und den vier Zählstichtagen gerechnet, Brutto- und Nettomethode jeweils an zwei Stichtagen, die Sperre nach Absatz 5 und die Befreiung im Vorjahr sind Belege." "293-deficit-not-counted" "10 000 000 Euro Fehlbetrag werden nicht in die Bilanzsumme einbezogen." (in_293_deficit_not_counted.findings293) in_293_deficit_not_counted.atTime.tick?
def in_293_deficit_counted : Grp := ({ gs with gross := [{ smallMother with deficit := 10000000, claimedBalance := some 20000000 }, smallDaughter] } : Grp)
def case_293_deficit_counted : PackageCase := mkCase "Geprüft sind die größenabhängigen Befreiungen nach § 293; Bilanzsumme und Arbeitnehmerzahl werden aus den Posten und den vier Zählstichtagen gerechnet, Brutto- und Nettomethode jeweils an zwei Stichtagen, die Sperre nach Absatz 5 und die Befreiung im Vorjahr sind Belege." "293-deficit-counted" "Die Gesellschaft setzt die Bilanzsumme einschließlich des Fehlbetrags an." (in_293_deficit_counted.findings293) in_293_deficit_counted.atTime.tick?
def in_293_apprentices_in_the_claim : Grp := ({ gs with gross := [{ smallMother with quarters := staffApp 100 20, claimedStaff := some 400 }, smallDaughter] } : Grp)
def case_293_apprentices_in_the_claim : PackageCase := mkCase "Geprüft sind die größenabhängigen Befreiungen nach § 293; Bilanzsumme und Arbeitnehmerzahl werden aus den Posten und den vier Zählstichtagen gerechnet, Brutto- und Nettomethode jeweils an zwei Stichtagen, die Sperre nach Absatz 5 und die Befreiung im Vorjahr sind Belege." "293-apprentices-in-the-claim" "Die Gesellschaft setzt die Beschäftigtenzahlen einschließlich der Auszubildenden an." (in_293_apprentices_in_the_claim.findings293) in_293_apprentices_in_the_claim.atTime.tick?
def in_293_three_count_dates : Grp := ({ gs with gross := [{ smallMother with quarters := [⟨100, 0⟩, ⟨100, 0⟩, ⟨100, 0⟩] }, smallDaughter] } : Grp)
def case_293_three_count_dates : PackageCase := mkCase "Geprüft sind die größenabhängigen Befreiungen nach § 293; Bilanzsumme und Arbeitnehmerzahl werden aus den Posten und den vier Zählstichtagen gerechnet, Brutto- und Nettomethode jeweils an zwei Stichtagen, die Sperre nach Absatz 5 und die Befreiung im Vorjahr sind Belege." "293-three-count-dates" "Die Arbeitnehmerzahl stützt sich nur auf drei Zählstichtage." (in_293_three_count_dates.findings293) in_293_three_count_dates.atTime.tick?
def in_293_other_version : Grp := ({ gs with pinnedVersionApplies := .no } : Grp)
def case_293_other_version : PackageCase := mkCase "Geprüft sind die größenabhängigen Befreiungen nach § 293; Bilanzsumme und Arbeitnehmerzahl werden aus den Posten und den vier Zählstichtagen gerechnet, Brutto- und Nettomethode jeweils an zwei Stichtagen, die Sperre nach Absatz 5 und die Befreiung im Vorjahr sind Belege." "293-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_293_other_version.findings293) in_293_other_version.atTime.tick?

def cases : List PackageCase := [
  case_289b_full,
  case_289b_not_declared,
  case_289b_small_company,
  case_289b_not_capital_market,
  case_289b_admission_applied,
  case_289b_exactly_500_employees,
  case_289b_apprentices_not_counted,
  case_289b_only_current_year,
  case_289b_first_year_after_formation,
  case_289b_figures_of_prior_year_missing,
  case_289b_reference_without_own_section,
  case_289b_reference_in_own_section,
  case_289b_parent_group_report,
  case_289b_parent_group_report_unexplained,
  case_289b_parent_group_report_wrong_language,
  case_289b_parent_group_report_not_compliant,
  case_289b_not_included_in_a_group_report,
  case_289b_parent_separate_group_report,
  case_289b_separate_report_with_management_report,
  case_289b_separate_report_on_website,
  case_289b_website_one_day_late,
  case_289b_website_retention_one_day_short,
  case_289b_website_without_reference,
  case_289b_separate_report_content_lacking,
  case_289b_separate_report_not_public,
  case_289b_review_published,
  case_289b_review_not_published,
  case_289b_not_corporation,
  case_289b_other_version,
  case_289c_full,
  case_289c_model_missing,
  case_289c_aspect_not_covered,
  case_289c_aspects_incomplete,
  case_289c_concept_not_described,
  case_289c_results_missing,
  case_289c_no_concept_explained,
  case_289c_no_concept_unexplained,
  case_289c_concept_unknown,
  case_289c_details_not_needed,
  case_289c_need_unknown,
  case_289c_own_risks_missing,
  case_289c_business_risks_missing,
  case_289c_business_risks_disproportionate,
  case_289c_indicators_missing,
  case_289c_amounts_missing,
  case_289c_amounts_not_needed,
  case_289c_not_corporation,
  case_289c_other_version,
  case_289d_full,
  case_289d_national_framework,
  case_289d_use_not_stated,
  case_289d_framework_not_named,
  case_289d_unrecognised_framework,
  case_289d_no_framework_with_reason,
  case_289d_no_framework_without_reason,
  case_289d_not_corporation,
  case_289e_nothing_omitted,
  case_289e_omitted_lawfully,
  case_289e_no_serious_disadvantage,
  case_289e_disadvantage_unknown,
  case_289e_understanding_prevented,
  case_289e_other_kind_of_details,
  case_289e_reasons_ceased_not_included,
  case_289e_reasons_ceased_included,
  case_289e_reasons_unknown,
  case_289f_full,
  case_289f_not_obliged,
  case_289f_statement_missing,
  case_289f_no_separate_section,
  case_289f_website_with_reference,
  case_289f_website_without_reference,
  case_289f_website_not_public,
  case_289f_debt_issuer_with_mtf_shares,
  case_289f_debt_issuer_without_own_initiative,
  case_289f_declaration_under_161_missing,
  case_289f_remuneration_reference_missing,
  case_289f_practices_missing,
  case_289f_working_methods_missing,
  case_289f_targets_missing,
  case_289f_targets_not_due,
  case_289f_board_quota_missing,
  case_289f_executive_quota_missing,
  case_289f_diversity_missing,
  case_289f_no_diversity_concept_explained,
  case_289f_no_diversity_concept_unexplained,
  case_289f_small_company_needs_no_diversity_concept,
  case_289f_size_not_determined,
  case_289f_partnership_limited_by_shares,
  case_289f_partnership_limited_by_shares_without_statement,
  case_289f_other_company_with_targets,
  case_289f_other_company_statement_missing,
  case_289f_other_company_without_report_on_website,
  case_289f_other_company_without_report_nothing,
  case_289f_other_company_without_report_disclosed_report,
  case_289f_other_version,
  case_290_full,
  case_290_late,
  case_290_last_day_of_five_months,
  case_290_not_prepared,
  case_290_capital_market_four_months,
  case_290_capital_market_late,
  case_290_no_control,
  case_290_agreement_adds_rights,
  case_290_agreement_not_enough,
  case_290_subsidiary_rights_counted,
  case_290_rights_held_for_others_deducted,
  case_290_rights_held_as_security_deducted,
  case_290_treasury_shares_reduce_the_base,
  case_290_treasury_shares_not_enough,
  case_290_appointment_right,
  case_290_appointment_right_without_membership,
  case_290_domination_agreement,
  case_290_special_purpose_entity,
  case_290_special_purpose_without_defined_goal,
  case_290_only_excludable_subsidiaries,
  case_290_foreign_seat,
  case_290_not_a_corporation,
  case_290_exempt_by_group_size,
  case_290_other_version,
  case_291_full,
  case_291_parent_outside_the_union,
  case_291_not_disclosed,
  case_291_disclosed_in_another_language,
  case_291_not_included,
  case_291_accounts_not_compliant,
  case_291_report_not_compliant,
  case_291_annex_lacks_the_parent,
  case_291_annex_lacks_method_differences,
  case_291_preparer_would_not_be_obliged,
  case_291_organised_market,
  case_291_organised_market_unknown,
  case_291_gmbh_minority_request_in_time,
  case_291_minority_request_one_day_late,
  case_291_gmbh_share_below_twenty_percent,
  case_291_stock_company_ten_percent,
  case_291_other_version,
  case_293_full,
  case_293_gross_method_only,
  case_293_net_method_only,
  case_293_neither_method,
  case_293_one_feature_over,
  case_293_two_features_over,
  case_293_limits_exactly_reached,
  case_293_balance_sheet_and_staff_over,
  case_293_prior_year_over_previously_exempt,
  case_293_prior_year_over_previously_liable,
  case_293_prior_exemption_unknown,
  case_293_first_year_after_formation,
  case_293_capital_market_group,
  case_293_regulated_sector,
  case_293_sector_unknown,
  case_293_deficit_not_counted,
  case_293_deficit_counted,
  case_293_apprentices_in_the_claim,
  case_293_three_count_dates,
  case_293_other_version]

/-! #### Nachweise -/

theorem duty_needs_a_large_capital_market_company_with_over_500_employees_on_two_stichtage :
    (in_289b_full.rule_289b_1_1.established &&
    in_289b_full.rule_289b_1_1_1.established &&
    in_289b_full.rule_289b_1_1_2.established &&
    in_289b_full.rule_289b_1_1_3.established &&
    in_289b_full.rule_289b_1_2.established &&
    in_289b_full.rule_289b_1_3.established &&
    !(in_289b_not_declared.rule_289b_1_1.established) &&
    in_289b_small_company.rule_289b_1_1_1.established false &&
    in_289b_small_company.rule_289b_1_1.established &&
    in_289b_not_capital_market.rule_289b_1_1_2.established false &&
    in_289b_not_capital_market.rule_289b_1_1.established &&
    in_289b_admission_applied.rule_289b_1_1_2.established &&
    in_289b_exactly_500_employees.rule_289b_1_1_3.established false &&
    in_289b_exactly_500_employees.rule_289b_1_1.established &&
    in_289b_apprentices_not_counted.rule_289b_1_1_3.established false &&
    in_289b_only_current_year.rule_289b_1_1_1.established false &&
    !(in_289b_only_current_year.rule_289b_1_1_3.established) &&
    in_289b_first_year_after_formation.rule_289b_1_1_1.established &&
    in_289b_first_year_after_formation.rule_289b_1_1_3.established &&
    in_289b_first_year_after_formation.rule_289b_1_2.established &&
    !(in_289b_figures_of_prior_year_missing.rule_289b_1_1_1.established) &&
    !(in_289b_figures_of_prior_year_missing.rule_289b_1_1_1.established) &&
    !(in_289b_figures_of_prior_year_missing.rule_289b_1_2.established) &&
    !(in_289b_figures_of_prior_year_missing.rule_289b_1_1.established) &&
    !(in_289b_reference_without_own_section.rule_289b_1_3.established) &&
    in_289b_reference_in_own_section.rule_289b_1_3.established &&
    !(in_289b_not_corporation.rule_289b_1_1.established) &&
    !(in_289b_other_version.rule_289b_1_1_1.established)) = true := by
  decide +kernel

theorem exemptions_follow_group_reports_and_separate_reports_and_must_be_explained :
    (in_289b_parent_group_report.rule_289b_2_1.established &&
    in_289b_parent_group_report.rule_289b_1_1.established &&
    in_289b_parent_group_report.rule_289b_2_3.established &&
    !(in_289b_parent_group_report.rule_289b_2_2.established) &&
    in_289b_parent_group_report_unexplained.rule_289b_2_1.established &&
    !(in_289b_parent_group_report_unexplained.rule_289b_2_3.established) &&
    !(in_289b_parent_group_report_wrong_language.rule_289b_2_3.established) &&
    !(in_289b_parent_group_report_not_compliant.rule_289b_2_1.established) &&
    !(in_289b_parent_group_report_not_compliant.rule_289b_1_1.established) &&
    in_289b_not_included_in_a_group_report.rule_289b_2_1.established false &&
    !(in_289b_not_included_in_a_group_report.rule_289b_1_1.established) &&
    in_289b_parent_separate_group_report.rule_289b_2_2.established &&
    !(in_289b_parent_separate_group_report.rule_289b_2_1.established) &&
    in_289b_parent_separate_group_report.rule_289b_1_1.established &&
    in_289b_parent_separate_group_report.rule_289b_2_3.established &&
    in_289b_separate_report_with_management_report.rule_289b_3_1.established &&
    in_289b_separate_report_with_management_report.rule_289b_3_1_2_a.established &&
    in_289b_separate_report_with_management_report.rule_289b_1_1.established &&
    in_289b_separate_report_on_website.rule_289b_3_1_2_b.established &&
    in_289b_separate_report_on_website.rule_289b_3_1_2.established &&
    !(in_289b_separate_report_on_website.rule_289b_3_1_2_a.established) &&
    in_289b_separate_report_on_website.rule_289b_3_1.established &&
    !(in_289b_website_one_day_late.rule_289b_3_1_2_b.established) &&
    !(in_289b_website_one_day_late.rule_289b_3_1.established) &&
    !(in_289b_website_one_day_late.rule_289b_1_1.established) &&
    !(in_289b_website_retention_one_day_short.rule_289b_3_1_2_b.established) &&
    !(in_289b_website_without_reference.rule_289b_3_1_2_b.established) &&
    in_289b_separate_report_content_lacking.rule_289b_3_1_1.established false &&
    !(in_289b_separate_report_content_lacking.rule_289b_3_1.established) &&
    !(in_289b_separate_report_not_public.rule_289b_3_1_2.established) &&
    in_289b_review_published.rule_289b_4_1.established &&
    !(in_289b_review_not_published.rule_289b_4_1.established) &&
    in_289b_full.rule_289b_4_1.established) = true := by
  decide +kernel

theorem statement_content_needs_model_aspects_concepts_results_risks_and_indicators :
    (in_289c_full.rule_289c_1_1.established &&
    in_289c_full.rule_289c_2_1.established &&
    in_289c_full.rule_289c_3_1.established &&
    in_289c_full.rule_289c_4_1.established &&
    in_289c_full.rule_289c_2_1_1.established &&
    in_289c_full.rule_289c_2_1_2.established &&
    in_289c_full.rule_289c_2_1_3.established &&
    in_289c_full.rule_289c_2_1_4.established &&
    in_289c_full.rule_289c_2_1_5.established &&
    in_289c_full.rule_289c_3_1_1.established &&
    in_289c_full.rule_289c_3_1_2.established &&
    in_289c_full.rule_289c_3_1_3.established &&
    in_289c_full.rule_289c_3_1_4.established &&
    in_289c_full.rule_289c_3_1_5.established &&
    in_289c_full.rule_289c_3_1_6.established &&
    in_289c_model_missing.rule_289c_1_1.established false &&
    in_289c_aspect_not_covered.rule_289c_2_1_5.established false &&
    in_289c_aspect_not_covered.rule_289c_2_1.established false &&
    in_289c_aspect_not_covered.rule_289c_2_1_1.established &&
    !(in_289c_aspects_incomplete.rule_289c_3_1_1.established) &&
    in_289c_aspects_incomplete.rule_289c_2_1.established false &&
    in_289c_concept_not_described.rule_289c_3_1_1.established false &&
    in_289c_concept_not_described.rule_289c_3_1.established false &&
    in_289c_results_missing.rule_289c_3_1_2.established false &&
    in_289c_results_missing.rule_289c_3_1_1.established &&
    in_289c_no_concept_explained.rule_289c_4_1.established &&
    in_289c_no_concept_explained.rule_289c_3_1_1.established &&
    in_289c_no_concept_unexplained.rule_289c_4_1.established false &&
    in_289c_no_concept_unexplained.rule_289c_3_1_1.established &&
    !(in_289c_concept_unknown.rule_289c_3_1_1.established) &&
    !(in_289c_concept_unknown.rule_289c_4_1.established) &&
    in_289c_details_not_needed.rule_289c_3_1_1.established &&
    !(in_289c_need_unknown.rule_289c_3_1_1.established) &&
    in_289c_own_risks_missing.rule_289c_3_1_3.established false &&
    in_289c_business_risks_missing.rule_289c_3_1_4.established false &&
    in_289c_business_risks_disproportionate.rule_289c_3_1_4.established &&
    in_289c_indicators_missing.rule_289c_3_1_5.established false &&
    in_289c_amounts_missing.rule_289c_3_1_6.established false &&
    in_289c_amounts_not_needed.rule_289c_3_1_6.established &&
    !(in_289c_not_corporation.rule_289c_1_1.established)) = true := by
  decide +kernel

theorem frameworks_must_be_stated_and_omissions_need_serious_disadvantage_and_balance :
    (in_289d_full.rule_289d_x_1.established &&
    in_289d_full.rule_289d_x_2.established &&
    in_289d_national_framework.rule_289d_x_1.established &&
    in_289d_use_not_stated.rule_289d_x_2.established false &&
    in_289d_framework_not_named.rule_289d_x_2.established false &&
    in_289d_unrecognised_framework.rule_289d_x_1.established false &&
    in_289d_no_framework_with_reason.rule_289d_x_2.established &&
    in_289d_no_framework_with_reason.rule_289d_x_1.established &&
    in_289d_no_framework_without_reason.rule_289d_x_2.established false &&
    !(in_289d_not_corporation.rule_289d_x_1.established) &&
    in_289e_nothing_omitted.rule_289e_1_1.established &&
    in_289e_nothing_omitted.rule_289e_2_1.established &&
    in_289e_omitted_lawfully.rule_289e_1_1.established &&
    in_289e_omitted_lawfully.rule_289e_1_1_1.established &&
    in_289e_omitted_lawfully.rule_289e_1_1_2.established &&
    in_289e_omitted_lawfully.rule_289e_2_1.established &&
    in_289e_no_serious_disadvantage.rule_289e_1_1_1.established false &&
    in_289e_no_serious_disadvantage.rule_289e_1_1.established false &&
    !(in_289e_disadvantage_unknown.rule_289e_1_1_1.established) &&
    !(in_289e_disadvantage_unknown.rule_289e_1_1.established) &&
    in_289e_understanding_prevented.rule_289e_1_1_2.established false &&
    in_289e_understanding_prevented.rule_289e_1_1.established false &&
    in_289e_other_kind_of_details.rule_289e_1_1.established false &&
    in_289e_reasons_ceased_not_included.rule_289e_2_1.established false &&
    in_289e_reasons_ceased_included.rule_289e_2_1.established &&
    !(in_289e_reasons_unknown.rule_289e_2_1.established)) = true := by
  decide +kernel

theorem governance_statement_is_owed_by_listed_companies_with_the_duty_gated_items :
    (in_289f_full.rule_289f_1_1.established &&
    in_289f_full.rule_289f_2_1.established &&
    in_289f_full.rule_289f_2_1_6.established &&
    in_289f_full.rule_289f_5_1.established &&
    in_289f_full.rule_289f_1_2.established &&
    in_289f_full.rule_289f_1_3.established &&
    in_289f_not_obliged.rule_289f_1_1.established &&
    in_289f_not_obliged.rule_289f_2_1_1.established &&
    in_289f_statement_missing.rule_289f_1_1.established false &&
    in_289f_no_separate_section.rule_289f_1_1.established false &&
    in_289f_website_with_reference.rule_289f_1_1.established &&
    in_289f_website_with_reference.rule_289f_1_3.established &&
    in_289f_website_without_reference.rule_289f_1_1.established false &&
    in_289f_website_without_reference.rule_289f_1_3.established false &&
    in_289f_website_not_public.rule_289f_1_2.established false &&
    in_289f_debt_issuer_with_mtf_shares.rule_289f_1_1.established false &&
    in_289f_debt_issuer_without_own_initiative.rule_289f_1_1.established &&
    in_289f_declaration_under_161_missing.rule_289f_2_1_1.established false &&
    in_289f_remuneration_reference_missing.rule_289f_2_1_1a.established false &&
    in_289f_practices_missing.rule_289f_2_1_2.established false &&
    in_289f_working_methods_missing.rule_289f_2_1_3.established false &&
    in_289f_targets_missing.rule_289f_2_1_4.established false &&
    in_289f_targets_not_due.rule_289f_2_1_4.established &&
    in_289f_board_quota_missing.rule_289f_2_1_5.established false &&
    in_289f_executive_quota_missing.rule_289f_2_1_5a.established false &&
    in_289f_diversity_missing.rule_289f_2_1_6.established false &&
    in_289f_no_diversity_concept_explained.rule_289f_5_1.established &&
    in_289f_no_diversity_concept_explained.rule_289f_2_1_6.established &&
    in_289f_no_diversity_concept_unexplained.rule_289f_5_1.established false &&
    in_289f_small_company_needs_no_diversity_concept.rule_289f_2_1_6.established &&
    !(in_289f_size_not_determined.rule_289f_2_1_6.established) &&
    in_289f_partnership_limited_by_shares.rule_289f_3_1.established &&
    in_289f_partnership_limited_by_shares_without_statement.rule_289f_3_1.established false &&
    in_289f_other_company_with_targets.rule_289f_4_1.established &&
    in_289f_other_company_statement_missing.rule_289f_4_1.established false &&
    in_289f_other_company_without_report_on_website.rule_289f_4_3.established &&
    in_289f_other_company_without_report_nothing.rule_289f_4_3.established false &&
    in_289f_other_company_without_report_disclosed_report.rule_289f_4_3.established &&
    !(in_289f_other_version.rule_289f_1_1.established)) = true := by
  decide +kernel

theorem group_accounts_are_owed_on_control_within_five_or_four_months :
    (in_290_full.rule_290_1_1.established &&
    in_290_full.rule_290_1_2.established &&
    in_290_full.rule_290_2_1_1.established &&
    in_290_late.rule_290_1_1.established false &&
    in_290_last_day_of_five_months.rule_290_1_1.established &&
    in_290_not_prepared.rule_290_1_1.established false &&
    in_290_capital_market_four_months.rule_290_1_2.established &&
    in_290_capital_market_late.rule_290_1_1.established &&
    in_290_capital_market_late.rule_290_1_2.established false &&
    in_290_no_control.rule_290_1_1.established &&
    in_290_no_control.rule_290_2_1_1.established false &&
    in_290_agreement_adds_rights.rule_290_2_1_1.established &&
    in_290_agreement_not_enough.rule_290_2_1_1.established false &&
    in_290_subsidiary_rights_counted.rule_290_2_1_1.established &&
    in_290_rights_held_for_others_deducted.rule_290_2_1_1.established false &&
    in_290_rights_held_as_security_deducted.rule_290_2_1_1.established false &&
    in_290_treasury_shares_reduce_the_base.rule_290_2_1_1.established &&
    in_290_treasury_shares_not_enough.rule_290_2_1_1.established false &&
    in_290_appointment_right.rule_290_2_1_2.established &&
    in_290_appointment_right_without_membership.rule_290_2_1_2.established false &&
    in_290_domination_agreement.rule_290_2_1_3.established &&
    in_290_special_purpose_entity.rule_290_2_1_4.established &&
    in_290_special_purpose_without_defined_goal.rule_290_2_1_4.established false &&
    in_290_only_excludable_subsidiaries.rule_290_5_1.established &&
    in_290_only_excludable_subsidiaries.rule_290_1_1.established &&
    in_290_foreign_seat.rule_290_1_1.established &&
    in_290_not_a_corporation.rule_290_1_1.established &&
    in_290_exempt_by_group_size.rule_290_1_1.established &&
    in_290_full.rule_290_5_1.established false &&
    !(in_290_other_version.rule_290_1_1.established)) = true := by
  decide +kernel

theorem exemption_by_a_parents_accounts_needs_all_conditions_and_no_blocking_ground :
    (in_291_full.rule_291_1_1.established &&
    in_291_full.rule_291_1_2.established &&
    in_291_full.rule_291_2_1_1.established &&
    in_291_full.rule_291_2_1_2.established &&
    in_291_full.rule_291_2_1_3.established &&
    in_291_full.rule_291_2_1_4.established &&
    in_291_full.rule_291_3_1.established &&
    !(in_291_parent_outside_the_union.rule_291_1_1.established) &&
    !(in_291_not_disclosed.rule_291_1_1.established) &&
    !(in_291_disclosed_in_another_language.rule_291_1_1.established) &&
    in_291_not_included.rule_291_2_1_1.established false &&
    !(in_291_not_included.rule_291_1_1.established) &&
    in_291_accounts_not_compliant.rule_291_2_1_2.established false &&
    in_291_report_not_compliant.rule_291_2_1_3.established false &&
    in_291_annex_lacks_the_parent.rule_291_2_1_4.established false &&
    in_291_annex_lacks_method_differences.rule_291_2_1_4.established false &&
    !(in_291_annex_lacks_method_differences.rule_291_1_1.established) &&
    in_291_preparer_would_not_be_obliged.rule_291_1_2.established false &&
    !(in_291_preparer_would_not_be_obliged.rule_291_1_1.established) &&
    in_291_organised_market.rule_291_3_1_1.established &&
    in_291_organised_market.rule_291_3_1.established false &&
    !(in_291_organised_market.rule_291_1_1.established) &&
    !(in_291_organised_market_unknown.rule_291_3_1.established) &&
    !(in_291_organised_market_unknown.rule_291_1_1.established) &&
    in_291_gmbh_minority_request_in_time.rule_291_3_1_2.established &&
    !(in_291_gmbh_minority_request_in_time.rule_291_1_1.established) &&
    in_291_minority_request_one_day_late.rule_291_3_1_2.established false &&
    in_291_minority_request_one_day_late.rule_291_1_1.established &&
    in_291_gmbh_share_below_twenty_percent.rule_291_3_1_2.established false &&
    in_291_gmbh_share_below_twenty_percent.rule_291_1_1.established &&
    in_291_stock_company_ten_percent.rule_291_3_1_2.established &&
    in_291_stock_company_ten_percent.rule_291_3_1.established false &&
    in_291_full.rule_291_3_1_1.established false &&
    !(in_291_other_version.rule_291_1_1.established)) = true := by
  decide +kernel

theorem size_exemption_needs_two_of_three_features_on_two_stichtage_and_no_blocking_ground :
    (in_293_full.rule_293_1_1.established &&
    in_293_full.rule_293_1_1_1.established &&
    in_293_full.rule_293_1_1_2.established &&
    in_293_full.rule_293_1_2.established &&
    in_293_full.rule_293_2_1.established &&
    !(in_293_full.rule_293_4_1.established) &&
    in_293_full.rule_293_5_1.established false &&
    in_293_gross_method_only.rule_293_1_1_1.established &&
    !(in_293_gross_method_only.rule_293_1_1_2.established) &&
    in_293_gross_method_only.rule_293_1_1.established &&
    in_293_net_method_only.rule_293_1_1_1.established false &&
    in_293_net_method_only.rule_293_1_1_2.established &&
    in_293_net_method_only.rule_293_1_1.established &&
    !(in_293_neither_method.rule_293_1_1.established) &&
    in_293_neither_method.rule_293_1_1_1.established false &&
    in_293_one_feature_over.rule_293_1_1_1.established &&
    in_293_two_features_over.rule_293_1_1_1.established false &&
    !(in_293_two_features_over.rule_293_1_1.established) &&
    in_293_limits_exactly_reached.rule_293_1_1_1.established &&
    in_293_balance_sheet_and_staff_over.rule_293_1_1_1.established false &&
    in_293_prior_year_over_previously_exempt.rule_293_1_1_1.established false &&
    in_293_prior_year_over_previously_exempt.rule_293_4_1.established &&
    in_293_prior_year_over_previously_liable.rule_293_4_1.established false &&
    !(in_293_prior_exemption_unknown.rule_293_4_1.established) &&
    in_293_first_year_after_formation.rule_293_4_2.established &&
    in_293_first_year_after_formation.rule_293_1_1_1.established false &&
    in_293_capital_market_group.rule_293_5_1.established &&
    in_293_capital_market_group.rule_293_1_1.established false &&
    !(in_293_capital_market_group.rule_293_4_2.established) &&
    in_293_regulated_sector.rule_293_5_1.established &&
    in_293_regulated_sector.rule_293_1_1.established false &&
    !(in_293_sector_unknown.rule_293_1_1.established) &&
    in_293_deficit_not_counted.rule_293_2_1.established &&
    in_293_deficit_not_counted.rule_293_1_1_1.established &&
    in_293_deficit_counted.rule_293_2_1.established false &&
    in_293_apprentices_in_the_claim.rule_293_1_2.established false &&
    in_293_three_count_dates.rule_293_1_1_1.established false &&
    in_293_three_count_dates.rule_293_1_2.established false &&
    !(in_293_other_version.rule_293_1_1.established)) = true := by
  decide +kernel

end Examples

def package : Package :=
  ⟨"sustainability-and-group-scope", "Nichtfinanzielle Erklärung, Erklärung zur Unternehmensführung und Pflicht zum Konzernabschluss nach §§ 289b–289f, 290, 291 und 293 HGB", Examples.cases⟩

end GermanLegalLean.HGB.SustainabilityAndGroupScope
