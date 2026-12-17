import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.HGB.AccountsDisclosure

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)

abbrev Day := BGB.Deadlines.Date

/-! ### Quellen -/

abbrev src_325_1_1_1 := "hgb.325.1.1.1.accounts-and-reports-disclosed-in-german"
abbrev src_325_1_1_2 := "hgb.325.1.1.2.supervisory-board-report-and-declaration-disclosed"
abbrev src_325_1_2 := "hgb.325.1.2.documents-submitted-electronically-to-the-register"
abbrev src_325_1_3 := "hgb.325.1.3.issuers-documents-forwarded-to-the-european-access-point"
abbrev src_325_1a_1 := "hgb.325.1a.1.documents-submitted-within-one-year-of-the-balance-sheet-date"
abbrev src_325_1a_2 := "hgb.325.1a.2.late-supervisory-documents-disclosed-without-delay"
abbrev src_325_1b_1 := "hgb.325.1b.1.amendments-disclosed"
abbrev src_325_1b_2 := "hgb.325.1b.2.appropriation-resolution-disclosed-once-available"
abbrev src_325_2a_1 := "hgb.325.2a.1.ifrs-single-entity-statement-may-replace-the-annual-financial-statements"
abbrev src_325_2a_2 := "hgb.325.2a.2.ifrs-standards-followed-in-full"
abbrev src_325_2b_1_1 := "hgb.325.2b.1.1.opinion-on-the-ifrs-statement-included"
abbrev src_325_2b_1_2 := "hgb.325.2b.1.2.appropriation-proposal-included-with-the-result"
abbrev src_325_2b_1_3 := "hgb.325.2b.1.3.annual-statements-filed-permanently-in-german-in-time"
abbrev src_325_3_1 := "hgb.325.3.1.group-accounts-disclosed-alike"
abbrev src_325_4_1 := "hgb.325.4.1.capital-market-companies-submit-within-four-months"
abbrev src_325_4_3 := "hgb.325.4.3.capital-market-companies-submit-together-with-the-internet-publication"
abbrev src_325a_1_1 := "hgb.325a.1.1.branch-discloses-the-head-offices-accounts"
abbrev src_325a_1_2 := "hgb.325a.1.2.one-branch-suffices-where-there-are-several"
abbrev src_325a_1_3 := "hgb.325a.1.3.other-branches-state-name-register-and-number"
abbrev src_325a_1_4 := "hgb.325a.1.4.documents-submitted-in-german"
abbrev src_325a_2_1 := "hgb.325a.2.1.credit-institutions-and-insurers-are-excluded"
abbrev src_325a_3_1 := "hgb.325a.3.1.micro-status-follows-the-law-of-the-other-state"
abbrev src_325a_3_2 := "hgb.325a.3.2.deposit-where-the-foreign-law-allows-it"
abbrev src_325a_4_1 := "hgb.325a.4.1.register-requests-prompt-disclosure-of-the-change"
abbrev src_326_1_1 := "hgb.326.1.1.small-companies-submit-only-balance-sheet-and-notes"
abbrev src_326_1_2 := "hgb.326.1.2.notes-without-income-statement-items"
abbrev src_326_2_1 := "hgb.326.2.1.micro-companies-submit-only-the-balance-sheet-and-may-demand-deposit"
abbrev src_326_2_2 := "hgb.326.2.2.micro-relief-needs-the-notice-on-the-size-criteria"
abbrev src_327_1 := "hgb.327.1.medium-companies-apply-paragraph-325-1-with-the-reliefs"
abbrev src_327_1_1 := "hgb.327.1.1.medium-companies-submit-the-balance-sheet-in-the-small-form"
abbrev src_327_2_1 := "hgb.327.2.1.listed-items-shown-separately"
abbrev src_327_1_2 := "hgb.327.1.2.notes-without-the-listed-items"
abbrev src_327a_1 := "hgb.327a.1.debt-issuers-with-large-denominations-are-relieved"
abbrev src_328_1_1 := "hgb.328.1.1.statements-reproduced-as-the-rules-require"
abbrev src_328_1_2 := "hgb.328.1.2.reproduction-complete-and-correct"
abbrev src_328_1_4_1 := "hgb.328.1.4.1.issuers-use-the-single-electronic-reporting-format"
abbrev src_328_1a_1 := "hgb.328.1a.1.date-of-adoption-stated"
abbrev src_328_1a_2 := "hgb.328.1a.2.audit-opinion-reproduced-in-full"
abbrev src_328_1a_3 := "hgb.328.1a.3.hint-where-disclosure-is-not-simultaneous"
abbrev src_328_2_1 := "hgb.328.2.1.headline-for-non-statutory-reproductions"
abbrev src_328_2_2 := "hgb.328.2.2.no-audit-opinion-on-non-statutory-reproductions"
abbrev src_328_3_2 := "hgb.328.3.2.late-documents-state-the-statement-and-the-place"
abbrev src_329_1_1 := "hgb.329.1.1.register-checks-timeliness-and-completeness"
abbrev src_329_1_2 := "hgb.329.1.2.issuers-checked-after-forwarding"
abbrev src_329_1_3 := "hgb.329.1.3.register-may-use-the-courts-data"
abbrev src_329_2_1 := "hgb.329.2.1.register-may-demand-revenue-and-staff-numbers"
abbrev src_329_2_2 := "hgb.329.2.2.unanswered-demand-makes-the-reliefs-unjustified"
abbrev src_329_3_1 := "hgb.329.3.1.translation-may-be-demanded"
abbrev src_329_4_1 := "hgb.329.4.1.missing-documents-reported-to-the-fine-authority"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

/-- Gemeinsame Eingaben jeder Prüfung. -/
structure Ctx where
  name : String
  atTime : Moment
  pinnedVersionApplies : Evidence := .unknown

def Ctx.base (c : Ctx) (source : String) : Guard := .all [
  .check "Der Gegenstand der Prüfung ist bezeichnet" (!c.name.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" c.pinnedVersionApplies [source]]

private def notAfter (a b : Day) : Bool := compare a b != .gt

private def sameDay (a b : Day) : Bool := compare a b == .eq

/-- Der Tag liegt vor, und er liegt nicht nach der Grenze. -/
private def onTime (d : Option Day) (limit : Day) : Bool :=
  match d with
  | some x => notAfter x limit
  | none => false

private def sameOpt (a b : Option Day) : Bool :=
  match a, b with
  | some x, some y => sameDay x y
  | _, _ => false

/-- Größenklasse nach § 267 und § 267a; die Einstufung ist Eingabe. -/
inductive Size where
  | micro | small | medium | large
  deriving BEq, DecidableEq

/-- Eine offenzulegende Unterlage. -/
structure Piece where
  name : String
  /-- Die Unterlage ist aufzustellen oder zu erstellen. -/
  due : Bool := true
  sent : Bool := false
  german : Bool := true

/-! ### § 325: Offenlegung -/

structure Disclosure extends Ctx where
  /-- Abschlussstichtag des Geschäftsjahrs. -/
  yearEnd : Day := date("2025-12-31")
  /-- Unterlagen nach Absatz 1 Satz 1 Nummer 1. -/
  accounts : List Piece := []
  /-- Unterlagen nach Absatz 1 Satz 1 Nummer 2. -/
  board : List Piece := []
  electronic : Bool := false
  issuer : Evidence := .unknown
  is327a : Evidence := .unknown
  forwarded : Bool := false
  /-- Tag der Übermittlung der Unterlagen nach Nummer 1. -/
  sentOn : Option Day := none
  boardAvailableOn : Option Day := none
  boardSentOn : Option Day := none
  promptly : Evidence := .unknown
  changed : Bool := false
  changeDisclosed : Bool := false
  onlyProposal : Bool := false
  resolutionAvailable : Bool := false
  resolutionDisclosed : Bool := false
  size : Size := .large
  ifrsStatement : Bool := false
  ifrsPrepared : Evidence := .unknown
  ifrsComplete : Evidence := .unknown
  opinionIncluded : Bool := false
  proposalIncluded : Bool := false
  resultStated : Bool := false
  filedPermanently : Bool := false
  groupDue : Bool := false
  groupDisclosed : Bool := false
  groupSentOn : Option Day := none
  is264d : Evidence := .unknown
  internetOn : Option Day := none

/-- Ende der Jahresfrist des Absatzes 1a Satz 1: gleicher Tag des zwölften folgenden Monats. -/
def Disclosure.oneYear (a : Disclosure) : Day := a.yearEnd.addMonthsClip (.ofNat 12)

/-- Ende der Frist des Absatzes 4 Satz 1: gleicher Tag des vierten folgenden Monats. -/
def Disclosure.fourMonths (a : Disclosure) : Day := a.yearEnd.addMonthsClip (.ofNat 4)

def Disclosure.hasAccounts (a : Disclosure) : Bool := a.accounts.any (·.due)

def Disclosure.rule_325_1_1_1 (a : Disclosure) : Guard := .all [
  a.base src_325_1_1_1,
  .check "Mindestens eine Unterlage nach Nummer 1 ist aufzustellen" a.hasAccounts,
  .all (a.accounts.map fun d => .check s!"{d.name}: nicht aufzustellen oder in deutscher Sprache offengelegt" (!d.due || (d.sent && d.german)))]

def Disclosure.rule_325_1_1_2 (a : Disclosure) : Guard := .all [
  a.base src_325_1_1_2,
  .check "Mindestens eine Unterlage nach Nummer 2 ist aufzustellen" (a.board.any (·.due)),
  .all (a.board.map fun d => .check s!"{d.name}: nicht aufzustellen oder in deutscher Sprache offengelegt" (!d.due || (d.sent && d.german)))]

def Disclosure.rule_325_1_2 (a : Disclosure) : Guard := .all [
  a.base src_325_1_2,
  .check "Es sind Unterlagen zu übermitteln" (a.hasAccounts || a.board.any (·.due)),
  .check "Die Unterlagen sind elektronisch zur Einstellung in das Unternehmensregister übermittelt" a.electronic]

def Disclosure.rule_325_1_3 (a : Disclosure) : Guard := .all [
  a.base src_325_1_3,
  .fact "Die Gesellschaft begibt als Inlandsemittent Wertpapiere" a.issuer [src_325_1_3],
  .neg (.fact "Die Gesellschaft ist eine Kapitalgesellschaft im Sinne des § 327a" a.is327a [src_325_1_3]),
  .check "Die Unterlagen sind auch zur Weiterleitung an das zentrale europäische Zugangsportal übermittelt" a.forwarded]

def Disclosure.rule_325_1a_1 (a : Disclosure) : Guard := .all [
  a.base src_325_1a_1,
  .check "Es sind Unterlagen nach Absatz 1 Satz 1 Nummer 1 zu übermitteln" a.hasAccounts,
  .check "Die Unterlagen sind spätestens ein Jahr nach dem Abschlussstichtag übermittelt" (onTime a.sentOn a.oneYear)]

def Disclosure.rule_325_1a_2 (a : Disclosure) : Guard := .all [
  a.base src_325_1a_2,
  .check "Die Unterlagen nach Nummer 2 lagen nicht innerhalb der Jahresfrist vor"
    (match a.boardAvailableOn with | some d => !notAfter d a.oneYear | none => false),
  .check "Die Unterlagen sind nicht vor ihrem Vorliegen übermittelt"
    (match a.boardAvailableOn, a.boardSentOn with | some v, some s => notAfter v s | _, _ => false),
  .fact "Die Unterlagen sind unverzüglich nach ihrem Vorliegen übermittelt" a.promptly [src_325_1a_2]]

def Disclosure.rule_325_1b_1 (a : Disclosure) : Guard := .all [
  a.base src_325_1b_1,
  .check "Der Jahresabschluss oder der Lagebericht ist geändert" a.changed,
  .check "Die Änderung ist offengelegt" a.changeDisclosed]

def Disclosure.rule_325_1b_2 (a : Disclosure) : Guard := .all [
  a.base src_325_1b_2,
  .check "Im Jahresabschluss ist nur der Vorschlag für die Ergebnisverwendung enthalten" a.onlyProposal,
  .check "Der Beschluss über die Ergebnisverwendung liegt vor" a.resolutionAvailable,
  .check "Der Beschluss ist offengelegt" a.resolutionDisclosed]

def Disclosure.rule_325_2a_1 (a : Disclosure) : Guard := .all [
  a.base src_325_2a_1,
  .check "Die Kapitalgesellschaft ist groß (§ 267 Absatz 3)" (a.size == .large),
  .check "An die Stelle des Jahresabschlusses tritt ein Einzelabschluss" a.ifrsStatement,
  .fact "Der Einzelabschluss ist nach den in § 315e Absatz 1 bezeichneten Standards aufgestellt" a.ifrsPrepared [src_325_2a_1]]

def Disclosure.rule_325_2a_2 (a : Disclosure) : Guard := .all [
  a.base src_325_2a_2,
  .check "Das Wahlrecht ist ausgeübt" a.ifrsStatement,
  .fact "Die Standards sind vollständig befolgt" a.ifrsComplete [src_325_2a_2]]

def Disclosure.rule_325_2b_1_1 (a : Disclosure) : Guard := .all [
  a.base src_325_2b_1_1,
  .check "Das Wahlrecht nach Absatz 2a ist ausgeübt" a.ifrsStatement,
  .check "Der Vermerk zum Abschluss nach Absatz 2a ist in die Offenlegung einbezogen" a.opinionIncluded]

def Disclosure.rule_325_2b_1_2 (a : Disclosure) : Guard := .all [
  a.base src_325_2b_1_2,
  .check "Das Wahlrecht nach Absatz 2a ist ausgeübt" a.ifrsStatement,
  .check "Der Verwendungsvorschlag und gegebenenfalls der Beschluss sind einbezogen" a.proposalIncluded,
  .check "Das Jahresergebnis ist angegeben" a.resultStated]

def Disclosure.rule_325_2b_1_3 (a : Disclosure) : Guard := .all [
  a.base src_325_2b_1_3,
  .check "Das Wahlrecht nach Absatz 2a ist ausgeübt" a.ifrsStatement,
  .check "Der Jahresabschluss mit Vermerk ist durch dauerhafte Hinterlegung elektronisch übermittelt" (a.electronic && a.filedPermanently),
  .check "Die Übermittlung ist innerhalb der Jahresfrist erfolgt" (onTime a.sentOn a.oneYear),
  .check "Die Unterlagen sind in deutscher Sprache" (a.accounts.all (·.german))]

def Disclosure.rule_325_3_1 (a : Disclosure) : Guard := .all [
  a.base src_325_3_1,
  .check "Die Gesellschaft hat einen Konzernabschluss und einen Konzernlagebericht aufzustellen" a.groupDue,
  .check "Der Konzernabschluss und der Konzernlagebericht sind offengelegt" a.groupDisclosed,
  .check "Die Übermittlung ist innerhalb der Jahresfrist erfolgt" (onTime a.groupSentOn a.oneYear)]

def Disclosure.rule_325_4_1 (a : Disclosure) : Guard := .all [
  a.base src_325_4_1,
  .fact "Die Gesellschaft ist kapitalmarktorientiert im Sinne des § 264d" a.is264d [src_325_4_1],
  .check "Die Unterlagen sind spätestens vier Monate nach dem Abschlussstichtag übermittelt" (onTime a.sentOn a.fourMonths)]

def Disclosure.rule_325_4_3 (a : Disclosure) : Guard := .all [
  a.base src_325_4_3,
  .fact "Die Gesellschaft ist kapitalmarktorientiert im Sinne des § 264d" a.is264d [src_325_4_3],
  .check "Die Übermittlung erfolgt am Tag der öffentlichen Zugänglichmachung im Internet" (sameOpt a.sentOn a.internetOn)]

/-! ### § 325a: Zweigniederlassungen von Kapitalgesellschaften mit Sitz im Ausland -/

structure ForeignBranch extends Ctx where
  foreignSeat : Bool := true
  mainDocsDisclosed : Bool := false
  /-- Zahl der inländischen Zweigniederlassungen derselben Gesellschaft. -/
  branches : Nat := 1
  /-- Zahl der Zweigniederlassungen, die die Unterlagen offengelegt haben. -/
  disclosingBranches : Nat := 0
  /-- Die geprüfte Zweigniederlassung hat selbst offengelegt. -/
  thisDisclosed : Bool := false
  referenceStated : Bool := false
  german : Bool := false
  creditInstitute : Evidence := .unknown
  insurer : Evidence := .unknown
  microByForeignLaw : Evidence := .unknown
  foreignDepositAllowed : Evidence := .unknown
  deposited : Bool := false
  changeReceived : Bool := false
  changeDisclosed : Bool := false
  requestedPromptly : Bool := false

def ForeignBranch.rule_325a_1_1 (a : ForeignBranch) : Guard := .all [
  a.base src_325a_1_1,
  .check "Die Gesellschaft hat ihren Sitz in einem anderen Staat" a.foreignSeat,
  .neg (.fact "Die Zweigniederlassung ist die eines Kreditinstituts im Sinne des § 340" a.creditInstitute [src_325a_1_1]),
  .neg (.fact "Die Zweigniederlassung ist die eines Versicherungsunternehmens im Sinne des § 341" a.insurer [src_325a_1_1]),
  .check "Die Unterlagen der Hauptniederlassung sind nach den §§ 325, 327a und 328 offengelegt" a.mainDocsDisclosed]

def ForeignBranch.rule_325a_1_2 (a : ForeignBranch) : Guard := .all [
  a.base src_325a_1_2,
  .check "Mehrere inländische Zweigniederlassungen derselben Gesellschaft bestehen" (2 ≤ a.branches),
  .check "Genau eine dieser Zweigniederlassungen hat die Unterlagen offengelegt" (a.disclosingBranches == 1)]

def ForeignBranch.rule_325a_1_3 (a : ForeignBranch) : Guard := .all [
  a.base src_325a_1_3,
  .check "Mehrere inländische Zweigniederlassungen derselben Gesellschaft bestehen" (2 ≤ a.branches),
  .check "Genau eine andere Zweigniederlassung hat die Unterlagen offengelegt" (a.disclosingBranches == 1 && !a.thisDisclosed),
  .check "Name, Register und Registernummer der offenlegenden Zweigniederlassung sind angegeben" a.referenceStated]

def ForeignBranch.rule_325a_1_4 (a : ForeignBranch) : Guard := .all [
  a.base src_325a_1_4,
  .check "Die Gesellschaft hat ihren Sitz in einem anderen Staat" a.foreignSeat,
  .check "Die Unterlagen sind in deutscher Sprache übermittelt" a.german]

def ForeignBranch.rule_325a_2_1 (a : ForeignBranch) : Guard := .all [
  a.base src_325a_2_1,
  .any [.fact "Die Zweigniederlassung ist die eines Kreditinstituts im Sinne des § 340" a.creditInstitute [src_325a_2_1],
        .fact "Die Zweigniederlassung ist die eines Versicherungsunternehmens im Sinne des § 341" a.insurer [src_325a_2_1]]]

def ForeignBranch.rule_325a_3_1 (a : ForeignBranch) : Guard := .all [
  a.base src_325a_3_1,
  .check "Die Gesellschaft hat ihren Sitz in einem anderen Staat" a.foreignSeat,
  .fact "Die Gesellschaft ist nach dem Recht des anderen Staates eine Kleinstkapitalgesellschaft" a.microByForeignLaw [src_325a_3_1]]

def ForeignBranch.rule_325a_3_2 (a : ForeignBranch) : Guard := .all [
  a.base src_325a_3_2,
  .fact "Die Gesellschaft ist nach dem Recht des anderen Staates eine Kleinstkapitalgesellschaft" a.microByForeignLaw [src_325a_3_2],
  .fact "Das maßgebliche Recht erlaubt die Erfüllung der Offenlegungspflicht durch Hinterlegung der Bilanz" a.foreignDepositAllowed [src_325a_3_2],
  .check "Die Offenlegung ist durch Hinterlegung bewirkt" a.deposited]

def ForeignBranch.rule_325a_4_1 (a : ForeignBranch) : Guard := .all [
  a.base src_325a_4_1,
  .check "Zum Zeitpunkt eines Dateneingangs nach § 9b Absatz 4 Satz 2 liegt eine Änderung vor" a.changeReceived,
  .check "Die Änderung ist noch nicht offengelegt" (!a.changeDisclosed),
  .check "Die Gesellschaft ist zur unverzüglichen Offenlegung aufgefordert" a.requestedPromptly]

/-! ### § 326: Erleichterungen für kleine Kapitalgesellschaften und Kleinstkapitalgesellschaften -/

structure SmallRelief extends Ctx where
  size : Size := .small
  balanceSent : Bool := false
  notesSent : Bool := false
  notesWithoutIncomeItems : Bool := false
  depositRequested : Bool := false
  /-- Das Merkmal Bilanzsumme nach § 267a Absatz 1 ist nicht überschritten. -/
  assetsWithin : Bool := false
  revenueWithin : Bool := false
  staffWithin : Bool := false
  notified : Bool := false

/-- Zahl der nicht überschrittenen Merkmale des § 267a Absatz 1. -/
def SmallRelief.within (a : SmallRelief) : Nat :=
  (if a.assetsWithin then 1 else 0) + (if a.revenueWithin then 1 else 0) + (if a.staffWithin then 1 else 0)

def SmallRelief.rule_326_1_1 (a : SmallRelief) : Guard := .all [
  a.base src_326_1_1,
  .check "Die Kapitalgesellschaft ist klein (§ 267 Absatz 1)" (a.size == .small),
  .check "Die Bilanz ist übermittelt" a.balanceSent,
  .check "Der Anhang ist übermittelt" a.notesSent]

def SmallRelief.rule_326_1_2 (a : SmallRelief) : Guard := .all [
  a.base src_326_1_2,
  .check "Die Kapitalgesellschaft ist klein (§ 267 Absatz 1)" (a.size == .small),
  .check "Der Anhang ist übermittelt" a.notesSent,
  .check "Der Anhang enthält die Angaben zur Gewinn- und Verlustrechnung nicht" a.notesWithoutIncomeItems]

def SmallRelief.rule_326_2_2 (a : SmallRelief) : Guard := .all [
  a.base src_326_2_2,
  .check "Die Kapitalgesellschaft ist eine Kleinstkapitalgesellschaft (§ 267a)" (a.size == .micro),
  .check "Mindestens zwei der drei Merkmale des § 267a Absatz 1 sind nicht überschritten" (2 ≤ a.within),
  .check "Die Mitteilung an die das Unternehmensregister führende Stelle ist erfolgt" a.notified]

def SmallRelief.rule_326_2_1 (a : SmallRelief) : Guard := .all [
  a.base src_326_2_1,
  .check "Die Kapitalgesellschaft ist eine Kleinstkapitalgesellschaft (§ 267a)" (a.size == .micro),
  .check "Die Bilanz ist übermittelt" a.balanceSent,
  .check "Die Einstellung durch dauerhafte Hinterlegung ist verlangt" a.depositRequested,
  a.rule_326_2_2]

/-! ### § 327: Erleichterungen für mittelgroße Kapitalgesellschaften -/

/-- Die nach § 327 Nummer 1 zusätzlich gesondert anzugebenden Posten des § 266 Absatz 2 und 3. -/
def requiredItems : List String :=
  ["A I 1", "A I 2", "A II 1", "A II 2", "A II 3", "A II 4", "A III 1", "A III 2", "A III 3", "A III 4",
   "B II 2", "B II 3", "B III 1", "C 1", "C 2", "C 6", "C 7"]

structure MediumRelief extends Ctx where
  size : Size := .medium
  shortForm : Bool := false
  shownSeparately : List String := []
  notesWithoutListed : Bool := false

def MediumRelief.rule_327_2_1 (a : MediumRelief) : Guard := .all [
  a.base src_327_2_1,
  .check "Die Kapitalgesellschaft ist mittelgroß (§ 267 Absatz 2)" (a.size == .medium),
  .check "Alle aufgeführten Posten sind in Bilanz oder Anhang gesondert angegeben" (requiredItems.all a.shownSeparately.contains)]

def MediumRelief.rule_327_1_1 (a : MediumRelief) : Guard := .all [
  a.base src_327_1_1,
  .check "Die Kapitalgesellschaft ist mittelgroß (§ 267 Absatz 2)" (a.size == .medium),
  .check "Die Bilanz ist nur in der für kleine Kapitalgesellschaften vorgeschriebenen Form übermittelt" a.shortForm,
  a.rule_327_2_1]

def MediumRelief.rule_327_1_2 (a : MediumRelief) : Guard := .all [
  a.base src_327_1_2,
  .check "Die Kapitalgesellschaft ist mittelgroß (§ 267 Absatz 2)" (a.size == .medium),
  .check "Der Anhang ist ohne die Angaben nach § 285 Nummer 2, 8 Buchstabe a und 12 übermittelt" a.notesWithoutListed]

def MediumRelief.rule_327_1 (a : MediumRelief) : Guard := .all [
  a.base src_327_1,
  .check "Die Kapitalgesellschaft ist mittelgroß (§ 267 Absatz 2)" (a.size == .medium),
  .any [a.rule_327_1_1, a.rule_327_1_2]]

/-! ### § 327a: Erleichterung für bestimmte kapitalmarktorientierte Kapitalgesellschaften -/

structure MarketRelief extends Ctx where
  /-- Die Gesellschaft begibt ausschließlich zum Handel an einem organisierten Markt zugelassene Schuldtitel. -/
  onlyDebt : Evidence := .unknown
  /-- Mindeststückelung in Euro, bei anderer Währung der Gegenwert am Ausgabetag. -/
  minDenomination : Nat := 0

def MarketRelief.rule_327a_1 (a : MarketRelief) : Guard := .all [
  a.base src_327a_1,
  .fact "Die Gesellschaft begibt ausschließlich zum Handel an einem organisierten Markt zugelassene Schuldtitel im Sinne des § 2 Absatz 1 Nummer 3 des Wertpapierhandelsgesetzes" a.onlyDebt [src_327a_1],
  .check "Die Mindeststückelung beträgt mindestens 100 000 Euro" (100000 ≤ a.minDenomination)]

/-! ### § 328: Form, Format und Inhalt der Unterlagen -/

structure Reproduction extends Ctx where
  conforms : Evidence := .unknown
  reliefUsed : Bool := false
  reliefAllowed : Evidence := .unknown
  complete : Evidence := .unknown
  correct : Evidence := .unknown
  issuer : Evidence := .unknown
  is327a : Evidence := .unknown
  esef : Bool := false
  dateStated : Bool := false
  audited : Bool := false
  opinionVerbatim : Bool := false
  onlyPartly : Bool := false
  onlyPartlyHint : Bool := false
  notSimultaneous : Bool := false
  hintGiven : Bool := false
  legalForm : Bool := true
  headlineHint : Bool := false
  opinionAttached : Bool := false
  late : Bool := false
  refersStated : Bool := false
  whereStated : Bool := false

def Reproduction.rule_328_1_1 (a : Reproduction) : Guard := .all [
  a.base src_328_1_1,
  .any [.fact "Die Wiedergabe entspricht den für die Aufstellung maßgeblichen Vorschriften" a.conforms [src_328_1_1],
        .all [.check "Erleichterungen nach den §§ 326 und 327 sind in Anspruch genommen" a.reliefUsed,
              .fact "Die Erleichterungen durften in Anspruch genommen werden" a.reliefAllowed [src_328_1_1]]]]

def Reproduction.rule_328_1_2 (a : Reproduction) : Guard := .all [
  a.base src_328_1_2,
  .fact "Die Wiedergabe ist vollständig" a.complete [src_328_1_2],
  .fact "Die Wiedergabe ist richtig" a.correct [src_328_1_2]]

def Reproduction.rule_328_1_4_1 (a : Reproduction) : Guard := .all [
  a.base src_328_1_4_1,
  .fact "Die Gesellschaft begibt als Inlandsemittent Wertpapiere" a.issuer [src_328_1_4_1],
  .neg (.fact "Die Gesellschaft ist eine Kapitalgesellschaft im Sinne des § 327a" a.is327a [src_328_1_4_1]),
  .check "Die Unterlagen sind im einheitlichen elektronischen Berichtsformat offengelegt" a.esef]

def Reproduction.rule_328_1a_1 (a : Reproduction) : Guard := .all [
  a.base src_328_1a_1,
  .check "Das Datum der Feststellung oder Billigung ist angegeben" a.dateStated]

def Reproduction.rule_328_1a_2 (a : Reproduction) : Guard := .all [
  a.base src_328_1a_2,
  .check "Der Abschluss ist auf Grund gesetzlicher Vorschriften geprüft" a.audited,
  .check "Der Bestätigungsvermerk ist im vollständigen Wortlaut wiedergegeben" a.opinionVerbatim,
  .any [.check "Der Jahresabschluss ist vollständig offengelegt" (!a.onlyPartly),
        .check "Bei nur teilweiser Offenlegung ist auf den Bezug zum vollständigen Jahresabschluss hingewiesen" a.onlyPartlyHint]]

def Reproduction.rule_328_1a_3 (a : Reproduction) : Guard := .all [
  a.base src_328_1a_3,
  .check "Die Offenlegung erfolgt nicht gleichzeitig mit allen anderen Unterlagen" a.notSimultaneous,
  .check "Darauf ist hingewiesen" a.hintGiven]

def Reproduction.rule_328_2_1 (a : Reproduction) : Guard := .all [
  a.base src_328_2_1,
  .check "Der Abschluss ist nicht in der vorgeschriebenen Form wiedergegeben" (!a.legalForm),
  .check "Die Überschrift weist darauf hin" a.headlineHint]

def Reproduction.rule_328_2_2 (a : Reproduction) : Guard := .all [
  a.base src_328_2_2,
  .check "Der Abschluss ist nicht in der vorgeschriebenen Form wiedergegeben" (!a.legalForm),
  .check "Ein Bestätigungsvermerk ist nicht beigefügt" (!a.opinionAttached)]

def Reproduction.rule_328_3_2 (a : Reproduction) : Guard := .all [
  a.base src_328_3_2,
  .check "Die Unterlagen werden nachträglich offengelegt" a.late,
  .check "Angegeben ist, auf welchen Abschluss sie sich beziehen" a.refersStated,
  .check "Angegeben ist, wo der Abschluss offengelegt worden ist" a.whereStated]

/-! ### § 329: Prüfungs- und Unterrichtungspflicht der das Unternehmensregister führenden Stelle -/

structure RegisterReview extends Ctx where
  checked : Bool := false
  checkedTimeliness : Bool := false
  checkedCompleteness : Bool := false
  issuer : Evidence := .unknown
  is327a : Evidence := .unknown
  checkedOn : Option Day := none
  forwardedOn : Option Day := none
  dataNeeded : Bool := false
  dataUsed : Bool := false
  doubtOnRelief : Evidence := .unknown
  demanded : Bool := false
  demandedOn : Day := date("2026-05-01")
  graceDays : Nat := 0
  repliedOn : Option Day := none
  translationCase : Bool := false
  translationDemanded : Bool := false
  received : Bool := true
  complete : Bool := true
  informed : Bool := false

/-- Letzter Tag der gesetzten Frist. -/
def RegisterReview.replyDue (a : RegisterReview) : Day := a.demandedOn.addDays (.ofNat a.graceDays)

def RegisterReview.rule_329_1_1 (a : RegisterReview) : Guard := .all [
  a.base src_329_1_1,
  .check "Die Stelle hat die Prüfung durchgeführt" a.checked,
  .check "Geprüft sind die Fristwahrung und die Vollzähligkeit" (a.checkedTimeliness && a.checkedCompleteness)]

def RegisterReview.rule_329_1_2 (a : RegisterReview) : Guard := .all [
  a.base src_329_1_2,
  .fact "Die Gesellschaft begibt als Inlandsemittent Wertpapiere" a.issuer [src_329_1_2],
  .neg (.fact "Die Gesellschaft ist eine Kapitalgesellschaft im Sinne des § 327a" a.is327a [src_329_1_2]),
  .check "Die Prüfung erfolgt nach der Weiterleitung an das zentrale europäische Zugangsportal"
    (match a.checkedOn, a.forwardedOn with | some c, some f => notAfter f c | _, _ => false)]

def RegisterReview.rule_329_1_3 (a : RegisterReview) : Guard := .all [
  a.base src_329_1_3,
  .check "Die Daten sind für die Erfüllung der Aufgaben nach Satz 1 erforderlich" a.dataNeeded,
  .check "Die von den Landesjustizverwaltungen nach § 8b Absatz 3 Satz 2 übermittelten Daten werden verwendet" a.dataUsed]

def RegisterReview.rule_329_2_1 (a : RegisterReview) : Guard := .all [
  a.base src_329_2_1,
  .fact "Die Prüfung gibt Anlass zu der Annahme, dass Erleichterungen nicht hätten in Anspruch genommen werden dürfen" a.doubtOnRelief [src_329_2_1],
  .check "Die Mitteilung der Umsatzerlöse und der durchschnittlichen Arbeitnehmerzahl ist verlangt" a.demanded,
  .check "Eine Frist ist gesetzt" (0 < a.graceDays)]

def RegisterReview.rule_329_2_2 (a : RegisterReview) : Guard := .all [
  a.base src_329_2_2,
  .check "Die Mitteilung ist verlangt und eine Frist gesetzt" (a.demanded && 0 < a.graceDays),
  .check "Die Mitteilung ist nicht fristgemäß erfolgt" (!onTime a.repliedOn a.replyDue)]

def RegisterReview.rule_329_3_1 (a : RegisterReview) : Guard := .all [
  a.base src_329_3_1,
  .check "Es liegt ein Fall des § 325a Absatz 1 Satz 5 oder des § 340l Absatz 2 Satz 6 vor" a.translationCase,
  .check "Die Vorlage der Übersetzung ist im Einzelfall verlangt" a.translationDemanded]

def RegisterReview.rule_329_4_1 (a : RegisterReview) : Guard := .all [
  a.base src_329_4_1,
  .check "Die Prüfung nach Absatz 1 Satz 1 ist durchgeführt" a.checked,
  .check "Die Unterlagen sind nicht oder unvollständig übermittelt" (!(a.received && a.complete)),
  .check "Die zuständige Verwaltungsbehörde ist unterrichtet" a.informed]

/-! ### Findings -/

def Disclosure.findings325 (a : Disclosure) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "accounts-and-reports-disclosed-in-german" [src_325_1_1_1] "Die aufzustellenden Unterlagen nach Nummer 1 sind in deutscher Sprache offengelegt" a.rule_325_1_1_1,
   b "supervisory-board-report-and-declaration-disclosed" [src_325_1_1_2] "Der Bericht des Aufsichtsrats und die Erklärung nach § 161 des Aktiengesetzes sind in deutscher Sprache offengelegt" a.rule_325_1_1_2,
   b "documents-submitted-electronically-to-the-register" [src_325_1_2] "Die Unterlagen sind der das Unternehmensregister führenden Stelle elektronisch übermittelt" a.rule_325_1_2,
   b "issuers-documents-forwarded-to-the-european-access-point" [src_325_1_3] "Die Unterlagen des Inlandsemittenten sind auch zur Weiterleitung an das zentrale europäische Zugangsportal übermittelt" a.rule_325_1_3,
   b "documents-submitted-within-one-year-of-the-balance-sheet-date" [src_325_1a_1] "Die Unterlagen sind spätestens ein Jahr nach dem Abschlussstichtag übermittelt" a.rule_325_1a_1,
   b "late-supervisory-documents-disclosed-without-delay" [src_325_1a_2] "Die erst nach der Jahresfrist vorliegenden Unterlagen nach Nummer 2 sind unverzüglich nach ihrem Vorliegen offengelegt" a.rule_325_1a_2,
   b "amendments-disclosed" [src_325_1b_1] "Die Änderung des Jahresabschlusses oder des Lageberichts ist offengelegt" a.rule_325_1b_1,
   b "appropriation-resolution-disclosed-once-available" [src_325_1b_2] "Der Beschluss über die Ergebnisverwendung ist nach seinem Vorliegen offengelegt" a.rule_325_1b_2,
   b "ifrs-single-entity-statement-may-replace-the-annual-financial-statements" [src_325_2a_1] "Bei einer großen Kapitalgesellschaft darf ein Einzelabschluss nach internationalen Rechnungslegungsstandards an die Stelle des Jahresabschlusses treten" a.rule_325_2a_1,
   b "ifrs-standards-followed-in-full" [src_325_2a_2] "Die internationalen Rechnungslegungsstandards sind vollständig befolgt" a.rule_325_2a_2,
   b "opinion-on-the-ifrs-statement-included" [src_325_2b_1_1] "Der Vermerk zum Einzelabschluss ist in die Offenlegung einbezogen" a.rule_325_2b_1_1,
   b "appropriation-proposal-included-with-the-result" [src_325_2b_1_2] "Der Verwendungsvorschlag ist unter Angabe des Jahresergebnisses in die Offenlegung einbezogen" a.rule_325_2b_1_2,
   b "annual-statements-filed-permanently-in-german-in-time" [src_325_2b_1_3] "Der Jahresabschluss mit Vermerk ist fristgerecht in deutscher Sprache durch dauerhafte Hinterlegung übermittelt" a.rule_325_2b_1_3,
   b "group-accounts-disclosed-alike" [src_325_3_1] "Der Konzernabschluss und der Konzernlagebericht sind entsprechend den Absätzen 1 bis 1b offengelegt" a.rule_325_3_1,
   b "capital-market-companies-submit-within-four-months" [src_325_4_1] "Die Unterlagen der kapitalmarktorientierten Kapitalgesellschaft sind innerhalb von vier Monaten übermittelt" a.rule_325_4_1,
   b "capital-market-companies-submit-together-with-the-internet-publication" [src_325_4_3] "Die Unterlagen sind gleichzeitig mit der öffentlichen Zugänglichmachung im Internet übermittelt" a.rule_325_4_3]

def ForeignBranch.findings325a (a : ForeignBranch) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "branch-discloses-the-head-offices-accounts" [src_325a_1_1] "Die Unterlagen der Rechnungslegung der Hauptniederlassung sind von der inländischen Zweigniederlassung nach den §§ 325, 327a und 328 offengelegt" a.rule_325a_1_1,
   b "one-branch-suffices-where-there-are-several" [src_325a_1_2] "Bei mehreren Zweigniederlassungen genügt die Offenlegung durch eine von ihnen" a.rule_325a_1_2,
   b "other-branches-state-name-register-and-number" [src_325a_1_3] "Die übrigen Zweigniederlassungen haben Name, Register und Registernummer der offenlegenden Zweigniederlassung angegeben" a.rule_325a_1_3,
   b "documents-submitted-in-german" [src_325a_1_4] "Die Unterlagen sind in deutscher Sprache übermittelt" a.rule_325a_1_4,
   b "credit-institutions-and-insurers-are-excluded" [src_325a_2_1] "Die Vorschrift gilt nicht für die Zweigniederlassung eines Kreditinstituts oder Versicherungsunternehmens" a.rule_325a_2_1,
   b "micro-status-follows-the-law-of-the-other-state" [src_325a_3_1] "Die Einstufung als Kleinstkapitalgesellschaft richtet sich nach dem Recht des anderen Staates" a.rule_325a_3_1,
   b "deposit-where-the-foreign-law-allows-it" [src_325a_3_2] "Die Offenlegung durch Hinterlegung der Bilanz ist zulässig, weil das ausländische Recht sie erlaubt" a.rule_325a_3_2,
   b "register-requests-prompt-disclosure-of-the-change" [src_325a_4_1] "Die Stelle fordert zur unverzüglichen Offenlegung der noch nicht offengelegten Änderung auf" a.rule_325a_4_1]

def SmallRelief.findings326 (a : SmallRelief) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "small-companies-submit-only-balance-sheet-and-notes" [src_326_1_1] "Die kleine Kapitalgesellschaft darf sich auf die Übermittlung von Bilanz und Anhang beschränken" a.rule_326_1_1,
   b "notes-without-income-statement-items" [src_326_1_2] "Der übermittelte Anhang darf die Angaben zur Gewinn- und Verlustrechnung weglassen" a.rule_326_1_2,
   b "micro-companies-submit-only-the-balance-sheet-and-may-demand-deposit" [src_326_2_1] "Die Kleinstkapitalgesellschaft darf nur die Bilanz übermitteln und die dauerhafte Hinterlegung verlangen" a.rule_326_2_1,
   b "micro-relief-needs-the-notice-on-the-size-criteria" [src_326_2_2] "Die Kleinstkapitalgesellschaft hat mitgeteilt, dass sie zwei der drei Merkmale nicht überschreitet" a.rule_326_2_2]

def MediumRelief.findings327 (a : MediumRelief) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "medium-companies-apply-paragraph-325-1-with-the-reliefs" [src_327_1] "Die mittelgroße Kapitalgesellschaft nimmt die Erleichterungen nach Nummer 1 oder 2 in Anspruch" a.rule_327_1,
   b "medium-companies-submit-the-balance-sheet-in-the-small-form" [src_327_1_1] "Die mittelgroße Kapitalgesellschaft darf die Bilanz in der für kleine Kapitalgesellschaften vorgeschriebenen Form übermitteln" a.rule_327_1_1,
   b "listed-items-shown-separately" [src_327_2_1] "Die aufgeführten Posten sind in Bilanz oder Anhang zusätzlich gesondert angegeben" a.rule_327_2_1,
   b "notes-without-the-listed-items" [src_327_1_2] "Die mittelgroße Kapitalgesellschaft darf den Anhang ohne die Angaben nach § 285 Nr. 2, 8 Buchstabe a und 12 übermitteln" a.rule_327_1_2]

def MarketRelief.findings327a (a : MarketRelief) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "debt-issuers-with-large-denominations-are-relieved" [src_327a_1] "Die Kapitalgesellschaft mit ausschließlich Schuldtiteln hoher Mindeststückelung ist von der Vier-Monats-Frist und der gleichzeitigen Übermittlung befreit" a.rule_327a_1]

def Reproduction.findings328 (a : Reproduction) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "statements-reproduced-as-the-rules-require" [src_328_1_1] "Die Abschlüsse und Berichte sind so wiedergegeben, dass sie den für ihre Aufstellung maßgeblichen Vorschriften entsprechen" a.rule_328_1_1,
   b "reproduction-complete-and-correct" [src_328_1_2] "Die Wiedergabe ist im Rahmen der Vorschriften vollständig und richtig" a.rule_328_1_2,
   b "issuers-use-the-single-electronic-reporting-format" [src_328_1_4_1] "Der Inlandsemittent hat die Unterlagen im einheitlichen elektronischen Berichtsformat offengelegt" a.rule_328_1_4_1,
   b "date-of-adoption-stated" [src_328_1a_1] "Das Datum der Feststellung oder Billigung ist angegeben" a.rule_328_1a_1,
   b "audit-opinion-reproduced-in-full" [src_328_1a_2] "Der Bestätigungsvermerk ist im vollständigen Wortlaut wiedergegeben und bei nur teilweiser Offenlegung ist darauf hingewiesen" a.rule_328_1a_2,
   b "hint-where-disclosure-is-not-simultaneous" [src_328_1a_3] "Auf die nicht gleichzeitige Offenlegung ist hingewiesen" a.rule_328_1a_3,
   b "headline-for-non-statutory-reproductions" [src_328_2_1] "Die Überschrift weist auf die fehlende gesetzliche Form hin" a.rule_328_2_1,
   b "no-audit-opinion-on-non-statutory-reproductions" [src_328_2_2] "Der nicht in gesetzlicher Form wiedergegebenen Veröffentlichung ist kein Bestätigungsvermerk beigefügt" a.rule_328_2_2,
   b "late-documents-state-the-statement-and-the-place" [src_328_3_2] "Bei der nachträglichen Offenlegung sind der Abschluss und der Ort seiner Offenlegung angegeben" a.rule_328_3_2]

def RegisterReview.findings329 (a : RegisterReview) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "register-checks-timeliness-and-completeness" [src_329_1_1] "Die Stelle hat die Fristwahrung und die Vollzähligkeit der Unterlagen geprüft" a.rule_329_1_1,
   b "issuers-checked-after-forwarding" [src_329_1_2] "Die Prüfung bei einem Inlandsemittenten erfolgt nach der Weiterleitung an das zentrale europäische Zugangsportal" a.rule_329_1_2,
   b "register-may-use-the-courts-data" [src_329_1_3] "Die Stelle darf die von den Landesjustizverwaltungen übermittelten Daten verwenden" a.rule_329_1_3,
   b "register-may-demand-revenue-and-staff-numbers" [src_329_2_1] "Die Stelle darf Umsatzerlöse und durchschnittliche Arbeitnehmerzahl innerhalb angemessener Frist verlangen" a.rule_329_2_1,
   b "unanswered-demand-makes-the-reliefs-unjustified" [src_329_2_2] "Die Erleichterungen gelten als zu Unrecht in Anspruch genommen" a.rule_329_2_2,
   b "translation-may-be-demanded" [src_329_3_1] "Die Vorlage einer Übersetzung in die deutsche Sprache darf im Einzelfall verlangt werden" a.rule_329_3_1,
   b "missing-documents-reported-to-the-fine-authority" [src_329_4_1] "Die für das Ordnungsgeldverfahren zuständige Verwaltungsbehörde ist unterrichtet" a.rule_329_4_1]


namespace Examples

def evaluation : Moment := ⟨date("2027-03-01"), 0⟩

def ctx : Ctx :=
  { name := "Offenlegung 2025", atTime := evaluation, pinnedVersionApplies := .yes }

def pFs : Piece := { name := "Jahresabschluss", sent := true }
def pRep : Piece := { name := "Lagebericht", sent := true }
def pOp : Piece := { name := "Bestätigungsvermerk", sent := true }
def pBoard : Piece := { name := "Bericht des Aufsichtsrats", sent := true }

/-- Große kapitalmarktorientierte Gesellschaft; Jahresabschluss am 31.03.2026 übermittelt, Bericht des Aufsichtsrats erst 2027 verfügbar. -/
def ex325 : Disclosure :=
  { ctx with
    yearEnd := date("2025-12-31"), accounts := [pFs, pRep, pOp], board := [pBoard], electronic := true,
    issuer := .yes, is327a := .no, forwarded := true, sentOn := some date("2026-03-31"),
    boardAvailableOn := some date("2027-02-01"), boardSentOn := some date("2027-02-10"), promptly := .yes,
    changed := true, changeDisclosed := true, onlyProposal := true, resolutionAvailable := true, resolutionDisclosed := true,
    size := .large, ifrsStatement := true, ifrsPrepared := .yes, ifrsComplete := .yes,
    opinionIncluded := true, proposalIncluded := true, resultStated := true, filedPermanently := true,
    groupDue := true, groupDisclosed := true, groupSentOn := some date("2026-03-31"),
    is264d := .yes, internetOn := some date("2026-03-31") }

/-- Zwei inländische Zweigniederlassungen; eine hat die Unterlagen offengelegt, die geprüfte nicht. -/
def ex325a : ForeignBranch :=
  { ctx with
    foreignSeat := true, mainDocsDisclosed := true, branches := 2, disclosingBranches := 1, thisDisclosed := false,
    referenceStated := true, german := true, creditInstitute := .no, insurer := .no,
    microByForeignLaw := .yes, foreignDepositAllowed := .yes, deposited := true,
    changeReceived := true, changeDisclosed := false, requestedPromptly := true }

def ex326 : SmallRelief :=
  { ctx with
    size := .small, balanceSent := true, notesSent := true, notesWithoutIncomeItems := true, depositRequested := true,
    assetsWithin := true, revenueWithin := true, staffWithin := false, notified := true }

def ex327 : MediumRelief :=
  { ctx with size := .medium, shortForm := true, shownSeparately := requiredItems, notesWithoutListed := true }

def ex327a : MarketRelief :=
  { ctx with onlyDebt := .yes, minDenomination := 100000 }

def ex328 : Reproduction :=
  { ctx with
    conforms := .yes, reliefUsed := false, reliefAllowed := .unknown, complete := .yes, correct := .yes,
    issuer := .yes, is327a := .no, esef := true, dateStated := true, audited := true, opinionVerbatim := true,
    onlyPartly := true, onlyPartlyHint := true, notSimultaneous := true, hintGiven := true,
    legalForm := false, headlineHint := true, opinionAttached := false,
    late := true, refersStated := true, whereStated := true }

/-- Frist von 14 Tagen ab 01.05.2026 endet am 15.05.2026; die Unterlagen sind unvollständig. -/
def ex329 : RegisterReview :=
  { ctx with
    checked := true, checkedTimeliness := true, checkedCompleteness := true, issuer := .yes, is327a := .no,
    checkedOn := some date("2026-04-10"), forwardedOn := some date("2026-04-01"), dataNeeded := true, dataUsed := true,
    doubtOnRelief := .yes, demanded := true, demandedOn := date("2026-05-01"), graceDays := 14, repliedOn := none,
    translationCase := true, translationDemanded := true, received := true, complete := false, informed := true }


private def mkCase (note id description : String) (findings : List (Branch String)) (t : Option Tick) : PackageCase :=
  ⟨"hgb-accounts-disclosure-" ++ id, description, findings, t, [], [note]⟩

def in_325_full : Disclosure := ex325
def case_325_full : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-full" "Eine große kapitalmarktorientierte Gesellschaft übermittelt Jahresabschluss und Konzernabschluss am 31.03.2026 elektronisch, der Bericht des Aufsichtsrats folgt unverzüglich nach seinem Vorliegen im Februar 2027." (in_325_full.findings325) in_325_full.atTime.tick?
def in_325_accounts_not_sent : Disclosure := ({ ex325 with accounts := [{ pFs with sent := false }, pRep, pOp] } : Disclosure)
def case_325_accounts_not_sent : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-accounts-not-sent" "Der Jahresabschluss ist nicht übermittelt." (in_325_accounts_not_sent.findings325) in_325_accounts_not_sent.atTime.tick?
def in_325_accounts_in_english : Disclosure := ({ ex325 with accounts := [{ pFs with german := false }, pRep, pOp] } : Disclosure)
def case_325_accounts_in_english : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-accounts-in-english" "Der Jahresabschluss ist in englischer Sprache übermittelt." (in_325_accounts_in_english.findings325) in_325_accounts_in_english.atTime.tick?
def in_325_nothing_to_submit : Disclosure := ({ ex325 with accounts := [{ pFs with due := false }], board := [{ pBoard with due := false }] } : Disclosure)
def case_325_nothing_to_submit : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-nothing-to-submit" "Keine Unterlage ist aufzustellen." (in_325_nothing_to_submit.findings325) in_325_nothing_to_submit.atTime.tick?
def in_325_board_report_missing : Disclosure := ({ ex325 with board := [{ pBoard with sent := false }] } : Disclosure)
def case_325_board_report_missing : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-board-report-missing" "Der Bericht des Aufsichtsrats ist nicht offengelegt." (in_325_board_report_missing.findings325) in_325_board_report_missing.atTime.tick?
def in_325_not_electronic : Disclosure := ({ ex325 with electronic := false } : Disclosure)
def case_325_not_electronic : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-not-electronic" "Die Unterlagen sind nicht elektronisch übermittelt." (in_325_not_electronic.findings325) in_325_not_electronic.atTime.tick?
def in_325_issuer_unknown : Disclosure := ({ ex325 with issuer := .unknown } : Disclosure)
def case_325_issuer_unknown : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-issuer-unknown" "Ob die Gesellschaft Inlandsemittent ist, ist nicht festgestellt." (in_325_issuer_unknown.findings325) in_325_issuer_unknown.atTime.tick?
def in_325_issuer_not_forwarded : Disclosure := ({ ex325 with forwarded := false } : Disclosure)
def case_325_issuer_not_forwarded : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-issuer-not-forwarded" "Der Inlandsemittent hat die Weiterleitung an das europäische Zugangsportal nicht übermittelt." (in_325_issuer_not_forwarded.findings325) in_325_issuer_not_forwarded.atTime.tick?
def in_325_issuer_under_327a : Disclosure := ({ ex325 with is327a := .yes } : Disclosure)
def case_325_issuer_under_327a : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-issuer-under-327a" "Die Gesellschaft ist eine Kapitalgesellschaft im Sinne des § 327a." (in_325_issuer_under_327a.findings325) in_325_issuer_under_327a.atTime.tick?
def in_325_last_day_of_the_year : Disclosure := ({ ex325 with sentOn := some date("2026-12-31") } : Disclosure)
def case_325_last_day_of_the_year : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-last-day-of-the-year" "Die Unterlagen gehen am letzten Tag der Jahresfrist ein." (in_325_last_day_of_the_year.findings325) in_325_last_day_of_the_year.atTime.tick?
def in_325_one_day_late : Disclosure := ({ ex325 with sentOn := some date("2027-01-01") } : Disclosure)
def case_325_one_day_late : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-one-day-late" "Die Unterlagen gehen einen Tag nach Ablauf der Jahresfrist ein." (in_325_one_day_late.findings325) in_325_one_day_late.atTime.tick?
def in_325_not_submitted : Disclosure := ({ ex325 with sentOn := none } : Disclosure)
def case_325_not_submitted : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-not-submitted" "Die Unterlagen sind nicht übermittelt." (in_325_not_submitted.findings325) in_325_not_submitted.atTime.tick?
def in_325_board_report_not_prompt : Disclosure := ({ ex325 with promptly := .no } : Disclosure)
def case_325_board_report_not_prompt : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-board-report-not-prompt" "Der Bericht des Aufsichtsrats ist nicht unverzüglich nach dem Vorliegen übermittelt." (in_325_board_report_not_prompt.findings325) in_325_board_report_not_prompt.atTime.tick?
def in_325_board_report_promptness_unknown : Disclosure := ({ ex325 with promptly := .unknown } : Disclosure)
def case_325_board_report_promptness_unknown : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-board-report-promptness-unknown" "Ob der Bericht des Aufsichtsrats unverzüglich übermittelt ist, ist nicht festgestellt." (in_325_board_report_promptness_unknown.findings325) in_325_board_report_promptness_unknown.atTime.tick?
def in_325_board_report_in_time : Disclosure := ({ ex325 with boardAvailableOn := some date("2026-11-30"), boardSentOn := some date("2026-12-01") } : Disclosure)
def case_325_board_report_in_time : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-board-report-in-time" "Der Bericht des Aufsichtsrats liegt innerhalb der Jahresfrist vor." (in_325_board_report_in_time.findings325) in_325_board_report_in_time.atTime.tick?
def in_325_amendment_not_disclosed : Disclosure := ({ ex325 with changeDisclosed := false } : Disclosure)
def case_325_amendment_not_disclosed : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-amendment-not-disclosed" "Die Änderung des Jahresabschlusses ist nicht offengelegt." (in_325_amendment_not_disclosed.findings325) in_325_amendment_not_disclosed.atTime.tick?
def in_325_no_amendment : Disclosure := ({ ex325 with changed := false } : Disclosure)
def case_325_no_amendment : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-no-amendment" "Der Jahresabschluss ist nicht geändert." (in_325_no_amendment.findings325) in_325_no_amendment.atTime.tick?
def in_325_resolution_not_disclosed : Disclosure := ({ ex325 with resolutionDisclosed := false } : Disclosure)
def case_325_resolution_not_disclosed : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-resolution-not-disclosed" "Der Beschluss über die Ergebnisverwendung ist nicht offengelegt." (in_325_resolution_not_disclosed.findings325) in_325_resolution_not_disclosed.atTime.tick?
def in_325_statement_by_a_medium_company : Disclosure := ({ ex325 with size := .medium } : Disclosure)
def case_325_statement_by_a_medium_company : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-statement-by-a-medium-company" "Eine mittelgroße Gesellschaft legt statt des Jahresabschlusses einen Einzelabschluss offen." (in_325_statement_by_a_medium_company.findings325) in_325_statement_by_a_medium_company.atTime.tick?
def in_325_ifrs_standards_unknown : Disclosure := ({ ex325 with ifrsPrepared := .unknown } : Disclosure)
def case_325_ifrs_standards_unknown : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-ifrs-standards-unknown" "Ob der Einzelabschluss nach den internationalen Standards aufgestellt ist, ist nicht festgestellt." (in_325_ifrs_standards_unknown.findings325) in_325_ifrs_standards_unknown.atTime.tick?
def in_325_ifrs_standards_incomplete : Disclosure := ({ ex325 with ifrsComplete := .no } : Disclosure)
def case_325_ifrs_standards_incomplete : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-ifrs-standards-incomplete" "Die internationalen Standards sind nicht vollständig befolgt." (in_325_ifrs_standards_incomplete.findings325) in_325_ifrs_standards_incomplete.atTime.tick?
def in_325_no_ifrs_statement : Disclosure := ({ ex325 with ifrsStatement := false } : Disclosure)
def case_325_no_ifrs_statement : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-no-ifrs-statement" "Die Gesellschaft legt den Jahresabschluss offen und übt das Wahlrecht nicht aus." (in_325_no_ifrs_statement.findings325) in_325_no_ifrs_statement.atTime.tick?
def in_325_ifrs_opinion_missing : Disclosure := ({ ex325 with opinionIncluded := false } : Disclosure)
def case_325_ifrs_opinion_missing : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-ifrs-opinion-missing" "Der Vermerk zum Einzelabschluss ist nicht einbezogen." (in_325_ifrs_opinion_missing.findings325) in_325_ifrs_opinion_missing.atTime.tick?
def in_325_ifrs_result_not_stated : Disclosure := ({ ex325 with resultStated := false } : Disclosure)
def case_325_ifrs_result_not_stated : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-ifrs-result-not-stated" "Das Jahresergebnis ist beim Verwendungsvorschlag nicht angegeben." (in_325_ifrs_result_not_stated.findings325) in_325_ifrs_result_not_stated.atTime.tick?
def in_325_ifrs_not_filed_permanently : Disclosure := ({ ex325 with filedPermanently := false } : Disclosure)
def case_325_ifrs_not_filed_permanently : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-ifrs-not-filed-permanently" "Der Jahresabschluss ist nicht durch dauerhafte Hinterlegung übermittelt." (in_325_ifrs_not_filed_permanently.findings325) in_325_ifrs_not_filed_permanently.atTime.tick?
def in_325_group_accounts_not_disclosed : Disclosure := ({ ex325 with groupDisclosed := false } : Disclosure)
def case_325_group_accounts_not_disclosed : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-group-accounts-not-disclosed" "Der Konzernabschluss ist nicht offengelegt." (in_325_group_accounts_not_disclosed.findings325) in_325_group_accounts_not_disclosed.atTime.tick?
def in_325_group_accounts_late : Disclosure := ({ ex325 with groupSentOn := some date("2027-01-01") } : Disclosure)
def case_325_group_accounts_late : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-group-accounts-late" "Der Konzernabschluss ist einen Tag nach Ablauf der Jahresfrist übermittelt." (in_325_group_accounts_late.findings325) in_325_group_accounts_late.atTime.tick?
def in_325_no_group_accounts : Disclosure := ({ ex325 with groupDue := false } : Disclosure)
def case_325_no_group_accounts : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-no-group-accounts" "Die Gesellschaft hat keinen Konzernabschluss aufzustellen." (in_325_no_group_accounts.findings325) in_325_no_group_accounts.atTime.tick?
def in_325_capital_market_five_months : Disclosure := ({ ex325 with sentOn := some date("2026-05-31"), internetOn := some date("2026-05-31") } : Disclosure)
def case_325_capital_market_five_months : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-capital-market-five-months" "Die kapitalmarktorientierte Gesellschaft übermittelt fünf Monate nach dem Abschlussstichtag." (in_325_capital_market_five_months.findings325) in_325_capital_market_five_months.atTime.tick?
def in_325_capital_market_last_day : Disclosure := ({ ex325 with sentOn := some date("2026-04-30"), internetOn := some date("2026-04-30") } : Disclosure)
def case_325_capital_market_last_day : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-capital-market-last-day" "Die kapitalmarktorientierte Gesellschaft übermittelt am 30.04.2026, dem Ende der Vier-Monats-Frist." (in_325_capital_market_last_day.findings325) in_325_capital_market_last_day.atTime.tick?
def in_325_capital_market_unknown : Disclosure := ({ ex325 with is264d := .unknown } : Disclosure)
def case_325_capital_market_unknown : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-capital-market-unknown" "Ob die Gesellschaft kapitalmarktorientiert im Sinne des § 264d ist, ist nicht festgestellt." (in_325_capital_market_unknown.findings325) in_325_capital_market_unknown.atTime.tick?
def in_325_internet_publication_on_another_day : Disclosure := ({ ex325 with internetOn := some date("2026-03-30") } : Disclosure)
def case_325_internet_publication_on_another_day : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-internet-publication-on-another-day" "Die Unterlagen sind einen Tag vor der Übermittlung im Internet zugänglich gemacht." (in_325_internet_publication_on_another_day.findings325) in_325_internet_publication_on_another_day.atTime.tick?
def in_325_other_version : Disclosure := ({ ex325 with pinnedVersionApplies := .no } : Disclosure)
def case_325_other_version : PackageCase := mkCase "Geprüft ist die Offenlegung nach § 325; die Jahresfrist und die Vier-Monats-Frist werden aus dem Abschlussstichtag gerechnet, Größenklasse und Wertungsbegriffe sind Eingaben oder Belege." "325-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_325_other_version.findings325) in_325_other_version.atTime.tick?

def in_325a_full : ForeignBranch := ex325a
def case_325a_full : PackageCase := mkCase "Geprüft ist die Offenlegung durch inländische Zweigniederlassungen ausländischer Kapitalgesellschaften nach § 325a; Einstufung nach ausländischem Recht und Ausschlüsse sind Belege." "325a-full" "Zwei inländische Zweigniederlassungen einer ausländischen Gesellschaft; die geprüfte nennt Name, Register und Nummer der offenlegenden Zweigniederlassung." (in_325a_full.findings325a) in_325a_full.atTime.tick?
def in_325a_domestic_seat : ForeignBranch := ({ ex325a with foreignSeat := false } : ForeignBranch)
def case_325a_domestic_seat : PackageCase := mkCase "Geprüft ist die Offenlegung durch inländische Zweigniederlassungen ausländischer Kapitalgesellschaften nach § 325a; Einstufung nach ausländischem Recht und Ausschlüsse sind Belege." "325a-domestic-seat" "Die Gesellschaft hat ihren Sitz im Inland." (in_325a_domestic_seat.findings325a) in_325a_domestic_seat.atTime.tick?
def in_325a_head_office_accounts_not_disclosed : ForeignBranch := ({ ex325a with mainDocsDisclosed := false } : ForeignBranch)
def case_325a_head_office_accounts_not_disclosed : PackageCase := mkCase "Geprüft ist die Offenlegung durch inländische Zweigniederlassungen ausländischer Kapitalgesellschaften nach § 325a; Einstufung nach ausländischem Recht und Ausschlüsse sind Belege." "325a-head-office-accounts-not-disclosed" "Die Unterlagen der Hauptniederlassung sind nicht offengelegt." (in_325a_head_office_accounts_not_disclosed.findings325a) in_325a_head_office_accounts_not_disclosed.atTime.tick?
def in_325a_credit_institution : ForeignBranch := ({ ex325a with creditInstitute := .yes } : ForeignBranch)
def case_325a_credit_institution : PackageCase := mkCase "Geprüft ist die Offenlegung durch inländische Zweigniederlassungen ausländischer Kapitalgesellschaften nach § 325a; Einstufung nach ausländischem Recht und Ausschlüsse sind Belege." "325a-credit-institution" "Die Zweigniederlassung gehört einem Kreditinstitut." (in_325a_credit_institution.findings325a) in_325a_credit_institution.atTime.tick?
def in_325a_insurer_unknown : ForeignBranch := ({ ex325a with insurer := .unknown } : ForeignBranch)
def case_325a_insurer_unknown : PackageCase := mkCase "Geprüft ist die Offenlegung durch inländische Zweigniederlassungen ausländischer Kapitalgesellschaften nach § 325a; Einstufung nach ausländischem Recht und Ausschlüsse sind Belege." "325a-insurer-unknown" "Ob die Zweigniederlassung einem Versicherungsunternehmen gehört, ist nicht festgestellt." (in_325a_insurer_unknown.findings325a) in_325a_insurer_unknown.atTime.tick?
def in_325a_insurance_undertaking : ForeignBranch := ({ ex325a with insurer := .yes } : ForeignBranch)
def case_325a_insurance_undertaking : PackageCase := mkCase "Geprüft ist die Offenlegung durch inländische Zweigniederlassungen ausländischer Kapitalgesellschaften nach § 325a; Einstufung nach ausländischem Recht und Ausschlüsse sind Belege." "325a-insurance-undertaking" "Die Zweigniederlassung gehört einem Versicherungsunternehmen." (in_325a_insurance_undertaking.findings325a) in_325a_insurance_undertaking.atTime.tick?
def in_325a_single_branch : ForeignBranch := ({ ex325a with branches := 1, disclosingBranches := 0 } : ForeignBranch)
def case_325a_single_branch : PackageCase := mkCase "Geprüft ist die Offenlegung durch inländische Zweigniederlassungen ausländischer Kapitalgesellschaften nach § 325a; Einstufung nach ausländischem Recht und Ausschlüsse sind Belege." "325a-single-branch" "Es besteht nur eine inländische Zweigniederlassung." (in_325a_single_branch.findings325a) in_325a_single_branch.atTime.tick?
def in_325a_two_branches_both_disclose : ForeignBranch := ({ ex325a with disclosingBranches := 2 } : ForeignBranch)
def case_325a_two_branches_both_disclose : PackageCase := mkCase "Geprüft ist die Offenlegung durch inländische Zweigniederlassungen ausländischer Kapitalgesellschaften nach § 325a; Einstufung nach ausländischem Recht und Ausschlüsse sind Belege." "325a-two-branches-both-disclose" "Beide Zweigniederlassungen haben die Unterlagen offengelegt." (in_325a_two_branches_both_disclose.findings325a) in_325a_two_branches_both_disclose.atTime.tick?
def in_325a_branch_discloses_itself : ForeignBranch := ({ ex325a with thisDisclosed := true } : ForeignBranch)
def case_325a_branch_discloses_itself : PackageCase := mkCase "Geprüft ist die Offenlegung durch inländische Zweigniederlassungen ausländischer Kapitalgesellschaften nach § 325a; Einstufung nach ausländischem Recht und Ausschlüsse sind Belege." "325a-branch-discloses-itself" "Die geprüfte Zweigniederlassung hat selbst offengelegt." (in_325a_branch_discloses_itself.findings325a) in_325a_branch_discloses_itself.atTime.tick?
def in_325a_reference_missing : ForeignBranch := ({ ex325a with referenceStated := false } : ForeignBranch)
def case_325a_reference_missing : PackageCase := mkCase "Geprüft ist die Offenlegung durch inländische Zweigniederlassungen ausländischer Kapitalgesellschaften nach § 325a; Einstufung nach ausländischem Recht und Ausschlüsse sind Belege." "325a-reference-missing" "Name, Register und Registernummer sind nicht angegeben." (in_325a_reference_missing.findings325a) in_325a_reference_missing.atTime.tick?
def in_325a_not_in_german : ForeignBranch := ({ ex325a with german := false } : ForeignBranch)
def case_325a_not_in_german : PackageCase := mkCase "Geprüft ist die Offenlegung durch inländische Zweigniederlassungen ausländischer Kapitalgesellschaften nach § 325a; Einstufung nach ausländischem Recht und Ausschlüsse sind Belege." "325a-not-in-german" "Die Unterlagen sind nicht in deutscher Sprache übermittelt." (in_325a_not_in_german.findings325a) in_325a_not_in_german.atTime.tick?
def in_325a_micro_unknown : ForeignBranch := ({ ex325a with microByForeignLaw := .unknown } : ForeignBranch)
def case_325a_micro_unknown : PackageCase := mkCase "Geprüft ist die Offenlegung durch inländische Zweigniederlassungen ausländischer Kapitalgesellschaften nach § 325a; Einstufung nach ausländischem Recht und Ausschlüsse sind Belege." "325a-micro-unknown" "Ob die Gesellschaft nach dem Recht des anderen Staates eine Kleinstkapitalgesellschaft ist, ist nicht festgestellt." (in_325a_micro_unknown.findings325a) in_325a_micro_unknown.atTime.tick?
def in_325a_not_micro_abroad : ForeignBranch := ({ ex325a with microByForeignLaw := .no } : ForeignBranch)
def case_325a_not_micro_abroad : PackageCase := mkCase "Geprüft ist die Offenlegung durch inländische Zweigniederlassungen ausländischer Kapitalgesellschaften nach § 325a; Einstufung nach ausländischem Recht und Ausschlüsse sind Belege." "325a-not-micro-abroad" "Die Gesellschaft ist nach dem Recht des anderen Staates keine Kleinstkapitalgesellschaft." (in_325a_not_micro_abroad.findings325a) in_325a_not_micro_abroad.atTime.tick?
def in_325a_deposit_not_allowed : ForeignBranch := ({ ex325a with foreignDepositAllowed := .no } : ForeignBranch)
def case_325a_deposit_not_allowed : PackageCase := mkCase "Geprüft ist die Offenlegung durch inländische Zweigniederlassungen ausländischer Kapitalgesellschaften nach § 325a; Einstufung nach ausländischem Recht und Ausschlüsse sind Belege." "325a-deposit-not-allowed" "Das ausländische Recht erlaubt die Offenlegung durch Hinterlegung nicht." (in_325a_deposit_not_allowed.findings325a) in_325a_deposit_not_allowed.atTime.tick?
def in_325a_not_deposited : ForeignBranch := ({ ex325a with deposited := false } : ForeignBranch)
def case_325a_not_deposited : PackageCase := mkCase "Geprüft ist die Offenlegung durch inländische Zweigniederlassungen ausländischer Kapitalgesellschaften nach § 325a; Einstufung nach ausländischem Recht und Ausschlüsse sind Belege." "325a-not-deposited" "Die Bilanz ist nicht hinterlegt." (in_325a_not_deposited.findings325a) in_325a_not_deposited.atTime.tick?
def in_325a_change_already_disclosed : ForeignBranch := ({ ex325a with changeDisclosed := true } : ForeignBranch)
def case_325a_change_already_disclosed : PackageCase := mkCase "Geprüft ist die Offenlegung durch inländische Zweigniederlassungen ausländischer Kapitalgesellschaften nach § 325a; Einstufung nach ausländischem Recht und Ausschlüsse sind Belege." "325a-change-already-disclosed" "Die Änderung ist bereits offengelegt." (in_325a_change_already_disclosed.findings325a) in_325a_change_already_disclosed.atTime.tick?
def in_325a_change_not_requested : ForeignBranch := ({ ex325a with requestedPromptly := false } : ForeignBranch)
def case_325a_change_not_requested : PackageCase := mkCase "Geprüft ist die Offenlegung durch inländische Zweigniederlassungen ausländischer Kapitalgesellschaften nach § 325a; Einstufung nach ausländischem Recht und Ausschlüsse sind Belege." "325a-change-not-requested" "Die Gesellschaft ist nicht zur unverzüglichen Offenlegung aufgefordert." (in_325a_change_not_requested.findings325a) in_325a_change_not_requested.atTime.tick?
def in_325a_other_version : ForeignBranch := ({ ex325a with pinnedVersionApplies := .no } : ForeignBranch)
def case_325a_other_version : PackageCase := mkCase "Geprüft ist die Offenlegung durch inländische Zweigniederlassungen ausländischer Kapitalgesellschaften nach § 325a; Einstufung nach ausländischem Recht und Ausschlüsse sind Belege." "325a-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_325a_other_version.findings325a) in_325a_other_version.atTime.tick?

def in_326_full : SmallRelief := ex326
def case_326_full : PackageCase := mkCase "Geprüft sind die Erleichterungen für kleine Kapitalgesellschaften und Kleinstkapitalgesellschaften nach § 326; die Größenklasse ist Eingabe, die Zahl der nicht überschrittenen Merkmale wird gerechnet." "326-full" "Eine kleine Kapitalgesellschaft übermittelt Bilanz und Anhang ohne die Angaben zur Gewinn- und Verlustrechnung." (in_326_full.findings326) in_326_full.atTime.tick?
def in_326_micro : SmallRelief := ({ ex326 with size := .micro, notesSent := false } : SmallRelief)
def case_326_micro : PackageCase := mkCase "Geprüft sind die Erleichterungen für kleine Kapitalgesellschaften und Kleinstkapitalgesellschaften nach § 326; die Größenklasse ist Eingabe, die Zahl der nicht überschrittenen Merkmale wird gerechnet." "326-micro" "Eine Kleinstkapitalgesellschaft übermittelt nur die Bilanz, verlangt die Hinterlegung und hat die Mitteilung gemacht." (in_326_micro.findings326) in_326_micro.atTime.tick?
def in_326_small_without_notes : SmallRelief := ({ ex326 with notesSent := false } : SmallRelief)
def case_326_small_without_notes : PackageCase := mkCase "Geprüft sind die Erleichterungen für kleine Kapitalgesellschaften und Kleinstkapitalgesellschaften nach § 326; die Größenklasse ist Eingabe, die Zahl der nicht überschrittenen Merkmale wird gerechnet." "326-small-without-notes" "Die kleine Kapitalgesellschaft übermittelt den Anhang nicht." (in_326_small_without_notes.findings326) in_326_small_without_notes.atTime.tick?
def in_326_notes_with_income_statement_items : SmallRelief := ({ ex326 with notesWithoutIncomeItems := false } : SmallRelief)
def case_326_notes_with_income_statement_items : PackageCase := mkCase "Geprüft sind die Erleichterungen für kleine Kapitalgesellschaften und Kleinstkapitalgesellschaften nach § 326; die Größenklasse ist Eingabe, die Zahl der nicht überschrittenen Merkmale wird gerechnet." "326-notes-with-income-statement-items" "Der Anhang enthält die Angaben zur Gewinn- und Verlustrechnung." (in_326_notes_with_income_statement_items.findings326) in_326_notes_with_income_statement_items.atTime.tick?
def in_326_small_without_balance_sheet : SmallRelief := ({ ex326 with balanceSent := false } : SmallRelief)
def case_326_small_without_balance_sheet : PackageCase := mkCase "Geprüft sind die Erleichterungen für kleine Kapitalgesellschaften und Kleinstkapitalgesellschaften nach § 326; die Größenklasse ist Eingabe, die Zahl der nicht überschrittenen Merkmale wird gerechnet." "326-small-without-balance-sheet" "Die kleine Kapitalgesellschaft übermittelt die Bilanz nicht." (in_326_small_without_balance_sheet.findings326) in_326_small_without_balance_sheet.atTime.tick?
def in_326_medium_company : SmallRelief := ({ ex326 with size := .medium } : SmallRelief)
def case_326_medium_company : PackageCase := mkCase "Geprüft sind die Erleichterungen für kleine Kapitalgesellschaften und Kleinstkapitalgesellschaften nach § 326; die Größenklasse ist Eingabe, die Zahl der nicht überschrittenen Merkmale wird gerechnet." "326-medium-company" "Die Kapitalgesellschaft ist mittelgroß." (in_326_medium_company.findings326) in_326_medium_company.atTime.tick?
def in_326_micro_not_notified : SmallRelief := ({ ex326 with size := .micro, notesSent := false, notified := false } : SmallRelief)
def case_326_micro_not_notified : PackageCase := mkCase "Geprüft sind die Erleichterungen für kleine Kapitalgesellschaften und Kleinstkapitalgesellschaften nach § 326; die Größenklasse ist Eingabe, die Zahl der nicht überschrittenen Merkmale wird gerechnet." "326-micro-not-notified" "Die Kleinstkapitalgesellschaft hat die Mitteilung nicht gemacht." (in_326_micro_not_notified.findings326) in_326_micro_not_notified.atTime.tick?
def in_326_micro_one_criterion : SmallRelief := ({ ex326 with size := .micro, notesSent := false, revenueWithin := false } : SmallRelief)
def case_326_micro_one_criterion : PackageCase := mkCase "Geprüft sind die Erleichterungen für kleine Kapitalgesellschaften und Kleinstkapitalgesellschaften nach § 326; die Größenklasse ist Eingabe, die Zahl der nicht überschrittenen Merkmale wird gerechnet." "326-micro-one-criterion" "Nur ein Merkmal des § 267a ist nicht überschritten." (in_326_micro_one_criterion.findings326) in_326_micro_one_criterion.atTime.tick?
def in_326_micro_two_other_criteria : SmallRelief := ({ ex326 with size := .micro, notesSent := false, assetsWithin := false, revenueWithin := true, staffWithin := true } : SmallRelief)
def case_326_micro_two_other_criteria : PackageCase := mkCase "Geprüft sind die Erleichterungen für kleine Kapitalgesellschaften und Kleinstkapitalgesellschaften nach § 326; die Größenklasse ist Eingabe, die Zahl der nicht überschrittenen Merkmale wird gerechnet." "326-micro-two-other-criteria" "Umsatzerlöse und Arbeitnehmerzahl sind nicht überschritten, die Bilanzsumme schon." (in_326_micro_two_other_criteria.findings326) in_326_micro_two_other_criteria.atTime.tick?
def in_326_micro_without_deposit_request : SmallRelief := ({ ex326 with size := .micro, notesSent := false, depositRequested := false } : SmallRelief)
def case_326_micro_without_deposit_request : PackageCase := mkCase "Geprüft sind die Erleichterungen für kleine Kapitalgesellschaften und Kleinstkapitalgesellschaften nach § 326; die Größenklasse ist Eingabe, die Zahl der nicht überschrittenen Merkmale wird gerechnet." "326-micro-without-deposit-request" "Die Kleinstkapitalgesellschaft verlangt die Hinterlegung nicht." (in_326_micro_without_deposit_request.findings326) in_326_micro_without_deposit_request.atTime.tick?
def in_326_micro_without_balance_sheet : SmallRelief := ({ ex326 with size := .micro, notesSent := false, balanceSent := false } : SmallRelief)
def case_326_micro_without_balance_sheet : PackageCase := mkCase "Geprüft sind die Erleichterungen für kleine Kapitalgesellschaften und Kleinstkapitalgesellschaften nach § 326; die Größenklasse ist Eingabe, die Zahl der nicht überschrittenen Merkmale wird gerechnet." "326-micro-without-balance-sheet" "Die Kleinstkapitalgesellschaft übermittelt die Bilanz nicht." (in_326_micro_without_balance_sheet.findings326) in_326_micro_without_balance_sheet.atTime.tick?
def in_326_other_version : SmallRelief := ({ ex326 with pinnedVersionApplies := .no } : SmallRelief)
def case_326_other_version : PackageCase := mkCase "Geprüft sind die Erleichterungen für kleine Kapitalgesellschaften und Kleinstkapitalgesellschaften nach § 326; die Größenklasse ist Eingabe, die Zahl der nicht überschrittenen Merkmale wird gerechnet." "326-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_326_other_version.findings326) in_326_other_version.atTime.tick?

def in_327_full : MediumRelief := ex327
def case_327_full : PackageCase := mkCase "Geprüft sind die Erleichterungen für mittelgroße Kapitalgesellschaften nach § 327; die Größenklasse ist Eingabe, die gesondert anzugebenden Posten werden mit der gesetzlichen Liste verglichen." "327-full" "Eine mittelgroße Kapitalgesellschaft übermittelt die verkürzte Bilanz mit den gesondert angegebenen Posten und den Anhang ohne die genannten Angaben." (in_327_full.findings327) in_327_full.atTime.tick?
def in_327_large_company : MediumRelief := ({ ex327 with size := .large } : MediumRelief)
def case_327_large_company : PackageCase := mkCase "Geprüft sind die Erleichterungen für mittelgroße Kapitalgesellschaften nach § 327; die Größenklasse ist Eingabe, die gesondert anzugebenden Posten werden mit der gesetzlichen Liste verglichen." "327-large-company" "Die Kapitalgesellschaft ist groß." (in_327_large_company.findings327) in_327_large_company.atTime.tick?
def in_327_full_balance_sheet : MediumRelief := ({ ex327 with shortForm := false } : MediumRelief)
def case_327_full_balance_sheet : PackageCase := mkCase "Geprüft sind die Erleichterungen für mittelgroße Kapitalgesellschaften nach § 327; die Größenklasse ist Eingabe, die gesondert anzugebenden Posten werden mit der gesetzlichen Liste verglichen." "327-full-balance-sheet" "Die Bilanz ist nicht in der verkürzten Form übermittelt." (in_327_full_balance_sheet.findings327) in_327_full_balance_sheet.atTime.tick?
def in_327_item_missing : MediumRelief := ({ ex327 with shownSeparately := requiredItems.drop 1 } : MediumRelief)
def case_327_item_missing : PackageCase := mkCase "Geprüft sind die Erleichterungen für mittelgroße Kapitalgesellschaften nach § 327; die Größenklasse ist Eingabe, die gesondert anzugebenden Posten werden mit der gesetzlichen Liste verglichen." "327-item-missing" "Der erste aufgeführte Posten ist nicht gesondert angegeben." (in_327_item_missing.findings327) in_327_item_missing.atTime.tick?
def in_327_no_items_shown : MediumRelief := ({ ex327 with shownSeparately := [] } : MediumRelief)
def case_327_no_items_shown : PackageCase := mkCase "Geprüft sind die Erleichterungen für mittelgroße Kapitalgesellschaften nach § 327; die Größenklasse ist Eingabe, die gesondert anzugebenden Posten werden mit der gesetzlichen Liste verglichen." "327-no-items-shown" "Kein aufgeführter Posten ist gesondert angegeben." (in_327_no_items_shown.findings327) in_327_no_items_shown.atTime.tick?
def in_327_additional_items_shown : MediumRelief := ({ ex327 with shownSeparately := requiredItems ++ ["A I 3"] } : MediumRelief)
def case_327_additional_items_shown : PackageCase := mkCase "Geprüft sind die Erleichterungen für mittelgroße Kapitalgesellschaften nach § 327; die Größenklasse ist Eingabe, die gesondert anzugebenden Posten werden mit der gesetzlichen Liste verglichen." "327-additional-items-shown" "Über die aufgeführten Posten hinaus ist ein weiterer Posten gesondert angegeben." (in_327_additional_items_shown.findings327) in_327_additional_items_shown.atTime.tick?
def in_327_notes_in_full : MediumRelief := ({ ex327 with notesWithoutListed := false } : MediumRelief)
def case_327_notes_in_full : PackageCase := mkCase "Geprüft sind die Erleichterungen für mittelgroße Kapitalgesellschaften nach § 327; die Größenklasse ist Eingabe, die gesondert anzugebenden Posten werden mit der gesetzlichen Liste verglichen." "327-notes-in-full" "Der Anhang ist mit den Angaben nach § 285 Nummer 2, 8 Buchstabe a und 12 übermittelt." (in_327_notes_in_full.findings327) in_327_notes_in_full.atTime.tick?
def in_327_no_relief_used : MediumRelief := ({ ex327 with shortForm := false, notesWithoutListed := false } : MediumRelief)
def case_327_no_relief_used : PackageCase := mkCase "Geprüft sind die Erleichterungen für mittelgroße Kapitalgesellschaften nach § 327; die Größenklasse ist Eingabe, die gesondert anzugebenden Posten werden mit der gesetzlichen Liste verglichen." "327-no-relief-used" "Die mittelgroße Kapitalgesellschaft nimmt keine Erleichterung in Anspruch." (in_327_no_relief_used.findings327) in_327_no_relief_used.atTime.tick?
def in_327_other_version : MediumRelief := ({ ex327 with pinnedVersionApplies := .no } : MediumRelief)
def case_327_other_version : PackageCase := mkCase "Geprüft sind die Erleichterungen für mittelgroße Kapitalgesellschaften nach § 327; die Größenklasse ist Eingabe, die gesondert anzugebenden Posten werden mit der gesetzlichen Liste verglichen." "327-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_327_other_version.findings327) in_327_other_version.atTime.tick?

def in_327a_full : MarketRelief := ex327a
def case_327a_full : PackageCase := mkCase "Geprüft ist die Erleichterung nach § 327a; die Mindeststückelung wird gegen 100 000 Euro verglichen, die Art der Wertpapiere ist Beleg." "327a-full" "Die Gesellschaft begibt ausschließlich Schuldtitel mit einer Mindeststückelung von 100 000 Euro." (in_327a_full.findings327a) in_327a_full.atTime.tick?
def in_327a_denomination_below : MarketRelief := ({ ex327a with minDenomination := 99999 } : MarketRelief)
def case_327a_denomination_below : PackageCase := mkCase "Geprüft ist die Erleichterung nach § 327a; die Mindeststückelung wird gegen 100 000 Euro verglichen, die Art der Wertpapiere ist Beleg." "327a-denomination-below" "Die Mindeststückelung beträgt 99 999 Euro." (in_327a_denomination_below.findings327a) in_327a_denomination_below.atTime.tick?
def in_327a_other_securities : MarketRelief := ({ ex327a with onlyDebt := .no } : MarketRelief)
def case_327a_other_securities : PackageCase := mkCase "Geprüft ist die Erleichterung nach § 327a; die Mindeststückelung wird gegen 100 000 Euro verglichen, die Art der Wertpapiere ist Beleg." "327a-other-securities" "Die Gesellschaft begibt nicht nur Schuldtitel." (in_327a_other_securities.findings327a) in_327a_other_securities.atTime.tick?
def in_327a_debt_only_unknown : MarketRelief := ({ ex327a with onlyDebt := .unknown } : MarketRelief)
def case_327a_debt_only_unknown : PackageCase := mkCase "Geprüft ist die Erleichterung nach § 327a; die Mindeststückelung wird gegen 100 000 Euro verglichen, die Art der Wertpapiere ist Beleg." "327a-debt-only-unknown" "Ob die Gesellschaft ausschließlich Schuldtitel begibt, ist nicht festgestellt." (in_327a_debt_only_unknown.findings327a) in_327a_debt_only_unknown.atTime.tick?
def in_327a_larger_denomination : MarketRelief := ({ ex327a with minDenomination := 250000 } : MarketRelief)
def case_327a_larger_denomination : PackageCase := mkCase "Geprüft ist die Erleichterung nach § 327a; die Mindeststückelung wird gegen 100 000 Euro verglichen, die Art der Wertpapiere ist Beleg." "327a-larger-denomination" "Die Mindeststückelung beträgt 250 000 Euro." (in_327a_larger_denomination.findings327a) in_327a_larger_denomination.atTime.tick?
def in_327a_other_version : MarketRelief := ({ ex327a with pinnedVersionApplies := .no } : MarketRelief)
def case_327a_other_version : PackageCase := mkCase "Geprüft ist die Erleichterung nach § 327a; die Mindeststückelung wird gegen 100 000 Euro verglichen, die Art der Wertpapiere ist Beleg." "327a-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_327a_other_version.findings327a) in_327a_other_version.atTime.tick?

def in_328_full : Reproduction := ex328
def case_328_full : PackageCase := mkCase "Geprüft sind Form, Format und Inhalt der offengelegten Unterlagen nach § 328; Übereinstimmung, Vollständigkeit und Richtigkeit sind Belege." "328-full" "Ein Inlandsemittent gibt den Abschluss nicht in gesetzlicher Form wieder, weist in der Überschrift darauf hin und fügt keinen Bestätigungsvermerk bei; die übrigen Angaben liegen vor." (in_328_full.findings328) in_328_full.atTime.tick?
def in_328_reproduction_deviates : Reproduction := ({ ex328 with conforms := .no } : Reproduction)
def case_328_reproduction_deviates : PackageCase := mkCase "Geprüft sind Form, Format und Inhalt der offengelegten Unterlagen nach § 328; Übereinstimmung, Vollständigkeit und Richtigkeit sind Belege." "328-reproduction-deviates" "Die Wiedergabe entspricht den maßgeblichen Vorschriften nicht." (in_328_reproduction_deviates.findings328) in_328_reproduction_deviates.atTime.tick?
def in_328_conformity_unknown : Reproduction := ({ ex328 with conforms := .unknown } : Reproduction)
def case_328_conformity_unknown : PackageCase := mkCase "Geprüft sind Form, Format und Inhalt der offengelegten Unterlagen nach § 328; Übereinstimmung, Vollständigkeit und Richtigkeit sind Belege." "328-conformity-unknown" "Ob die Wiedergabe den Vorschriften entspricht, ist nicht festgestellt." (in_328_conformity_unknown.findings328) in_328_conformity_unknown.atTime.tick?
def in_328_relief_taken : Reproduction := ({ ex328 with conforms := .no, reliefUsed := true, reliefAllowed := .yes } : Reproduction)
def case_328_relief_taken : PackageCase := mkCase "Geprüft sind Form, Format und Inhalt der offengelegten Unterlagen nach § 328; Übereinstimmung, Vollständigkeit und Richtigkeit sind Belege." "328-relief-taken" "Die Wiedergabe weicht wegen zulässiger Erleichterungen ab." (in_328_relief_taken.findings328) in_328_relief_taken.atTime.tick?
def in_328_relief_not_allowed : Reproduction := ({ ex328 with conforms := .no, reliefUsed := true, reliefAllowed := .no } : Reproduction)
def case_328_relief_not_allowed : PackageCase := mkCase "Geprüft sind Form, Format und Inhalt der offengelegten Unterlagen nach § 328; Übereinstimmung, Vollständigkeit und Richtigkeit sind Belege." "328-relief-not-allowed" "Die Wiedergabe weicht wegen unzulässig in Anspruch genommener Erleichterungen ab." (in_328_relief_not_allowed.findings328) in_328_relief_not_allowed.atTime.tick?
def in_328_reproduction_incomplete : Reproduction := ({ ex328 with complete := .no } : Reproduction)
def case_328_reproduction_incomplete : PackageCase := mkCase "Geprüft sind Form, Format und Inhalt der offengelegten Unterlagen nach § 328; Übereinstimmung, Vollständigkeit und Richtigkeit sind Belege." "328-reproduction-incomplete" "Die Wiedergabe ist unvollständig." (in_328_reproduction_incomplete.findings328) in_328_reproduction_incomplete.atTime.tick?
def in_328_correctness_unknown : Reproduction := ({ ex328 with correct := .unknown } : Reproduction)
def case_328_correctness_unknown : PackageCase := mkCase "Geprüft sind Form, Format und Inhalt der offengelegten Unterlagen nach § 328; Übereinstimmung, Vollständigkeit und Richtigkeit sind Belege." "328-correctness-unknown" "Ob die Wiedergabe richtig ist, ist nicht festgestellt." (in_328_correctness_unknown.findings328) in_328_correctness_unknown.atTime.tick?
def in_328_issuer_without_reporting_format : Reproduction := ({ ex328 with esef := false } : Reproduction)
def case_328_issuer_without_reporting_format : PackageCase := mkCase "Geprüft sind Form, Format und Inhalt der offengelegten Unterlagen nach § 328; Übereinstimmung, Vollständigkeit und Richtigkeit sind Belege." "328-issuer-without-reporting-format" "Der Inlandsemittent legt nicht im einheitlichen elektronischen Berichtsformat offen." (in_328_issuer_without_reporting_format.findings328) in_328_issuer_without_reporting_format.atTime.tick?
def in_328_issuer_under_327a : Reproduction := ({ ex328 with is327a := .yes } : Reproduction)
def case_328_issuer_under_327a : PackageCase := mkCase "Geprüft sind Form, Format und Inhalt der offengelegten Unterlagen nach § 328; Übereinstimmung, Vollständigkeit und Richtigkeit sind Belege." "328-issuer-under-327a" "Die Gesellschaft ist eine Kapitalgesellschaft im Sinne des § 327a." (in_328_issuer_under_327a.findings328) in_328_issuer_under_327a.atTime.tick?
def in_328_issuer_unknown : Reproduction := ({ ex328 with issuer := .unknown } : Reproduction)
def case_328_issuer_unknown : PackageCase := mkCase "Geprüft sind Form, Format und Inhalt der offengelegten Unterlagen nach § 328; Übereinstimmung, Vollständigkeit und Richtigkeit sind Belege." "328-issuer-unknown" "Ob die Gesellschaft Inlandsemittent ist, ist nicht festgestellt." (in_328_issuer_unknown.findings328) in_328_issuer_unknown.atTime.tick?
def in_328_date_missing : Reproduction := ({ ex328 with dateStated := false } : Reproduction)
def case_328_date_missing : PackageCase := mkCase "Geprüft sind Form, Format und Inhalt der offengelegten Unterlagen nach § 328; Übereinstimmung, Vollständigkeit und Richtigkeit sind Belege." "328-date-missing" "Das Datum der Feststellung ist nicht angegeben." (in_328_date_missing.findings328) in_328_date_missing.atTime.tick?
def in_328_opinion_abridged : Reproduction := ({ ex328 with opinionVerbatim := false } : Reproduction)
def case_328_opinion_abridged : PackageCase := mkCase "Geprüft sind Form, Format und Inhalt der offengelegten Unterlagen nach § 328; Übereinstimmung, Vollständigkeit und Richtigkeit sind Belege." "328-opinion-abridged" "Der Bestätigungsvermerk ist gekürzt wiedergegeben." (in_328_opinion_abridged.findings328) in_328_opinion_abridged.atTime.tick?
def in_328_not_audited : Reproduction := ({ ex328 with audited := false } : Reproduction)
def case_328_not_audited : PackageCase := mkCase "Geprüft sind Form, Format und Inhalt der offengelegten Unterlagen nach § 328; Übereinstimmung, Vollständigkeit und Richtigkeit sind Belege." "328-not-audited" "Der Abschluss ist nicht auf Grund gesetzlicher Vorschriften geprüft." (in_328_not_audited.findings328) in_328_not_audited.atTime.tick?
def in_328_partial_without_hint : Reproduction := ({ ex328 with onlyPartlyHint := false } : Reproduction)
def case_328_partial_without_hint : PackageCase := mkCase "Geprüft sind Form, Format und Inhalt der offengelegten Unterlagen nach § 328; Übereinstimmung, Vollständigkeit und Richtigkeit sind Belege." "328-partial-without-hint" "Der Jahresabschluss ist nur teilweise offengelegt, ohne Hinweis auf den Bezug des Vermerks." (in_328_partial_without_hint.findings328) in_328_partial_without_hint.atTime.tick?
def in_328_complete_without_hint : Reproduction := ({ ex328 with onlyPartly := false, onlyPartlyHint := false } : Reproduction)
def case_328_complete_without_hint : PackageCase := mkCase "Geprüft sind Form, Format und Inhalt der offengelegten Unterlagen nach § 328; Übereinstimmung, Vollständigkeit und Richtigkeit sind Belege." "328-complete-without-hint" "Der Jahresabschluss ist vollständig offengelegt; ein Hinweis ist nicht nötig." (in_328_complete_without_hint.findings328) in_328_complete_without_hint.atTime.tick?
def in_328_not_simultaneous_without_hint : Reproduction := ({ ex328 with hintGiven := false } : Reproduction)
def case_328_not_simultaneous_without_hint : PackageCase := mkCase "Geprüft sind Form, Format und Inhalt der offengelegten Unterlagen nach § 328; Übereinstimmung, Vollständigkeit und Richtigkeit sind Belege." "328-not-simultaneous-without-hint" "Die Offenlegung erfolgt nicht gleichzeitig und es fehlt der Hinweis." (in_328_not_simultaneous_without_hint.findings328) in_328_not_simultaneous_without_hint.atTime.tick?
def in_328_simultaneous : Reproduction := ({ ex328 with notSimultaneous := false } : Reproduction)
def case_328_simultaneous : PackageCase := mkCase "Geprüft sind Form, Format und Inhalt der offengelegten Unterlagen nach § 328; Übereinstimmung, Vollständigkeit und Richtigkeit sind Belege." "328-simultaneous" "Die Offenlegung erfolgt gleichzeitig mit allen anderen Unterlagen." (in_328_simultaneous.findings328) in_328_simultaneous.atTime.tick?
def in_328_no_headline : Reproduction := ({ ex328 with headlineHint := false } : Reproduction)
def case_328_no_headline : PackageCase := mkCase "Geprüft sind Form, Format und Inhalt der offengelegten Unterlagen nach § 328; Übereinstimmung, Vollständigkeit und Richtigkeit sind Belege." "328-no-headline" "Die Überschrift weist nicht auf die fehlende gesetzliche Form hin." (in_328_no_headline.findings328) in_328_no_headline.atTime.tick?
def in_328_statutory_form : Reproduction := ({ ex328 with legalForm := true } : Reproduction)
def case_328_statutory_form : PackageCase := mkCase "Geprüft sind Form, Format und Inhalt der offengelegten Unterlagen nach § 328; Übereinstimmung, Vollständigkeit und Richtigkeit sind Belege." "328-statutory-form" "Der Abschluss ist in der vorgeschriebenen Form wiedergegeben." (in_328_statutory_form.findings328) in_328_statutory_form.atTime.tick?
def in_328_opinion_attached : Reproduction := ({ ex328 with opinionAttached := true } : Reproduction)
def case_328_opinion_attached : PackageCase := mkCase "Geprüft sind Form, Format und Inhalt der offengelegten Unterlagen nach § 328; Übereinstimmung, Vollständigkeit und Richtigkeit sind Belege." "328-opinion-attached" "Der nicht in gesetzlicher Form wiedergegebenen Veröffentlichung ist ein Bestätigungsvermerk beigefügt." (in_328_opinion_attached.findings328) in_328_opinion_attached.atTime.tick?
def in_328_late_without_reference : Reproduction := ({ ex328 with refersStated := false } : Reproduction)
def case_328_late_without_reference : PackageCase := mkCase "Geprüft sind Form, Format und Inhalt der offengelegten Unterlagen nach § 328; Übereinstimmung, Vollständigkeit und Richtigkeit sind Belege." "328-late-without-reference" "Bei der nachträglichen Offenlegung fehlt die Angabe des Abschlusses." (in_328_late_without_reference.findings328) in_328_late_without_reference.atTime.tick?
def in_328_late_place_missing : Reproduction := ({ ex328 with whereStated := false } : Reproduction)
def case_328_late_place_missing : PackageCase := mkCase "Geprüft sind Form, Format und Inhalt der offengelegten Unterlagen nach § 328; Übereinstimmung, Vollständigkeit und Richtigkeit sind Belege." "328-late-place-missing" "Bei der nachträglichen Offenlegung fehlt die Angabe des Ortes der Offenlegung." (in_328_late_place_missing.findings328) in_328_late_place_missing.atTime.tick?
def in_328_not_late : Reproduction := ({ ex328 with late := false } : Reproduction)
def case_328_not_late : PackageCase := mkCase "Geprüft sind Form, Format und Inhalt der offengelegten Unterlagen nach § 328; Übereinstimmung, Vollständigkeit und Richtigkeit sind Belege." "328-not-late" "Die Unterlagen werden nicht nachträglich offengelegt." (in_328_not_late.findings328) in_328_not_late.atTime.tick?
def in_328_other_version : Reproduction := ({ ex328 with pinnedVersionApplies := .no } : Reproduction)
def case_328_other_version : PackageCase := mkCase "Geprüft sind Form, Format und Inhalt der offengelegten Unterlagen nach § 328; Übereinstimmung, Vollständigkeit und Richtigkeit sind Belege." "328-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_328_other_version.findings328) in_328_other_version.atTime.tick?

def in_329_full : RegisterReview := ex329
def case_329_full : PackageCase := mkCase "Geprüft sind die Prüfungs- und Unterrichtungspflichten der das Unternehmensregister führenden Stelle nach § 329; die Frist zur Mitteilung wird in Tagen gerechnet." "329-full" "Die Stelle prüft nach der Weiterleitung, verlangt Angaben mit einer Frist von 14 Tagen, erhält keine Antwort und unterrichtet die Behörde über unvollständige Unterlagen." (in_329_full.findings329) in_329_full.atTime.tick?
def in_329_not_checked : RegisterReview := ({ ex329 with checked := false } : RegisterReview)
def case_329_not_checked : PackageCase := mkCase "Geprüft sind die Prüfungs- und Unterrichtungspflichten der das Unternehmensregister führenden Stelle nach § 329; die Frist zur Mitteilung wird in Tagen gerechnet." "329-not-checked" "Die Stelle hat nicht geprüft." (in_329_not_checked.findings329) in_329_not_checked.atTime.tick?
def in_329_timeliness_not_checked : RegisterReview := ({ ex329 with checkedTimeliness := false } : RegisterReview)
def case_329_timeliness_not_checked : PackageCase := mkCase "Geprüft sind die Prüfungs- und Unterrichtungspflichten der das Unternehmensregister führenden Stelle nach § 329; die Frist zur Mitteilung wird in Tagen gerechnet." "329-timeliness-not-checked" "Die Fristwahrung ist nicht geprüft." (in_329_timeliness_not_checked.findings329) in_329_timeliness_not_checked.atTime.tick?
def in_329_check_before_forwarding : RegisterReview := ({ ex329 with checkedOn := some date("2026-03-30") } : RegisterReview)
def case_329_check_before_forwarding : PackageCase := mkCase "Geprüft sind die Prüfungs- und Unterrichtungspflichten der das Unternehmensregister führenden Stelle nach § 329; die Frist zur Mitteilung wird in Tagen gerechnet." "329-check-before-forwarding" "Die Prüfung erfolgt vor der Weiterleitung an das europäische Zugangsportal." (in_329_check_before_forwarding.findings329) in_329_check_before_forwarding.atTime.tick?
def in_329_issuer_unknown : RegisterReview := ({ ex329 with issuer := .unknown } : RegisterReview)
def case_329_issuer_unknown : PackageCase := mkCase "Geprüft sind die Prüfungs- und Unterrichtungspflichten der das Unternehmensregister führenden Stelle nach § 329; die Frist zur Mitteilung wird in Tagen gerechnet." "329-issuer-unknown" "Ob die Gesellschaft Inlandsemittent ist, ist nicht festgestellt." (in_329_issuer_unknown.findings329) in_329_issuer_unknown.atTime.tick?
def in_329_data_not_needed : RegisterReview := ({ ex329 with dataNeeded := false } : RegisterReview)
def case_329_data_not_needed : PackageCase := mkCase "Geprüft sind die Prüfungs- und Unterrichtungspflichten der das Unternehmensregister führenden Stelle nach § 329; die Frist zur Mitteilung wird in Tagen gerechnet." "329-data-not-needed" "Die Daten sind für die Prüfung nicht erforderlich." (in_329_data_not_needed.findings329) in_329_data_not_needed.atTime.tick?
def in_329_data_not_used : RegisterReview := ({ ex329 with dataUsed := false } : RegisterReview)
def case_329_data_not_used : PackageCase := mkCase "Geprüft sind die Prüfungs- und Unterrichtungspflichten der das Unternehmensregister führenden Stelle nach § 329; die Frist zur Mitteilung wird in Tagen gerechnet." "329-data-not-used" "Die Daten der Landesjustizverwaltungen werden nicht verwendet." (in_329_data_not_used.findings329) in_329_data_not_used.atTime.tick?
def in_329_no_doubt : RegisterReview := ({ ex329 with doubtOnRelief := .no } : RegisterReview)
def case_329_no_doubt : PackageCase := mkCase "Geprüft sind die Prüfungs- und Unterrichtungspflichten der das Unternehmensregister führenden Stelle nach § 329; die Frist zur Mitteilung wird in Tagen gerechnet." "329-no-doubt" "Die Prüfung gibt keinen Anlass zu Zweifeln an den Erleichterungen." (in_329_no_doubt.findings329) in_329_no_doubt.atTime.tick?
def in_329_doubt_unknown : RegisterReview := ({ ex329 with doubtOnRelief := .unknown } : RegisterReview)
def case_329_doubt_unknown : PackageCase := mkCase "Geprüft sind die Prüfungs- und Unterrichtungspflichten der das Unternehmensregister führenden Stelle nach § 329; die Frist zur Mitteilung wird in Tagen gerechnet." "329-doubt-unknown" "Ob Anlass zu Zweifeln besteht, ist nicht festgestellt." (in_329_doubt_unknown.findings329) in_329_doubt_unknown.atTime.tick?
def in_329_no_grace_period : RegisterReview := ({ ex329 with graceDays := 0 } : RegisterReview)
def case_329_no_grace_period : PackageCase := mkCase "Geprüft sind die Prüfungs- und Unterrichtungspflichten der das Unternehmensregister führenden Stelle nach § 329; die Frist zur Mitteilung wird in Tagen gerechnet." "329-no-grace-period" "Es ist keine Frist gesetzt." (in_329_no_grace_period.findings329) in_329_no_grace_period.atTime.tick?
def in_329_reply_on_the_last_day : RegisterReview := ({ ex329 with repliedOn := some date("2026-05-15") } : RegisterReview)
def case_329_reply_on_the_last_day : PackageCase := mkCase "Geprüft sind die Prüfungs- und Unterrichtungspflichten der das Unternehmensregister führenden Stelle nach § 329; die Frist zur Mitteilung wird in Tagen gerechnet." "329-reply-on-the-last-day" "Die Gesellschaft antwortet am letzten Tag der Frist." (in_329_reply_on_the_last_day.findings329) in_329_reply_on_the_last_day.atTime.tick?
def in_329_reply_one_day_late : RegisterReview := ({ ex329 with repliedOn := some date("2026-05-16") } : RegisterReview)
def case_329_reply_one_day_late : PackageCase := mkCase "Geprüft sind die Prüfungs- und Unterrichtungspflichten der das Unternehmensregister führenden Stelle nach § 329; die Frist zur Mitteilung wird in Tagen gerechnet." "329-reply-one-day-late" "Die Gesellschaft antwortet einen Tag nach Ablauf der Frist." (in_329_reply_one_day_late.findings329) in_329_reply_one_day_late.atTime.tick?
def in_329_nothing_demanded : RegisterReview := ({ ex329 with demanded := false } : RegisterReview)
def case_329_nothing_demanded : PackageCase := mkCase "Geprüft sind die Prüfungs- und Unterrichtungspflichten der das Unternehmensregister führenden Stelle nach § 329; die Frist zur Mitteilung wird in Tagen gerechnet." "329-nothing-demanded" "Die Stelle hat keine Mitteilung verlangt." (in_329_nothing_demanded.findings329) in_329_nothing_demanded.atTime.tick?
def in_329_translation_not_demanded : RegisterReview := ({ ex329 with translationDemanded := false } : RegisterReview)
def case_329_translation_not_demanded : PackageCase := mkCase "Geprüft sind die Prüfungs- und Unterrichtungspflichten der das Unternehmensregister führenden Stelle nach § 329; die Frist zur Mitteilung wird in Tagen gerechnet." "329-translation-not-demanded" "Eine Übersetzung ist nicht verlangt." (in_329_translation_not_demanded.findings329) in_329_translation_not_demanded.atTime.tick?
def in_329_no_translation_case : RegisterReview := ({ ex329 with translationCase := false } : RegisterReview)
def case_329_no_translation_case : PackageCase := mkCase "Geprüft sind die Prüfungs- und Unterrichtungspflichten der das Unternehmensregister führenden Stelle nach § 329; die Frist zur Mitteilung wird in Tagen gerechnet." "329-no-translation-case" "Es liegt kein Fall des § 325a Absatz 1 Satz 5 vor." (in_329_no_translation_case.findings329) in_329_no_translation_case.atTime.tick?
def in_329_documents_complete : RegisterReview := ({ ex329 with complete := true } : RegisterReview)
def case_329_documents_complete : PackageCase := mkCase "Geprüft sind die Prüfungs- und Unterrichtungspflichten der das Unternehmensregister führenden Stelle nach § 329; die Frist zur Mitteilung wird in Tagen gerechnet." "329-documents-complete" "Die Unterlagen sind vollständig übermittelt." (in_329_documents_complete.findings329) in_329_documents_complete.atTime.tick?
def in_329_documents_not_received : RegisterReview := ({ ex329 with received := false, complete := true } : RegisterReview)
def case_329_documents_not_received : PackageCase := mkCase "Geprüft sind die Prüfungs- und Unterrichtungspflichten der das Unternehmensregister führenden Stelle nach § 329; die Frist zur Mitteilung wird in Tagen gerechnet." "329-documents-not-received" "Die Unterlagen sind nicht übermittelt." (in_329_documents_not_received.findings329) in_329_documents_not_received.atTime.tick?
def in_329_authority_not_informed : RegisterReview := ({ ex329 with informed := false } : RegisterReview)
def case_329_authority_not_informed : PackageCase := mkCase "Geprüft sind die Prüfungs- und Unterrichtungspflichten der das Unternehmensregister führenden Stelle nach § 329; die Frist zur Mitteilung wird in Tagen gerechnet." "329-authority-not-informed" "Die Verwaltungsbehörde ist nicht unterrichtet." (in_329_authority_not_informed.findings329) in_329_authority_not_informed.atTime.tick?
def in_329_other_version : RegisterReview := ({ ex329 with pinnedVersionApplies := .no } : RegisterReview)
def case_329_other_version : PackageCase := mkCase "Geprüft sind die Prüfungs- und Unterrichtungspflichten der das Unternehmensregister führenden Stelle nach § 329; die Frist zur Mitteilung wird in Tagen gerechnet." "329-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_329_other_version.findings329) in_329_other_version.atTime.tick?

def cases : List PackageCase := [
  case_325_full,
  case_325_accounts_not_sent,
  case_325_accounts_in_english,
  case_325_nothing_to_submit,
  case_325_board_report_missing,
  case_325_not_electronic,
  case_325_issuer_unknown,
  case_325_issuer_not_forwarded,
  case_325_issuer_under_327a,
  case_325_last_day_of_the_year,
  case_325_one_day_late,
  case_325_not_submitted,
  case_325_board_report_not_prompt,
  case_325_board_report_promptness_unknown,
  case_325_board_report_in_time,
  case_325_amendment_not_disclosed,
  case_325_no_amendment,
  case_325_resolution_not_disclosed,
  case_325_statement_by_a_medium_company,
  case_325_ifrs_standards_unknown,
  case_325_ifrs_standards_incomplete,
  case_325_no_ifrs_statement,
  case_325_ifrs_opinion_missing,
  case_325_ifrs_result_not_stated,
  case_325_ifrs_not_filed_permanently,
  case_325_group_accounts_not_disclosed,
  case_325_group_accounts_late,
  case_325_no_group_accounts,
  case_325_capital_market_five_months,
  case_325_capital_market_last_day,
  case_325_capital_market_unknown,
  case_325_internet_publication_on_another_day,
  case_325_other_version,
  case_325a_full,
  case_325a_domestic_seat,
  case_325a_head_office_accounts_not_disclosed,
  case_325a_credit_institution,
  case_325a_insurer_unknown,
  case_325a_insurance_undertaking,
  case_325a_single_branch,
  case_325a_two_branches_both_disclose,
  case_325a_branch_discloses_itself,
  case_325a_reference_missing,
  case_325a_not_in_german,
  case_325a_micro_unknown,
  case_325a_not_micro_abroad,
  case_325a_deposit_not_allowed,
  case_325a_not_deposited,
  case_325a_change_already_disclosed,
  case_325a_change_not_requested,
  case_325a_other_version,
  case_326_full,
  case_326_micro,
  case_326_small_without_notes,
  case_326_notes_with_income_statement_items,
  case_326_small_without_balance_sheet,
  case_326_medium_company,
  case_326_micro_not_notified,
  case_326_micro_one_criterion,
  case_326_micro_two_other_criteria,
  case_326_micro_without_deposit_request,
  case_326_micro_without_balance_sheet,
  case_326_other_version,
  case_327_full,
  case_327_large_company,
  case_327_full_balance_sheet,
  case_327_item_missing,
  case_327_no_items_shown,
  case_327_additional_items_shown,
  case_327_notes_in_full,
  case_327_no_relief_used,
  case_327_other_version,
  case_327a_full,
  case_327a_denomination_below,
  case_327a_other_securities,
  case_327a_debt_only_unknown,
  case_327a_larger_denomination,
  case_327a_other_version,
  case_328_full,
  case_328_reproduction_deviates,
  case_328_conformity_unknown,
  case_328_relief_taken,
  case_328_relief_not_allowed,
  case_328_reproduction_incomplete,
  case_328_correctness_unknown,
  case_328_issuer_without_reporting_format,
  case_328_issuer_under_327a,
  case_328_issuer_unknown,
  case_328_date_missing,
  case_328_opinion_abridged,
  case_328_not_audited,
  case_328_partial_without_hint,
  case_328_complete_without_hint,
  case_328_not_simultaneous_without_hint,
  case_328_simultaneous,
  case_328_no_headline,
  case_328_statutory_form,
  case_328_opinion_attached,
  case_328_late_without_reference,
  case_328_late_place_missing,
  case_328_not_late,
  case_328_other_version,
  case_329_full,
  case_329_not_checked,
  case_329_timeliness_not_checked,
  case_329_check_before_forwarding,
  case_329_issuer_unknown,
  case_329_data_not_needed,
  case_329_data_not_used,
  case_329_no_doubt,
  case_329_doubt_unknown,
  case_329_no_grace_period,
  case_329_reply_on_the_last_day,
  case_329_reply_one_day_late,
  case_329_nothing_demanded,
  case_329_translation_not_demanded,
  case_329_no_translation_case,
  case_329_documents_complete,
  case_329_documents_not_received,
  case_329_authority_not_informed,
  case_329_other_version]

/-! #### Nachweise -/

theorem accounts_are_disclosed_electronically_in_german_within_one_year_and_changes_follow :
    (in_325_full.rule_325_1_1_1.established &&
    in_325_full.rule_325_1_1_2.established &&
    in_325_full.rule_325_1_2.established &&
    in_325_full.rule_325_1_3.established &&
    in_325_full.rule_325_1a_1.established &&
    in_325_full.rule_325_1a_2.established &&
    in_325_full.rule_325_1b_1.established &&
    in_325_full.rule_325_1b_2.established &&
    in_325_accounts_not_sent.rule_325_1_1_1.established false &&
    in_325_accounts_in_english.rule_325_1_1_1.established false &&
    in_325_nothing_to_submit.rule_325_1_1_1.established false &&
    in_325_nothing_to_submit.rule_325_1_1_2.established false &&
    in_325_nothing_to_submit.rule_325_1_2.established false &&
    in_325_nothing_to_submit.rule_325_1a_1.established false &&
    in_325_board_report_missing.rule_325_1_1_2.established false &&
    in_325_not_electronic.rule_325_1_2.established false &&
    !(in_325_issuer_unknown.rule_325_1_3.established) &&
    in_325_issuer_not_forwarded.rule_325_1_3.established false &&
    in_325_issuer_under_327a.rule_325_1_3.established false &&
    in_325_last_day_of_the_year.rule_325_1a_1.established &&
    in_325_one_day_late.rule_325_1a_1.established false &&
    in_325_not_submitted.rule_325_1a_1.established false &&
    in_325_board_report_not_prompt.rule_325_1a_2.established false &&
    !(in_325_board_report_promptness_unknown.rule_325_1a_2.established) &&
    in_325_board_report_in_time.rule_325_1a_2.established false &&
    in_325_amendment_not_disclosed.rule_325_1b_1.established false &&
    in_325_no_amendment.rule_325_1b_1.established false &&
    in_325_resolution_not_disclosed.rule_325_1b_2.established false &&
    in_325_other_version.rule_325_1_1_1.established false) = true := by
  decide +kernel

theorem single_entity_option_group_accounts_and_capital_market_deadlines_follow_their_conditions :
    (in_325_full.rule_325_2a_1.established &&
    in_325_full.rule_325_2a_2.established &&
    in_325_full.rule_325_2b_1_1.established &&
    in_325_full.rule_325_2b_1_2.established &&
    in_325_full.rule_325_2b_1_3.established &&
    in_325_full.rule_325_3_1.established &&
    in_325_full.rule_325_4_1.established &&
    in_325_full.rule_325_4_3.established &&
    in_325_statement_by_a_medium_company.rule_325_2a_1.established false &&
    !(in_325_ifrs_standards_unknown.rule_325_2a_1.established) &&
    in_325_ifrs_standards_incomplete.rule_325_2a_2.established false &&
    in_325_no_ifrs_statement.rule_325_2a_1.established false &&
    in_325_no_ifrs_statement.rule_325_2b_1_1.established false &&
    in_325_no_ifrs_statement.rule_325_2b_1_3.established false &&
    in_325_ifrs_opinion_missing.rule_325_2b_1_1.established false &&
    in_325_ifrs_result_not_stated.rule_325_2b_1_2.established false &&
    in_325_ifrs_not_filed_permanently.rule_325_2b_1_3.established false &&
    in_325_one_day_late.rule_325_2b_1_3.established false &&
    in_325_accounts_in_english.rule_325_2b_1_3.established false &&
    in_325_group_accounts_not_disclosed.rule_325_3_1.established false &&
    in_325_group_accounts_late.rule_325_3_1.established false &&
    in_325_no_group_accounts.rule_325_3_1.established false &&
    in_325_capital_market_five_months.rule_325_4_1.established false &&
    in_325_capital_market_five_months.rule_325_1a_1.established &&
    in_325_capital_market_five_months.rule_325_4_3.established &&
    in_325_capital_market_last_day.rule_325_4_1.established &&
    !(in_325_capital_market_unknown.rule_325_4_1.established) &&
    !(in_325_capital_market_unknown.rule_325_4_3.established) &&
    in_325_last_day_of_the_year.rule_325_4_1.established false &&
    in_325_internet_publication_on_another_day.rule_325_4_3.established false &&
    in_325_other_version.rule_325_4_1.established false) = true := by
  decide +kernel

theorem branches_disclose_the_head_offices_accounts_in_german_once_and_the_foreign_law_governs_the_deposit :
    (in_325a_full.rule_325a_1_1.established &&
    in_325a_full.rule_325a_1_2.established &&
    in_325a_full.rule_325a_1_3.established &&
    in_325a_full.rule_325a_1_4.established &&
    in_325a_full.rule_325a_2_1.established false &&
    in_325a_full.rule_325a_3_1.established &&
    in_325a_full.rule_325a_3_2.established &&
    in_325a_full.rule_325a_4_1.established &&
    in_325a_domestic_seat.rule_325a_1_1.established false &&
    in_325a_domestic_seat.rule_325a_1_4.established false &&
    in_325a_domestic_seat.rule_325a_3_1.established false &&
    in_325a_head_office_accounts_not_disclosed.rule_325a_1_1.established false &&
    in_325a_credit_institution.rule_325a_2_1.established &&
    in_325a_credit_institution.rule_325a_1_1.established false &&
    !(in_325a_insurer_unknown.rule_325a_1_1.established) &&
    in_325a_insurance_undertaking.rule_325a_2_1.established &&
    in_325a_insurance_undertaking.rule_325a_1_1.established false &&
    in_325a_single_branch.rule_325a_1_2.established false &&
    in_325a_single_branch.rule_325a_1_3.established false &&
    in_325a_two_branches_both_disclose.rule_325a_1_2.established false &&
    in_325a_two_branches_both_disclose.rule_325a_1_3.established false &&
    in_325a_branch_discloses_itself.rule_325a_1_3.established false &&
    in_325a_branch_discloses_itself.rule_325a_1_2.established &&
    in_325a_reference_missing.rule_325a_1_3.established false &&
    in_325a_not_in_german.rule_325a_1_4.established false &&
    !(in_325a_micro_unknown.rule_325a_3_1.established) &&
    !(in_325a_micro_unknown.rule_325a_3_2.established) &&
    in_325a_not_micro_abroad.rule_325a_3_1.established false &&
    in_325a_not_micro_abroad.rule_325a_3_2.established false &&
    in_325a_deposit_not_allowed.rule_325a_3_2.established false &&
    in_325a_not_deposited.rule_325a_3_2.established false &&
    in_325a_change_already_disclosed.rule_325a_4_1.established false &&
    in_325a_change_not_requested.rule_325a_4_1.established false &&
    in_325a_other_version.rule_325a_1_1.established false) = true := by
  decide +kernel

theorem small_companies_submit_balance_sheet_and_notes_and_micro_companies_the_balance_sheet_with_a_notice :
    (in_326_full.rule_326_1_1.established &&
    in_326_full.rule_326_1_2.established &&
    in_326_full.rule_326_2_1.established false &&
    in_326_full.rule_326_2_2.established false &&
    in_326_micro.rule_326_2_1.established &&
    in_326_micro.rule_326_2_2.established &&
    in_326_micro.rule_326_1_1.established false &&
    in_326_micro.rule_326_1_2.established false &&
    in_326_small_without_notes.rule_326_1_1.established false &&
    in_326_small_without_notes.rule_326_1_2.established false &&
    in_326_notes_with_income_statement_items.rule_326_1_2.established false &&
    in_326_notes_with_income_statement_items.rule_326_1_1.established &&
    in_326_small_without_balance_sheet.rule_326_1_1.established false &&
    in_326_medium_company.rule_326_1_1.established false &&
    in_326_medium_company.rule_326_1_2.established false &&
    in_326_micro_not_notified.rule_326_2_2.established false &&
    in_326_micro_not_notified.rule_326_2_1.established false &&
    in_326_micro_one_criterion.rule_326_2_2.established false &&
    in_326_micro_one_criterion.rule_326_2_1.established false &&
    in_326_micro_two_other_criteria.rule_326_2_2.established &&
    in_326_micro_without_deposit_request.rule_326_2_1.established false &&
    in_326_micro_without_deposit_request.rule_326_2_2.established &&
    in_326_micro_without_balance_sheet.rule_326_2_1.established false &&
    in_326_other_version.rule_326_1_1.established false) = true := by
  decide +kernel

theorem medium_companies_may_submit_the_small_form_with_the_listed_items_and_a_shortened_notes :
    (in_327_full.rule_327_1.established &&
    in_327_full.rule_327_1_1.established &&
    in_327_full.rule_327_2_1.established &&
    in_327_full.rule_327_1_2.established &&
    in_327_large_company.rule_327_1.established false &&
    in_327_large_company.rule_327_1_1.established false &&
    in_327_large_company.rule_327_2_1.established false &&
    in_327_large_company.rule_327_1_2.established false &&
    in_327_full_balance_sheet.rule_327_1_1.established false &&
    in_327_full_balance_sheet.rule_327_1.established &&
    in_327_item_missing.rule_327_2_1.established false &&
    in_327_item_missing.rule_327_1_1.established false &&
    in_327_no_items_shown.rule_327_2_1.established false &&
    in_327_additional_items_shown.rule_327_2_1.established &&
    in_327_notes_in_full.rule_327_1_2.established false &&
    in_327_notes_in_full.rule_327_1.established &&
    in_327_no_relief_used.rule_327_1.established false &&
    in_327_other_version.rule_327_1.established false) = true := by
  decide +kernel

theorem debt_issuers_with_a_denomination_of_100000_euro_are_relieved :
    (in_327a_full.rule_327a_1.established &&
    in_327a_denomination_below.rule_327a_1.established false &&
    in_327a_other_securities.rule_327a_1.established false &&
    !(in_327a_debt_only_unknown.rule_327a_1.established) &&
    in_327a_larger_denomination.rule_327a_1.established &&
    in_327a_other_version.rule_327a_1.established false) = true := by
  decide +kernel

theorem reproduction_follows_the_rules_is_complete_and_correct_and_carries_the_required_notes :
    (in_328_full.rule_328_1_1.established &&
    in_328_full.rule_328_1_2.established &&
    in_328_full.rule_328_1_4_1.established &&
    in_328_full.rule_328_1a_1.established &&
    in_328_full.rule_328_1a_2.established &&
    in_328_full.rule_328_1a_3.established &&
    in_328_reproduction_deviates.rule_328_1_1.established false &&
    !(in_328_conformity_unknown.rule_328_1_1.established) &&
    in_328_relief_taken.rule_328_1_1.established &&
    in_328_relief_not_allowed.rule_328_1_1.established false &&
    in_328_reproduction_incomplete.rule_328_1_2.established false &&
    !(in_328_correctness_unknown.rule_328_1_2.established) &&
    in_328_issuer_without_reporting_format.rule_328_1_4_1.established false &&
    in_328_issuer_under_327a.rule_328_1_4_1.established false &&
    !(in_328_issuer_unknown.rule_328_1_4_1.established) &&
    in_328_date_missing.rule_328_1a_1.established false &&
    in_328_opinion_abridged.rule_328_1a_2.established false &&
    in_328_not_audited.rule_328_1a_2.established false &&
    in_328_partial_without_hint.rule_328_1a_2.established false &&
    in_328_complete_without_hint.rule_328_1a_2.established &&
    in_328_not_simultaneous_without_hint.rule_328_1a_3.established false &&
    in_328_simultaneous.rule_328_1a_3.established false &&
    in_328_other_version.rule_328_1_1.established false) = true := by
  decide +kernel

theorem non_statutory_reproductions_carry_a_headline_and_no_opinion_and_late_documents_name_their_statement :
    (in_328_full.rule_328_2_1.established &&
    in_328_full.rule_328_2_2.established &&
    in_328_full.rule_328_3_2.established &&
    in_328_no_headline.rule_328_2_1.established false &&
    in_328_statutory_form.rule_328_2_1.established false &&
    in_328_statutory_form.rule_328_2_2.established false &&
    in_328_opinion_attached.rule_328_2_2.established false &&
    in_328_late_without_reference.rule_328_3_2.established false &&
    in_328_late_place_missing.rule_328_3_2.established false &&
    in_328_not_late.rule_328_3_2.established false &&
    in_328_other_version.rule_328_2_1.established false) = true := by
  decide +kernel

theorem the_register_checks_demands_proof_and_reports_missing_documents_to_the_fine_authority :
    (in_329_full.rule_329_1_1.established &&
    in_329_full.rule_329_1_2.established &&
    in_329_full.rule_329_1_3.established &&
    in_329_full.rule_329_2_1.established &&
    in_329_full.rule_329_2_2.established &&
    in_329_full.rule_329_3_1.established &&
    in_329_full.rule_329_4_1.established &&
    in_329_not_checked.rule_329_1_1.established false &&
    in_329_not_checked.rule_329_4_1.established false &&
    in_329_timeliness_not_checked.rule_329_1_1.established false &&
    in_329_check_before_forwarding.rule_329_1_2.established false &&
    !(in_329_issuer_unknown.rule_329_1_2.established) &&
    in_329_data_not_needed.rule_329_1_3.established false &&
    in_329_data_not_used.rule_329_1_3.established false &&
    in_329_no_doubt.rule_329_2_1.established false &&
    !(in_329_doubt_unknown.rule_329_2_1.established) &&
    in_329_no_grace_period.rule_329_2_1.established false &&
    in_329_no_grace_period.rule_329_2_2.established false &&
    in_329_reply_on_the_last_day.rule_329_2_2.established false &&
    in_329_reply_one_day_late.rule_329_2_2.established &&
    in_329_nothing_demanded.rule_329_2_1.established false &&
    in_329_nothing_demanded.rule_329_2_2.established false &&
    in_329_translation_not_demanded.rule_329_3_1.established false &&
    in_329_no_translation_case.rule_329_3_1.established false &&
    in_329_documents_complete.rule_329_4_1.established false &&
    in_329_documents_not_received.rule_329_4_1.established &&
    in_329_authority_not_informed.rule_329_4_1.established false &&
    in_329_other_version.rule_329_1_1.established false) = true := by
  decide +kernel

end Examples

def package : Package :=
  ⟨"accounts-disclosure", "Offenlegung des Jahresabschlusses: Offenlegungspflicht und Fristen, Zweigniederlassungen ausländischer Gesellschaften, Erleichterungen nach Größenklassen und für Schuldtitelemittenten, Form und Inhalt der Unterlagen sowie die Prüfung durch die das Unternehmensregister führende Stelle nach §§ 325 bis 329 HGB", Examples.cases⟩

end GermanLegalLean.HGB.AccountsDisclosure
