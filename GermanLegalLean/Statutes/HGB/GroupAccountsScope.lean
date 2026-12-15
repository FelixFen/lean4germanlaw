import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.HGB.GroupAccountsScope

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)

abbrev Day := BGB.Deadlines.Date

/-! ### Quellen -/

abbrev src_292_1_1 := "hgb.292.1.1.exempt-by-third-country-parent-accounts"
abbrev src_292_1_1_1 := "hgb.292.1.1.1.accounts-prepared-on-an-accepted-basis"
abbrev src_292_1_1_1_a := "hgb.292.1.1.1.a.member-state-law-and-directive-2013-34"
abbrev src_292_1_1_1_b := "hgb.292.1.1.1.b.international-standards-of-paragraph-315e"
abbrev src_292_1_1_1_c := "hgb.292.1.1.1.c.equivalent-to-member-state-accounts"
abbrev src_292_1_1_1_d := "hgb.292.1.1.1.d.standards-of-regulation-1569-2007"
abbrev src_292_1_1_2 := "hgb.292.1.1.2.group-report-on-the-basis-of-letter-a-or-equivalent"
abbrev src_292_1_1_3 := "hgb.292.1.1.3.audited-by-an-authorised-auditor"
abbrev src_292_1_1_4 := "hgb.292.1.1.4.disclosed-in-german-or-english"
abbrev src_292_2_1 := "hgb.292.2.1.effect-only-with-the-annex-statements"
abbrev src_292_2_2 := "hgb.292.2.2.paragraph-291-blocking-grounds-apply-alike"
abbrev src_292_3_1 := "hgb.292.3.1.auditor-of-equivalent-qualification"
abbrev src_292_3_2 := "hgb.292.3.2.third-country-auditor-registered-or-recognised"
abbrev src_292_3_3 := "hgb.292.3.3.exception-for-debt-securities"
abbrev src_292_3_3_1 := "hgb.292.3.3.1.denomination-100000-euro"
abbrev src_292_3_3_2 := "hgb.292.3.3.2.denomination-50000-euro-issued-before-2011"
abbrev src_292_3_4 := "hgb.292.3.4.certificate-of-the-chamber-disclosed"
abbrev src_294_1_1 := "hgb.294.1.1.all-subsidiaries-included-unless-paragraph-296"
abbrev src_294_2_1 := "hgb.294.2.1.changes-in-composition-explained"
abbrev src_294_3_1 := "hgb.294.3.1.subsidiaries-submit-their-documents-promptly"
abbrev src_294_3_2 := "hgb.294.3.2.parent-may-demand-explanations"
abbrev src_296_1_1 := "hgb.296.1.1.subsidiary-may-be-left-out-on-a-ground-of-paragraph-1"
abbrev src_296_1_1_1 := "hgb.296.1.1.1.significant-lasting-restrictions"
abbrev src_296_1_1_2 := "hgb.296.1.1.2.information-only-at-disproportionate-cost"
abbrev src_296_1_1_3 := "hgb.296.1.1.3.shares-held-only-for-resale"
abbrev src_296_2_1 := "hgb.296.2.1.subsidiary-of-minor-importance"
abbrev src_296_2_2 := "hgb.296.2.2.several-minor-subsidiaries-included-if-together-not-minor"
abbrev src_296_3_1 := "hgb.296.3.1.waiver-explained-in-the-group-annex"
abbrev src_297_1_1 := "hgb.297.1.1.five-components-of-the-group-accounts"
abbrev src_297_1_2 := "hgb.297.1.2.segment-reporting-may-be-added"
abbrev src_297_1a_1 := "hgb.297.1a.1.parent-firm-seat-court-and-number"
abbrev src_297_1a_2 := "hgb.297.1a.2.liquidation-stated"
abbrev src_297_2_1 := "hgb.297.2.1.clear-and-orderly"
abbrev src_297_2_2 := "hgb.297.2.2.true-and-fair-view"
abbrev src_297_2_3 := "hgb.297.2.3.additional-notes-for-special-circumstances"
abbrev src_297_2_4 := "hgb.297.2.4.affirmation-by-the-board-of-a-domestic-issuer"
abbrev src_297_3_1 := "hgb.297.3.1.presented-as-a-single-enterprise"
abbrev src_297_3_2 := "hgb.297.3.2.consolidation-methods-kept"
abbrev src_297_3_3 := "hgb.297.3.3.departure-allowed-in-exceptional-cases"
abbrev src_297_3_4 := "hgb.297.3.4.departure-stated-and-reasoned"
abbrev src_297_3_5 := "hgb.297.3.5.departure-effect-stated"
abbrev src_298_1_1 := "hgb.298.1.1.rules-on-annual-accounts-apply-correspondingly"
abbrev src_298_2_1 := "hgb.298.2.1.annexes-may-be-combined"
abbrev src_298_2_2 := "hgb.298.2.2.combined-annexes-disclosed-together"
abbrev src_298_2_3 := "hgb.298.2.3.combined-annex-shows-group-and-parent-items"
abbrev src_299_1_1 := "hgb.299.1.1.group-date-is-the-parents-date"
abbrev src_299_2_1 := "hgb.299.2.1.subsidiary-accounts-prepared-as-of-the-group-date"
abbrev src_299_2_2 := "hgb.299.2.2.interim-accounts-if-more-than-three-months-earlier"
abbrev src_299_3_1 := "hgb.299.3.1.events-between-the-dates-taken-into-account-or-stated"
abbrev src_300_1_1 := "hgb.300.1.1.parent-and-subsidiary-accounts-combined"
abbrev src_300_1_2 := "hgb.300.1.2.shares-replaced-by-the-subsidiaries-items"
abbrev src_300_2_1 := "hgb.300.2.1.items-taken-over-in-full-unless-banned-or-optional"
abbrev src_300_2_2 := "hgb.300.2.2.recognition-options-exercised-independently"
abbrev src_300_2_3 := "hgb.300.2.3.sector-specific-recognition-kept-with-a-note"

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

/-- Letzter Tag, der `n` Monate vor dem Ablauf des am Stichtag endenden Geschäftsjahrs liegt. -/
def monthsBefore (stichtag : Day) (n : Nat) : Day := ((stichtag.addDays 1).subMonthsClip (.ofNat n)).subDays 1

inductive Lang where
  | de | en | other
  deriving BEq, DecidableEq

inductive Form where
  | ag | kgaa | gmbh | other
  deriving BEq, DecidableEq

/-! ### § 292: befreiender Konzernabschluss eines Mutterunternehmens in einem Drittstaat -/

/-- Grundlage, nach der der befreiende Konzernabschluss aufgestellt ist (Absatz 1 Nummer 1 Buchstaben a bis d). -/
inductive Standard where
  | memberStateLaw | ifrs | equivalent | regulation1569
  deriving BEq, DecidableEq

structure Exempt extends Ctx where
  stichtag : Day := date("2025-12-31")
  /-- Das Mutterunternehmen ist zugleich Tochterunternehmen eines Mutterunternehmens mit Sitz in einem Staat außerhalb der Union und des EWR. -/
  thirdCountryParent : Evidence := .unknown
  /-- Das zu befreiende Mutterunternehmen ist in den befreienden Konzernabschluss einbezogen (§ 291 Absatz 2 Nummer 1). -/
  includedInExempting : Evidence := .unknown
  standard : Option Standard := none
  reportOnMemberStateLaw : Evidence := .unknown
  reportEquivalent : Evidence := .unknown
  auditedByAuthorised : Evidence := .unknown
  /-- Konzernabschluss, Konzernlagebericht und Bestätigungsvermerk sind nach den maßgeblichen Vorschriften offengelegt. -/
  disclosed : Evidence := .unknown
  language : Option Lang := none
  annexName : Bool := false
  annexHint : Bool := false
  annexMethods : Bool := false
  annexStandard : Bool := false
  annexState : Bool := false
  marketUsed : Evidence := .unknown
  form : Form := .other
  /-- Anteil der Gesellschafter, die die Aufstellung beantragt haben, in vom Hundert. -/
  requestPercent : Nat := 0
  requestedOn : Option Day := none
  /-- Der Prüfer ist in Übereinstimmung mit der Richtlinie 2006/43/EG zugelassen. -/
  directiveAuditor : Evidence := .unknown
  equivalentQualification : Evidence := .unknown
  auditedPerThirdSection : Evidence := .unknown
  /-- Wertpapiere des Unternehmens sind an einer inländischen Börse zum Handel am regulierten Markt zugelassen. -/
  thirdCountryListed : Evidence := .unknown
  chamberRegistered : Evidence := .unknown
  equivalenceRecognised : Evidence := .unknown
  onlyDebt : Evidence := .unknown
  /-- Mindeststückelung in Euro oder entsprechendem Betrag anderer Währung. -/
  denomination : Option Nat := none
  issuedOn : Option Day := none
  certificateDisclosed : Evidence := .unknown

def Exempt.std (a : Exempt) (s : Standard) : Bool := a.standard == some s

def Exempt.rule_292_1_1_1_a (a : Exempt) : Guard := .all [
  a.base src_292_1_1_1_a,
  .check "Der befreiende Konzernabschluss ist nach dem Recht eines Mitgliedstaats der Union oder eines EWR-Vertragsstaats im Einklang mit der Richtlinie 2013/34/EU aufgestellt" (a.std .memberStateLaw)]

def Exempt.rule_292_1_1_1_b (a : Exempt) : Guard := .all [
  a.base src_292_1_1_1_b,
  .check "Der befreiende Konzernabschluss ist im Einklang mit den in § 315e Absatz 1 bezeichneten Rechnungslegungsstandards aufgestellt" (a.std .ifrs)]

def Exempt.rule_292_1_1_1_c (a : Exempt) : Guard := .all [
  a.base src_292_1_1_1_c,
  .check "Der befreiende Konzernabschluss ist einem nach Buchstabe a aufgestellten Konzernabschluss gleichwertig" (a.std .equivalent)]

def Exempt.rule_292_1_1_1_d (a : Exempt) : Guard := .all [
  a.base src_292_1_1_1_d,
  .check "Der befreiende Konzernabschluss entspricht den nach der Verordnung (EG) Nr. 1569/2007 festgelegten internationalen Standards" (a.std .regulation1569)]

def Exempt.rule_292_1_1_1 (a : Exempt) : Guard := .all [
  a.base src_292_1_1_1,
  .any [a.rule_292_1_1_1_a, a.rule_292_1_1_1_b, a.rule_292_1_1_1_c, a.rule_292_1_1_1_d]]

def Exempt.rule_292_1_1_2 (a : Exempt) : Guard := .all [
  a.base src_292_1_1_2,
  .any [.fact "Der befreiende Konzernlagebericht ist nach den Vorgaben der Nummer 1 Buchstabe a aufgestellt" a.reportOnMemberStateLaw [src_292_1_1_2],
        .fact "Der befreiende Konzernlagebericht ist einem nach diesen Vorgaben aufgestellten Konzernlagebericht gleichwertig" a.reportEquivalent [src_292_1_1_2]]]

def Exempt.rule_292_1_1_3 (a : Exempt) : Guard := .all [
  a.base src_292_1_1_3,
  .fact "Der befreiende Konzernabschluss ist von einem nach dem Recht des Aufstellers zur Prüfung zugelassenen Abschlussprüfer oder einer solchen Prüfungsgesellschaft geprüft" a.auditedByAuthorised [src_292_1_1_3]]

def Exempt.rule_292_1_1_4 (a : Exempt) : Guard := .all [
  a.base src_292_1_1_4,
  .fact "Befreiender Konzernabschluss, Konzernlagebericht und Bestätigungsvermerk sind nach den maßgeblichen Vorschriften offengelegt" a.disclosed [src_292_1_1_4],
  .check "Die Offenlegung erfolgt in deutscher oder englischer Sprache" (a.language == some .de || a.language == some .en)]

def Exempt.rule_292_1_1 (a : Exempt) : Guard := .all [
  a.base src_292_1_1,
  .fact "Das Mutterunternehmen ist zugleich Tochterunternehmen eines Mutterunternehmens mit Sitz in einem Drittstaat" a.thirdCountryParent [src_292_1_1],
  .fact "Das zu befreiende Mutterunternehmen ist in den befreienden Konzernabschluss einbezogen" a.includedInExempting [src_292_1_1],
  a.rule_292_1_1_1, a.rule_292_1_1_2, a.rule_292_1_1_3, a.rule_292_1_1_4]

def Exempt.rule_292_2_1 (a : Exempt) : Guard := .all [
  a.base src_292_2_1,
  .check "Der Anhang nennt Name und Sitz des Mutterunternehmens" a.annexName,
  .check "Der Anhang weist auf die Befreiung hin" a.annexHint,
  .check "Der Anhang erläutert die vom deutschen Recht abweichend angewandten Methoden" a.annexMethods,
  .check "Der Anhang gibt an, nach welcher der Vorgaben des Absatzes 1 Nummer 1 aufgestellt wurde" a.annexStandard,
  .check "Beim Recht eines Staates ist angegeben, nach dem Recht welchen Staates aufgestellt wurde" (!(a.std .memberStateLaw || a.std .equivalent) || a.annexState)]

def Exempt.minorityShare (a : Exempt) : Bool :=
  match a.form with
  | .ag | .kgaa => 10 ≤ a.requestPercent
  | .gmbh => 20 ≤ a.requestPercent
  | .other => false

def Exempt.requestInTime (a : Exempt) : Bool :=
  match a.requestedOn with
  | some d => notAfter d (monthsBefore a.stichtag 6)
  | none => false

def Exempt.minority (a : Exempt) : Guard := .all [
  .check "Die antragstellenden Gesellschafter halten mindestens den nach der Rechtsform maßgeblichen Anteil" a.minorityShare,
  .check "Der Antrag ist spätestens sechs Monate vor Ablauf des Konzerngeschäftsjahrs gestellt" a.requestInTime]

def Exempt.rule_292_2_2 (a : Exempt) : Guard := .all [
  a.base src_292_2_2,
  .neg (.fact "Das zu befreiende Mutterunternehmen nimmt durch ausgegebene Wertpapiere einen organisierten Markt in Anspruch" a.marketUsed [src_292_2_2]),
  .neg a.minority]

def Exempt.rule_292_3_1 (a : Exempt) : Guard := .all [
  a.base src_292_3_1,
  .any [.fact "Der Abschlussprüfer ist in Übereinstimmung mit der Richtlinie 2006/43/EG zugelassen" a.directiveAuditor [src_292_3_1],
        .all [.fact "Der Abschlussprüfer hat eine gleichwertige Befähigung" a.equivalentQualification [src_292_3_1],
              .fact "Der Konzernabschluss ist in einer den Anforderungen des Dritten Unterabschnitts entsprechenden Weise geprüft" a.auditedPerThirdSection [src_292_3_1]]]]

def Exempt.rule_292_3_3_1 (a : Exempt) : Guard := .all [
  a.base src_292_3_3_1,
  .fact "Zum Handel am regulierten Markt sind ausschließlich Schuldtitel zugelassen" a.onlyDebt [src_292_3_3_1],
  .check "Die Mindeststückelung beträgt mindestens 100 000 Euro" (a.denomination.any (100000 ≤ ·))]

def Exempt.issuedBefore2011 (a : Exempt) : Bool :=
  match a.issuedOn with
  | some d => compare d date("2010-12-31") == .lt
  | none => false

def Exempt.rule_292_3_3_2 (a : Exempt) : Guard := .all [
  a.base src_292_3_3_2,
  .fact "Zum Handel am regulierten Markt sind ausschließlich Schuldtitel zugelassen" a.onlyDebt [src_292_3_3_2],
  .check "Die Mindeststückelung beträgt mindestens 50 000 Euro" (a.denomination.any (50000 ≤ ·)),
  .check "Die Schuldtitel sind vor dem 31. Dezember 2010 begeben" a.issuedBefore2011]

def Exempt.rule_292_3_3 (a : Exempt) : Guard := .all [
  a.base src_292_3_3, .any [a.rule_292_3_3_1, a.rule_292_3_3_2]]

def Exempt.rule_292_3_2 (a : Exempt) : Guard := .all [
  a.base src_292_3_2,
  .any [.fact "Der Abschlussprüfer ist in Übereinstimmung mit der Richtlinie 2006/43/EG zugelassen" a.directiveAuditor [src_292_3_2],
        .neg (.fact "Wertpapiere des Unternehmens sind an einer inländischen Börse zum Handel am regulierten Markt zugelassen" a.thirdCountryListed [src_292_3_2]),
        .fact "Der Abschlussprüfer ist bei der Wirtschaftsprüferkammer eingetragen" a.chamberRegistered [src_292_3_2],
        .fact "Die Gleichwertigkeit ist von der Wirtschaftsprüferkammer anerkannt" a.equivalenceRecognised [src_292_3_2],
        a.rule_292_3_3]]

def Exempt.rule_292_3_4 (a : Exempt) : Guard := .all [
  a.base src_292_3_4,
  .any [.fact "Der Abschlussprüfer ist in Übereinstimmung mit der Richtlinie 2006/43/EG zugelassen" a.directiveAuditor [src_292_3_4],
        .neg (.fact "Wertpapiere des Unternehmens sind an einer inländischen Börse zum Handel am regulierten Markt zugelassen" a.thirdCountryListed [src_292_3_4]),
        a.rule_292_3_3,
        .fact "Die Bescheinigung oder Bestätigung der Wirtschaftsprüferkammer ist mit dem Bestätigungsvermerk offengelegt" a.certificateDisclosed [src_292_3_4]]]

/-- Die Befreiung nach § 292 tritt ein: Absatz 1 erfüllt, Anhangangaben gemacht, keine Sperre und Prüferanforderungen erfüllt. -/
def Exempt.effective (a : Exempt) : Guard := .all [
  a.rule_292_1_1, a.rule_292_2_1, a.rule_292_2_2, a.rule_292_3_1, a.rule_292_3_2, a.rule_292_3_4]

/-! ### § 294: Konsolidierungskreis -/

structure Tochter where
  name : String
  included : Bool := true
  /-- Auf die Einbeziehung darf nach § 296 verzichtet werden. -/
  waiver296 : Evidence := .unknown

structure Incl extends Ctx where
  parentIncluded : Bool := true
  subs : List Tochter := []
  compositionChanged : Evidence := .unknown
  changeNotes : Bool := false
  groupDue : Evidence := .unknown
  documentsPromptly : Evidence := .unknown
  audited : Evidence := .unknown
  auditReportSubmitted : Bool := false
  interimNeeded : Evidence := .unknown
  interimSubmitted : Bool := false
  explanationNeeded : Evidence := .unknown

def Incl.rule_294_1_1 (a : Incl) : Guard := .all [
  a.base src_294_1_1,
  .check "Das Mutterunternehmen ist einbezogen" a.parentIncluded,
  .all (a.subs.map fun s => .any [
    .check s!"{s.name} ist in den Konzernabschluss einbezogen" s.included,
    .fact s!"Auf die Einbeziehung von {s.name} darf nach § 296 verzichtet werden" s.waiver296 [src_294_1_1]])]

def Incl.rule_294_2_1 (a : Incl) : Guard := .all [
  a.base src_294_2_1,
  .any [.neg (.fact "Die Zusammensetzung der einbezogenen Unternehmen hat sich im Geschäftsjahr wesentlich geändert" a.compositionChanged [src_294_2_1]),
        .check "Der Konzernabschluss enthält Angaben, die den Vergleich aufeinanderfolgender Konzernabschlüsse ermöglichen" a.changeNotes]]

def Incl.rule_294_3_1 (a : Incl) : Guard := .all [
  a.base src_294_3_1,
  .fact "Die Tochterunternehmen haben Jahresabschlüsse und Lageberichte unverzüglich eingereicht" a.documentsPromptly [src_294_3_1],
  .any [.neg (.fact "Eine Abschlussprüfung hat stattgefunden" a.audited [src_294_3_1]),
        .check "Die Prüfungsberichte sind eingereicht" a.auditReportSubmitted],
  .any [.neg (.fact "Ein Zwischenabschluss ist aufzustellen" a.interimNeeded [src_294_3_1]),
        .check "Der auf den Konzernstichtag aufgestellte Abschluss ist eingereicht" a.interimSubmitted]]

def Incl.rule_294_3_2 (a : Incl) : Guard := .all [
  a.base src_294_3_2,
  .fact "Ein Konzernabschluss, Konzernlagebericht oder gesonderter nichtfinanzieller Konzernbericht ist aufzustellen" a.groupDue [src_294_3_2],
  .fact "Die verlangten Aufklärungen und Nachweise sind für die Aufstellung erforderlich" a.explanationNeeded [src_294_3_2]]

/-! ### § 296: Verzicht auf die Einbeziehung -/

structure Waiver extends Ctx where
  restrictionSignificant : Evidence := .unknown
  restrictionLasting : Evidence := .unknown
  restrictionImpairs : Evidence := .unknown
  infoCostly : Evidence := .unknown
  resaleOnly : Evidence := .unknown
  subordinate : Evidence := .unknown
  /-- Zahl weiterer Tochterunternehmen, auf deren Einbeziehung nach Absatz 2 verzichtet werden soll. -/
  otherWaived : Nat := 0
  togetherSubordinate : Evidence := .unknown
  waived : Bool := true
  reasonStated : Bool := false

def Waiver.rule_296_1_1_1 (a : Waiver) : Guard := .all [
  a.base src_296_1_1_1,
  .fact "Die Beschränkungen sind erheblich" a.restrictionSignificant [src_296_1_1_1],
  .fact "Die Beschränkungen sind andauernd" a.restrictionLasting [src_296_1_1_1],
  .fact "Die Beschränkungen beeinträchtigen die Ausübung der Rechte in Bezug auf Vermögen oder Geschäftsführung nachhaltig" a.restrictionImpairs [src_296_1_1_1]]

def Waiver.rule_296_1_1_2 (a : Waiver) : Guard := .all [
  a.base src_296_1_1_2,
  .fact "Die erforderlichen Angaben sind nicht ohne unverhältnismäßig hohe Kosten oder unangemessene Verzögerungen zu erhalten" a.infoCostly [src_296_1_1_2]]

def Waiver.rule_296_1_1_3 (a : Waiver) : Guard := .all [
  a.base src_296_1_1_3,
  .fact "Die Anteile werden ausschließlich zum Zweck der Weiterveräußerung gehalten" a.resaleOnly [src_296_1_1_3]]

def Waiver.rule_296_1_1 (a : Waiver) : Guard := .all [
  a.base src_296_1_1, .any [a.rule_296_1_1_1, a.rule_296_1_1_2, a.rule_296_1_1_3]]

def Waiver.rule_296_2_2 (a : Waiver) : Guard := .all [
  a.base src_296_2_2,
  .fact "Das Tochterunternehmen ist für die Vermittlung eines den tatsächlichen Verhältnissen entsprechenden Bildes von untergeordneter Bedeutung" a.subordinate [src_296_2_2],
  .check "Auf die Einbeziehung mehrerer Tochterunternehmen soll verzichtet werden" (1 ≤ a.otherWaived),
  .neg (.fact "Die Tochterunternehmen sind zusammen von untergeordneter Bedeutung" a.togetherSubordinate [src_296_2_2])]

def Waiver.rule_296_2_1 (a : Waiver) : Guard := .all [
  a.base src_296_2_1,
  .fact "Das Tochterunternehmen ist für die Vermittlung eines den tatsächlichen Verhältnissen entsprechenden Bildes von untergeordneter Bedeutung" a.subordinate [src_296_2_1],
  .neg a.rule_296_2_2]

def Waiver.rule_296_3_1 (a : Waiver) : Guard := .all [
  a.base src_296_3_1,
  .any [.check "Auf die Einbeziehung wird nicht verzichtet" (!a.waived),
        .check "Der Verzicht ist im Konzernanhang begründet" a.reasonStated]]

/-! ### § 297: Inhalt des Konzernabschlusses -/

structure Cont extends Ctx where
  balanceSheet : Bool := false
  incomeStatement : Bool := false
  notes : Bool := false
  cashFlow : Bool := false
  equityStatement : Bool := false
  segmentReport : Bool := false
  firmStated : Bool := false
  seatStated : Bool := false
  courtStated : Bool := false
  numberStated : Bool := false
  liquidation : Evidence := .unknown
  liquidationStated : Bool := false
  clear : Evidence := .unknown
  trueAndFair : Evidence := .unknown
  special : Evidence := .unknown
  additionalNotes : Bool := false
  domesticIssuer : Evidence := .unknown
  capitalCompany327a : Evidence := .unknown
  affirmation : Bool := false
  singleEntity : Evidence := .unknown
  methodsChanged : Bool := false
  changeExceptional : Evidence := .unknown
  changeStated : Bool := false
  changeReasoned : Bool := false
  effectStated : Bool := false

def Cont.rule_297_1_1 (a : Cont) : Guard := .all [
  a.base src_297_1_1,
  .check "Die Konzernbilanz ist aufgestellt" a.balanceSheet,
  .check "Die Konzern-Gewinn- und Verlustrechnung ist aufgestellt" a.incomeStatement,
  .check "Der Konzernanhang ist aufgestellt" a.notes,
  .check "Die Kapitalflussrechnung ist aufgestellt" a.cashFlow,
  .check "Der Eigenkapitalspiegel ist aufgestellt" a.equityStatement]

def Cont.rule_297_1_2 (a : Cont) : Guard := .all [
  a.base src_297_1_2, .check "Der Konzernabschluss ist um eine Segmentberichterstattung erweitert" a.segmentReport]

def Cont.rule_297_1a_1 (a : Cont) : Guard := .all [
  a.base src_297_1a_1,
  .check "Die Firma des Mutterunternehmens ist angegeben" a.firmStated,
  .check "Der Sitz des Mutterunternehmens ist angegeben" a.seatStated,
  .check "Das Registergericht ist angegeben" a.courtStated,
  .check "Die Handelsregisternummer ist angegeben" a.numberStated]

def Cont.rule_297_1a_2 (a : Cont) : Guard := .all [
  a.base src_297_1a_2,
  .any [.neg (.fact "Das Mutterunternehmen befindet sich in Liquidation oder Abwicklung" a.liquidation [src_297_1a_2]),
        .check "Die Liquidation oder Abwicklung ist angegeben" a.liquidationStated]]

def Cont.rule_297_2_1 (a : Cont) : Guard := .all [
  a.base src_297_2_1, .fact "Der Konzernabschluss ist klar und übersichtlich aufgestellt" a.clear [src_297_2_1]]

def Cont.rule_297_2_2 (a : Cont) : Guard := .all [
  a.base src_297_2_2,
  .fact "Der Konzernabschluss vermittelt unter Beachtung der Grundsätze ordnungsmäßiger Buchführung ein den tatsächlichen Verhältnissen entsprechendes Bild" a.trueAndFair [src_297_2_2]]

def Cont.rule_297_2_3 (a : Cont) : Guard := .all [
  a.base src_297_2_3,
  .any [.neg (.fact "Besondere Umstände führen dazu, dass der Konzernabschluss kein den tatsächlichen Verhältnissen entsprechendes Bild vermittelt" a.special [src_297_2_3]),
        .check "Der Konzernanhang enthält zusätzliche Angaben" a.additionalNotes]]

def Cont.rule_297_2_4 (a : Cont) : Guard := .all [
  a.base src_297_2_4,
  .any [.neg (.fact "Das Mutterunternehmen begibt als Inlandsemittent Wertpapiere" a.domesticIssuer [src_297_2_4]),
        .fact "Das Mutterunternehmen ist eine Kapitalgesellschaft im Sinne des § 327a" a.capitalCompany327a [src_297_2_4],
        .check "Dem Konzernabschluss ist die schriftliche Versicherung des vertretungsberechtigten Organs beigefügt" a.affirmation]]

def Cont.rule_297_3_1 (a : Cont) : Guard := .all [
  a.base src_297_3_1,
  .fact "Die Lage der einbezogenen Unternehmen ist so dargestellt, als wären sie ein einziges Unternehmen" a.singleEntity [src_297_3_1]]

def Cont.rule_297_3_3 (a : Cont) : Guard := .all [
  a.base src_297_3_3,
  .check "Die Konsolidierungsmethoden weichen vom vorhergehenden Konzernabschluss ab" a.methodsChanged,
  .fact "Es liegt ein Ausnahmefall vor" a.changeExceptional [src_297_3_3]]

def Cont.rule_297_3_2 (a : Cont) : Guard := .all [
  a.base src_297_3_2,
  .any [.check "Die Konsolidierungsmethoden sind gegenüber dem vorhergehenden Konzernabschluss beibehalten" (!a.methodsChanged), a.rule_297_3_3]]

def Cont.rule_297_3_4 (a : Cont) : Guard := .all [
  a.base src_297_3_4,
  .any [.check "Die Konsolidierungsmethoden sind beibehalten" (!a.methodsChanged),
        .all [.check "Die Abweichung ist im Konzernanhang angegeben" a.changeStated,
              .check "Die Abweichung ist im Konzernanhang begründet" a.changeReasoned]]]

def Cont.rule_297_3_5 (a : Cont) : Guard := .all [
  a.base src_297_3_5,
  .any [.check "Die Konsolidierungsmethoden sind beibehalten" (!a.methodsChanged),
        .check "Der Einfluss der Abweichung auf die Vermögens-, Finanz- und Ertragslage ist angegeben" a.effectStated]]

/-! ### § 298: anzuwendende Vorschriften -/

structure Appl extends Ctx where
  listedRulesApplied : Evidence := .unknown
  legalFormRulesApplied : Evidence := .unknown
  bothNotes : Evidence := .unknown
  combined : Bool := false
  jointlyDisclosed : Bool := false
  attributionShown : Bool := false

def Appl.rule_298_1_1 (a : Appl) : Guard := .all [
  a.base src_298_1_1,
  .fact "Die §§ 244 bis 256a, 264c, 265, 266, 268 Absatz 1 bis 7, 270, 271, 272 Absatz 1 bis 4, 274, 275 und 277 sind entsprechend angewandt, soweit die Eigenart des Konzernabschlusses keine Abweichung bedingt" a.listedRulesApplied [src_298_1_1],
  .fact "Die für Rechtsform und Geschäftszweig der einbezogenen inländischen Unternehmen geltenden Vorschriften für große Kapitalgesellschaften sind entsprechend angewandt" a.legalFormRulesApplied [src_298_1_1]]

def Appl.rule_298_2_1 (a : Appl) : Guard := .all [
  a.base src_298_2_1,
  .fact "Es bestehen ein Konzernanhang und ein Anhang des Jahresabschlusses des Mutterunternehmens" a.bothNotes [src_298_2_1],
  .check "Beide Anhänge sind zusammengefasst" a.combined]

def Appl.rule_298_2_2 (a : Appl) : Guard := .all [
  a.base src_298_2_2,
  .any [.check "Die Anhänge sind nicht zusammengefasst" (!a.combined),
        .check "Konzernabschluss und Jahresabschluss des Mutterunternehmens sind gemeinsam offengelegt" a.jointlyDisclosed]]

def Appl.rule_298_2_3 (a : Appl) : Guard := .all [
  a.base src_298_2_3,
  .any [.check "Die Anhänge sind nicht zusammengefasst" (!a.combined),
        .check "Aus dem zusammengefassten Anhang geht hervor, welche Angaben den Konzern und welche nur das Mutterunternehmen betreffen" a.attributionShown]]

/-! ### § 299: Stichtag -/

structure Cut where
  name : String
  ends : Day
  interim : Bool := false
  events : Evidence := .unknown
  adjusted : Bool := false
  disclosed : Bool := false

def Cut.same (c : Cut) (g : Day) : Bool := compare c.ends g == .eq

/-- Der Abschlussstichtag liegt um mehr als drei Monate vor dem Stichtag des Konzernabschlusses. -/
def Cut.far (c : Cut) (g : Day) : Bool := compare c.ends (monthsBefore g 3) == .lt

structure Cutoff extends Ctx where
  parentDate : Day := date("2025-12-31")
  groupDate : Day := date("2025-12-31")
  subs : List Cut := []

def Cutoff.rule_299_1_1 (a : Cutoff) : Guard := .all [
  a.base src_299_1_1,
  .check "Der Stichtag des Konzernabschlusses ist der Stichtag des Jahresabschlusses des Mutterunternehmens" (compare a.groupDate a.parentDate == .eq)]

def Cutoff.rule_299_2_1 (a : Cutoff) : Guard := .all [
  a.base src_299_2_1,
  .check "Es sind Tochterunternehmen einbezogen" (!a.subs.isEmpty),
  .all (a.subs.map fun s => .check s!"Der Jahresabschluss von {s.name} ist auf den Stichtag des Konzernabschlusses aufgestellt" (s.same a.groupDate))]

def Cutoff.rule_299_2_2 (a : Cutoff) : Guard := .all [
  a.base src_299_2_2,
  .check "Es sind Tochterunternehmen einbezogen" (!a.subs.isEmpty),
  .all (a.subs.map fun s => .check s!"{s.name}: Der Stichtag liegt höchstens drei Monate früher oder es ist ein Zwischenabschluss aufgestellt" (!s.far a.groupDate || s.interim))]

def Cutoff.rule_299_3_1 (a : Cutoff) : Guard := .all [
  a.base src_299_3_1,
  .check "Es sind Tochterunternehmen einbezogen" (!a.subs.isEmpty),
  .all (a.subs.map fun s => .any [
    .check s!"{s.name}: Der Stichtag stimmt überein oder ein Zwischenabschluss ist einbezogen" (s.same a.groupDate || s.interim),
    .neg (.fact s!"{s.name}: Zwischen den Stichtagen sind Vorgänge von besonderer Bedeutung eingetreten" s.events [src_299_3_1]),
    .check s!"{s.name}: Die Vorgänge sind berücksichtigt oder im Konzernanhang angegeben" (s.adjusted || s.disclosed)])]

/-! ### § 300: Konsolidierungsgrundsätze -/

inductive Status where
  | duty | option | ban
  deriving BEq, DecidableEq

structure Item where
  name : String
  status : Status
  takenOver : Bool
  /-- Der Posten ist im Jahresabschluss des einbezogenen Unternehmens angesetzt. -/
  inSubAccounts : Bool := true

structure Consol extends Ctx where
  included : List String := []
  combined : List String := []
  sharesEliminated : Bool := false
  assetsTakenOver : Bool := false
  nonRecognisableExcluded : Bool := false
  items : List Item := []
  sectorBasis : Evidence := .unknown
  hintInAnnex : Bool := false

def Consol.rule_300_1_1 (a : Consol) : Guard := .all [
  a.base src_300_1_1,
  .check "Es sind Unternehmen einbezogen" (!a.included.isEmpty),
  .check "Alle einbezogenen Unternehmen sind in der Zusammenfassung enthalten" (a.included.all a.combined.contains)]

def Consol.rule_300_1_2 (a : Consol) : Guard := .all [
  a.base src_300_1_2,
  .check "Die Anteile des Mutterunternehmens sind durch die Posten der Tochterunternehmen ersetzt" a.sharesEliminated,
  .check "Vermögensgegenstände, Schulden, Rechnungsabgrenzungsposten und Sonderposten sind übernommen" a.assetsTakenOver,
  .check "Nach dem Recht des Mutterunternehmens nicht bilanzierungsfähige Posten sind ausgeschlossen" a.nonRecognisableExcluded]

def Consol.rule_300_2_1 (a : Consol) : Guard := .all [
  a.base src_300_2_1,
  .check "Es liegen Posten vor" (!a.items.isEmpty),
  .all (a.items.map fun i => .check s!"{i.name}: aufgenommen, wenn kein Verbot und kein Wahlrecht besteht; nicht aufgenommen bei Verbot"
    (match i.status with | .duty => i.takenOver | .ban => !i.takenOver | .option => true))]

def Consol.rule_300_2_2 (a : Consol) : Guard := .all [
  a.base src_300_2_2,
  .check "Mindestens ein Posten unterliegt einem Bilanzierungswahlrecht nach dem Recht des Mutterunternehmens" (a.items.any (·.status == .option))]

def Consol.rule_300_2_3 (a : Consol) : Guard := .all [
  a.base src_300_2_3,
  .fact "Ein Ansatz beruht auf den für Kreditinstitute oder Versicherungsunternehmen geltenden Vorschriften" a.sectorBasis [src_300_2_3],
  .check "Im Konzernanhang ist auf die Anwendung der Ausnahme hingewiesen" a.hintInAnnex]

/-! ### Findings -/

def Exempt.findings292 (a : Exempt) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "exempt-by-third-country-parent-accounts" [src_292_1_1] "Das Mutterunternehmen ist durch den befreienden Konzernabschluss seines Mutterunternehmens in einem Drittstaat nach Absatz 1 befreit" a.rule_292_1_1,
   b "accounts-prepared-on-an-accepted-basis" [src_292_1_1_1] "Der befreiende Konzernabschluss ist nach einer der Grundlagen der Buchstaben a bis d aufgestellt" a.rule_292_1_1_1,
   b "member-state-law-and-directive-2013-34" [src_292_1_1_1_a] "Der Konzernabschluss ist nach dem Recht eines Mitgliedstaats im Einklang mit der Richtlinie 2013/34/EU aufgestellt" a.rule_292_1_1_1_a,
   b "international-standards-of-paragraph-315e" [src_292_1_1_1_b] "Der Konzernabschluss ist im Einklang mit den in § 315e Absatz 1 bezeichneten Standards aufgestellt" a.rule_292_1_1_1_b,
   b "equivalent-to-member-state-accounts" [src_292_1_1_1_c] "Der Konzernabschluss ist einem nach Buchstabe a erstellten Konzernabschluss gleichwertig" a.rule_292_1_1_1_c,
   b "standards-of-regulation-1569-2007" [src_292_1_1_1_d] "Der Konzernabschluss entspricht den nach der Verordnung (EG) Nr. 1569/2007 festgelegten gleichwertigen Standards" a.rule_292_1_1_1_d,
   b "group-report-on-the-basis-of-letter-a-or-equivalent" [src_292_1_1_2] "Der Konzernlagebericht ist nach den Vorgaben des Buchstabens a aufgestellt oder gleichwertig" a.rule_292_1_1_2,
   b "audited-by-an-authorised-auditor" [src_292_1_1_3] "Der Konzernabschluss ist von einem nach dem Recht des Aufstellers zugelassenen Prüfer geprüft" a.rule_292_1_1_3,
   b "disclosed-in-german-or-english" [src_292_1_1_4] "Befreiender Konzernabschluss, Konzernlagebericht und Bestätigungsvermerk sind in deutscher oder englischer Sprache offengelegt" a.rule_292_1_1_4,
   b "effect-only-with-the-annex-statements" [src_292_2_1] "Der Anhang nennt Mutterunternehmen, Befreiung, abweichende Methoden und die Aufstellungsgrundlage" a.rule_292_2_1,
   b "paragraph-291-blocking-grounds-apply-alike" [src_292_2_2] "Weder ein organisierter Markt noch ein rechtzeitiger Minderheitsantrag sperrt die Befreiung" a.rule_292_2_2,
   b "auditor-of-equivalent-qualification" [src_292_3_1] "Der Prüfer ist richtlinienkonform zugelassen oder gleichwertig befähigt und der Abschluss gleichwertig geprüft" a.rule_292_3_1,
   b "third-country-auditor-registered-or-recognised" [src_292_3_2] "Ein Drittstaatenprüfer bei börsennotierter Gesellschaft ist registriert oder anerkannt, oder die Regel greift nicht" a.rule_292_3_2,
   b "exception-for-debt-securities" [src_292_3_3] "Satz 2 gilt nicht, weil ausschließlich Schuldtitel mit ausreichender Mindeststückelung zugelassen sind" a.rule_292_3_3,
   b "denomination-100000-euro" [src_292_3_3_1] "Die Schuldtitel haben eine Mindeststückelung von 100 000 Euro" a.rule_292_3_3_1,
   b "denomination-50000-euro-issued-before-2011" [src_292_3_3_2] "Die Schuldtitel haben eine Mindeststückelung von 50 000 Euro und sind vor dem 31. Dezember 2010 begeben" a.rule_292_3_3_2,
   b "certificate-of-the-chamber-disclosed" [src_292_3_4] "Die Bescheinigung oder Bestätigung der Wirtschaftsprüferkammer ist mit dem Bestätigungsvermerk offengelegt, oder Satz 2 greift nicht" a.rule_292_3_4]

def Incl.findings294 (a : Incl) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "all-subsidiaries-included-unless-paragraph-296" [src_294_1_1] "Mutterunternehmen und alle Tochterunternehmen sind einbezogen oder nach § 296 ausgenommen" a.rule_294_1_1,
   b "changes-in-composition-explained" [src_294_2_1] "Bei wesentlicher Änderung des Konsolidierungskreises sind Vergleichsangaben aufgenommen" a.rule_294_2_1,
   b "subsidiaries-submit-their-documents-promptly" [src_294_3_1] "Die Tochterunternehmen haben ihre Abschlüsse, Berichte und gegebenenfalls Zwischenabschlüsse unverzüglich eingereicht" a.rule_294_3_1,
   b "parent-may-demand-explanations" [src_294_3_2] "Das Mutterunternehmen darf Aufklärungen und Nachweise verlangen, soweit die Aufstellung sie erfordert" a.rule_294_3_2]

def Waiver.findings296 (a : Waiver) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "subsidiary-may-be-left-out-on-a-ground-of-paragraph-1" [src_296_1_1] "Auf die Einbeziehung darf verzichtet werden, weil ein Grund des Absatzes 1 vorliegt" a.rule_296_1_1,
   b "significant-lasting-restrictions" [src_296_1_1_1] "Erhebliche und andauernde Beschränkungen beeinträchtigen die Rechte des Mutterunternehmens nachhaltig" a.rule_296_1_1_1,
   b "information-only-at-disproportionate-cost" [src_296_1_1_2] "Die erforderlichen Angaben sind nur mit unverhältnismäßig hohen Kosten oder unangemessenen Verzögerungen zu erhalten" a.rule_296_1_1_2,
   b "shares-held-only-for-resale" [src_296_1_1_3] "Die Anteile werden ausschließlich zur Weiterveräußerung gehalten" a.rule_296_1_1_3,
   b "subsidiary-of-minor-importance" [src_296_2_1] "Auf die Einbeziehung darf verzichtet werden, weil das Tochterunternehmen von untergeordneter Bedeutung ist" a.rule_296_2_1,
   b "several-minor-subsidiaries-included-if-together-not-minor" [src_296_2_2] "Mehrere Tochterunternehmen von untergeordneter Bedeutung sind einzubeziehen, wenn sie zusammen nicht von untergeordneter Bedeutung sind" a.rule_296_2_2,
   b "waiver-explained-in-the-group-annex" [src_296_3_1] "Der Verzicht ist im Konzernanhang begründet, oder es wird nicht verzichtet" a.rule_296_3_1]

def Cont.findings297 (a : Cont) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "five-components-of-the-group-accounts" [src_297_1_1] "Der Konzernabschluss enthält alle fünf Bestandteile" a.rule_297_1_1,
   b "segment-reporting-may-be-added" [src_297_1_2] "Der Konzernabschluss ist um eine Segmentberichterstattung erweitert" a.rule_297_1_2,
   b "parent-firm-seat-court-and-number" [src_297_1a_1] "Firma, Sitz, Registergericht und Registernummer des Mutterunternehmens sind angegeben" a.rule_297_1a_1,
   b "liquidation-stated" [src_297_1a_2] "Eine Liquidation oder Abwicklung ist angegeben, oder sie besteht nicht" a.rule_297_1a_2,
   b "clear-and-orderly" [src_297_2_1] "Der Konzernabschluss ist klar und übersichtlich" a.rule_297_2_1,
   b "true-and-fair-view" [src_297_2_2] "Der Konzernabschluss vermittelt unter Beachtung der Grundsätze ordnungsmäßiger Buchführung ein den tatsächlichen Verhältnissen entsprechendes Bild" a.rule_297_2_2,
   b "additional-notes-for-special-circumstances" [src_297_2_3] "Bei besonderen Umständen sind zusätzliche Angaben im Konzernanhang gemacht, oder sie liegen nicht vor" a.rule_297_2_3,
   b "affirmation-by-the-board-of-a-domestic-issuer" [src_297_2_4] "Das Organ eines Inlandsemittenten hat die schriftliche Versicherung beigefügt, oder die Pflicht besteht nicht" a.rule_297_2_4,
   b "presented-as-a-single-enterprise" [src_297_3_1] "Die Lage ist so dargestellt, als wären die einbezogenen Unternehmen ein einziges Unternehmen" a.rule_297_3_1,
   b "consolidation-methods-kept" [src_297_3_2] "Die Konsolidierungsmethoden sind beibehalten oder die Abweichung ist zulässig" a.rule_297_3_2,
   b "departure-allowed-in-exceptional-cases" [src_297_3_3] "Die Abweichung von den bisherigen Methoden ist in einem Ausnahmefall zulässig" a.rule_297_3_3,
   b "departure-stated-and-reasoned" [src_297_3_4] "Eine Abweichung ist im Konzernanhang angegeben und begründet, oder es gibt keine" a.rule_297_3_4,
   b "departure-effect-stated" [src_297_3_5] "Der Einfluss einer Abweichung ist angegeben, oder es gibt keine" a.rule_297_3_5]

def Appl.findings298 (a : Appl) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "rules-on-annual-accounts-apply-correspondingly" [src_298_1_1] "Die genannten Vorschriften über den Jahresabschluss und die Vorschriften für große Kapitalgesellschaften sind entsprechend angewandt" a.rule_298_1_1,
   b "annexes-may-be-combined" [src_298_2_1] "Konzernanhang und Anhang des Mutterunternehmens sind zusammengefasst" a.rule_298_2_1,
   b "combined-annexes-disclosed-together" [src_298_2_2] "Bei zusammengefasstem Anhang sind Konzernabschluss und Jahresabschluss gemeinsam offengelegt" a.rule_298_2_2,
   b "combined-annex-shows-group-and-parent-items" [src_298_2_3] "Im zusammengefassten Anhang ist erkennbar, welche Angaben den Konzern und welche nur das Mutterunternehmen betreffen" a.rule_298_2_3]

def Cutoff.findings299 (a : Cutoff) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "group-date-is-the-parents-date" [src_299_1_1] "Der Stichtag des Konzernabschlusses ist der des Jahresabschlusses des Mutterunternehmens" a.rule_299_1_1,
   b "subsidiary-accounts-prepared-as-of-the-group-date" [src_299_2_1] "Alle einbezogenen Jahresabschlüsse sind auf den Stichtag des Konzernabschlusses aufgestellt" a.rule_299_2_1,
   b "interim-accounts-if-more-than-three-months-earlier" [src_299_2_2] "Wo der Stichtag mehr als drei Monate früher liegt, ist ein Zwischenabschluss aufgestellt" a.rule_299_2_2,
   b "events-between-the-dates-taken-into-account-or-stated" [src_299_3_1] "Vorgänge von besonderer Bedeutung zwischen den Stichtagen sind berücksichtigt oder im Konzernanhang angegeben" a.rule_299_3_1]

def Consol.findings300 (a : Consol) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "parent-and-subsidiary-accounts-combined" [src_300_1_1] "Der Jahresabschluss des Mutterunternehmens ist mit denen aller einbezogenen Tochterunternehmen zusammengefasst" a.rule_300_1_1,
   b "shares-replaced-by-the-subsidiaries-items" [src_300_1_2] "Die Anteile sind durch die nach dem Recht des Mutterunternehmens bilanzierungsfähigen Posten der Tochterunternehmen ersetzt" a.rule_300_1_2,
   b "items-taken-over-in-full-unless-banned-or-optional" [src_300_2_1] "Jeder Posten ist aufgenommen, soweit kein Bilanzierungsverbot und kein Wahlrecht besteht, und nicht aufgenommen, soweit ein Verbot besteht" a.rule_300_2_1,
   b "recognition-options-exercised-independently" [src_300_2_2] "Ein Bilanzierungswahlrecht darf im Konzernabschluss unabhängig von seiner Ausübung in den Einzelabschlüssen ausgeübt werden" a.rule_300_2_2,
   b "sector-specific-recognition-kept-with-a-note" [src_300_2_3] "Branchenbedingte Ansätze sind beibehalten und im Konzernanhang angegeben" a.rule_300_2_3]


namespace Examples

def evaluation : Moment := ⟨date("2026-12-15"), 0⟩

def ctx : Ctx :=
  { name := "Konzernabschluss 2025", atTime := evaluation, pinnedVersionApplies := .yes }

/-- Befreiender Konzernabschluss eines Drittstaaten-Mutterunternehmens: alle Voraussetzungen erfüllt, Prüfer richtlinienkonform. -/
def ex : Exempt :=
  { ctx with
    stichtag := date("2025-12-31"), thirdCountryParent := .yes, includedInExempting := .yes, standard := some .memberStateLaw,
    reportOnMemberStateLaw := .yes, reportEquivalent := .no, auditedByAuthorised := .yes, disclosed := .yes, language := some .en,
    annexName := true, annexHint := true, annexMethods := true, annexStandard := true, annexState := true,
    marketUsed := .no, form := .gmbh, requestPercent := 0, requestedOn := none,
    directiveAuditor := .yes, equivalentQualification := .no, auditedPerThirdSection := .no, thirdCountryListed := .no,
    chamberRegistered := .no, equivalenceRecognised := .no, onlyDebt := .no, certificateDisclosed := .no }

def inc : Incl :=
  { ctx with
    parentIncluded := true, subs := [{ name := "A GmbH", waiver296 := .no }, { name := "B GmbH", included := false, waiver296 := .yes }],
    compositionChanged := .no, changeNotes := false, groupDue := .yes, documentsPromptly := .yes, audited := .yes,
    auditReportSubmitted := true, interimNeeded := .no, interimSubmitted := false, explanationNeeded := .yes }

/-- Erhebliche, andauernde Beschränkungen; Verzicht erklärt und begründet. -/
def wv : Waiver :=
  { ctx with
    restrictionSignificant := .yes, restrictionLasting := .yes, restrictionImpairs := .yes, infoCostly := .no, resaleOnly := .no,
    subordinate := .no, otherWaived := 0, togetherSubordinate := .unknown, waived := true, reasonStated := true }

def ct : Cont :=
  { ctx with
    balanceSheet := true, incomeStatement := true, notes := true, cashFlow := true, equityStatement := true, segmentReport := false,
    firmStated := true, seatStated := true, courtStated := true, numberStated := true, liquidation := .no, liquidationStated := false,
    clear := .yes, trueAndFair := .yes, special := .no, additionalNotes := false, domesticIssuer := .no, capitalCompany327a := .no,
    affirmation := false, singleEntity := .yes, methodsChanged := false, changeExceptional := .no, changeStated := false,
    changeReasoned := false, effectStated := false }

def ap : Appl :=
  { ctx with
    listedRulesApplied := .yes, legalFormRulesApplied := .yes, bothNotes := .yes, combined := true, jointlyDisclosed := true, attributionShown := true }

def cutA : Cut := { name := "Tochter A", ends := date("2025-12-31"), events := .no }
def cutB : Cut := { name := "Tochter B", ends := date("2025-12-31"), events := .no }

def cu : Cutoff :=
  { ctx with parentDate := date("2025-12-31"), groupDate := date("2025-12-31"), subs := [cutA, cutB] }

def itemDuty : Item := { name := "Forderung", status := .duty, takenOver := true, inSubAccounts := false }
def itemBan : Item := { name := "Selbst geschaffene Marke", status := .ban, takenOver := false, inSubAccounts := true }
def itemOption : Item := { name := "Entwicklungskosten", status := .option, takenOver := true, inSubAccounts := false }

def cs : Consol :=
  { ctx with
    included := ["A GmbH", "B GmbH"], combined := ["Mutter AG", "A GmbH", "B GmbH"], sharesEliminated := true, assetsTakenOver := true,
    nonRecognisableExcluded := true, items := [itemDuty, itemBan, itemOption], sectorBasis := .no, hintInAnnex := false }


private def mkCase (note id description : String) (findings : List (Branch String)) (t : Option Tick) : PackageCase :=
  ⟨"hgb-group-accounts-" ++ id, description, findings, t, [], [note]⟩

def in_292_full : Exempt := ex
def case_292_full : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-full" "Der Konzernabschluss des Drittstaaten-Mutterunternehmens ist nach dem Recht eines Mitgliedstaats aufgestellt; alle Voraussetzungen liegen vor." (in_292_full.findings292) in_292_full.atTime.tick?
def in_292_ifrs_basis : Exempt := ({ ex with standard := some .ifrs, annexState := false } : Exempt)
def case_292_ifrs_basis : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-ifrs-basis" "Der Konzernabschluss ist nach den in § 315e Absatz 1 bezeichneten Standards aufgestellt." (in_292_ifrs_basis.findings292) in_292_ifrs_basis.atTime.tick?
def in_292_equivalent_basis : Exempt := ({ ex with standard := some .equivalent } : Exempt)
def case_292_equivalent_basis : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-equivalent-basis" "Der Konzernabschluss ist einem nach Buchstabe a aufgestellten gleichwertig." (in_292_equivalent_basis.findings292) in_292_equivalent_basis.atTime.tick?
def in_292_regulation_1569_basis : Exempt := ({ ex with standard := some .regulation1569, annexState := false } : Exempt)
def case_292_regulation_1569_basis : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-regulation-1569-basis" "Der Konzernabschluss entspricht den nach der Verordnung (EG) Nr. 1569/2007 festgelegten Standards." (in_292_regulation_1569_basis.findings292) in_292_regulation_1569_basis.atTime.tick?
def in_292_parent_in_the_union : Exempt := ({ ex with thirdCountryParent := .no } : Exempt)
def case_292_parent_in_the_union : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-parent-in-the-union" "Das übergeordnete Mutterunternehmen hat seinen Sitz in der Union." (in_292_parent_in_the_union.findings292) in_292_parent_in_the_union.atTime.tick?
def in_292_no_accepted_basis : Exempt := ({ ex with standard := none } : Exempt)
def case_292_no_accepted_basis : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-no-accepted-basis" "Der Konzernabschluss ist nach keiner der Grundlagen der Buchstaben a bis d aufgestellt." (in_292_no_accepted_basis.findings292) in_292_no_accepted_basis.atTime.tick?
def in_292_report_equivalent : Exempt := ({ ex with reportOnMemberStateLaw := .no, reportEquivalent := .yes } : Exempt)
def case_292_report_equivalent : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-report-equivalent" "Der Konzernlagebericht ist nicht nach Buchstabe a, aber einem solchen gleichwertig aufgestellt." (in_292_report_equivalent.findings292) in_292_report_equivalent.atTime.tick?
def in_292_report_not_equivalent : Exempt := ({ ex with reportOnMemberStateLaw := .no, reportEquivalent := .no } : Exempt)
def case_292_report_not_equivalent : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-report-not-equivalent" "Der Konzernlagebericht entspricht den Vorgaben nicht und ist nicht gleichwertig." (in_292_report_not_equivalent.findings292) in_292_report_not_equivalent.atTime.tick?
def in_292_not_audited : Exempt := ({ ex with auditedByAuthorised := .no } : Exempt)
def case_292_not_audited : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-not-audited" "Der Konzernabschluss ist nicht von einem zugelassenen Prüfer geprüft." (in_292_not_audited.findings292) in_292_not_audited.atTime.tick?
def in_292_disclosed_in_french : Exempt := ({ ex with language := some .other } : Exempt)
def case_292_disclosed_in_french : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-disclosed-in-french" "Die Offenlegung erfolgt weder auf Deutsch noch auf Englisch." (in_292_disclosed_in_french.findings292) in_292_disclosed_in_french.atTime.tick?
def in_292_not_disclosed : Exempt := ({ ex with disclosed := .no } : Exempt)
def case_292_not_disclosed : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-not-disclosed" "Der befreiende Konzernabschluss ist nicht offengelegt." (in_292_not_disclosed.findings292) in_292_not_disclosed.atTime.tick?
def in_292_not_included : Exempt := ({ ex with includedInExempting := .no } : Exempt)
def case_292_not_included : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-not-included" "Das zu befreiende Mutterunternehmen ist nicht in den befreienden Konzernabschluss einbezogen." (in_292_not_included.findings292) in_292_not_included.atTime.tick?
def in_292_annex_lacks_the_basis : Exempt := ({ ex with annexStandard := false } : Exempt)
def case_292_annex_lacks_the_basis : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-annex-lacks-the-basis" "Der Anhang sagt nicht, nach welcher Vorgabe der befreiende Konzernabschluss aufgestellt ist." (in_292_annex_lacks_the_basis.findings292) in_292_annex_lacks_the_basis.atTime.tick?
def in_292_annex_lacks_the_state : Exempt := ({ ex with annexState := false } : Exempt)
def case_292_annex_lacks_the_state : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-annex-lacks-the-state" "Der Anhang nennt nicht den Staat, dessen Recht der Konzernabschluss folgt." (in_292_annex_lacks_the_state.findings292) in_292_annex_lacks_the_state.atTime.tick?
def in_292_annex_lacks_the_methods : Exempt := ({ ex with annexMethods := false } : Exempt)
def case_292_annex_lacks_the_methods : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-annex-lacks-the-methods" "Der Anhang erläutert die abweichenden Methoden nicht." (in_292_annex_lacks_the_methods.findings292) in_292_annex_lacks_the_methods.atTime.tick?
def in_292_organised_market : Exempt := ({ ex with marketUsed := .yes } : Exempt)
def case_292_organised_market : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-organised-market" "Das zu befreiende Mutterunternehmen nimmt einen organisierten Markt in Anspruch." (in_292_organised_market.findings292) in_292_organised_market.atTime.tick?
def in_292_organised_market_unknown : Exempt := ({ ex with marketUsed := .unknown } : Exempt)
def case_292_organised_market_unknown : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-organised-market-unknown" "Ob ein organisierter Markt in Anspruch genommen wird, ist nicht festgestellt." (in_292_organised_market_unknown.findings292) in_292_organised_market_unknown.atTime.tick?
def in_292_minority_request_in_time : Exempt := ({ ex with form := .gmbh, requestPercent := 20, requestedOn := some date("2025-06-30") } : Exempt)
def case_292_minority_request_in_time : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-minority-request-in-time" "Gesellschafter mit 20 vom Hundert beantragen am 30. Juni die Aufstellung." (in_292_minority_request_in_time.findings292) in_292_minority_request_in_time.atTime.tick?
def in_292_minority_request_one_day_late : Exempt := ({ ex with form := .gmbh, requestPercent := 20, requestedOn := some date("2025-07-01") } : Exempt)
def case_292_minority_request_one_day_late : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-minority-request-one-day-late" "Der Antrag geht am 1. Juli ein." (in_292_minority_request_one_day_late.findings292) in_292_minority_request_one_day_late.atTime.tick?
def in_292_auditor_equivalent : Exempt := ({ ex with directiveAuditor := .no, equivalentQualification := .yes, auditedPerThirdSection := .yes, thirdCountryListed := .no } : Exempt)
def case_292_auditor_equivalent : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-auditor-equivalent" "Der Prüfer ist nicht richtlinienkonform zugelassen, aber gleichwertig befähigt, und die Prüfung ist gleichwertig." (in_292_auditor_equivalent.findings292) in_292_auditor_equivalent.atTime.tick?
def in_292_auditor_not_equivalent : Exempt := ({ ex with directiveAuditor := .no, equivalentQualification := .no } : Exempt)
def case_292_auditor_not_equivalent : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-auditor-not-equivalent" "Der Prüfer ist nicht richtlinienkonform zugelassen und nicht gleichwertig befähigt." (in_292_auditor_not_equivalent.findings292) in_292_auditor_not_equivalent.atTime.tick?
def in_292_listed_auditor_registered : Exempt := ({ ex with directiveAuditor := .no, equivalentQualification := .yes, auditedPerThirdSection := .yes, thirdCountryListed := .yes, chamberRegistered := .yes, certificateDisclosed := .yes } : Exempt)
def case_292_listed_auditor_registered : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-listed-auditor-registered" "Das Unternehmen ist börsennotiert; der Prüfer ist bei der Wirtschaftsprüferkammer eingetragen, die Bescheinigung ist offengelegt." (in_292_listed_auditor_registered.findings292) in_292_listed_auditor_registered.atTime.tick?
def in_292_listed_auditor_unregistered : Exempt := ({ ex with directiveAuditor := .no, equivalentQualification := .yes, auditedPerThirdSection := .yes, thirdCountryListed := .yes } : Exempt)
def case_292_listed_auditor_unregistered : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-listed-auditor-unregistered" "Das Unternehmen ist börsennotiert; der Prüfer ist weder eingetragen noch anerkannt." (in_292_listed_auditor_unregistered.findings292) in_292_listed_auditor_unregistered.atTime.tick?
def in_292_listed_auditor_recognised : Exempt := ({ ex with directiveAuditor := .no, equivalentQualification := .yes, auditedPerThirdSection := .yes, thirdCountryListed := .yes, equivalenceRecognised := .yes, certificateDisclosed := .yes } : Exempt)
def case_292_listed_auditor_recognised : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-listed-auditor-recognised" "Die Gleichwertigkeit des Prüfers ist anerkannt, die Bestätigung ist offengelegt." (in_292_listed_auditor_recognised.findings292) in_292_listed_auditor_recognised.atTime.tick?
def in_292_listed_auditor_registered_without_certificate : Exempt := ({ ex with directiveAuditor := .no, equivalentQualification := .yes, auditedPerThirdSection := .yes, thirdCountryListed := .yes, chamberRegistered := .yes, certificateDisclosed := .no } : Exempt)
def case_292_listed_auditor_registered_without_certificate : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-listed-auditor-registered-without-certificate" "Der Prüfer ist eingetragen, die Bescheinigung fehlt." (in_292_listed_auditor_registered_without_certificate.findings292) in_292_listed_auditor_registered_without_certificate.atTime.tick?
def in_292_debt_securities_100000 : Exempt := ({ ex with directiveAuditor := .no, equivalentQualification := .yes, auditedPerThirdSection := .yes, thirdCountryListed := .yes, onlyDebt := .yes, denomination := some 100000 } : Exempt)
def case_292_debt_securities_100000 : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-debt-securities-100000" "Ausschließlich Schuldtitel mit 100 000 Euro Mindeststückelung sind zugelassen." (in_292_debt_securities_100000.findings292) in_292_debt_securities_100000.atTime.tick?
def in_292_debt_securities_99999 : Exempt := ({ ex with directiveAuditor := .no, equivalentQualification := .yes, auditedPerThirdSection := .yes, thirdCountryListed := .yes, onlyDebt := .yes, denomination := some 99999 } : Exempt)
def case_292_debt_securities_99999 : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-debt-securities-99999" "Ausschließlich Schuldtitel mit 99 999 Euro Mindeststückelung sind zugelassen." (in_292_debt_securities_99999.findings292) in_292_debt_securities_99999.atTime.tick?
def in_292_debt_securities_50000_before_2011 : Exempt := ({ ex with directiveAuditor := .no, equivalentQualification := .yes, auditedPerThirdSection := .yes, thirdCountryListed := .yes, onlyDebt := .yes, denomination := some 50000, issuedOn := some date("2010-12-30") } : Exempt)
def case_292_debt_securities_50000_before_2011 : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-debt-securities-50000-before-2011" "Schuldtitel mit 50 000 Euro Mindeststückelung sind am 30. Dezember 2010 begeben." (in_292_debt_securities_50000_before_2011.findings292) in_292_debt_securities_50000_before_2011.atTime.tick?
def in_292_debt_securities_50000_on_31_december_2010 : Exempt := ({ ex with directiveAuditor := .no, equivalentQualification := .yes, auditedPerThirdSection := .yes, thirdCountryListed := .yes, onlyDebt := .yes, denomination := some 50000, issuedOn := some date("2010-12-31") } : Exempt)
def case_292_debt_securities_50000_on_31_december_2010 : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-debt-securities-50000-on-31-december-2010" "Schuldtitel mit 50 000 Euro Mindeststückelung sind am 31. Dezember 2010 begeben." (in_292_debt_securities_50000_on_31_december_2010.findings292) in_292_debt_securities_50000_on_31_december_2010.atTime.tick?
def in_292_debt_securities_with_other_securities : Exempt := ({ ex with directiveAuditor := .no, equivalentQualification := .yes, auditedPerThirdSection := .yes, thirdCountryListed := .yes, onlyDebt := .no, denomination := some 100000 } : Exempt)
def case_292_debt_securities_with_other_securities : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-debt-securities-with-other-securities" "Neben Schuldtiteln mit 100 000 Euro sind andere Wertpapiere zugelassen." (in_292_debt_securities_with_other_securities.findings292) in_292_debt_securities_with_other_securities.atTime.tick?
def in_292_other_version : Exempt := ({ ex with pinnedVersionApplies := .no } : Exempt)
def case_292_other_version : PackageCase := mkCase "Geprüft ist die Befreiung durch den Konzernabschluss eines Mutterunternehmens in einem Drittstaat nach § 292; Sitz, Einbeziehung, Grundlage, Prüfung und Offenlegung sind Belege oder Eingaben, Mindeststückelung, Ausgabetag und Antragsfrist werden gerechnet." "292-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_292_other_version.findings292) in_292_other_version.atTime.tick?

def in_294_full : Incl := inc
def case_294_full : PackageCase := mkCase "Geprüft sind der Konsolidierungskreis und die Pflichten der Tochterunternehmen nach § 294; Verzichtsgründe nach § 296 sind Belege." "294-full" "Eine Tochter ist einbezogen, eine nach § 296 ausgenommen; alles ist eingereicht." (in_294_full.findings294) in_294_full.atTime.tick?
def in_294_left_out_without_waiver : Incl := ({ inc with subs := [{ name := "A GmbH", waiver296 := .no }, { name := "B GmbH", included := false, waiver296 := .no }] } : Incl)
def case_294_left_out_without_waiver : PackageCase := mkCase "Geprüft sind der Konsolidierungskreis und die Pflichten der Tochterunternehmen nach § 294; Verzichtsgründe nach § 296 sind Belege." "294-left-out-without-waiver" "Ein Tochterunternehmen ist nicht einbezogen und ein Verzichtsgrund besteht nicht." (in_294_left_out_without_waiver.findings294) in_294_left_out_without_waiver.atTime.tick?
def in_294_waiver_unknown : Incl := ({ inc with subs := [{ name := "B GmbH", included := false, waiver296 := .unknown }] } : Incl)
def case_294_waiver_unknown : PackageCase := mkCase "Geprüft sind der Konsolidierungskreis und die Pflichten der Tochterunternehmen nach § 294; Verzichtsgründe nach § 296 sind Belege." "294-waiver-unknown" "Ob ein Verzichtsgrund besteht, ist nicht festgestellt." (in_294_waiver_unknown.findings294) in_294_waiver_unknown.atTime.tick?
def in_294_parent_not_included : Incl := ({ inc with parentIncluded := false } : Incl)
def case_294_parent_not_included : PackageCase := mkCase "Geprüft sind der Konsolidierungskreis und die Pflichten der Tochterunternehmen nach § 294; Verzichtsgründe nach § 296 sind Belege." "294-parent-not-included" "Das Mutterunternehmen ist nicht einbezogen." (in_294_parent_not_included.findings294) in_294_parent_not_included.atTime.tick?
def in_294_composition_changed_with_notes : Incl := ({ inc with compositionChanged := .yes, changeNotes := true } : Incl)
def case_294_composition_changed_with_notes : PackageCase := mkCase "Geprüft sind der Konsolidierungskreis und die Pflichten der Tochterunternehmen nach § 294; Verzichtsgründe nach § 296 sind Belege." "294-composition-changed-with-notes" "Der Konsolidierungskreis hat sich wesentlich geändert; Vergleichsangaben sind aufgenommen." (in_294_composition_changed_with_notes.findings294) in_294_composition_changed_with_notes.atTime.tick?
def in_294_composition_changed_without_notes : Incl := ({ inc with compositionChanged := .yes, changeNotes := false } : Incl)
def case_294_composition_changed_without_notes : PackageCase := mkCase "Geprüft sind der Konsolidierungskreis und die Pflichten der Tochterunternehmen nach § 294; Verzichtsgründe nach § 296 sind Belege." "294-composition-changed-without-notes" "Der Konsolidierungskreis hat sich wesentlich geändert; Vergleichsangaben fehlen." (in_294_composition_changed_without_notes.findings294) in_294_composition_changed_without_notes.atTime.tick?
def in_294_composition_unknown : Incl := ({ inc with compositionChanged := .unknown } : Incl)
def case_294_composition_unknown : PackageCase := mkCase "Geprüft sind der Konsolidierungskreis und die Pflichten der Tochterunternehmen nach § 294; Verzichtsgründe nach § 296 sind Belege." "294-composition-unknown" "Ob sich der Konsolidierungskreis wesentlich geändert hat, ist nicht festgestellt." (in_294_composition_unknown.findings294) in_294_composition_unknown.atTime.tick?
def in_294_documents_late : Incl := ({ inc with documentsPromptly := .no } : Incl)
def case_294_documents_late : PackageCase := mkCase "Geprüft sind der Konsolidierungskreis und die Pflichten der Tochterunternehmen nach § 294; Verzichtsgründe nach § 296 sind Belege." "294-documents-late" "Die Tochterunternehmen reichen ihre Unterlagen nicht unverzüglich ein." (in_294_documents_late.findings294) in_294_documents_late.atTime.tick?
def in_294_documents_unknown : Incl := ({ inc with documentsPromptly := .unknown } : Incl)
def case_294_documents_unknown : PackageCase := mkCase "Geprüft sind der Konsolidierungskreis und die Pflichten der Tochterunternehmen nach § 294; Verzichtsgründe nach § 296 sind Belege." "294-documents-unknown" "Ob die Unterlagen unverzüglich eingereicht sind, ist nicht festgestellt." (in_294_documents_unknown.findings294) in_294_documents_unknown.atTime.tick?
def in_294_audit_report_missing : Incl := ({ inc with audited := .yes, auditReportSubmitted := false } : Incl)
def case_294_audit_report_missing : PackageCase := mkCase "Geprüft sind der Konsolidierungskreis und die Pflichten der Tochterunternehmen nach § 294; Verzichtsgründe nach § 296 sind Belege." "294-audit-report-missing" "Eine Abschlussprüfung hat stattgefunden, der Prüfungsbericht fehlt." (in_294_audit_report_missing.findings294) in_294_audit_report_missing.atTime.tick?
def in_294_interim_submitted : Incl := ({ inc with interimNeeded := .yes, interimSubmitted := true } : Incl)
def case_294_interim_submitted : PackageCase := mkCase "Geprüft sind der Konsolidierungskreis und die Pflichten der Tochterunternehmen nach § 294; Verzichtsgründe nach § 296 sind Belege." "294-interim-submitted" "Ein Zwischenabschluss ist aufzustellen und eingereicht." (in_294_interim_submitted.findings294) in_294_interim_submitted.atTime.tick?
def in_294_interim_missing : Incl := ({ inc with interimNeeded := .yes, interimSubmitted := false } : Incl)
def case_294_interim_missing : PackageCase := mkCase "Geprüft sind der Konsolidierungskreis und die Pflichten der Tochterunternehmen nach § 294; Verzichtsgründe nach § 296 sind Belege." "294-interim-missing" "Ein Zwischenabschluss ist aufzustellen und nicht eingereicht." (in_294_interim_missing.findings294) in_294_interim_missing.atTime.tick?
def in_294_no_explanations_needed : Incl := ({ inc with explanationNeeded := .no } : Incl)
def case_294_no_explanations_needed : PackageCase := mkCase "Geprüft sind der Konsolidierungskreis und die Pflichten der Tochterunternehmen nach § 294; Verzichtsgründe nach § 296 sind Belege." "294-no-explanations-needed" "Die verlangten Aufklärungen sind für die Aufstellung nicht erforderlich." (in_294_no_explanations_needed.findings294) in_294_no_explanations_needed.atTime.tick?
def in_294_group_accounts_not_due : Incl := ({ inc with groupDue := .no } : Incl)
def case_294_group_accounts_not_due : PackageCase := mkCase "Geprüft sind der Konsolidierungskreis und die Pflichten der Tochterunternehmen nach § 294; Verzichtsgründe nach § 296 sind Belege." "294-group-accounts-not-due" "Es ist kein Konzernabschluss aufzustellen." (in_294_group_accounts_not_due.findings294) in_294_group_accounts_not_due.atTime.tick?
def in_294_other_version : Incl := ({ inc with pinnedVersionApplies := .no } : Incl)
def case_294_other_version : PackageCase := mkCase "Geprüft sind der Konsolidierungskreis und die Pflichten der Tochterunternehmen nach § 294; Verzichtsgründe nach § 296 sind Belege." "294-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_294_other_version.findings294) in_294_other_version.atTime.tick?

def in_296_full : Waiver := wv
def case_296_full : PackageCase := mkCase "Geprüft ist der Verzicht auf die Einbeziehung nach § 296; die Gründe sind Belege, die Zahl weiterer Verzichte ist Eingabe." "296-full" "Erhebliche und andauernde Beschränkungen beeinträchtigen die Rechte nachhaltig; der Verzicht ist begründet." (in_296_full.findings296) in_296_full.atTime.tick?
def in_296_restriction_not_lasting : Waiver := ({ wv with restrictionLasting := .no } : Waiver)
def case_296_restriction_not_lasting : PackageCase := mkCase "Geprüft ist der Verzicht auf die Einbeziehung nach § 296; die Gründe sind Belege, die Zahl weiterer Verzichte ist Eingabe." "296-restriction-not-lasting" "Die Beschränkungen sind nicht andauernd, andere Gründe bestehen nicht." (in_296_restriction_not_lasting.findings296) in_296_restriction_not_lasting.atTime.tick?
def in_296_costly_information : Waiver := ({ wv with restrictionLasting := .no, infoCostly := .yes } : Waiver)
def case_296_costly_information : PackageCase := mkCase "Geprüft ist der Verzicht auf die Einbeziehung nach § 296; die Gründe sind Belege, die Zahl weiterer Verzichte ist Eingabe." "296-costly-information" "Die Angaben sind nur mit unverhältnismäßig hohen Kosten zu erhalten." (in_296_costly_information.findings296) in_296_costly_information.atTime.tick?
def in_296_held_for_resale : Waiver := ({ wv with restrictionImpairs := .no, resaleOnly := .yes } : Waiver)
def case_296_held_for_resale : PackageCase := mkCase "Geprüft ist der Verzicht auf die Einbeziehung nach § 296; die Gründe sind Belege, die Zahl weiterer Verzichte ist Eingabe." "296-held-for-resale" "Die Anteile werden ausschließlich zur Weiterveräußerung gehalten." (in_296_held_for_resale.findings296) in_296_held_for_resale.atTime.tick?
def in_296_grounds_unknown : Waiver := ({ wv with restrictionSignificant := .unknown, restrictionLasting := .unknown, restrictionImpairs := .unknown, infoCostly := .unknown, resaleOnly := .unknown } : Waiver)
def case_296_grounds_unknown : PackageCase := mkCase "Geprüft ist der Verzicht auf die Einbeziehung nach § 296; die Gründe sind Belege, die Zahl weiterer Verzichte ist Eingabe." "296-grounds-unknown" "Ob ein Verzichtsgrund besteht, ist nicht festgestellt." (in_296_grounds_unknown.findings296) in_296_grounds_unknown.atTime.tick?
def in_296_minor_importance : Waiver := ({ wv with restrictionSignificant := .no, restrictionLasting := .no, restrictionImpairs := .no, subordinate := .yes } : Waiver)
def case_296_minor_importance : PackageCase := mkCase "Geprüft ist der Verzicht auf die Einbeziehung nach § 296; die Gründe sind Belege, die Zahl weiterer Verzichte ist Eingabe." "296-minor-importance" "Das Tochterunternehmen ist von untergeordneter Bedeutung; weitere Verzichte gibt es nicht." (in_296_minor_importance.findings296) in_296_minor_importance.atTime.tick?
def in_296_several_minor_not_together_minor : Waiver := ({ wv with subordinate := .yes, otherWaived := 1, togetherSubordinate := .no } : Waiver)
def case_296_several_minor_not_together_minor : PackageCase := mkCase "Geprüft ist der Verzicht auf die Einbeziehung nach § 296; die Gründe sind Belege, die Zahl weiterer Verzichte ist Eingabe." "296-several-minor-not-together-minor" "Mehrere Tochterunternehmen sind einzeln, zusammen aber nicht von untergeordneter Bedeutung." (in_296_several_minor_not_together_minor.findings296) in_296_several_minor_not_together_minor.atTime.tick?
def in_296_several_minor_together_minor : Waiver := ({ wv with subordinate := .yes, otherWaived := 1, togetherSubordinate := .yes } : Waiver)
def case_296_several_minor_together_minor : PackageCase := mkCase "Geprüft ist der Verzicht auf die Einbeziehung nach § 296; die Gründe sind Belege, die Zahl weiterer Verzichte ist Eingabe." "296-several-minor-together-minor" "Mehrere Tochterunternehmen sind auch zusammen von untergeordneter Bedeutung." (in_296_several_minor_together_minor.findings296) in_296_several_minor_together_minor.atTime.tick?
def in_296_several_minor_together_unknown : Waiver := ({ wv with subordinate := .yes, otherWaived := 1, togetherSubordinate := .unknown } : Waiver)
def case_296_several_minor_together_unknown : PackageCase := mkCase "Geprüft ist der Verzicht auf die Einbeziehung nach § 296; die Gründe sind Belege, die Zahl weiterer Verzichte ist Eingabe." "296-several-minor-together-unknown" "Ob mehrere Tochterunternehmen zusammen von untergeordneter Bedeutung sind, ist nicht festgestellt." (in_296_several_minor_together_unknown.findings296) in_296_several_minor_together_unknown.atTime.tick?
def in_296_reason_missing : Waiver := ({ wv with reasonStated := false } : Waiver)
def case_296_reason_missing : PackageCase := mkCase "Geprüft ist der Verzicht auf die Einbeziehung nach § 296; die Gründe sind Belege, die Zahl weiterer Verzichte ist Eingabe." "296-reason-missing" "Der Konzernanhang begründet den Verzicht nicht." (in_296_reason_missing.findings296) in_296_reason_missing.atTime.tick?
def in_296_no_waiver : Waiver := ({ wv with waived := false, reasonStated := false } : Waiver)
def case_296_no_waiver : PackageCase := mkCase "Geprüft ist der Verzicht auf die Einbeziehung nach § 296; die Gründe sind Belege, die Zahl weiterer Verzichte ist Eingabe." "296-no-waiver" "Auf die Einbeziehung wird nicht verzichtet." (in_296_no_waiver.findings296) in_296_no_waiver.atTime.tick?
def in_296_other_version : Waiver := ({ wv with pinnedVersionApplies := .no } : Waiver)
def case_296_other_version : PackageCase := mkCase "Geprüft ist der Verzicht auf die Einbeziehung nach § 296; die Gründe sind Belege, die Zahl weiterer Verzichte ist Eingabe." "296-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_296_other_version.findings296) in_296_other_version.atTime.tick?

def in_297_full : Cont := ct
def case_297_full : PackageCase := mkCase "Geprüft sind Inhalt, Form und Grundsätze des Konzernabschlusses nach § 297; das Vorhandensein der Bestandteile und Angaben ist Eingabe, Klarheit, Ausnahmefall und Inlandsemittent sind Belege." "297-full" "Alle fünf Bestandteile, Angaben zum Mutterunternehmen und ein klares, richtiges Bild; Methoden beibehalten." (in_297_full.findings297) in_297_full.atTime.tick?
def in_297_cash_flow_missing : Cont := ({ ct with cashFlow := false } : Cont)
def case_297_cash_flow_missing : PackageCase := mkCase "Geprüft sind Inhalt, Form und Grundsätze des Konzernabschlusses nach § 297; das Vorhandensein der Bestandteile und Angaben ist Eingabe, Klarheit, Ausnahmefall und Inlandsemittent sind Belege." "297-cash-flow-missing" "Die Kapitalflussrechnung fehlt." (in_297_cash_flow_missing.findings297) in_297_cash_flow_missing.atTime.tick?
def in_297_equity_statement_missing : Cont := ({ ct with equityStatement := false } : Cont)
def case_297_equity_statement_missing : PackageCase := mkCase "Geprüft sind Inhalt, Form und Grundsätze des Konzernabschlusses nach § 297; das Vorhandensein der Bestandteile und Angaben ist Eingabe, Klarheit, Ausnahmefall und Inlandsemittent sind Belege." "297-equity-statement-missing" "Der Eigenkapitalspiegel fehlt." (in_297_equity_statement_missing.findings297) in_297_equity_statement_missing.atTime.tick?
def in_297_segment_reporting_added : Cont := ({ ct with segmentReport := true } : Cont)
def case_297_segment_reporting_added : PackageCase := mkCase "Geprüft sind Inhalt, Form und Grundsätze des Konzernabschlusses nach § 297; das Vorhandensein der Bestandteile und Angaben ist Eingabe, Klarheit, Ausnahmefall und Inlandsemittent sind Belege." "297-segment-reporting-added" "Der Konzernabschluss ist um eine Segmentberichterstattung erweitert." (in_297_segment_reporting_added.findings297) in_297_segment_reporting_added.atTime.tick?
def in_297_register_number_missing : Cont := ({ ct with numberStated := false } : Cont)
def case_297_register_number_missing : PackageCase := mkCase "Geprüft sind Inhalt, Form und Grundsätze des Konzernabschlusses nach § 297; das Vorhandensein der Bestandteile und Angaben ist Eingabe, Klarheit, Ausnahmefall und Inlandsemittent sind Belege." "297-register-number-missing" "Die Handelsregisternummer des Mutterunternehmens fehlt." (in_297_register_number_missing.findings297) in_297_register_number_missing.atTime.tick?
def in_297_liquidation_stated : Cont := ({ ct with liquidation := .yes, liquidationStated := true } : Cont)
def case_297_liquidation_stated : PackageCase := mkCase "Geprüft sind Inhalt, Form und Grundsätze des Konzernabschlusses nach § 297; das Vorhandensein der Bestandteile und Angaben ist Eingabe, Klarheit, Ausnahmefall und Inlandsemittent sind Belege." "297-liquidation-stated" "Das Mutterunternehmen ist in Liquidation; die Tatsache ist angegeben." (in_297_liquidation_stated.findings297) in_297_liquidation_stated.atTime.tick?
def in_297_liquidation_not_stated : Cont := ({ ct with liquidation := .yes, liquidationStated := false } : Cont)
def case_297_liquidation_not_stated : PackageCase := mkCase "Geprüft sind Inhalt, Form und Grundsätze des Konzernabschlusses nach § 297; das Vorhandensein der Bestandteile und Angaben ist Eingabe, Klarheit, Ausnahmefall und Inlandsemittent sind Belege." "297-liquidation-not-stated" "Das Mutterunternehmen ist in Liquidation; die Tatsache fehlt." (in_297_liquidation_not_stated.findings297) in_297_liquidation_not_stated.atTime.tick?
def in_297_liquidation_unknown : Cont := ({ ct with liquidation := .unknown } : Cont)
def case_297_liquidation_unknown : PackageCase := mkCase "Geprüft sind Inhalt, Form und Grundsätze des Konzernabschlusses nach § 297; das Vorhandensein der Bestandteile und Angaben ist Eingabe, Klarheit, Ausnahmefall und Inlandsemittent sind Belege." "297-liquidation-unknown" "Ob das Mutterunternehmen in Liquidation ist, ist nicht festgestellt." (in_297_liquidation_unknown.findings297) in_297_liquidation_unknown.atTime.tick?
def in_297_not_clear : Cont := ({ ct with clear := .no } : Cont)
def case_297_not_clear : PackageCase := mkCase "Geprüft sind Inhalt, Form und Grundsätze des Konzernabschlusses nach § 297; das Vorhandensein der Bestandteile und Angaben ist Eingabe, Klarheit, Ausnahmefall und Inlandsemittent sind Belege." "297-not-clear" "Der Konzernabschluss ist nicht klar und übersichtlich." (in_297_not_clear.findings297) in_297_not_clear.atTime.tick?
def in_297_clarity_unknown : Cont := ({ ct with clear := .unknown } : Cont)
def case_297_clarity_unknown : PackageCase := mkCase "Geprüft sind Inhalt, Form und Grundsätze des Konzernabschlusses nach § 297; das Vorhandensein der Bestandteile und Angaben ist Eingabe, Klarheit, Ausnahmefall und Inlandsemittent sind Belege." "297-clarity-unknown" "Ob der Konzernabschluss klar und übersichtlich ist, ist nicht festgestellt." (in_297_clarity_unknown.findings297) in_297_clarity_unknown.atTime.tick?
def in_297_no_true_and_fair_view : Cont := ({ ct with trueAndFair := .no } : Cont)
def case_297_no_true_and_fair_view : PackageCase := mkCase "Geprüft sind Inhalt, Form und Grundsätze des Konzernabschlusses nach § 297; das Vorhandensein der Bestandteile und Angaben ist Eingabe, Klarheit, Ausnahmefall und Inlandsemittent sind Belege." "297-no-true-and-fair-view" "Der Konzernabschluss vermittelt kein den tatsächlichen Verhältnissen entsprechendes Bild." (in_297_no_true_and_fair_view.findings297) in_297_no_true_and_fair_view.atTime.tick?
def in_297_special_circumstances_explained : Cont := ({ ct with special := .yes, additionalNotes := true } : Cont)
def case_297_special_circumstances_explained : PackageCase := mkCase "Geprüft sind Inhalt, Form und Grundsätze des Konzernabschlusses nach § 297; das Vorhandensein der Bestandteile und Angaben ist Eingabe, Klarheit, Ausnahmefall und Inlandsemittent sind Belege." "297-special-circumstances-explained" "Besondere Umstände verhindern das Bild; der Konzernanhang enthält zusätzliche Angaben." (in_297_special_circumstances_explained.findings297) in_297_special_circumstances_explained.atTime.tick?
def in_297_special_circumstances_unexplained : Cont := ({ ct with special := .yes, additionalNotes := false } : Cont)
def case_297_special_circumstances_unexplained : PackageCase := mkCase "Geprüft sind Inhalt, Form und Grundsätze des Konzernabschlusses nach § 297; das Vorhandensein der Bestandteile und Angaben ist Eingabe, Klarheit, Ausnahmefall und Inlandsemittent sind Belege." "297-special-circumstances-unexplained" "Besondere Umstände verhindern das Bild; zusätzliche Angaben fehlen." (in_297_special_circumstances_unexplained.findings297) in_297_special_circumstances_unexplained.atTime.tick?
def in_297_issuer_with_affirmation : Cont := ({ ct with domesticIssuer := .yes, affirmation := true } : Cont)
def case_297_issuer_with_affirmation : PackageCase := mkCase "Geprüft sind Inhalt, Form und Grundsätze des Konzernabschlusses nach § 297; das Vorhandensein der Bestandteile und Angaben ist Eingabe, Klarheit, Ausnahmefall und Inlandsemittent sind Belege." "297-issuer-with-affirmation" "Ein Inlandsemittent hat die schriftliche Versicherung beigefügt." (in_297_issuer_with_affirmation.findings297) in_297_issuer_with_affirmation.atTime.tick?
def in_297_issuer_without_affirmation : Cont := ({ ct with domesticIssuer := .yes, affirmation := false } : Cont)
def case_297_issuer_without_affirmation : PackageCase := mkCase "Geprüft sind Inhalt, Form und Grundsätze des Konzernabschlusses nach § 297; das Vorhandensein der Bestandteile und Angaben ist Eingabe, Klarheit, Ausnahmefall und Inlandsemittent sind Belege." "297-issuer-without-affirmation" "Ein Inlandsemittent hat die schriftliche Versicherung nicht beigefügt." (in_297_issuer_without_affirmation.findings297) in_297_issuer_without_affirmation.atTime.tick?
def in_297_issuer_capital_company : Cont := ({ ct with domesticIssuer := .yes, capitalCompany327a := .yes, affirmation := false } : Cont)
def case_297_issuer_capital_company : PackageCase := mkCase "Geprüft sind Inhalt, Form und Grundsätze des Konzernabschlusses nach § 297; das Vorhandensein der Bestandteile und Angaben ist Eingabe, Klarheit, Ausnahmefall und Inlandsemittent sind Belege." "297-issuer-capital-company" "Der Inlandsemittent ist eine Kapitalgesellschaft im Sinne des § 327a." (in_297_issuer_capital_company.findings297) in_297_issuer_capital_company.atTime.tick?
def in_297_issuer_unknown : Cont := ({ ct with domesticIssuer := .unknown } : Cont)
def case_297_issuer_unknown : PackageCase := mkCase "Geprüft sind Inhalt, Form und Grundsätze des Konzernabschlusses nach § 297; das Vorhandensein der Bestandteile und Angaben ist Eingabe, Klarheit, Ausnahmefall und Inlandsemittent sind Belege." "297-issuer-unknown" "Ob das Mutterunternehmen Inlandsemittent ist, ist nicht festgestellt." (in_297_issuer_unknown.findings297) in_297_issuer_unknown.atTime.tick?
def in_297_not_a_single_enterprise : Cont := ({ ct with singleEntity := .no } : Cont)
def case_297_not_a_single_enterprise : PackageCase := mkCase "Geprüft sind Inhalt, Form und Grundsätze des Konzernabschlusses nach § 297; das Vorhandensein der Bestandteile und Angaben ist Eingabe, Klarheit, Ausnahmefall und Inlandsemittent sind Belege." "297-not-a-single-enterprise" "Die Lage ist nicht so dargestellt, als wären die Unternehmen ein einziges." (in_297_not_a_single_enterprise.findings297) in_297_not_a_single_enterprise.atTime.tick?
def in_297_method_departure_exceptional : Cont := ({ ct with methodsChanged := true, changeExceptional := .yes, changeStated := true, changeReasoned := true, effectStated := true } : Cont)
def case_297_method_departure_exceptional : PackageCase := mkCase "Geprüft sind Inhalt, Form und Grundsätze des Konzernabschlusses nach § 297; das Vorhandensein der Bestandteile und Angaben ist Eingabe, Klarheit, Ausnahmefall und Inlandsemittent sind Belege." "297-method-departure-exceptional" "Die Methoden weichen in einem Ausnahmefall ab; Abweichung, Begründung und Einfluss sind angegeben." (in_297_method_departure_exceptional.findings297) in_297_method_departure_exceptional.atTime.tick?
def in_297_method_departure_ordinary : Cont := ({ ct with methodsChanged := true, changeExceptional := .no, changeStated := true, changeReasoned := true, effectStated := true } : Cont)
def case_297_method_departure_ordinary : PackageCase := mkCase "Geprüft sind Inhalt, Form und Grundsätze des Konzernabschlusses nach § 297; das Vorhandensein der Bestandteile und Angaben ist Eingabe, Klarheit, Ausnahmefall und Inlandsemittent sind Belege." "297-method-departure-ordinary" "Die Methoden weichen ohne Ausnahmefall ab." (in_297_method_departure_ordinary.findings297) in_297_method_departure_ordinary.atTime.tick?
def in_297_method_departure_not_stated : Cont := ({ ct with methodsChanged := true, changeExceptional := .yes, changeStated := false, changeReasoned := false, effectStated := true } : Cont)
def case_297_method_departure_not_stated : PackageCase := mkCase "Geprüft sind Inhalt, Form und Grundsätze des Konzernabschlusses nach § 297; das Vorhandensein der Bestandteile und Angaben ist Eingabe, Klarheit, Ausnahmefall und Inlandsemittent sind Belege." "297-method-departure-not-stated" "Die Methoden weichen im Ausnahmefall ab, der Konzernanhang erwähnt dies nicht." (in_297_method_departure_not_stated.findings297) in_297_method_departure_not_stated.atTime.tick?
def in_297_method_departure_unreasoned : Cont := ({ ct with methodsChanged := true, changeExceptional := .yes, changeStated := true, changeReasoned := false, effectStated := true } : Cont)
def case_297_method_departure_unreasoned : PackageCase := mkCase "Geprüft sind Inhalt, Form und Grundsätze des Konzernabschlusses nach § 297; das Vorhandensein der Bestandteile und Angaben ist Eingabe, Klarheit, Ausnahmefall und Inlandsemittent sind Belege." "297-method-departure-unreasoned" "Die Abweichung ist angegeben, aber nicht begründet." (in_297_method_departure_unreasoned.findings297) in_297_method_departure_unreasoned.atTime.tick?
def in_297_method_departure_effect_missing : Cont := ({ ct with methodsChanged := true, changeExceptional := .yes, changeStated := true, changeReasoned := true, effectStated := false } : Cont)
def case_297_method_departure_effect_missing : PackageCase := mkCase "Geprüft sind Inhalt, Form und Grundsätze des Konzernabschlusses nach § 297; das Vorhandensein der Bestandteile und Angaben ist Eingabe, Klarheit, Ausnahmefall und Inlandsemittent sind Belege." "297-method-departure-effect-missing" "Der Einfluss der Abweichung ist nicht angegeben." (in_297_method_departure_effect_missing.findings297) in_297_method_departure_effect_missing.atTime.tick?
def in_297_method_departure_unknown : Cont := ({ ct with methodsChanged := true, changeExceptional := .unknown } : Cont)
def case_297_method_departure_unknown : PackageCase := mkCase "Geprüft sind Inhalt, Form und Grundsätze des Konzernabschlusses nach § 297; das Vorhandensein der Bestandteile und Angaben ist Eingabe, Klarheit, Ausnahmefall und Inlandsemittent sind Belege." "297-method-departure-unknown" "Ob ein Ausnahmefall vorliegt, ist nicht festgestellt." (in_297_method_departure_unknown.findings297) in_297_method_departure_unknown.atTime.tick?
def in_297_other_version : Cont := ({ ct with pinnedVersionApplies := .no } : Cont)
def case_297_other_version : PackageCase := mkCase "Geprüft sind Inhalt, Form und Grundsätze des Konzernabschlusses nach § 297; das Vorhandensein der Bestandteile und Angaben ist Eingabe, Klarheit, Ausnahmefall und Inlandsemittent sind Belege." "297-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_297_other_version.findings297) in_297_other_version.atTime.tick?

def in_298_full : Appl := ap
def case_298_full : PackageCase := mkCase "Geprüft sind die entsprechend anzuwendenden Vorschriften und die Zusammenfassung der Anhänge nach § 298." "298-full" "Konzernanhang und Anhang sind zusammengefasst, gemeinsam offengelegt und gegliedert." (in_298_full.findings298) in_298_full.atTime.tick?
def in_298_annexes_separate : Appl := ({ ap with combined := false, jointlyDisclosed := false, attributionShown := false } : Appl)
def case_298_annexes_separate : PackageCase := mkCase "Geprüft sind die entsprechend anzuwendenden Vorschriften und die Zusammenfassung der Anhänge nach § 298." "298-annexes-separate" "Die Anhänge sind nicht zusammengefasst." (in_298_annexes_separate.findings298) in_298_annexes_separate.atTime.tick?
def in_298_not_disclosed_together : Appl := ({ ap with jointlyDisclosed := false } : Appl)
def case_298_not_disclosed_together : PackageCase := mkCase "Geprüft sind die entsprechend anzuwendenden Vorschriften und die Zusammenfassung der Anhänge nach § 298." "298-not-disclosed-together" "Die Anhänge sind zusammengefasst, die Abschlüsse nicht gemeinsam offengelegt." (in_298_not_disclosed_together.findings298) in_298_not_disclosed_together.atTime.tick?
def in_298_attribution_missing : Appl := ({ ap with attributionShown := false } : Appl)
def case_298_attribution_missing : PackageCase := mkCase "Geprüft sind die entsprechend anzuwendenden Vorschriften und die Zusammenfassung der Anhänge nach § 298." "298-attribution-missing" "Der zusammengefasste Anhang trennt die Angaben nicht." (in_298_attribution_missing.findings298) in_298_attribution_missing.atTime.tick?
def in_298_listed_rules_not_applied : Appl := ({ ap with listedRulesApplied := .no } : Appl)
def case_298_listed_rules_not_applied : PackageCase := mkCase "Geprüft sind die entsprechend anzuwendenden Vorschriften und die Zusammenfassung der Anhänge nach § 298." "298-listed-rules-not-applied" "Die in Absatz 1 genannten Vorschriften sind nicht angewandt." (in_298_listed_rules_not_applied.findings298) in_298_listed_rules_not_applied.atTime.tick?
def in_298_legal_form_rules_not_applied : Appl := ({ ap with legalFormRulesApplied := .no } : Appl)
def case_298_legal_form_rules_not_applied : PackageCase := mkCase "Geprüft sind die entsprechend anzuwendenden Vorschriften und die Zusammenfassung der Anhänge nach § 298." "298-legal-form-rules-not-applied" "Die Vorschriften für große Kapitalgesellschaften sind nicht angewandt." (in_298_legal_form_rules_not_applied.findings298) in_298_legal_form_rules_not_applied.atTime.tick?
def in_298_rules_unknown : Appl := ({ ap with listedRulesApplied := .unknown } : Appl)
def case_298_rules_unknown : PackageCase := mkCase "Geprüft sind die entsprechend anzuwendenden Vorschriften und die Zusammenfassung der Anhänge nach § 298." "298-rules-unknown" "Ob die Vorschriften angewandt sind, ist nicht festgestellt." (in_298_rules_unknown.findings298) in_298_rules_unknown.atTime.tick?
def in_298_notes_unknown : Appl := ({ ap with bothNotes := .unknown } : Appl)
def case_298_notes_unknown : PackageCase := mkCase "Geprüft sind die entsprechend anzuwendenden Vorschriften und die Zusammenfassung der Anhänge nach § 298." "298-notes-unknown" "Ob beide Anhänge bestehen, ist nicht festgestellt." (in_298_notes_unknown.findings298) in_298_notes_unknown.atTime.tick?
def in_298_other_version : Appl := ({ ap with pinnedVersionApplies := .no } : Appl)
def case_298_other_version : PackageCase := mkCase "Geprüft sind die entsprechend anzuwendenden Vorschriften und die Zusammenfassung der Anhänge nach § 298." "298-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_298_other_version.findings298) in_298_other_version.atTime.tick?

def in_299_full : Cutoff := cu
def case_299_full : PackageCase := mkCase "Geprüft ist der Stichtag des Konzernabschlusses nach § 299; der Abstand der Stichtage wird aus Tagen gerechnet, bedeutende Vorgänge sind Belege." "299-full" "Konzern- und Jahresabschlüsse haben denselben Stichtag." (in_299_full.findings299) in_299_full.atTime.tick?
def in_299_group_date_differs_from_parent : Cutoff := ({ cu with groupDate := date("2026-03-31") } : Cutoff)
def case_299_group_date_differs_from_parent : PackageCase := mkCase "Geprüft ist der Stichtag des Konzernabschlusses nach § 299; der Abstand der Stichtage wird aus Tagen gerechnet, bedeutende Vorgänge sind Belege." "299-group-date-differs-from-parent" "Der Konzernabschluss ist auf einen anderen Stichtag als den des Mutterunternehmens aufgestellt." (in_299_group_date_differs_from_parent.findings299) in_299_group_date_differs_from_parent.atTime.tick?
def in_299_subsidiary_three_months_earlier : Cutoff := ({ cu with parentDate := date("2026-03-31"), groupDate := date("2026-03-31"), subs := [cutA] } : Cutoff)
def case_299_subsidiary_three_months_earlier : PackageCase := mkCase "Geprüft ist der Stichtag des Konzernabschlusses nach § 299; der Abstand der Stichtage wird aus Tagen gerechnet, bedeutende Vorgänge sind Belege." "299-subsidiary-three-months-earlier" "Der Stichtag des Tochterunternehmens liegt genau drei Monate früher." (in_299_subsidiary_three_months_earlier.findings299) in_299_subsidiary_three_months_earlier.atTime.tick?
def in_299_subsidiary_more_than_three_months_earlier : Cutoff := ({ cu with parentDate := date("2026-03-31"), groupDate := date("2026-03-31"), subs := [{ cutA with ends := date("2025-12-30") }] } : Cutoff)
def case_299_subsidiary_more_than_three_months_earlier : PackageCase := mkCase "Geprüft ist der Stichtag des Konzernabschlusses nach § 299; der Abstand der Stichtage wird aus Tagen gerechnet, bedeutende Vorgänge sind Belege." "299-subsidiary-more-than-three-months-earlier" "Der Stichtag liegt einen Tag mehr als drei Monate früher, ein Zwischenabschluss fehlt." (in_299_subsidiary_more_than_three_months_earlier.findings299) in_299_subsidiary_more_than_three_months_earlier.atTime.tick?
def in_299_subsidiary_with_interim_accounts : Cutoff := ({ cu with parentDate := date("2026-03-31"), groupDate := date("2026-03-31"), subs := [{ cutA with ends := date("2025-09-30"), interim := true }] } : Cutoff)
def case_299_subsidiary_with_interim_accounts : PackageCase := mkCase "Geprüft ist der Stichtag des Konzernabschlusses nach § 299; der Abstand der Stichtage wird aus Tagen gerechnet, bedeutende Vorgänge sind Belege." "299-subsidiary-with-interim-accounts" "Der Stichtag liegt sechs Monate früher, ein Zwischenabschluss ist einbezogen." (in_299_subsidiary_with_interim_accounts.findings299) in_299_subsidiary_with_interim_accounts.atTime.tick?
def in_299_events_not_covered : Cutoff := ({ cu with parentDate := date("2026-03-31"), groupDate := date("2026-03-31"), subs := [{ cutA with events := .yes }] } : Cutoff)
def case_299_events_not_covered : PackageCase := mkCase "Geprüft ist der Stichtag des Konzernabschlusses nach § 299; der Abstand der Stichtage wird aus Tagen gerechnet, bedeutende Vorgänge sind Belege." "299-events-not-covered" "Zwischen den Stichtagen ist ein bedeutender Vorgang eingetreten, der weder berücksichtigt noch angegeben ist." (in_299_events_not_covered.findings299) in_299_events_not_covered.atTime.tick?
def in_299_events_disclosed_in_the_annex : Cutoff := ({ cu with parentDate := date("2026-03-31"), groupDate := date("2026-03-31"), subs := [{ cutA with events := .yes, disclosed := true }] } : Cutoff)
def case_299_events_disclosed_in_the_annex : PackageCase := mkCase "Geprüft ist der Stichtag des Konzernabschlusses nach § 299; der Abstand der Stichtage wird aus Tagen gerechnet, bedeutende Vorgänge sind Belege." "299-events-disclosed-in-the-annex" "Der bedeutende Vorgang ist im Konzernanhang angegeben." (in_299_events_disclosed_in_the_annex.findings299) in_299_events_disclosed_in_the_annex.atTime.tick?
def in_299_events_adjusted_in_the_statements : Cutoff := ({ cu with parentDate := date("2026-03-31"), groupDate := date("2026-03-31"), subs := [{ cutA with events := .yes, adjusted := true }] } : Cutoff)
def case_299_events_adjusted_in_the_statements : PackageCase := mkCase "Geprüft ist der Stichtag des Konzernabschlusses nach § 299; der Abstand der Stichtage wird aus Tagen gerechnet, bedeutende Vorgänge sind Belege." "299-events-adjusted-in-the-statements" "Der bedeutende Vorgang ist in Konzernbilanz und Konzern-Gewinn- und Verlustrechnung berücksichtigt." (in_299_events_adjusted_in_the_statements.findings299) in_299_events_adjusted_in_the_statements.atTime.tick?
def in_299_events_unknown : Cutoff := ({ cu with parentDate := date("2026-03-31"), groupDate := date("2026-03-31"), subs := [{ cutA with events := .unknown }] } : Cutoff)
def case_299_events_unknown : PackageCase := mkCase "Geprüft ist der Stichtag des Konzernabschlusses nach § 299; der Abstand der Stichtage wird aus Tagen gerechnet, bedeutende Vorgänge sind Belege." "299-events-unknown" "Ob ein bedeutender Vorgang eingetreten ist, ist nicht festgestellt." (in_299_events_unknown.findings299) in_299_events_unknown.atTime.tick?
def in_299_no_subsidiaries : Cutoff := ({ cu with subs := [] } : Cutoff)
def case_299_no_subsidiaries : PackageCase := mkCase "Geprüft ist der Stichtag des Konzernabschlusses nach § 299; der Abstand der Stichtage wird aus Tagen gerechnet, bedeutende Vorgänge sind Belege." "299-no-subsidiaries" "Es sind keine Tochterunternehmen einbezogen." (in_299_no_subsidiaries.findings299) in_299_no_subsidiaries.atTime.tick?
def in_299_other_version : Cutoff := ({ cu with pinnedVersionApplies := .no } : Cutoff)
def case_299_other_version : PackageCase := mkCase "Geprüft ist der Stichtag des Konzernabschlusses nach § 299; der Abstand der Stichtage wird aus Tagen gerechnet, bedeutende Vorgänge sind Belege." "299-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_299_other_version.findings299) in_299_other_version.atTime.tick?

def in_300_full : Consol := cs
def case_300_full : PackageCase := mkCase "Geprüft sind die Konsolidierungsgrundsätze nach § 300; Posten werden nach Pflicht, Wahlrecht und Verbot unterschieden, die branchenbedingte Ausnahme ist Beleg." "300-full" "Alle Unternehmen sind zusammengefasst, die Posten richtig übernommen." (in_300_full.findings300) in_300_full.atTime.tick?
def in_300_subsidiary_left_out_of_the_combination : Consol := ({ cs with combined := ["Mutter AG", "A GmbH"] } : Consol)
def case_300_subsidiary_left_out_of_the_combination : PackageCase := mkCase "Geprüft sind die Konsolidierungsgrundsätze nach § 300; Posten werden nach Pflicht, Wahlrecht und Verbot unterschieden, die branchenbedingte Ausnahme ist Beleg." "300-subsidiary-left-out-of-the-combination" "Ein einbezogenes Tochterunternehmen fehlt in der Zusammenfassung." (in_300_subsidiary_left_out_of_the_combination.findings300) in_300_subsidiary_left_out_of_the_combination.atTime.tick?
def in_300_shares_not_eliminated : Consol := ({ cs with sharesEliminated := false } : Consol)
def case_300_shares_not_eliminated : PackageCase := mkCase "Geprüft sind die Konsolidierungsgrundsätze nach § 300; Posten werden nach Pflicht, Wahlrecht und Verbot unterschieden, die branchenbedingte Ausnahme ist Beleg." "300-shares-not-eliminated" "Die Anteile des Mutterunternehmens sind nicht ersetzt." (in_300_shares_not_eliminated.findings300) in_300_shares_not_eliminated.atTime.tick?
def in_300_non_recognisable_items_taken_over : Consol := ({ cs with nonRecognisableExcluded := false } : Consol)
def case_300_non_recognisable_items_taken_over : PackageCase := mkCase "Geprüft sind die Konsolidierungsgrundsätze nach § 300; Posten werden nach Pflicht, Wahlrecht und Verbot unterschieden, die branchenbedingte Ausnahme ist Beleg." "300-non-recognisable-items-taken-over" "Nach dem Recht des Mutterunternehmens nicht bilanzierungsfähige Posten sind übernommen." (in_300_non_recognisable_items_taken_over.findings300) in_300_non_recognisable_items_taken_over.atTime.tick?
def in_300_duty_item_omitted : Consol := ({ cs with items := [{ itemDuty with takenOver := false }, itemBan, itemOption] } : Consol)
def case_300_duty_item_omitted : PackageCase := mkCase "Geprüft sind die Konsolidierungsgrundsätze nach § 300; Posten werden nach Pflicht, Wahlrecht und Verbot unterschieden, die branchenbedingte Ausnahme ist Beleg." "300-duty-item-omitted" "Ein im Tochterabschluss nicht angesetzter Pflichtposten ist nicht aufgenommen." (in_300_duty_item_omitted.findings300) in_300_duty_item_omitted.atTime.tick?
def in_300_banned_item_taken_over : Consol := ({ cs with items := [itemDuty, { itemBan with takenOver := true }, itemOption] } : Consol)
def case_300_banned_item_taken_over : PackageCase := mkCase "Geprüft sind die Konsolidierungsgrundsätze nach § 300; Posten werden nach Pflicht, Wahlrecht und Verbot unterschieden, die branchenbedingte Ausnahme ist Beleg." "300-banned-item-taken-over" "Ein Posten unter Bilanzierungsverbot ist aufgenommen." (in_300_banned_item_taken_over.findings300) in_300_banned_item_taken_over.atTime.tick?
def in_300_option_item_not_taken_over : Consol := ({ cs with items := [itemDuty, itemBan, { itemOption with takenOver := false }] } : Consol)
def case_300_option_item_not_taken_over : PackageCase := mkCase "Geprüft sind die Konsolidierungsgrundsätze nach § 300; Posten werden nach Pflicht, Wahlrecht und Verbot unterschieden, die branchenbedingte Ausnahme ist Beleg." "300-option-item-not-taken-over" "Ein Wahlrechtsposten wird im Konzernabschluss nicht angesetzt." (in_300_option_item_not_taken_over.findings300) in_300_option_item_not_taken_over.atTime.tick?
def in_300_no_option_items : Consol := ({ cs with items := [itemDuty, itemBan] } : Consol)
def case_300_no_option_items : PackageCase := mkCase "Geprüft sind die Konsolidierungsgrundsätze nach § 300; Posten werden nach Pflicht, Wahlrecht und Verbot unterschieden, die branchenbedingte Ausnahme ist Beleg." "300-no-option-items" "Kein Posten unterliegt einem Bilanzierungswahlrecht." (in_300_no_option_items.findings300) in_300_no_option_items.atTime.tick?
def in_300_sector_basis_with_note : Consol := ({ cs with sectorBasis := .yes, hintInAnnex := true } : Consol)
def case_300_sector_basis_with_note : PackageCase := mkCase "Geprüft sind die Konsolidierungsgrundsätze nach § 300; Posten werden nach Pflicht, Wahlrecht und Verbot unterschieden, die branchenbedingte Ausnahme ist Beleg." "300-sector-basis-with-note" "Branchenbedingte Ansätze sind beibehalten; der Konzernanhang weist darauf hin." (in_300_sector_basis_with_note.findings300) in_300_sector_basis_with_note.atTime.tick?
def in_300_sector_basis_without_note : Consol := ({ cs with sectorBasis := .yes, hintInAnnex := false } : Consol)
def case_300_sector_basis_without_note : PackageCase := mkCase "Geprüft sind die Konsolidierungsgrundsätze nach § 300; Posten werden nach Pflicht, Wahlrecht und Verbot unterschieden, die branchenbedingte Ausnahme ist Beleg." "300-sector-basis-without-note" "Branchenbedingte Ansätze sind beibehalten; der Hinweis fehlt." (in_300_sector_basis_without_note.findings300) in_300_sector_basis_without_note.atTime.tick?
def in_300_sector_basis_unknown : Consol := ({ cs with sectorBasis := .unknown, hintInAnnex := true } : Consol)
def case_300_sector_basis_unknown : PackageCase := mkCase "Geprüft sind die Konsolidierungsgrundsätze nach § 300; Posten werden nach Pflicht, Wahlrecht und Verbot unterschieden, die branchenbedingte Ausnahme ist Beleg." "300-sector-basis-unknown" "Ob Ansätze auf Branchenvorschriften beruhen, ist nicht festgestellt." (in_300_sector_basis_unknown.findings300) in_300_sector_basis_unknown.atTime.tick?
def in_300_other_version : Consol := ({ cs with pinnedVersionApplies := .no } : Consol)
def case_300_other_version : PackageCase := mkCase "Geprüft sind die Konsolidierungsgrundsätze nach § 300; Posten werden nach Pflicht, Wahlrecht und Verbot unterschieden, die branchenbedingte Ausnahme ist Beleg." "300-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_300_other_version.findings300) in_300_other_version.atTime.tick?

def cases : List PackageCase := [
  case_292_full,
  case_292_ifrs_basis,
  case_292_equivalent_basis,
  case_292_regulation_1569_basis,
  case_292_parent_in_the_union,
  case_292_no_accepted_basis,
  case_292_report_equivalent,
  case_292_report_not_equivalent,
  case_292_not_audited,
  case_292_disclosed_in_french,
  case_292_not_disclosed,
  case_292_not_included,
  case_292_annex_lacks_the_basis,
  case_292_annex_lacks_the_state,
  case_292_annex_lacks_the_methods,
  case_292_organised_market,
  case_292_organised_market_unknown,
  case_292_minority_request_in_time,
  case_292_minority_request_one_day_late,
  case_292_auditor_equivalent,
  case_292_auditor_not_equivalent,
  case_292_listed_auditor_registered,
  case_292_listed_auditor_unregistered,
  case_292_listed_auditor_recognised,
  case_292_listed_auditor_registered_without_certificate,
  case_292_debt_securities_100000,
  case_292_debt_securities_99999,
  case_292_debt_securities_50000_before_2011,
  case_292_debt_securities_50000_on_31_december_2010,
  case_292_debt_securities_with_other_securities,
  case_292_other_version,
  case_294_full,
  case_294_left_out_without_waiver,
  case_294_waiver_unknown,
  case_294_parent_not_included,
  case_294_composition_changed_with_notes,
  case_294_composition_changed_without_notes,
  case_294_composition_unknown,
  case_294_documents_late,
  case_294_documents_unknown,
  case_294_audit_report_missing,
  case_294_interim_submitted,
  case_294_interim_missing,
  case_294_no_explanations_needed,
  case_294_group_accounts_not_due,
  case_294_other_version,
  case_296_full,
  case_296_restriction_not_lasting,
  case_296_costly_information,
  case_296_held_for_resale,
  case_296_grounds_unknown,
  case_296_minor_importance,
  case_296_several_minor_not_together_minor,
  case_296_several_minor_together_minor,
  case_296_several_minor_together_unknown,
  case_296_reason_missing,
  case_296_no_waiver,
  case_296_other_version,
  case_297_full,
  case_297_cash_flow_missing,
  case_297_equity_statement_missing,
  case_297_segment_reporting_added,
  case_297_register_number_missing,
  case_297_liquidation_stated,
  case_297_liquidation_not_stated,
  case_297_liquidation_unknown,
  case_297_not_clear,
  case_297_clarity_unknown,
  case_297_no_true_and_fair_view,
  case_297_special_circumstances_explained,
  case_297_special_circumstances_unexplained,
  case_297_issuer_with_affirmation,
  case_297_issuer_without_affirmation,
  case_297_issuer_capital_company,
  case_297_issuer_unknown,
  case_297_not_a_single_enterprise,
  case_297_method_departure_exceptional,
  case_297_method_departure_ordinary,
  case_297_method_departure_not_stated,
  case_297_method_departure_unreasoned,
  case_297_method_departure_effect_missing,
  case_297_method_departure_unknown,
  case_297_other_version,
  case_298_full,
  case_298_annexes_separate,
  case_298_not_disclosed_together,
  case_298_attribution_missing,
  case_298_listed_rules_not_applied,
  case_298_legal_form_rules_not_applied,
  case_298_rules_unknown,
  case_298_notes_unknown,
  case_298_other_version,
  case_299_full,
  case_299_group_date_differs_from_parent,
  case_299_subsidiary_three_months_earlier,
  case_299_subsidiary_more_than_three_months_earlier,
  case_299_subsidiary_with_interim_accounts,
  case_299_events_not_covered,
  case_299_events_disclosed_in_the_annex,
  case_299_events_adjusted_in_the_statements,
  case_299_events_unknown,
  case_299_no_subsidiaries,
  case_299_other_version,
  case_300_full,
  case_300_subsidiary_left_out_of_the_combination,
  case_300_shares_not_eliminated,
  case_300_non_recognisable_items_taken_over,
  case_300_duty_item_omitted,
  case_300_banned_item_taken_over,
  case_300_option_item_not_taken_over,
  case_300_no_option_items,
  case_300_sector_basis_with_note,
  case_300_sector_basis_without_note,
  case_300_sector_basis_unknown,
  case_300_other_version]

/-! #### Nachweise -/

theorem third_country_exemption_needs_an_accepted_basis_audit_disclosure_annex_statements_and_no_blocking_ground :
    (in_292_full.rule_292_1_1.established &&
    in_292_full.rule_292_1_1_1.established &&
    in_292_full.rule_292_1_1_1_a.established &&
    in_292_full.rule_292_1_1_1_b.established false &&
    in_292_full.rule_292_1_1_2.established &&
    in_292_full.rule_292_1_1_3.established &&
    in_292_full.rule_292_1_1_4.established &&
    in_292_full.rule_292_2_1.established &&
    in_292_full.rule_292_2_2.established &&
    in_292_full.rule_292_3_1.established &&
    in_292_full.rule_292_3_2.established &&
    in_292_full.rule_292_3_4.established &&
    in_292_full.rule_292_3_3.established false &&
    in_292_full.rule_292_3_3_1.established false &&
    in_292_full.rule_292_3_3_2.established false &&
    in_292_ifrs_basis.rule_292_1_1_1_b.established &&
    in_292_ifrs_basis.rule_292_1_1_1_a.established false &&
    in_292_ifrs_basis.rule_292_2_1.established &&
    in_292_ifrs_basis.rule_292_1_1.established &&
    in_292_equivalent_basis.rule_292_1_1_1_c.established &&
    in_292_equivalent_basis.rule_292_1_1.established &&
    in_292_regulation_1569_basis.rule_292_1_1_1_d.established &&
    in_292_regulation_1569_basis.rule_292_1_1.established &&
    in_292_parent_in_the_union.rule_292_1_1.established false &&
    in_292_no_accepted_basis.rule_292_1_1_1.established false &&
    in_292_no_accepted_basis.rule_292_1_1.established false &&
    in_292_report_equivalent.rule_292_1_1_2.established &&
    in_292_report_equivalent.rule_292_1_1.established &&
    in_292_report_not_equivalent.rule_292_1_1_2.established false &&
    in_292_report_not_equivalent.rule_292_1_1.established false &&
    in_292_not_audited.rule_292_1_1_3.established false &&
    in_292_not_audited.rule_292_1_1.established false &&
    in_292_disclosed_in_french.rule_292_1_1_4.established false &&
    in_292_not_disclosed.rule_292_1_1_4.established false &&
    in_292_not_included.rule_292_1_1.established false &&
    in_292_annex_lacks_the_basis.rule_292_2_1.established false &&
    in_292_annex_lacks_the_state.rule_292_2_1.established false &&
    in_292_annex_lacks_the_methods.rule_292_2_1.established false &&
    in_292_annex_lacks_the_state.rule_292_1_1.established &&
    in_292_organised_market.rule_292_2_2.established false &&
    !(in_292_organised_market_unknown.rule_292_2_2.established) &&
    in_292_minority_request_in_time.rule_292_2_2.established false &&
    in_292_minority_request_one_day_late.rule_292_2_2.established &&
    in_292_auditor_equivalent.rule_292_3_1.established &&
    in_292_auditor_equivalent.rule_292_3_2.established &&
    in_292_auditor_not_equivalent.rule_292_3_1.established false &&
    in_292_listed_auditor_registered.rule_292_3_2.established &&
    in_292_listed_auditor_registered.rule_292_3_4.established &&
    in_292_listed_auditor_unregistered.rule_292_3_2.established false &&
    in_292_listed_auditor_unregistered.rule_292_3_4.established false &&
    in_292_listed_auditor_recognised.rule_292_3_2.established &&
    in_292_listed_auditor_recognised.rule_292_3_4.established &&
    in_292_listed_auditor_registered_without_certificate.rule_292_3_2.established &&
    in_292_listed_auditor_registered_without_certificate.rule_292_3_4.established false &&
    in_292_debt_securities_100000.rule_292_3_3_1.established &&
    in_292_debt_securities_100000.rule_292_3_3.established &&
    in_292_debt_securities_100000.rule_292_3_2.established &&
    in_292_debt_securities_100000.rule_292_3_4.established &&
    in_292_debt_securities_99999.rule_292_3_3_1.established false &&
    in_292_debt_securities_99999.rule_292_3_3_2.established false &&
    in_292_debt_securities_99999.rule_292_3_2.established false &&
    in_292_debt_securities_50000_before_2011.rule_292_3_3_2.established &&
    in_292_debt_securities_50000_before_2011.rule_292_3_3_1.established false &&
    in_292_debt_securities_50000_before_2011.rule_292_3_3.established &&
    in_292_debt_securities_50000_before_2011.rule_292_3_2.established &&
    in_292_debt_securities_50000_on_31_december_2010.rule_292_3_3_2.established false &&
    in_292_debt_securities_50000_on_31_december_2010.rule_292_3_2.established false &&
    in_292_debt_securities_with_other_securities.rule_292_3_3_1.established false &&
    in_292_debt_securities_with_other_securities.rule_292_3_2.established false &&
    in_292_other_version.rule_292_1_1.established false) = true := by
  decide +kernel

theorem all_subsidiaries_are_included_unless_waived_and_changes_documents_and_explanations_are_covered :
    (in_294_full.rule_294_1_1.established &&
    in_294_full.rule_294_2_1.established &&
    in_294_full.rule_294_3_1.established &&
    in_294_full.rule_294_3_2.established &&
    in_294_left_out_without_waiver.rule_294_1_1.established false &&
    !(in_294_waiver_unknown.rule_294_1_1.established) &&
    in_294_parent_not_included.rule_294_1_1.established false &&
    in_294_composition_changed_with_notes.rule_294_2_1.established &&
    in_294_composition_changed_without_notes.rule_294_2_1.established false &&
    !(in_294_composition_unknown.rule_294_2_1.established) &&
    in_294_documents_late.rule_294_3_1.established false &&
    !(in_294_documents_unknown.rule_294_3_1.established) &&
    in_294_audit_report_missing.rule_294_3_1.established false &&
    in_294_interim_submitted.rule_294_3_1.established &&
    in_294_interim_missing.rule_294_3_1.established false &&
    in_294_no_explanations_needed.rule_294_3_2.established false &&
    in_294_group_accounts_not_due.rule_294_3_2.established false &&
    in_294_other_version.rule_294_1_1.established false) = true := by
  decide +kernel

theorem waiver_needs_a_ground_and_several_minor_subsidiaries_are_included_if_together_not_minor :
    (in_296_full.rule_296_1_1.established &&
    in_296_full.rule_296_1_1_1.established &&
    in_296_full.rule_296_1_1_2.established false &&
    in_296_full.rule_296_1_1_3.established false &&
    in_296_full.rule_296_2_1.established false &&
    in_296_full.rule_296_2_2.established false &&
    in_296_full.rule_296_3_1.established &&
    in_296_restriction_not_lasting.rule_296_1_1_1.established false &&
    in_296_restriction_not_lasting.rule_296_1_1.established false &&
    in_296_costly_information.rule_296_1_1_2.established &&
    in_296_costly_information.rule_296_1_1.established &&
    in_296_held_for_resale.rule_296_1_1_3.established &&
    in_296_held_for_resale.rule_296_1_1.established &&
    !(in_296_grounds_unknown.rule_296_1_1.established) &&
    !(in_296_grounds_unknown.rule_296_1_1_1.established) &&
    in_296_minor_importance.rule_296_2_1.established &&
    in_296_minor_importance.rule_296_2_2.established false &&
    in_296_minor_importance.rule_296_1_1.established false &&
    in_296_several_minor_not_together_minor.rule_296_2_2.established &&
    in_296_several_minor_not_together_minor.rule_296_2_1.established false &&
    in_296_several_minor_together_minor.rule_296_2_1.established &&
    in_296_several_minor_together_minor.rule_296_2_2.established false &&
    !(in_296_several_minor_together_unknown.rule_296_2_1.established) &&
    !(in_296_several_minor_together_unknown.rule_296_2_2.established) &&
    in_296_reason_missing.rule_296_3_1.established false &&
    in_296_no_waiver.rule_296_3_1.established &&
    in_296_other_version.rule_296_1_1.established false) = true := by
  decide +kernel

theorem content_needs_five_components_a_true_and_fair_view_and_stated_departures_from_methods :
    (in_297_full.rule_297_1_1.established &&
    in_297_full.rule_297_1_2.established false &&
    in_297_full.rule_297_1a_1.established &&
    in_297_full.rule_297_1a_2.established &&
    in_297_full.rule_297_2_1.established &&
    in_297_full.rule_297_2_2.established &&
    in_297_full.rule_297_2_3.established &&
    in_297_full.rule_297_2_4.established &&
    in_297_full.rule_297_3_1.established &&
    in_297_full.rule_297_3_2.established &&
    in_297_full.rule_297_3_3.established false &&
    in_297_full.rule_297_3_4.established &&
    in_297_full.rule_297_3_5.established &&
    in_297_cash_flow_missing.rule_297_1_1.established false &&
    in_297_equity_statement_missing.rule_297_1_1.established false &&
    in_297_segment_reporting_added.rule_297_1_2.established &&
    in_297_register_number_missing.rule_297_1a_1.established false &&
    in_297_liquidation_stated.rule_297_1a_2.established &&
    in_297_liquidation_not_stated.rule_297_1a_2.established false &&
    !(in_297_liquidation_unknown.rule_297_1a_2.established) &&
    in_297_not_clear.rule_297_2_1.established false &&
    !(in_297_clarity_unknown.rule_297_2_1.established) &&
    in_297_no_true_and_fair_view.rule_297_2_2.established false &&
    in_297_special_circumstances_explained.rule_297_2_3.established &&
    in_297_special_circumstances_unexplained.rule_297_2_3.established false &&
    in_297_issuer_with_affirmation.rule_297_2_4.established &&
    in_297_issuer_without_affirmation.rule_297_2_4.established false &&
    in_297_issuer_capital_company.rule_297_2_4.established &&
    !(in_297_issuer_unknown.rule_297_2_4.established) &&
    in_297_not_a_single_enterprise.rule_297_3_1.established false &&
    in_297_method_departure_exceptional.rule_297_3_2.established &&
    in_297_method_departure_exceptional.rule_297_3_3.established &&
    in_297_method_departure_exceptional.rule_297_3_4.established &&
    in_297_method_departure_exceptional.rule_297_3_5.established &&
    in_297_method_departure_ordinary.rule_297_3_2.established false &&
    in_297_method_departure_ordinary.rule_297_3_3.established false &&
    in_297_method_departure_not_stated.rule_297_3_2.established &&
    in_297_method_departure_not_stated.rule_297_3_4.established false &&
    in_297_method_departure_unreasoned.rule_297_3_4.established false &&
    in_297_method_departure_effect_missing.rule_297_3_5.established false &&
    !(in_297_method_departure_unknown.rule_297_3_2.established) &&
    in_297_other_version.rule_297_1_1.established false) = true := by
  decide +kernel

theorem annexes_may_be_combined_only_if_disclosed_together_and_attributed_and_the_listed_rules_apply :
    (in_298_full.rule_298_1_1.established &&
    in_298_full.rule_298_2_1.established &&
    in_298_full.rule_298_2_2.established &&
    in_298_full.rule_298_2_3.established &&
    in_298_annexes_separate.rule_298_2_1.established false &&
    in_298_annexes_separate.rule_298_2_2.established &&
    in_298_annexes_separate.rule_298_2_3.established &&
    in_298_not_disclosed_together.rule_298_2_2.established false &&
    in_298_attribution_missing.rule_298_2_3.established false &&
    in_298_listed_rules_not_applied.rule_298_1_1.established false &&
    in_298_legal_form_rules_not_applied.rule_298_1_1.established false &&
    !(in_298_rules_unknown.rule_298_1_1.established) &&
    !(in_298_notes_unknown.rule_298_2_1.established) &&
    in_298_other_version.rule_298_1_1.established false) = true := by
  decide +kernel

theorem cut_off_date_needs_the_parents_date_interim_accounts_beyond_three_months_and_notes_on_events :
    (in_299_full.rule_299_1_1.established &&
    in_299_full.rule_299_2_1.established &&
    in_299_full.rule_299_2_2.established &&
    in_299_full.rule_299_3_1.established &&
    in_299_group_date_differs_from_parent.rule_299_1_1.established false &&
    in_299_subsidiary_three_months_earlier.rule_299_1_1.established &&
    in_299_subsidiary_three_months_earlier.rule_299_2_1.established false &&
    in_299_subsidiary_three_months_earlier.rule_299_2_2.established &&
    in_299_subsidiary_more_than_three_months_earlier.rule_299_2_2.established false &&
    in_299_subsidiary_with_interim_accounts.rule_299_2_2.established &&
    in_299_subsidiary_with_interim_accounts.rule_299_2_1.established false &&
    in_299_subsidiary_with_interim_accounts.rule_299_3_1.established &&
    in_299_events_not_covered.rule_299_3_1.established false &&
    in_299_events_disclosed_in_the_annex.rule_299_3_1.established &&
    in_299_events_adjusted_in_the_statements.rule_299_3_1.established &&
    !(in_299_events_unknown.rule_299_3_1.established) &&
    in_299_no_subsidiaries.rule_299_2_1.established false &&
    in_299_other_version.rule_299_1_1.established false) = true := by
  decide +kernel

theorem consolidation_takes_over_duty_items_never_banned_ones_and_keeps_sector_specific_items_with_a_note :
    (in_300_full.rule_300_1_1.established &&
    in_300_full.rule_300_1_2.established &&
    in_300_full.rule_300_2_1.established &&
    in_300_full.rule_300_2_2.established &&
    in_300_full.rule_300_2_3.established false &&
    in_300_subsidiary_left_out_of_the_combination.rule_300_1_1.established false &&
    in_300_shares_not_eliminated.rule_300_1_2.established false &&
    in_300_non_recognisable_items_taken_over.rule_300_1_2.established false &&
    in_300_duty_item_omitted.rule_300_2_1.established false &&
    in_300_banned_item_taken_over.rule_300_2_1.established false &&
    in_300_option_item_not_taken_over.rule_300_2_1.established &&
    in_300_option_item_not_taken_over.rule_300_2_2.established &&
    in_300_no_option_items.rule_300_2_2.established false &&
    in_300_no_option_items.rule_300_2_1.established &&
    in_300_sector_basis_with_note.rule_300_2_3.established &&
    in_300_sector_basis_without_note.rule_300_2_3.established false &&
    !(in_300_sector_basis_unknown.rule_300_2_3.established) &&
    in_300_other_version.rule_300_1_1.established false) = true := by
  decide +kernel

end Examples

def package : Package :=
  ⟨"group-accounts-scope", "Konzernabschluss: Drittstaatenbefreiung, Konsolidierungskreis, Verzicht, Inhalt, Vorschriften, Stichtag und Konsolidierungsgrundsätze nach §§ 292, 294, 296 bis 300 HGB", Examples.cases⟩

end GermanLegalLean.HGB.GroupAccountsScope
