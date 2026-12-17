import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.HGB.StatutoryAudit

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)

abbrev Day := BGB.Deadlines.Date

/-! ### Quellen -/

abbrev src_316_1_1 := "hgb.316.1.1.annual-accounts-of-non-small-companies-are-audited"
abbrev src_316_1_2 := "hgb.316.1.2.no-adoption-without-audit"
abbrev src_316_2_1 := "hgb.316.2.1.group-accounts-are-audited"
abbrev src_316_2_2 := "hgb.316.2.2.no-approval-of-group-accounts-without-audit"
abbrev src_316_3_1 := "hgb.316.3.1.changed-accounts-are-audited-again"
abbrev src_316_3_2 := "hgb.316.3.2.result-reported-and-certificate-supplemented"
abbrev src_316_3_3 := "hgb.316.3.3.same-for-the-reproduction-of-a-domestic-issuer"
abbrev src_324a_1_1 := "hgb.324a.1.1.rules-on-annual-accounts-apply-to-separate-accounts"
abbrev src_324a_1_2 := "hgb.324a.1.2.approval-of-separate-accounts-needs-an-audit"
abbrev src_324a_2_1 := "hgb.324a.2.1.annual-auditor-deemed-appointed-for-separate-accounts"
abbrev src_324a_2_2 := "hgb.324a.2.2.audit-reports-may-be-combined"
abbrev src_319_1_1 := "hgb.319.1.1.auditors-may-be-auditors-and-audit-firms"
abbrev src_319_1_2 := "hgb.319.1.2.sworn-book-auditors-for-medium-companies"
abbrev src_319_1_3 := "hgb.319.1.3.professional-register-extract-within-six-weeks"
abbrev src_319_1_4 := "hgb.319.1.4.deletion-of-the-entry-reported-promptly"
abbrev src_319_2_1 := "hgb.319.2.1.excluded-on-grounds-of-bias"
abbrev src_319_3_1_1 := "hgb.319.3.1.1.shares-or-financial-interests"
abbrev src_319_3_1_2 := "hgb.319.3.1.2.officer-or-employee-of-the-company"
abbrev src_319_3_1_3 := "hgb.319.3.1.3.services-beyond-the-audit"
abbrev src_319_3_1_3_a := "hgb.319.3.1.3.a.bookkeeping-or-preparation-of-the-accounts"
abbrev src_319_3_1_3_b := "hgb.319.3.1.3.b.internal-audit-in-a-responsible-position"
abbrev src_319_3_1_3_c := "hgb.319.3.1.3.c.management-or-financial-services"
abbrev src_319_3_1_3_d := "hgb.319.3.1.3.d.actuarial-or-valuation-services"
abbrev src_319_3_1_4 := "hgb.319.3.1.4.employs-a-person-who-is-excluded"
abbrev src_319_3_1_5 := "hgb.319.3.1.5.more-than-thirty-percent-of-revenue-from-the-client"
abbrev src_319_3_1_5_exemption := "hgb.319.3.1.5.chamber-may-grant-temporary-exemptions"
abbrev src_319_3_1 := "hgb.319.3.1.excluded-in-particular-on-the-grounds-of-paragraph-3"
abbrev src_319_3_2 := "hgb.319.3.2.spouse-or-partner-meets-a-ground"
abbrev src_319_4_1 := "hgb.319.4.1.audit-firm-excluded-through-its-persons"
abbrev src_319_4_2 := "hgb.319.4.2.also-through-board-members-and-grouped-shareholders"
abbrev src_319_5_1 := "hgb.319.5.1.same-grounds-for-the-group-auditor"
abbrev src_319b_1_3 := "hgb.319b.1.3.a-network-is-a-lasting-cooperation-for-common-interests"
abbrev src_319b_1_1 := "hgb.319b.1.1.network-member-with-a-ground-excludes-the-auditor"
abbrev src_319b_1_2 := "hgb.319b.1.2.network-member-with-a-service-ground-excludes-the-auditor"
abbrev src_319b_2_1 := "hgb.319b.2.1.same-for-the-group-auditor"
abbrev src_318_1_1 := "hgb.318.1.1.auditor-is-elected-by-the-shareholders"
abbrev src_318_1_2 := "hgb.318.1.2.articles-of-a-limited-company-may-provide-otherwise"
abbrev src_318_1_3 := "hgb.318.1.3.auditor-should-be-elected-before-the-year-ends"
abbrev src_318_1_4 := "hgb.318.1.4.mandate-is-given-promptly-after-the-election"
abbrev src_318_1_5 := "hgb.318.1.5.mandate-revoked-only-after-a-court-appointment"
abbrev src_318_1a_1 := "hgb.318.1a.1.agreements-restricting-the-choice-are-void"
abbrev src_318_2_1 := "hgb.318.2.1.group-auditor-is-the-parents-auditor-unless-another-is-appointed"
abbrev src_318_3_1 := "hgb.318.3.1.court-appoints-another-auditor-on-application"
abbrev src_318_3_1_1 := "hgb.318.3.1.1.ground-in-the-person-of-the-elected-auditor"
abbrev src_318_3_1_2 := "hgb.318.3.1.2.breach-of-the-rules-on-appointment-or-term"
abbrev src_318_3_2 := "hgb.318.3.2.application-within-two-weeks-of-the-election"
abbrev src_318_3_3 := "hgb.318.3.3.later-ground-two-weeks-after-knowledge"
abbrev src_318_3_4 := "hgb.318.3.4.stockholders-held-the-shares-for-three-months"
abbrev src_318_3_6 := "hgb.318.3.6.supervisory-authority-may-apply"
abbrev src_318_3_7 := "hgb.318.3.7.no-application-after-the-certificate"
abbrev src_318_4_1 := "hgb.318.4.1.court-appoints-if-no-auditor-was-elected-by-year-end"
abbrev src_318_4_2 := "hgb.318.4.2.court-appoints-if-the-elected-auditor-drops-out"
abbrev src_318_4_3 := "hgb.318.4.3.legal-representatives-must-apply"
abbrev src_317_1_1 := "hgb.317.1.1.bookkeeping-is-included"
abbrev src_317_1_2 := "hgb.317.1.2.audit-covers-law-and-articles"
abbrev src_317_1_3 := "hgb.317.1.3.audit-planned-to-detect-material-misstatements"
abbrev src_317_2_1 := "hgb.317.2.1.management-report-is-examined"
abbrev src_317_2_2 := "hgb.317.2.2.opportunities-and-risks-are-examined"
abbrev src_317_2_5 := "hgb.317.2.5.supplementary-audit-four-months-after-the-balance-sheet-date"
abbrev src_317_3_1 := "hgb.317.3.1.group-auditor-examines-the-included-accounts"
abbrev src_317_3_2 := "hgb.317.3.2.work-of-another-auditor-is-reviewed-and-documented"
abbrev src_317_4_1 := "hgb.317.4.1.risk-monitoring-system-of-a-listed-company"
abbrev src_317_5_1 := "hgb.317.5.1.international-auditing-standards-apply"
abbrev src_320_1_1 := "hgb.320.1.1.accounts-submitted-promptly-after-preparation"
abbrev src_320_1_2 := "hgb.320.1.2.books-and-assets-may-be-examined"
abbrev src_320_2_1 := "hgb.320.2.1.auditor-may-demand-explanations-and-evidence"
abbrev src_320_2_2 := "hgb.320.2.2.rights-already-before-the-accounts-are-prepared"
abbrev src_320_2_3 := "hgb.320.2.3.rights-also-against-parent-and-subsidiaries"
abbrev src_320_3_1 := "hgb.320.3.1.group-documents-submitted-to-the-group-auditor"
abbrev src_320_4_1 := "hgb.320.4.1.former-auditor-reports-to-the-new-one"
abbrev src_320_5_1 := "hgb.320.5.1.documents-may-be-passed-to-a-third-country-group-auditor"
abbrev src_321_1_1 := "hgb.321.1.1.report-on-nature-scope-and-result"
abbrev src_321_1_2 := "hgb.321.1.2.written-clear-and-with-a-position-on-the-situation-first"
abbrev src_321_1_3 := "hgb.321.1.3.irregularities-and-threats-are-reported"
abbrev src_321_2_1 := "hgb.321.2.1.main-part-states-whether-the-accounts-comply"
abbrev src_321_3_1 := "hgb.321.3.1.special-section-on-subject-nature-and-scope"
abbrev src_321_4a_1 := "hgb.321.4a.1.independence-is-confirmed"
abbrev src_321_5_1 := "hgb.321.5.1.signed-with-date-and-submitted-to-the-representatives"
abbrev src_321_5_2 := "hgb.321.5.2.mandate-by-the-board-report-also-to-the-committee"
abbrev src_321a_1_1 := "hgb.321a.1.1.creditors-and-shareholders-may-inspect-the-reports-of-three-years"
abbrev src_321a_1_2 := "hgb.321a.1.2.claim-lies-against-the-holder-of-the-reports"
abbrev src_321a_2_1 := "hgb.321a.2.1.stock-corporation-shareholders-need-one-percent-or-100000-euro"
abbrev src_321a_2_2 := "hgb.321a.2.2.auditor-may-explain-the-report"
abbrev src_321a_3_1 := "hgb.321a.3.1.administrator-may-object-to-disclosing-secrets"
abbrev src_321a_3_2 := "hgb.321a.3.2.paragraph-323-remains-unaffected"
abbrev src_321a_3_3 := "hgb.321a.3.3.persons-entitled-to-inspect-keep-the-contents-secret"
abbrev src_321a_4_1 := "hgb.321a.4.1.same-rules-for-the-group-accounts"
abbrev src_322_1_1 := "hgb.322.1.1.result-summarised-in-writing-in-a-certificate"
abbrev src_322_2_1 := "hgb.322.2.1.assessment-states-the-outcome-beyond-doubt"
abbrev src_322_2_1_1 := "hgb.322.2.1.1.unqualified-certificate"
abbrev src_322_2_1_2 := "hgb.322.2.1.2.qualified-certificate"
abbrev src_322_2_1_3 := "hgb.322.2.1.3.refused-on-the-grounds-of-objections"
abbrev src_322_2_1_4 := "hgb.322.2.1.4.refused-because-no-opinion-can-be-given"
abbrev src_322_4_1 := "hgb.322.4.1.objections-lead-to-qualification-or-refusal"
abbrev src_322_4_4 := "hgb.322.4.4.qualification-only-if-the-picture-remains-materially-fair"
abbrev src_322_5_1 := "hgb.322.5.1.refusal-if-no-opinion-can-be-given"
abbrev src_322_7_1 := "hgb.322.7.1.signed-with-place-and-date"
abbrev src_322_7_3 := "hgb.322.7.3.audit-firm-signs-through-the-responsible-auditor"
abbrev src_323_1_3 := "hgb.323.1.3.damages-for-a-breach-of-duty"
abbrev src_323_2_1_1 := "hgb.323.2.1.1.cap-for-public-interest-entities-of-number-1"
abbrev src_323_2_1_2 := "hgb.323.2.1.2.cap-for-public-interest-entities-of-numbers-2-and-3"
abbrev src_323_2_1_3 := "hgb.323.2.1.3.cap-for-other-companies"
abbrev src_323_2_2 := "hgb.323.2.2.no-cap-for-intent-or-gross-negligence-of-number-1"
abbrev src_323_2_3 := "hgb.323.2.3.gross-negligence-cap-of-32-million-for-number-2"
abbrev src_323_2_4 := "hgb.323.2.4.gross-negligence-cap-of-12-million-for-number-3"
abbrev src_323_2_5 := "hgb.323.2.5.caps-apply-to-several-persons-and-acts"
abbrev src_323_3_1 := "hgb.323.3.1.audit-firm-keeps-secrecy-also-towards-its-own-board"
abbrev src_323_4_1 := "hgb.323.4.1.liability-cannot-be-excluded-by-contract"
abbrev src_324_1_2_1 := "hgb.324.1.2.1.exemption-for-asset-backed-issuers"
abbrev src_324_1_2_2 := "hgb.324.1.2.2.exemption-for-credit-institutions-with-small-debt-issues"
abbrev src_324_1_2_3 := "hgb.324.1.2.3.exemption-for-investment-funds"
abbrev src_324_1_1 := "hgb.324.1.1.public-interest-entities-without-a-board-need-a-committee"
abbrev src_324_1_3 := "hgb.324.1.3.annex-explains-the-missing-committee"
abbrev src_324_2_1 := "hgb.324.2.1.members-are-elected-by-the-shareholders"
abbrev src_324_2_2 := "hgb.324.2.2.majority-and-chair-are-independent"
abbrev src_324_2_3 := "hgb.324.2.3.chair-is-not-entrusted-with-management"
abbrev src_324_2_5 := "hgb.324.2.5.committee-proposes-the-auditor"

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


/-! ### §§ 316 und 324a: Pflicht zur Prüfung -/

inductive Groesse where
  | klein | mittel | gross
  deriving BEq, DecidableEq

inductive Rechtsform where
  | ag | gmbh | phg | sonstige
  deriving BEq, DecidableEq

/-- Prüfungspflicht nach § 316 und Anwendung auf den Einzelabschluss nach § 324a. -/
structure Pflicht extends Ctx where
  /-- Größenklasse nach § 267 (Kleinstgesellschaften zählen als klein). -/
  size : Groesse := .gross
  capCompany : Evidence := .unknown
  annualAudited : Bool := false
  annualAdopted : Bool := false
  groupDue : Evidence := .unknown
  groupAudited : Bool := false
  groupApproved : Bool := false
  changedAfterReport : Evidence := .unknown
  reaudited : Bool := false
  reported : Bool := false
  certSupplemented : Bool := false
  issuer : Evidence := .unknown
  capCompany327a : Evidence := .unknown
  reproductionReaudited : Bool := false
  separateDue : Evidence := .unknown
  separateRulesApplied : Bool := false
  separateAudited : Bool := false
  separateApproved : Bool := false
  sameAuditor : Bool := false
  reportsCombined : Bool := false

def Pflicht.rule_316_1_1 (a : Pflicht) : Guard := .all [
  a.base src_316_1_1,
  .fact "Es handelt sich um eine Kapitalgesellschaft" a.capCompany,
  .any [.check "Die Gesellschaft ist klein im Sinne des § 267 Absatz 1" (a.size == .klein),
    .check "Jahresabschluss und Lagebericht sind durch einen Abschlussprüfer geprüft" (a.annualAudited)]]

def Pflicht.rule_316_1_2 (a : Pflicht) : Guard := .all [
  a.base src_316_1_2,
  .fact "Es handelt sich um eine Kapitalgesellschaft" a.capCompany,
  .any [.check "Die Gesellschaft ist klein im Sinne des § 267 Absatz 1" (a.size == .klein),
    .check "Die Prüfung hat stattgefunden" (a.annualAudited),
    .check "Der Jahresabschluss ist nicht festgestellt" (!a.annualAdopted)]]

def Pflicht.rule_316_2_1 (a : Pflicht) : Guard := .all [
  a.base src_316_2_1,
  .fact "Eine Kapitalgesellschaft hat einen Konzernabschluss aufzustellen" a.groupDue,
  .check "Der Konzernabschluss ist geprüft" (a.groupAudited)]

def Pflicht.rule_316_2_2 (a : Pflicht) : Guard := .all [
  a.base src_316_2_2,
  .fact "Eine Kapitalgesellschaft hat einen Konzernabschluss aufzustellen" a.groupDue,
  .any [.check "Der Konzernabschluss ist geprüft" (a.groupAudited),
    .check "Der Konzernabschluss ist nicht gebilligt" (!a.groupApproved)]]

def Pflicht.rule_316_3_1 (a : Pflicht) : Guard := .all [
  a.base src_316_3_1,
  .any [.neg (.fact "Die Unterlagen sind nach Vorlage des Prüfungsberichts geändert worden" a.changedAfterReport),
    .check "Die Unterlagen sind erneut geprüft" (a.reaudited)]]

def Pflicht.rule_316_3_2 (a : Pflicht) : Guard := .all [
  a.base src_316_3_2,
  .any [.neg (.fact "Die Unterlagen sind nach Vorlage des Prüfungsberichts geändert worden" a.changedAfterReport),
    .all [.check "Über das Ergebnis ist berichtet" (a.reported), .check "Der Bestätigungsvermerk ist ergänzt" (a.certSupplemented)]]]

def Pflicht.rule_316_3_3 (a : Pflicht) : Guard := .all [
  a.base src_316_3_3,
  .fact "Die Gesellschaft ist Inlandsemittent" a.issuer,
  .neg (.fact "Die Gesellschaft ist Kapitalgesellschaft im Sinne des § 327a" a.capCompany327a),
  .any [.neg (.fact "Die Unterlagen sind nach Vorlage des Prüfungsberichts geändert worden" a.changedAfterReport),
    .check "Die Wiedergabe ist erneut geprüft" (a.reproductionReaudited)]]

def Pflicht.rule_324a_1_1 (a : Pflicht) : Guard := .all [
  a.base src_324a_1_1,
  .fact "Ein Einzelabschluss nach § 325 Absatz 2a ist aufzustellen" a.separateDue,
  .check "Die Vorschriften sind entsprechend angewandt" (a.separateRulesApplied)]

def Pflicht.rule_324a_1_2 (a : Pflicht) : Guard := .all [
  a.base src_324a_1_2,
  .fact "Ein Einzelabschluss nach § 325 Absatz 2a ist aufzustellen" a.separateDue,
  .any [.check "Der Einzelabschluss ist geprüft" (a.separateAudited),
    .check "Der Einzelabschluss ist nicht gebilligt" (!a.separateApproved)]]

def Pflicht.rule_324a_2_1 (a : Pflicht) : Guard := .all [
  a.base src_324a_2_1,
  .fact "Ein Einzelabschluss nach § 325 Absatz 2a ist aufzustellen" a.separateDue,
  .check "Der Prüfer des Einzelabschlusses ist der des Jahresabschlusses" (a.sameAuditor)]

def Pflicht.rule_324a_2_2 (a : Pflicht) : Guard := .all [
  a.base src_324a_2_2,
  .fact "Ein Einzelabschluss nach § 325 Absatz 2a ist aufzustellen" a.separateDue,
  .check "Die Prüfungsberichte sind zusammengefasst" (a.reportsCombined)]

def Pflicht.findings (a : Pflicht) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "annual-accounts-of-non-small-companies-are-audited" [src_316_1_1] "Jahresabschluss und Lagebericht sind durch einen Abschlussprüfer geprüft, oder die Kapitalgesellschaft ist klein" a.rule_316_1_1,
   b "no-adoption-without-audit" [src_316_1_2] "Ohne Prüfung ist der Jahresabschluss einer nicht kleinen Kapitalgesellschaft nicht festgestellt" a.rule_316_1_2,
   b "group-accounts-are-audited" [src_316_2_1] "Konzernabschluss und Konzernlagebericht sind durch einen Abschlussprüfer geprüft" a.rule_316_2_1,
   b "no-approval-of-group-accounts-without-audit" [src_316_2_2] "Ohne Prüfung ist der Konzernabschluss nicht gebilligt" a.rule_316_2_2,
   b "changed-accounts-are-audited-again" [src_316_3_1] "Geänderte Unterlagen sind erneut geprüft, oder sie sind nicht geändert" a.rule_316_3_1,
   b "result-reported-and-certificate-supplemented" [src_316_3_2] "Über die erneute Prüfung ist berichtet und der Bestätigungsvermerk ergänzt, oder es gab keine Änderung" a.rule_316_3_2,
   b "same-for-the-reproduction-of-a-domestic-issuer" [src_316_3_3] "Die Wiedergabe eines Inlandsemittenten ist erneut geprüft, oder es gab keine Änderung" a.rule_316_3_3,
   b "rules-on-annual-accounts-apply-to-separate-accounts" [src_324a_1_1] "Die Prüfungsvorschriften sind auf den Einzelabschluss angewandt" a.rule_324a_1_1,
   b "approval-of-separate-accounts-needs-an-audit" [src_324a_1_2] "Ohne Prüfung ist der Einzelabschluss nicht gebilligt" a.rule_324a_1_2,
   b "annual-auditor-deemed-appointed-for-separate-accounts" [src_324a_2_1] "Der Prüfer des Jahresabschlusses prüft auch den Einzelabschluss" a.rule_324a_2_1,
   b "audit-reports-may-be-combined" [src_324a_2_2] "Die Prüfungsberichte sind zusammengefasst" a.rule_324a_2_2]


/-! ### §§ 319 und 319b: Auswahl der Abschlussprüfer und Ausschlussgründe -/

inductive Pruefer where
  | wp | wpg | vbp | bpg | sonstige
  deriving BEq, DecidableEq

/-- Auswahl des Abschlussprüfers und Ausschlussgründe (§ 319, § 319b). -/
structure Auswahl extends Ctx where
  kind : Pruefer := .wp
  size : Groesse := .gross
  form : Rechtsform := .ag
  groupAuditor : Bool := false
  extractAtAcceptance : Bool := false
  firstAudit : Bool := false
  /-- Tage nach Annahme des Auftrags, an denen der Auszug vorlag. -/
  extractAfterDays : Option Nat := none
  deletion : Evidence := .unknown
  deletionNotified : Bool := false
  bias : Evidence := .unknown
  byOwnOrPartner : Evidence := .unknown
  interestInClient : Evidence := .unknown
  holdingInRelated : Evidence := .unknown
  relatedAffiliate : Bool := false
  /-- Anteil der geprüften Gesellschaft am anderen Unternehmen in vom Hundert. -/
  clientStakePercent : Nat := 0
  positionInClient : Evidence := .unknown
  positionInRelated : Evidence := .unknown
  bookkeeping : Evidence := .unknown
  internalAudit : Evidence := .unknown
  management : Evidence := .unknown
  valuation : Evidence := .unknown
  serviceMinor : Evidence := .unknown
  viaFirm : Bool := false
  firmRole : Evidence := .unknown
  firmVotePercent : Nat := 0
  employsExcluded : Evidence := .unknown
  revenueShares : List Nat := []
  expectedCurrent : Evidence := .unknown
  hardship : Evidence := .unknown
  exemptionGranted : Bool := false
  spouseNr1 : Evidence := .unknown
  spouseNr2 : Evidence := .unknown
  spouseNr3 : Evidence := .unknown
  firmOwn : Evidence := .unknown
  firmLegalRep : Evidence := .unknown
  firmBigShareholder : Evidence := .unknown
  firmAffiliated : Evidence := .unknown
  firmResponsible : Evidence := .unknown
  firmInfluencer : Evidence := .unknown
  boardGround : Evidence := .unknown
  groupedPercent : Nat := 0
  groupedGround : Evidence := .unknown
  networkGround : Evidence := .unknown
  networkNr3 : Evidence := .unknown
  cannotInfluence : Evidence := .unknown
  commonInterests : Evidence := .unknown
  someDuration : Evidence := .unknown

def Auswahl.natural (a : Auswahl) : Bool := a.kind == .wp || a.kind == .vbp
def Auswahl.juridical (a : Auswahl) : Bool := a.kind == .wpg || a.kind == .bpg
def Auswahl.related (a : Auswahl) : Bool := a.relatedAffiliate || 20 < a.clientStakePercent

def Auswahl.rule_319_1_1 (a : Auswahl) : Guard := .all [
  a.base src_319_1_1,
  .check "Der Prüfer ist Wirtschaftsprüfer oder Wirtschaftsprüfungsgesellschaft" (a.kind == .wp || a.kind == .wpg)]

def Auswahl.rule_319_1_2 (a : Auswahl) : Guard := .all [
  a.base src_319_1_2,
  .check "Der Prüfer ist vereidigter Buchprüfer oder Buchprüfungsgesellschaft" (a.kind == .vbp || a.kind == .bpg),
  .check "Die Gesellschaft ist mittelgroß" (a.size == .mittel),
  .check "Die Gesellschaft ist GmbH oder Personenhandelsgesellschaft nach § 264a" (a.form == .gmbh || a.form == .phg)]

def Auswahl.rule_319_1_3 (a : Auswahl) : Guard := .all [
  a.base src_319_1_3,
  .check "Der Prüfer ist nach Satz 1 oder 2 zugelassen" (a.kind != .sonstige),
  .any [.check "Der Auszug liegt bei Annahme vor" (a.extractAtAcceptance),
    .all [.check "Es ist die erste gesetzliche Abschlussprüfung" (a.firstAudit), .check "Der Auszug liegt spätestens 42 Tage nach Annahme vor" (a.extractAfterDays.any (· ≤ 42))]]]

def Auswahl.rule_319_1_4 (a : Auswahl) : Guard := .all [
  a.base src_319_1_4,
  .any [.neg (.fact "Die Eintragung ist während der Prüfung gelöscht worden" a.deletion),
    .check "Die Löschung ist der Gesellschaft angezeigt" (a.deletionNotified)]]

def Auswahl.rule_319_2_1 (a : Auswahl) : Guard := .all [
  a.base src_319_2_1,
  .check "Der Prüfer ist Wirtschaftsprüfer oder vereidigter Buchprüfer" (a.natural),
  .fact "Es bestehen Gründe, nach denen die Besorgnis der Befangenheit besteht" a.bias]

def Auswahl.serviceCond (a : Auswahl) : Guard := .all [
  .neg (.fact "Die Tätigkeit ist von untergeordneter Bedeutung" a.serviceMinor),
  .any [.check "Der Prüfer übt die Tätigkeit selbst aus" (!a.viaFirm),
        .fact "Der Prüfer hat bei dem tätigen Unternehmen eine der genannten Stellungen" a.firmRole,
        .check "Der Prüfer hält mehr als 20 vom Hundert der Stimmrechte" (20 < a.firmVotePercent)]]

def Auswahl.rule_319_3_1_1 (a : Auswahl) : Guard := .all [
  a.base src_319_3_1_1,
  .check "Der Prüfer ist Wirtschaftsprüfer oder vereidigter Buchprüfer" (a.natural),
  .fact "Der Tatbestand liegt beim Prüfer oder einer Person vor, mit der er den Beruf gemeinsam ausübt" a.byOwnOrPartner,
  .any [.fact "Der Prüfer besitzt Anteile oder nicht nur unwesentliche finanzielle Interessen an der geprüften Gesellschaft" a.interestInClient,
    .all [.fact "Der Prüfer ist an einem anderen Unternehmen beteiligt" a.holdingInRelated, .check "Das Unternehmen ist verbunden oder die Gesellschaft hält mehr als 20 vom Hundert" (a.related)]]]

def Auswahl.rule_319_3_1_2 (a : Auswahl) : Guard := .all [
  a.base src_319_3_1_2,
  .check "Der Prüfer ist Wirtschaftsprüfer oder vereidigter Buchprüfer" (a.natural),
  .fact "Der Tatbestand liegt beim Prüfer oder einer Person vor, mit der er den Beruf gemeinsam ausübt" a.byOwnOrPartner,
  .any [.fact "Der Prüfer ist gesetzlicher Vertreter, Aufsichtsratsmitglied oder Arbeitnehmer der geprüften Gesellschaft" a.positionInClient,
    .all [.fact "Der Prüfer hat diese Stellung bei einem anderen Unternehmen" a.positionInRelated, .check "Das Unternehmen ist verbunden oder die Gesellschaft hält mehr als 20 vom Hundert" (a.related)]]]

def Auswahl.rule_319_3_1_3 (a : Auswahl) : Guard := .all [
  a.base src_319_3_1_3,
  .check "Der Prüfer ist Wirtschaftsprüfer oder vereidigter Buchprüfer" (a.natural),
  .fact "Der Tatbestand liegt beim Prüfer oder einer Person vor, mit der er den Beruf gemeinsam ausübt" a.byOwnOrPartner,
  a.serviceCond,
  .any [.fact "Buchführung" a.bookkeeping,
    .fact "Interne Revision" a.internalAudit,
    .fact "Unternehmensleitung" a.management,
    .fact "Bewertung" a.valuation]]

def Auswahl.rule_319_3_1_3_a (a : Auswahl) : Guard := .all [
  a.base src_319_3_1_3_a,
  .check "Der Prüfer ist Wirtschaftsprüfer oder vereidigter Buchprüfer" (a.natural),
  .fact "Der Tatbestand liegt beim Prüfer oder einer Person vor, mit der er den Beruf gemeinsam ausübt" a.byOwnOrPartner,
  a.serviceCond,
  .fact "Der Prüfer hat bei der Buchführung oder Aufstellung mitgewirkt" a.bookkeeping]

def Auswahl.rule_319_3_1_3_b (a : Auswahl) : Guard := .all [
  a.base src_319_3_1_3_b,
  .check "Der Prüfer ist Wirtschaftsprüfer oder vereidigter Buchprüfer" (a.natural),
  .fact "Der Tatbestand liegt beim Prüfer oder einer Person vor, mit der er den Beruf gemeinsam ausübt" a.byOwnOrPartner,
  a.serviceCond,
  .fact "Der Prüfer hat in verantwortlicher Position bei der internen Revision mitgewirkt" a.internalAudit]

def Auswahl.rule_319_3_1_3_c (a : Auswahl) : Guard := .all [
  a.base src_319_3_1_3_c,
  .check "Der Prüfer ist Wirtschaftsprüfer oder vereidigter Buchprüfer" (a.natural),
  .fact "Der Tatbestand liegt beim Prüfer oder einer Person vor, mit der er den Beruf gemeinsam ausübt" a.byOwnOrPartner,
  a.serviceCond,
  .fact "Der Prüfer hat Unternehmensleitungs- oder Finanzdienstleistungen erbracht" a.management]

def Auswahl.rule_319_3_1_3_d (a : Auswahl) : Guard := .all [
  a.base src_319_3_1_3_d,
  .check "Der Prüfer ist Wirtschaftsprüfer oder vereidigter Buchprüfer" (a.natural),
  .fact "Der Tatbestand liegt beim Prüfer oder einer Person vor, mit der er den Beruf gemeinsam ausübt" a.byOwnOrPartner,
  a.serviceCond,
  .fact "Der Prüfer hat eigenständige versicherungsmathematische oder Bewertungsleistungen erbracht" a.valuation]

def Auswahl.rule_319_3_1_4 (a : Auswahl) : Guard := .all [
  a.base src_319_3_1_4,
  .check "Der Prüfer ist Wirtschaftsprüfer oder vereidigter Buchprüfer" (a.natural),
  .fact "Der Tatbestand liegt beim Prüfer oder einer Person vor, mit der er den Beruf gemeinsam ausübt" a.byOwnOrPartner,
  .fact "Der Prüfer beschäftigt bei der Prüfung eine Person, die nach Nummer 1 bis 3 nicht Prüfer sein darf" a.employsExcluded]

def Auswahl.rule_319_3_1_5 (a : Auswahl) : Guard := .all [
  a.base src_319_3_1_5,
  .check "Der Prüfer ist Wirtschaftsprüfer oder vereidigter Buchprüfer" (a.natural),
  .fact "Der Tatbestand liegt beim Prüfer oder einer Person vor, mit der er den Beruf gemeinsam ausübt" a.byOwnOrPartner,
  .check "Die Gesellschaft stellte in den letzten fünf Jahren jeweils mehr als 30 vom Hundert der Gesamteinnahmen" (a.revenueShares.length == 5 && a.revenueShares.all (30 < ·)),
  .fact "Dies ist auch im laufenden Geschäftsjahr zu erwarten" a.expectedCurrent,
  .check "Es ist keine Ausnahmegenehmigung erteilt" (!a.exemptionGranted)]

def Auswahl.rule_319_3_1_5_exemption (a : Auswahl) : Guard := .all [
  a.base src_319_3_1_5_exemption,
  .check "Der Prüfer ist Wirtschaftsprüfer oder vereidigter Buchprüfer" (a.natural),
  .fact "Es liegt ein Härtefall vor" a.hardship,
  .check "Eine befristete Ausnahmegenehmigung ist erteilt" (a.exemptionGranted)]

def Auswahl.rule_319_3_1 (a : Auswahl) : Guard := .all [
  a.base src_319_3_1,
  .check "Der Prüfer ist Wirtschaftsprüfer oder vereidigter Buchprüfer" (a.natural),
  .fact "Der Tatbestand liegt beim Prüfer oder einer Person vor, mit der er den Beruf gemeinsam ausübt" a.byOwnOrPartner,
  .any [a.rule_319_3_1_1,
    a.rule_319_3_1_2,
    a.rule_319_3_1_3,
    a.rule_319_3_1_4,
    a.rule_319_3_1_5]]

def Auswahl.rule_319_3_2 (a : Auswahl) : Guard := .all [
  a.base src_319_3_2,
  .check "Der Prüfer ist Wirtschaftsprüfer oder vereidigter Buchprüfer" (a.natural),
  .any [.fact "Der Ehegatte erfüllt Nummer 1" a.spouseNr1,
    .fact "Der Ehegatte erfüllt Nummer 2" a.spouseNr2,
    .fact "Der Ehegatte erfüllt Nummer 3" a.spouseNr3]]

def Auswahl.rule_319_4_1 (a : Auswahl) : Guard := .all [
  a.base src_319_4_1,
  .check "Der Prüfer ist Wirtschaftsprüfungs- oder Buchprüfungsgesellschaft" (a.juridical),
  .any [.fact "Die Gesellschaft selbst ist ausgeschlossen" a.firmOwn,
    .fact "Ein gesetzlicher Vertreter ist ausgeschlossen" a.firmLegalRep,
    .fact "Ein Gesellschafter mit mehr als 20 vom Hundert der Stimmrechte ist ausgeschlossen" a.firmBigShareholder,
    .fact "Ein verbundenes Unternehmen ist ausgeschlossen" a.firmAffiliated,
    .fact "Ein verantwortlich beschäftigter Gesellschafter ist ausgeschlossen" a.firmResponsible,
    .fact "Eine andere beschäftigte Person mit Einfluss auf das Ergebnis ist ausgeschlossen" a.firmInfluencer]]

def Auswahl.rule_319_4_2 (a : Auswahl) : Guard := .all [
  a.base src_319_4_2,
  .check "Der Prüfer ist Wirtschaftsprüfungs- oder Buchprüfungsgesellschaft" (a.juridical),
  .any [.fact "Ein Aufsichtsratsmitglied ist nach Absatz 3 Satz 1 Nummer 2 ausgeschlossen" a.boardGround,
    .all [.check "Mehrere Gesellschafter besitzen zusammen mehr als 20 vom Hundert der Stimmrechte" (20 < a.groupedPercent), .fact "Sie sind einzeln oder zusammen ausgeschlossen" a.groupedGround]]]

def Auswahl.excludedAny (a : Auswahl) : Guard := .any [a.rule_319_2_1, a.rule_319_3_1, a.rule_319_3_2, a.rule_319_4_1, a.rule_319_4_2]

def Auswahl.rule_319_5_1 (a : Auswahl) : Guard := .all [
  a.base src_319_5_1,
  .check "Der Prüfer ist Abschlussprüfer des Konzernabschlusses" (a.groupAuditor),
  a.excludedAny]

def Auswahl.rule_319b_1_3 (a : Auswahl) : Guard := .all [
  a.base src_319b_1_3,
  .all [.fact "Personen wirken bei der Berufsausübung zur Verfolgung gemeinsamer wirtschaftlicher Interessen zusammen" a.commonInterests, .fact "Das Zusammenwirken besteht für eine gewisse Dauer" a.someDuration]]

def Auswahl.rule_319b_1_1 (a : Auswahl) : Guard := .all [
  a.base src_319b_1_1,
  a.rule_319b_1_3,
  .fact "Ein Netzwerkmitglied erfüllt einen Ausschlussgrund nach § 319 Absatz 2, 3 Satz 1 Nummer 1, 2, 4, Absatz 3 Satz 2 oder Absatz 4" a.networkGround,
  .neg (.fact "Das Netzwerkmitglied kann auf das Ergebnis keinen Einfluss nehmen" a.cannotInfluence)]

def Auswahl.rule_319b_1_2 (a : Auswahl) : Guard := .all [
  a.base src_319b_1_2,
  a.rule_319b_1_3,
  .fact "Ein Netzwerkmitglied erfüllt § 319 Absatz 3 Satz 1 Nummer 3" a.networkNr3]

def Auswahl.rule_319b_2_1 (a : Auswahl) : Guard := .all [
  a.base src_319b_2_1,
  .check "Der Prüfer ist Abschlussprüfer des Konzernabschlusses" (a.groupAuditor),
  .any [a.rule_319b_1_1,
    a.rule_319b_1_2]]

def Auswahl.findings (a : Auswahl) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "auditors-may-be-auditors-and-audit-firms" [src_319_1_1] "Der Prüfer ist Wirtschaftsprüfer oder Wirtschaftsprüfungsgesellschaft" a.rule_319_1_1,
   b "sworn-book-auditors-for-medium-companies" [src_319_1_2] "Ein vereidigter Buchprüfer prüft eine mittelgroße GmbH oder Personenhandelsgesellschaft" a.rule_319_1_2,
   b "professional-register-extract-within-six-weeks" [src_319_1_3] "Der Prüfer verfügt über den Berufsregisterauszug, bei erstmaliger Prüfung spätestens sechs Wochen nach Annahme" a.rule_319_1_3,
   b "deletion-of-the-entry-reported-promptly" [src_319_1_4] "Eine Löschung der Eintragung ist angezeigt, oder es gab keine" a.rule_319_1_4,
   b "excluded-on-grounds-of-bias" [src_319_2_1] "Der Prüfer ist wegen der Besorgnis der Befangenheit ausgeschlossen" a.rule_319_2_1,
   b "shares-or-financial-interests" [src_319_3_1_1] "Der Prüfer hat Anteile oder finanzielle Interessen an der Gesellschaft oder einem verbundenen Unternehmen" a.rule_319_3_1_1,
   b "officer-or-employee-of-the-company" [src_319_3_1_2] "Der Prüfer ist gesetzlicher Vertreter, Aufsichtsratsmitglied oder Arbeitnehmer der Gesellschaft oder eines verbundenen Unternehmens" a.rule_319_3_1_2,
   b "services-beyond-the-audit" [src_319_3_1_3] "Der Prüfer hat über die Prüfung hinaus mitgewirkt oder Leistungen erbracht, die nicht von untergeordneter Bedeutung sind" a.rule_319_3_1_3,
   b "bookkeeping-or-preparation-of-the-accounts" [src_319_3_1_3_a] "Der Prüfer hat bei der Buchführung oder Aufstellung mitgewirkt" a.rule_319_3_1_3_a,
   b "internal-audit-in-a-responsible-position" [src_319_3_1_3_b] "Der Prüfer hat in verantwortlicher Position bei der internen Revision mitgewirkt" a.rule_319_3_1_3_b,
   b "management-or-financial-services" [src_319_3_1_3_c] "Der Prüfer hat Unternehmensleitungs- oder Finanzdienstleistungen erbracht" a.rule_319_3_1_3_c,
   b "actuarial-or-valuation-services" [src_319_3_1_3_d] "Der Prüfer hat eigenständige versicherungsmathematische oder Bewertungsleistungen erbracht" a.rule_319_3_1_3_d,
   b "employs-a-person-who-is-excluded" [src_319_3_1_4] "Der Prüfer beschäftigt bei der Prüfung eine nach den Nummern 1 bis 3 ausgeschlossene Person" a.rule_319_3_1_4,
   b "more-than-thirty-percent-of-revenue-from-the-client" [src_319_3_1_5] "Der Prüfer bezog fünf Jahre lang mehr als 30 vom Hundert seiner Einnahmen von der Gesellschaft" a.rule_319_3_1_5,
   b "chamber-may-grant-temporary-exemptions" [src_319_3_1_5_exemption] "Die Wirtschaftsprüferkammer hat zur Vermeidung eines Härtefalls eine befristete Ausnahme erteilt" a.rule_319_3_1_5_exemption,
   b "excluded-in-particular-on-the-grounds-of-paragraph-3" [src_319_3_1] "Der Prüfer ist wegen eines der Gründe der Nummern 1 bis 5 ausgeschlossen" a.rule_319_3_1,
   b "spouse-or-partner-meets-a-ground" [src_319_3_2] "Der Ehegatte oder Lebenspartner erfüllt einen Ausschlussgrund nach Satz 1 Nummer 1, 2 oder 3" a.rule_319_3_2,
   b "audit-firm-excluded-through-its-persons" [src_319_4_1] "Die Prüfungsgesellschaft ist ausgeschlossen, weil sie selbst oder eine ihrer Personen nach Absatz 2 oder 3 ausgeschlossen ist" a.rule_319_4_1,
   b "also-through-board-members-and-grouped-shareholders" [src_319_4_2] "Die Prüfungsgesellschaft ist wegen eines Aufsichtsratsmitglieds oder mehrerer Gesellschafter mit zusammen mehr als 20 vom Hundert ausgeschlossen" a.rule_319_4_2,
   b "same-grounds-for-the-group-auditor" [src_319_5_1] "Der Konzernabschlussprüfer ist nach den Absätzen 2 bis 4 ausgeschlossen" a.rule_319_5_1,
   b "a-network-is-a-lasting-cooperation-for-common-interests" [src_319b_1_3] "Ein Netzwerk liegt vor" a.rule_319b_1_3,
   b "network-member-with-a-ground-excludes-the-auditor" [src_319b_1_1] "Ein Netzwerkmitglied erfüllt einen Ausschlussgrund und kann auf das Ergebnis Einfluss nehmen" a.rule_319b_1_1,
   b "network-member-with-a-service-ground-excludes-the-auditor" [src_319b_1_2] "Ein Netzwerkmitglied erfüllt den Ausschlussgrund der Nummer 3" a.rule_319b_1_2,
   b "same-for-the-group-auditor" [src_319b_2_1] "Der Konzernabschlussprüfer ist wegen seines Netzwerks ausgeschlossen" a.rule_319b_2_1]


/-! ### § 318: Bestellung und Abberufung -/

inductive Wahlorgan where
  | gesellschafter | muttergesellschafter | sonstige
  deriving BEq, DecidableEq

inductive Antragsteller where
  | vertreter | aufsichtsrat | gesellschafter | behoerde | sonstige
  deriving BEq, DecidableEq

/-- Bestellung und Abberufung des Abschlussprüfers (§ 318). -/
structure Mandat extends Ctx where
  groupAudit : Bool := false
  elector : Wahlorgan := .gesellschafter
  form : Rechtsform := .ag
  contractDeviates : Bool := false
  electedBeforeYearEnd : Bool := false
  mandateGiven : Bool := false
  mandatePrompt : Evidence := .unknown
  revoked : Bool := false
  otherByCourt : Bool := false
  restriction : Bool := false
  restrictionApplied : Bool := false
  otherAppointed : Bool := false
  isParentAuditor : Bool := false
  applicant : Antragsteller := .vertreter
  /-- Anteil am Grundkapital oder an den Stimmrechten in vom Tausend. -/
  sharePermille : Nat := 0
  marketValue : Nat := 0
  personGround : Evidence := .unknown
  procedureBreach : Evidence := .unknown
  courtAppointed : Bool := false
  applicationDays : Nat := 0
  isStockholder : Bool := false
  objected : Bool := false
  laterGround : Evidence := .unknown
  daysAfterKnowledge : Nat := 0
  holdingMonths : Nat := 0
  stateSupervised : Evidence := .unknown
  afterCertificate : Bool := false
  declined : Evidence := .unknown
  replacementElected : Bool := false
  applicationFiled : Bool := false

def Mandat.applicantEligible (a : Mandat) : Bool :=
  match a.applicant with
  | .vertreter | .aufsichtsrat => true
  | .gesellschafter => 50 ≤ a.sharePermille || 500000 ≤ a.marketValue
  | _ => false

def Mandat.rule_318_1_1 (a : Mandat) : Guard := .all [
  a.base src_318_1_1,
  .check "Der Wahlberechtigte hat gewählt" (if a.groupAudit then a.elector == .muttergesellschafter else a.elector == .gesellschafter)]

def Mandat.rule_318_1_2 (a : Mandat) : Guard := .all [
  a.base src_318_1_2,
  .check "Die Gesellschaft ist GmbH oder Gesellschaft nach § 264a" (a.form == .gmbh || a.form == .phg),
  .check "Der Gesellschaftsvertrag weicht ab" (a.contractDeviates)]

def Mandat.rule_318_1_3 (a : Mandat) : Guard := .all [
  a.base src_318_1_3,
  .check "Die Wahl liegt vor Ablauf des Geschäftsjahrs" (a.electedBeforeYearEnd)]

def Mandat.rule_318_1_4 (a : Mandat) : Guard := .all [
  a.base src_318_1_4,
  .check "Der Auftrag ist erteilt" (a.mandateGiven),
  .fact "Die Erteilung folgt unverzüglich" a.mandatePrompt]

def Mandat.rule_318_1_5 (a : Mandat) : Guard := .all [
  a.base src_318_1_5,
  .any [.check "Der Auftrag ist nicht widerrufen" (!a.revoked),
    .check "Ein anderer Prüfer ist nach Absatz 3 bestellt" (a.otherByCourt)]]

def Mandat.rule_318_1a_1 (a : Mandat) : Guard := .all [
  a.base src_318_1a_1,
  .any [.check "Es besteht keine beschränkende Vereinbarung" (!a.restriction),
    .check "Die Vereinbarung wird nicht angewandt" (!a.restrictionApplied)]]

def Mandat.rule_318_2_1 (a : Mandat) : Guard := .all [
  a.base src_318_2_1,
  .check "Es geht um den Konzernabschluss" (a.groupAudit),
  .any [.check "Ein anderer Prüfer ist bestellt" (a.otherAppointed),
    .check "Der Prüfer des Mutterunternehmens gilt als bestellt" (a.isParentAuditor)]]

def Mandat.rule_318_3_1 (a : Mandat) : Guard := .all [
  a.base src_318_3_1,
  .check "Der Antragsteller ist berechtigt (Vertreter, Aufsichtsrat oder ein Zwanzigstel beziehungsweise 500 000 Euro Börsenwert)" (a.applicantEligible),
  .any [.fact "Ein Grund in der Person liegt vor" a.personGround,
    .fact "Die Vorschriften sind nicht eingehalten" a.procedureBreach],
  .check "Das Gericht hat bestellt" (a.courtAppointed)]

def Mandat.rule_318_3_1_1 (a : Mandat) : Guard := .all [
  a.base src_318_3_1_1,
  .fact "Ein Ausschlussgrund oder Verstoß gegen die Verordnung (EU) Nr. 537/2014 besteht" a.personGround]

def Mandat.rule_318_3_1_2 (a : Mandat) : Guard := .all [
  a.base src_318_3_1_2,
  .fact "Die Vorschriften der Verordnung (EU) Nr. 537/2014 sind nicht eingehalten" a.procedureBreach]

def Mandat.rule_318_3_2 (a : Mandat) : Guard := .all [
  a.base src_318_3_2,
  .check "Der Antrag ist binnen 14 Tagen nach der Wahl gestellt" (a.applicationDays ≤ 14),
  .any [.check "Der Antragsteller ist kein Aktionär" (!a.isStockholder),
    .check "Der Aktionär hat Widerspruch erklärt" (a.objected)]]

def Mandat.rule_318_3_3 (a : Mandat) : Guard := .all [
  a.base src_318_3_3,
  .fact "Der Grund wird erst nach der Wahl bekannt oder tritt dann ein" a.laterGround,
  .check "Der Antrag ist binnen 14 Tagen nach Kenntnis gestellt" (a.daysAfterKnowledge ≤ 14)]

def Mandat.rule_318_3_4 (a : Mandat) : Guard := .all [
  a.base src_318_3_4,
  .check "Der Antragsteller ist Aktionär" (a.isStockholder),
  .check "Die Haltedauer beträgt mindestens drei Monate" (3 ≤ a.holdingMonths)]

def Mandat.rule_318_3_6 (a : Mandat) : Guard := .all [
  a.base src_318_3_6,
  .fact "Die Gesellschaft unterliegt staatlicher Aufsicht" a.stateSupervised,
  .check "Antragsteller ist die Aufsichtsbehörde" (a.applicant == .behoerde)]

def Mandat.rule_318_3_7 (a : Mandat) : Guard := .all [
  a.base src_318_3_7,
  .check "Der Bestätigungsvermerk ist noch nicht erteilt" (!a.afterCertificate)]

def Mandat.rule_318_4_1 (a : Mandat) : Guard := .all [
  a.base src_318_4_1,
  .check "Es ist bis Ablauf des Geschäftsjahrs nicht gewählt" (!a.electedBeforeYearEnd),
  .check "Antragsteller sind Vertreter, Aufsichtsrat oder ein Gesellschafter" (a.applicant == .vertreter || a.applicant == .aufsichtsrat || a.applicant == .gesellschafter),
  .check "Das Gericht hat bestellt" (a.courtAppointed)]

def Mandat.rule_318_4_2 (a : Mandat) : Guard := .all [
  a.base src_318_4_2,
  .fact "Der gewählte Prüfer hat abgelehnt, ist weggefallen oder verhindert" a.declined,
  .check "Ein anderer Prüfer ist nicht gewählt" (!a.replacementElected),
  .check "Das Gericht hat bestellt" (a.courtAppointed)]

def Mandat.rule_318_4_3 (a : Mandat) : Guard := .all [
  a.base src_318_4_3,
  .check "Es ist kein Prüfer gewählt" (!a.electedBeforeYearEnd),
  .check "Der Antrag ist gestellt" (a.applicationFiled)]

def Mandat.findings (a : Mandat) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "auditor-is-elected-by-the-shareholders" [src_318_1_1] "Der Prüfer ist von den Gesellschaftern, beim Konzernabschluss von denen des Mutterunternehmens, gewählt" a.rule_318_1_1,
   b "articles-of-a-limited-company-may-provide-otherwise" [src_318_1_2] "Der Gesellschaftsvertrag einer GmbH oder Personenhandelsgesellschaft bestimmt etwas anderes" a.rule_318_1_2,
   b "auditor-should-be-elected-before-the-year-ends" [src_318_1_3] "Der Prüfer ist vor Ablauf des Geschäftsjahrs gewählt" a.rule_318_1_3,
   b "mandate-is-given-promptly-after-the-election" [src_318_1_4] "Der Prüfungsauftrag ist unverzüglich nach der Wahl erteilt" a.rule_318_1_4,
   b "mandate-revoked-only-after-a-court-appointment" [src_318_1_5] "Der Auftrag ist nicht widerrufen oder ein anderer Prüfer ist gerichtlich bestellt" a.rule_318_1_5,
   b "agreements-restricting-the-choice-are-void" [src_318_1a_1] "Eine beschränkende Vereinbarung besteht nicht oder wird nicht angewandt" a.rule_318_1a_1,
   b "group-auditor-is-the-parents-auditor-unless-another-is-appointed" [src_318_2_1] "Der Prüfer des Mutterunternehmens gilt als Konzernabschlussprüfer, wenn kein anderer bestellt ist" a.rule_318_2_1,
   b "court-appoints-another-auditor-on-application" [src_318_3_1] "Auf Antrag eines Berechtigten ist ein anderer Prüfer gerichtlich bestellt" a.rule_318_3_1,
   b "ground-in-the-person-of-the-elected-auditor" [src_318_3_1_1] "Ein Grund in der Person des gewählten Prüfers liegt vor" a.rule_318_3_1_1,
   b "breach-of-the-rules-on-appointment-or-term" [src_318_3_1_2] "Die Vorschriften zur Bestellung oder Laufzeit sind nicht eingehalten" a.rule_318_3_1_2,
   b "application-within-two-weeks-of-the-election" [src_318_3_2] "Der Antrag ist binnen vierzehn Tagen gestellt; Aktionäre haben Widerspruch erklärt" a.rule_318_3_2,
   b "later-ground-two-weeks-after-knowledge" [src_318_3_3] "Bei später bekannt gewordenem Grund ist der Antrag binnen vierzehn Tagen nach Kenntnis gestellt" a.rule_318_3_3,
   b "stockholders-held-the-shares-for-three-months" [src_318_3_4] "Der Aktionär hält die Aktien seit mindestens drei Monaten vor der Wahl" a.rule_318_3_4,
   b "supervisory-authority-may-apply" [src_318_3_6] "Die Aufsichtsbehörde hat den Antrag gestellt" a.rule_318_3_6,
   b "no-application-after-the-certificate" [src_318_3_7] "Der Antrag ist vor Erteilung des Bestätigungsvermerks gestellt" a.rule_318_3_7,
   b "court-appoints-if-no-auditor-was-elected-by-year-end" [src_318_4_1] "Bis Ablauf des Geschäftsjahrs wurde kein Prüfer gewählt; das Gericht hat auf Antrag bestellt" a.rule_318_4_1,
   b "court-appoints-if-the-elected-auditor-drops-out" [src_318_4_2] "Der gewählte Prüfer ist weggefallen und kein anderer gewählt; das Gericht hat bestellt" a.rule_318_4_2,
   b "legal-representatives-must-apply" [src_318_4_3] "Die gesetzlichen Vertreter haben den Antrag gestellt" a.rule_318_4_3]


/-! ### § 317: Gegenstand und Umfang -/

/-- Gegenstand und Umfang der Prüfung (§ 317). -/
structure Umfang extends Ctx where
  bookkeepingIncluded : Bool := false
  coversLaw : Bool := false
  coversStatutes : Bool := false
  planDetects : Bool := false
  reportExamined : Bool := false
  risksExamined : Bool := false
  separateReportPath : Evidence := .unknown
  supplementMonths : Nat := 0
  groupAudit : Bool := false
  includedChecked : Bool := false
  otherAuditor : Evidence := .unknown
  reviewed : Bool := false
  documented : Bool := false
  listedAG : Evidence := .unknown
  riskSystemAssessed : Bool := false
  standardsApplied : Bool := false

def Umfang.rule_317_1_1 (a : Umfang) : Guard := .all [
  a.base src_317_1_1,
  .check "Die Buchführung ist einbezogen" (a.bookkeepingIncluded)]

def Umfang.rule_317_1_2 (a : Umfang) : Guard := .all [
  a.base src_317_1_2,
  .check "Gesetzliche Vorschriften sind geprüft" (a.coversLaw),
  .check "Ergänzende Bestimmungen sind geprüft" (a.coversStatutes)]

def Umfang.rule_317_1_3 (a : Umfang) : Guard := .all [
  a.base src_317_1_3,
  .check "Die Prüfung ist entsprechend angelegt" (a.planDetects)]

def Umfang.rule_317_2_1 (a : Umfang) : Guard := .all [
  a.base src_317_2_1,
  .check "Der Lagebericht ist geprüft" (a.reportExamined)]

def Umfang.rule_317_2_2 (a : Umfang) : Guard := .all [
  a.base src_317_2_2,
  .check "Chancen und Risiken sind geprüft" (a.risksExamined)]

def Umfang.rule_317_2_5 (a : Umfang) : Guard := .all [
  a.base src_317_2_5,
  .fact "Der gesonderte nichtfinanzielle Bericht wird nach § 289b Absatz 3 Nummer 2 Buchstabe b vorgelegt" a.separateReportPath,
  .check "Die ergänzende Prüfung erfolgt vier Monate nach dem Stichtag" (a.supplementMonths == 4)]

def Umfang.rule_317_3_1 (a : Umfang) : Guard := .all [
  a.base src_317_3_1,
  .check "Es geht um den Konzernabschluss" (a.groupAudit),
  .check "Die zusammengefassten Jahresabschlüsse sind geprüft" (a.includedChecked)]

def Umfang.rule_317_3_2 (a : Umfang) : Guard := .all [
  a.base src_317_3_2,
  .fact "Die Jahresabschlüsse sind von einem anderen Prüfer geprüft" a.otherAuditor,
  .check "Die Arbeit ist überprüft und dokumentiert" (a.reviewed && a.documented)]

def Umfang.rule_317_4_1 (a : Umfang) : Guard := .all [
  a.base src_317_4_1,
  .fact "Die Gesellschaft ist eine börsennotierte Aktiengesellschaft" a.listedAG,
  .check "Das Überwachungssystem ist beurteilt" (a.riskSystemAssessed)]

def Umfang.rule_317_5_1 (a : Umfang) : Guard := .all [
  a.base src_317_5_1,
  .check "Die Prüfungsstandards sind angewandt" (a.standardsApplied)]

def Umfang.findings (a : Umfang) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "bookkeeping-is-included" [src_317_1_1] "Die Buchführung ist in die Prüfung einbezogen" a.rule_317_1_1,
   b "audit-covers-law-and-articles" [src_317_1_2] "Die Prüfung erstreckt sich auf gesetzliche Vorschriften und Satzungsbestimmungen" a.rule_317_1_2,
   b "audit-planned-to-detect-material-misstatements" [src_317_1_3] "Die Prüfung ist so angelegt, dass wesentliche Unrichtigkeiten erkannt werden" a.rule_317_1_3,
   b "management-report-is-examined" [src_317_2_1] "Der Lagebericht ist auf Einklang und zutreffendes Bild geprüft" a.rule_317_2_1,
   b "opportunities-and-risks-are-examined" [src_317_2_2] "Die Darstellung der Chancen und Risiken ist geprüft" a.rule_317_2_2,
   b "supplementary-audit-four-months-after-the-balance-sheet-date" [src_317_2_5] "Bei gesondertem Bericht ist vier Monate nach dem Stichtag ergänzend geprüft" a.rule_317_2_5,
   b "group-auditor-examines-the-included-accounts" [src_317_3_1] "Der Konzernabschlussprüfer prüft auch die zusammengefassten Jahresabschlüsse" a.rule_317_3_1,
   b "work-of-another-auditor-is-reviewed-and-documented" [src_317_3_2] "Die Arbeit eines anderen Prüfers ist überprüft und dokumentiert" a.rule_317_3_2,
   b "risk-monitoring-system-of-a-listed-company" [src_317_4_1] "Bei einer börsennotierten Aktiengesellschaft ist das Überwachungssystem beurteilt" a.rule_317_4_1,
   b "international-auditing-standards-apply" [src_317_5_1] "Die internationalen Prüfungsstandards sind angewandt" a.rule_317_5_1]


/-! ### § 320: Vorlagepflicht und Auskunftsrecht -/

/-- Vorlagepflicht und Auskunftsrecht (§ 320). -/
structure Vorlage extends Ctx where
  promptly : Evidence := .unknown
  docsSubmitted : Bool := false
  accessGranted : Bool := false
  necessary : Evidence := .unknown
  provided : Bool := false
  preparation : Evidence := .unknown
  rightBefore : Bool := false
  affiliatesProvided : Bool := false
  groupDocsSubmitted : Bool := false
  auditHeld : Evidence := .unknown
  reportsSubmitted : Bool := false
  writtenRequest : Bool := false
  predecessorReported : Bool := false
  thirdCountryParent : Evidence := .unknown
  necessaryForGroup : Bool := false
  forwarded : Bool := false

def Vorlage.rule_320_1_1 (a : Vorlage) : Guard := .all [
  a.base src_320_1_1,
  .check "Die Unterlagen sind vorgelegt" (a.docsSubmitted),
  .fact "Die Vorlage erfolgt unverzüglich" a.promptly]

def Vorlage.rule_320_1_2 (a : Vorlage) : Guard := .all [
  a.base src_320_1_2,
  .check "Der Zugang ist gestattet" (a.accessGranted)]

def Vorlage.rule_320_2_1 (a : Vorlage) : Guard := .all [
  a.base src_320_2_1,
  .fact "Die Aufklärungen sind für eine sorgfältige Prüfung notwendig" a.necessary,
  .check "Sie sind erbracht" (a.provided)]

def Vorlage.rule_320_2_2 (a : Vorlage) : Guard := .all [
  a.base src_320_2_2,
  .fact "Die Vorbereitung der Prüfung erfordert es" a.preparation,
  .check "Der Prüfer kann die Rechte vor der Aufstellung ausüben" (a.rightBefore)]

def Vorlage.rule_320_2_3 (a : Vorlage) : Guard := .all [
  a.base src_320_2_3,
  .fact "Es ist für eine sorgfältige Prüfung notwendig" a.necessary,
  .check "Mutter- und Tochterunternehmen erbringen die Auskünfte" (a.affiliatesProvided)]

def Vorlage.rule_320_3_1 (a : Vorlage) : Guard := .all [
  a.base src_320_3_1,
  .check "Die Konzernunterlagen sind vorgelegt" (a.groupDocsSubmitted),
  .any [.neg (.fact "Eine Prüfung hat stattgefunden" a.auditHeld),
    .check "Die Prüfungsberichte sind vorgelegt" (a.reportsSubmitted)]]

def Vorlage.rule_320_4_1 (a : Vorlage) : Guard := .all [
  a.base src_320_4_1,
  .check "Eine schriftliche Anfrage liegt vor" (a.writtenRequest),
  .check "Der bisherige Prüfer hat berichtet" (a.predecessorReported)]

def Vorlage.rule_320_5_1 (a : Vorlage) : Guard := .all [
  a.base src_320_5_1,
  .fact "Das Mutterunternehmen hat seinen Sitz außerhalb der Union und des EWR" a.thirdCountryParent,
  .check "Die Unterlagen sind für die Konzernprüfung erforderlich" (a.necessaryForGroup),
  .check "Sie sind weitergegeben" (a.forwarded)]

def Vorlage.findings (a : Vorlage) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "accounts-submitted-promptly-after-preparation" [src_320_1_1] "Jahresabschluss, Lagebericht und nichtfinanzieller Bericht sind unverzüglich vorgelegt" a.rule_320_1_1,
   b "books-and-assets-may-be-examined" [src_320_1_2] "Dem Prüfer ist die Prüfung der Bücher und Vermögensgegenstände gestattet" a.rule_320_1_2,
   b "auditor-may-demand-explanations-and-evidence" [src_320_2_1] "Notwendige Aufklärungen und Nachweise sind erbracht" a.rule_320_2_1,
   b "rights-already-before-the-accounts-are-prepared" [src_320_2_2] "Die Rechte bestehen schon vor Aufstellung des Jahresabschlusses" a.rule_320_2_2,
   b "rights-also-against-parent-and-subsidiaries" [src_320_2_3] "Die Rechte bestehen auch gegenüber Mutter- und Tochterunternehmen" a.rule_320_2_3,
   b "group-documents-submitted-to-the-group-auditor" [src_320_3_1] "Dem Konzernabschlussprüfer sind Konzernunterlagen und Prüfungsberichte vorgelegt" a.rule_320_3_1,
   b "former-auditor-reports-to-the-new-one" [src_320_4_1] "Der bisherige Prüfer hat auf schriftliche Anfrage berichtet" a.rule_320_4_1,
   b "documents-may-be-passed-to-a-third-country-group-auditor" [src_320_5_1] "Unterlagen sind an den Konzernprüfer eines Drittstaaten-Mutterunternehmens weitergegeben" a.rule_320_5_1]


/-! ### § 321: Prüfungsbericht -/

/-- Prüfungsbericht (§ 321). -/
structure Bericht extends Ctx where
  reportsOnScope : Bool := false
  written : Bool := false
  clear : Bool := false
  positionFirst : Bool := false
  irregularities : Evidence := .unknown
  irregularitiesReported : Bool := false
  mainPartStates : Bool := false
  scopeSection : Bool := false
  independenceConfirmed : Bool := false
  signedDated : Bool := false
  submittedToReps : Bool := false
  boardMandate : Evidence := .unknown
  toBoard : Bool := false
  committeeExists : Evidence := .unknown
  simultaneous : Bool := false

def Bericht.rule_321_1_1 (a : Bericht) : Guard := .all [
  a.base src_321_1_1,
  .check "Der Bericht liegt vor" (a.reportsOnScope)]

def Bericht.rule_321_1_2 (a : Bericht) : Guard := .all [
  a.base src_321_1_2,
  .check "Der Bericht ist schriftlich" (a.written),
  .check "Der Bericht ist klar" (a.clear),
  .check "Die Stellungnahme zur Lage steht vorweg" (a.positionFirst)]

def Bericht.rule_321_1_3 (a : Bericht) : Guard := .all [
  a.base src_321_1_3,
  .any [.neg (.fact "Es wurden Unrichtigkeiten, Verstöße oder Bestandsgefährdungen festgestellt" a.irregularities),
    .check "Sie sind im Bericht dargestellt" (a.irregularitiesReported)]]

def Bericht.rule_321_2_1 (a : Bericht) : Guard := .all [
  a.base src_321_2_1,
  .check "Der Hauptteil enthält die Feststellung" (a.mainPartStates)]

def Bericht.rule_321_3_1 (a : Bericht) : Guard := .all [
  a.base src_321_3_1,
  .check "Der Abschnitt liegt vor" (a.scopeSection)]

def Bericht.rule_321_4a_1 (a : Bericht) : Guard := .all [
  a.base src_321_4a_1,
  .check "Die Bestätigung liegt vor" (a.independenceConfirmed)]

def Bericht.rule_321_5_1 (a : Bericht) : Guard := .all [
  a.base src_321_5_1,
  .check "Der Bericht ist datiert unterzeichnet" (a.signedDated),
  .check "Er ist den gesetzlichen Vertretern vorgelegt" (a.submittedToReps)]

def Bericht.rule_321_5_2 (a : Bericht) : Guard := .all [
  a.base src_321_5_2,
  .fact "Der Aufsichtsrat hat den Auftrag erteilt" a.boardMandate,
  .check "Der Bericht ist dem Aufsichtsrat vorgelegt" (a.toBoard),
  .any [.neg (.fact "Ein Prüfungsausschuss ist eingerichtet" a.committeeExists),
    .check "Die Vorlage erfolgt gleichzeitig" (a.simultaneous)]]

def Bericht.findings (a : Bericht) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "report-on-nature-scope-and-result" [src_321_1_1] "Der Prüfer hat über Art, Umfang und Ergebnis berichtet" a.rule_321_1_1,
   b "written-clear-and-with-a-position-on-the-situation-first" [src_321_1_2] "Der Bericht ist schriftlich, klar und nimmt vorweg zur Lage Stellung" a.rule_321_1_2,
   b "irregularities-and-threats-are-reported" [src_321_1_3] "Festgestellte Unrichtigkeiten und Bestandsgefährdungen sind berichtet, oder es gab keine" a.rule_321_1_3,
   b "main-part-states-whether-the-accounts-comply" [src_321_2_1] "Der Hauptteil stellt die Gesetzmäßigkeit fest" a.rule_321_2_1,
   b "special-section-on-subject-nature-and-scope" [src_321_3_1] "Ein besonderer Abschnitt erläutert Gegenstand, Art und Umfang" a.rule_321_3_1,
   b "independence-is-confirmed" [src_321_4a_1] "Die Unabhängigkeit ist bestätigt" a.rule_321_4a_1,
   b "signed-with-date-and-submitted-to-the-representatives" [src_321_5_1] "Der Bericht ist datiert unterzeichnet und den gesetzlichen Vertretern vorgelegt" a.rule_321_5_1,
   b "mandate-by-the-board-report-also-to-the-committee" [src_321_5_2] "Bei Auftrag durch den Aufsichtsrat ist der Bericht ihm und gleichzeitig dem Prüfungsausschuss vorgelegt" a.rule_321_5_2]


/-! ### § 321a: Offenlegung des Prüfungsberichts -/

inductive Berechtigter where
  | glaeubiger | gesellschafter | sonstige
  deriving BEq, DecidableEq

/-- Offenlegung des Prüfungsberichts in besonderen Fällen (§ 321a). -/
structure Insolvenz extends Ctx where
  procedure : Evidence := .unknown
  requester : Berechtigter := .glaeubiger
  yearsRequested : Nat := 0
  holderClaim : Bool := false
  stockCorp : Bool := false
  holdingPermille : Nat := 0
  holdingValue : Nat := 0
  explained : Bool := false
  disadvantage : Evidence := .unknown
  objectionRaised : Bool := false
  confidentialityPreserved : Bool := false
  secrecyKept : Bool := false
  groupDue : Evidence := .unknown
  groupRulesApplied : Bool := false

def Insolvenz.rule_321a_1_1 (a : Insolvenz) : Guard := .all [
  a.base src_321a_1_1,
  .fact "Ein Insolvenzverfahren ist eröffnet oder mangels Masse abgewiesen" a.procedure,
  .check "Der Antragsteller ist Gläubiger oder Gesellschafter" (a.requester != .sonstige),
  .check "Die Einsicht betrifft höchstens die letzten drei Geschäftsjahre" (1 ≤ a.yearsRequested && a.yearsRequested ≤ 3)]

def Insolvenz.rule_321a_1_2 (a : Insolvenz) : Guard := .all [
  a.base src_321a_1_2,
  .check "Der Anspruch ist gegen den Besitzer gerichtet" (a.holderClaim)]

def Insolvenz.rule_321a_2_1 (a : Insolvenz) : Guard := .all [
  a.base src_321a_2_1,
  .check "Die Gesellschaft ist Aktiengesellschaft oder KGaA" (a.stockCorp),
  .check "Der Antragsteller ist Gesellschafter" (a.requester == .gesellschafter),
  .check "Die Anteile erreichen ein Hundertstel oder 100 000 Euro" (10 ≤ a.holdingPermille || 100000 ≤ a.holdingValue)]

def Insolvenz.rule_321a_2_2 (a : Insolvenz) : Guard := .all [
  a.base src_321a_2_2,
  .check "Der Empfänger ist nach Absatz 1 Satz 1 berechtigt" (a.requester != .sonstige),
  .check "Die Erläuterung ist erfolgt" (a.explained)]

def Insolvenz.rule_321a_3_1 (a : Insolvenz) : Guard := .all [
  a.base src_321a_3_1,
  .fact "Die Offenlegung ist geeignet, der Gesellschaft einen erheblichen Nachteil zuzufügen" a.disadvantage,
  .check "Der Widerspruch ist erhoben" (a.objectionRaised)]

def Insolvenz.rule_321a_3_2 (a : Insolvenz) : Guard := .all [
  a.base src_321a_3_2,
  .check "Die Pflicht ist gewahrt" (a.confidentialityPreserved)]

def Insolvenz.rule_321a_3_3 (a : Insolvenz) : Guard := .all [
  a.base src_321a_3_3,
  .check "Der Einsehende ist nach Absatz 1 Satz 1 berechtigt" (a.requester != .sonstige),
  .check "Er wahrt die Verschwiegenheit" (a.secrecyKept)]

def Insolvenz.rule_321a_4_1 (a : Insolvenz) : Guard := .all [
  a.base src_321a_4_1,
  .fact "Der Schuldner hat einen Konzernabschluss und Konzernlagebericht aufzustellen" a.groupDue,
  .check "Die Absätze sind entsprechend angewandt" (a.groupRulesApplied)]

def Insolvenz.findings (a : Insolvenz) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "creditors-and-shareholders-may-inspect-the-reports-of-three-years" [src_321a_1_1] "Bei Insolvenzeröffnung oder Abweisung mangels Masse ist die Einsicht in die Berichte der letzten drei Geschäftsjahre gewährt" a.rule_321a_1_1,
   b "claim-lies-against-the-holder-of-the-reports" [src_321a_1_2] "Der Anspruch richtet sich gegen den Besitzer der Berichte" a.rule_321a_1_2,
   b "stock-corporation-shareholders-need-one-percent-or-100000-euro" [src_321a_2_1] "Gesellschafter einer AG oder KGaA erreichen ein Hundertstel des Grundkapitals oder 100 000 Euro Börsenwert" a.rule_321a_2_1,
   b "auditor-may-explain-the-report" [src_321a_2_2] "Der Prüfer hat den Bericht gegenüber den Berechtigten erläutert" a.rule_321a_2_2,
   b "administrator-may-object-to-disclosing-secrets" [src_321a_3_1] "Der Insolvenzverwalter oder gesetzliche Vertreter hat der Offenlegung von Geheimnissen widersprochen" a.rule_321a_3_1,
   b "paragraph-323-remains-unaffected" [src_321a_3_2] "Die Verschwiegenheitspflicht nach § 323 bleibt gewahrt" a.rule_321a_3_2,
   b "persons-entitled-to-inspect-keep-the-contents-secret" [src_321a_3_3] "Die Berechtigten wahren die Verschwiegenheit über den Inhalt" a.rule_321a_3_3,
   b "same-rules-for-the-group-accounts" [src_321a_4_1] "Die Absätze 1 bis 3 sind auf den Konzernabschluss angewandt" a.rule_321a_4_1]


/-! ### § 322: Bestätigungsvermerk -/

inductive Ergebnis where
  | uneingeschraenkt | eingeschraenkt | versagtEinwendungen | versagtOhneUrteil
  deriving BEq, DecidableEq

/-- Bestätigungsvermerk (§ 322). -/
structure Vermerk extends Ctx where
  written : Bool := false
  outcomeStated : Bool := false
  outcome : Ergebnis := .uneingeschraenkt
  objections : Evidence := .unknown
  fairViewMaterial : Evidence := .unknown
  unableAfterAll : Evidence := .unknown
  signedPlaceDate : Bool := false
  isFirm : Bool := false
  signedByResponsible : Bool := false

def Vermerk.rule_322_1_1 (a : Vermerk) : Guard := .all [
  a.base src_322_1_1,
  .check "Der Vermerk ist schriftlich erteilt" (a.written)]

def Vermerk.rule_322_2_1 (a : Vermerk) : Guard := .all [
  a.base src_322_2_1,
  .check "Das Ergebnis ist zweifelsfrei angegeben" (a.outcomeStated)]

def Vermerk.rule_322_2_1_1 (a : Vermerk) : Guard := .all [
  a.base src_322_2_1_1,
  .check "Das Ergebnis ist angegeben" (a.outcomeStated),
  .check "Ein uneingeschränkter Bestätigungsvermerk ist erteilt" (a.outcome == .uneingeschraenkt)]

def Vermerk.rule_322_2_1_2 (a : Vermerk) : Guard := .all [
  a.base src_322_2_1_2,
  .check "Das Ergebnis ist angegeben" (a.outcomeStated),
  .check "Ein eingeschränkter Bestätigungsvermerk ist erteilt" (a.outcome == .eingeschraenkt)]

def Vermerk.rule_322_2_1_3 (a : Vermerk) : Guard := .all [
  a.base src_322_2_1_3,
  .check "Das Ergebnis ist angegeben" (a.outcomeStated),
  .check "Der Bestätigungsvermerk ist aufgrund von Einwendungen versagt" (a.outcome == .versagtEinwendungen)]

def Vermerk.rule_322_2_1_4 (a : Vermerk) : Guard := .all [
  a.base src_322_2_1_4,
  .check "Das Ergebnis ist angegeben" (a.outcomeStated),
  .check "Der Bestätigungsvermerk ist versagt, weil kein Prüfungsurteil abgegeben werden kann" (a.outcome == .versagtOhneUrteil)]

def Vermerk.rule_322_4_1 (a : Vermerk) : Guard := .all [
  a.base src_322_4_1,
  .any [.neg (.fact "Es sind Einwendungen zu erheben" a.objections),
    .check "Der Vermerk ist eingeschränkt oder versagt" (a.outcome == .eingeschraenkt || a.outcome == .versagtEinwendungen)]]

def Vermerk.rule_322_4_4 (a : Vermerk) : Guard := .all [
  a.base src_322_4_4,
  .check "Ein eingeschränkter Vermerk ist erteilt" (a.outcome == .eingeschraenkt),
  .fact "Der Abschluss vermittelt im Wesentlichen ein den tatsächlichen Verhältnissen entsprechendes Bild" a.fairViewMaterial]

def Vermerk.rule_322_5_1 (a : Vermerk) : Guard := .all [
  a.base src_322_5_1,
  .fact "Der Prüfer kann nach Ausschöpfung aller Möglichkeiten kein Urteil abgeben" a.unableAfterAll,
  .check "Der Vermerk ist versagt" (a.outcome == .versagtOhneUrteil)]

def Vermerk.rule_322_7_1 (a : Vermerk) : Guard := .all [
  a.base src_322_7_1,
  .check "Ort und Tag sind angegeben" (a.signedPlaceDate)]

def Vermerk.rule_322_7_3 (a : Vermerk) : Guard := .all [
  a.base src_322_7_3,
  .check "Der Prüfer ist eine Prüfungsgesellschaft" (a.isFirm),
  .check "Der verantwortliche Wirtschaftsprüfer hat unterzeichnet" (a.signedByResponsible)]

def Vermerk.findings (a : Vermerk) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "result-summarised-in-writing-in-a-certificate" [src_322_1_1] "Das Ergebnis ist schriftlich in einem Bestätigungsvermerk zusammengefasst" a.rule_322_1_1,
   b "assessment-states-the-outcome-beyond-doubt" [src_322_2_1] "Die Beurteilung ergibt zweifelsfrei, welcher Fall vorliegt" a.rule_322_2_1,
   b "unqualified-certificate" [src_322_2_1_1] "Ein uneingeschränkter Bestätigungsvermerk ist erteilt" a.rule_322_2_1_1,
   b "qualified-certificate" [src_322_2_1_2] "Ein eingeschränkter Bestätigungsvermerk ist erteilt" a.rule_322_2_1_2,
   b "refused-on-the-grounds-of-objections" [src_322_2_1_3] "Der Bestätigungsvermerk ist aufgrund von Einwendungen versagt" a.rule_322_2_1_3,
   b "refused-because-no-opinion-can-be-given" [src_322_2_1_4] "Der Bestätigungsvermerk ist versagt, weil kein Prüfungsurteil abgegeben werden kann" a.rule_322_2_1_4,
   b "objections-lead-to-qualification-or-refusal" [src_322_4_1] "Bei Einwendungen ist die Erklärung eingeschränkt oder versagt" a.rule_322_4_1,
   b "qualification-only-if-the-picture-remains-materially-fair" [src_322_4_4] "Ein eingeschränkter Vermerk ist erteilt und das Bild entspricht im Wesentlichen den Verhältnissen" a.rule_322_4_4,
   b "refusal-if-no-opinion-can-be-given" [src_322_5_1] "Der Vermerk ist versagt, weil trotz Ausschöpfung aller Möglichkeiten kein Urteil möglich ist" a.rule_322_5_1,
   b "signed-with-place-and-date" [src_322_7_1] "Der Vermerk ist mit Ort und Tag unterzeichnet" a.rule_322_7_1,
   b "audit-firm-signs-through-the-responsible-auditor" [src_322_7_3] "Eine Prüfungsgesellschaft hat durch den verantwortlichen Wirtschaftsprüfer unterzeichnet" a.rule_322_7_3]


/-! ### § 323: Verantwortlichkeit -/

inductive Vorsatz where
  | fahrlaessig | grobFahrlaessig | vorsaetzlich
  deriving BEq, DecidableEq

/-- Kategorie nach § 316a Satz 2: Nummer 1, Nummer 2 oder 3, sonstige. -/
inductive Kategorie where
  | nummer1 | nummer23 | sonstige
  deriving BEq, DecidableEq

/-- Verantwortlichkeit des Abschlussprüfers (§ 323); Beträge in Euro. -/
structure Haftung extends Ctx where
  breach : Evidence := .unknown
  intent : Vorsatz := .fahrlaessig
  cat : Kategorie := .sonstige
  damage : Nat := 0
  awarded : Nat := 0
  multiple : Bool := false
  isFirm : Bool := false
  confidentialToBoard : Bool := false
  clause : Bool := false
  clauseApplied : Bool := false

/-- Höchstbetrag je Prüfung; `none` bedeutet unbeschränkt. -/
def Haftung.cap (a : Haftung) : Option Nat :=
  match a.intent, a.cat with
  | .vorsaetzlich, _ => none
  | .grobFahrlaessig, .nummer1 => none
  | .grobFahrlaessig, .nummer23 => some 32000000
  | .grobFahrlaessig, .sonstige => some 12000000
  | _, .nummer1 => some 16000000
  | _, .nummer23 => some 4000000
  | _, .sonstige => some 1500000

def Haftung.limited (a : Haftung) : Nat :=
  match a.cap with
  | none => a.damage
  | some c => min a.damage c

def Haftung.rule_323_1_3 (a : Haftung) : Guard := .all [
  a.base src_323_1_3,
  .fact "Der Prüfer hat seine Pflichten verletzt" a.breach,
  .check "Ein Schaden ist entstanden und Ersatz zuerkannt" (0 < a.damage && 0 < a.awarded)]

def Haftung.rule_323_2_1_1 (a : Haftung) : Guard := .all [
  a.base src_323_2_1_1,
  .check "Die Kategorie stimmt" (a.cat == .nummer1),
  .check "Es liegt einfache Fahrlässigkeit vor" (a.intent == .fahrlaessig),
  .check "Der zuerkannte Betrag entspricht dem Höchstbetrag von 16 Millionen Euro" (a.awarded == a.limited)]

def Haftung.rule_323_2_1_2 (a : Haftung) : Guard := .all [
  a.base src_323_2_1_2,
  .check "Die Kategorie stimmt" (a.cat == .nummer23),
  .check "Es liegt einfache Fahrlässigkeit vor" (a.intent == .fahrlaessig),
  .check "Der zuerkannte Betrag entspricht dem Höchstbetrag von 4 Millionen Euro" (a.awarded == a.limited)]

def Haftung.rule_323_2_1_3 (a : Haftung) : Guard := .all [
  a.base src_323_2_1_3,
  .check "Die Kategorie stimmt" (a.cat == .sonstige),
  .check "Es liegt einfache Fahrlässigkeit vor" (a.intent == .fahrlaessig),
  .check "Der zuerkannte Betrag entspricht dem Höchstbetrag von 1,5 Millionen Euro" (a.awarded == a.limited)]

def Haftung.rule_323_2_2 (a : Haftung) : Guard := .all [
  a.base src_323_2_2,
  .check "Vorsatz oder grobe Fahrlässigkeit bei Nummer 1" (a.intent == .vorsaetzlich || (a.intent == .grobFahrlaessig && a.cat == .nummer1)),
  .check "Der zuerkannte Betrag entspricht dem Schaden" (a.awarded == a.damage)]

def Haftung.rule_323_2_3 (a : Haftung) : Guard := .all [
  a.base src_323_2_3,
  .check "Kategorie Nummer 2 oder 3 und grobe Fahrlässigkeit" (a.cat == .nummer23 && a.intent == .grobFahrlaessig),
  .check "Der zuerkannte Betrag entspricht dem Höchstbetrag" (a.awarded == a.limited)]

def Haftung.rule_323_2_4 (a : Haftung) : Guard := .all [
  a.base src_323_2_4,
  .check "Sonstige Gesellschaft und grobe Fahrlässigkeit" (a.cat == .sonstige && a.intent == .grobFahrlaessig),
  .check "Der zuerkannte Betrag entspricht dem Höchstbetrag" (a.awarded == a.limited)]

def Haftung.rule_323_2_5 (a : Haftung) : Guard := .all [
  a.base src_323_2_5,
  .check "Mehrere Personen oder Handlungen" (a.multiple),
  .check "Der Gesamtbetrag entspricht dem Höchstbetrag" (a.awarded == a.limited)]

def Haftung.rule_323_3_1 (a : Haftung) : Guard := .all [
  a.base src_323_3_1,
  .check "Der Prüfer ist eine Prüfungsgesellschaft" (a.isFirm),
  .check "Die Verschwiegenheit gilt auch gegenüber dem Aufsichtsrat" (a.confidentialToBoard)]

def Haftung.rule_323_4_1 (a : Haftung) : Guard := .all [
  a.base src_323_4_1,
  .any [.check "Es besteht keine Klausel" (!a.clause),
    .check "Die Klausel wird nicht angewandt" (!a.clauseApplied)]]

def Haftung.findings (a : Haftung) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "damages-for-a-breach-of-duty" [src_323_1_3] "Wegen einer Pflichtverletzung ist Schadensersatz zuerkannt" a.rule_323_1_3,
   b "cap-for-public-interest-entities-of-number-1" [src_323_2_1_1] "Bei leichter Fahrlässigkeit ist der Ersatz auf 16 Millionen Euro je Prüfung beschränkt" a.rule_323_2_1_1,
   b "cap-for-public-interest-entities-of-numbers-2-and-3" [src_323_2_1_2] "Bei leichter Fahrlässigkeit ist der Ersatz auf 4 Millionen Euro je Prüfung beschränkt" a.rule_323_2_1_2,
   b "cap-for-other-companies" [src_323_2_1_3] "Bei leichter Fahrlässigkeit ist der Ersatz auf 1,5 Millionen Euro je Prüfung beschränkt" a.rule_323_2_1_3,
   b "no-cap-for-intent-or-gross-negligence-of-number-1" [src_323_2_2] "Bei Vorsatz oder grober Fahrlässigkeit bei Nummer 1 ist der volle Schaden ersetzt" a.rule_323_2_2,
   b "gross-negligence-cap-of-32-million-for-number-2" [src_323_2_3] "Bei grober Fahrlässigkeit gilt für Nummer 2 ein Höchstbetrag von 32 Millionen Euro" a.rule_323_2_3,
   b "gross-negligence-cap-of-12-million-for-number-3" [src_323_2_4] "Bei grober Fahrlässigkeit gilt für sonstige Gesellschaften ein Höchstbetrag von 12 Millionen Euro" a.rule_323_2_4,
   b "caps-apply-to-several-persons-and-acts" [src_323_2_5] "Die Höchstgrenze gilt auch bei mehreren Beteiligten oder Handlungen" a.rule_323_2_5,
   b "audit-firm-keeps-secrecy-also-towards-its-own-board" [src_323_3_1] "Die Prüfungsgesellschaft wahrt Verschwiegenheit auch gegenüber ihrem Aufsichtsrat" a.rule_323_3_1,
   b "liability-cannot-be-excluded-by-contract" [src_323_4_1] "Eine vertragliche Haftungsbeschränkung besteht nicht oder wird nicht angewandt" a.rule_323_4_1]


/-! ### § 324: Prüfungsausschuss -/

/-- Prüfungsausschuss (§ 324). -/
structure Ausschuss extends Ctx where
  publicInterest : Evidence := .unknown
  hasBoard : Evidence := .unknown
  committeeSet : Bool := false
  abs : Evidence := .unknown
  creditInst : Evidence := .unknown
  debtOnly : Evidence := .unknown
  /-- Nominalwert der Schuldtitel in Euro. -/
  nominalValue : Nat := 0
  prospectus : Evidence := .unknown
  fund : Evidence := .unknown
  annexExplains : Bool := false
  electedByShareholders : Bool := false
  independent : Nat := 0
  total : Nat := 0
  chairIndependent : Bool := false
  chairManaging : Bool := false
  noBoardCompetent : Evidence := .unknown
  proposalMade : Bool := false

def Ausschuss.rule_324_1_2_1 (a : Ausschuss) : Guard := .all [
  a.base src_324_1_2_1,
  .fact "Die Kapitalgesellschaft ist ein Unternehmen von öffentlichem Interesse" a.publicInterest,
  .neg (.fact "Die Gesellschaft hat einen Aufsichts- oder Verwaltungsrat nach § 100 Absatz 5 AktG" a.hasBoard),
  .fact "Der ausschließliche Zweck ist die Ausgabe besicherter Wertpapiere" a.abs]

def Ausschuss.rule_324_1_2_2 (a : Ausschuss) : Guard := .all [
  a.base src_324_1_2_2,
  .fact "Die Kapitalgesellschaft ist ein Unternehmen von öffentlichem Interesse" a.publicInterest,
  .neg (.fact "Die Gesellschaft hat einen Aufsichts- oder Verwaltungsrat nach § 100 Absatz 5 AktG" a.hasBoard),
  .fact "Die Gesellschaft ist Kreditinstitut" a.creditInst,
  .fact "Sie nimmt den organisierten Markt nur durch Schuldtitel in Anspruch" a.debtOnly,
  .check "Der Nominalwert übersteigt 100 Millionen Euro nicht" (a.nominalValue ≤ 100000000),
  .neg (.fact "Es besteht eine Prospektpflicht" a.prospectus)]

def Ausschuss.rule_324_1_2_3 (a : Ausschuss) : Guard := .all [
  a.base src_324_1_2_3,
  .fact "Die Kapitalgesellschaft ist ein Unternehmen von öffentlichem Interesse" a.publicInterest,
  .neg (.fact "Die Gesellschaft hat einen Aufsichts- oder Verwaltungsrat nach § 100 Absatz 5 AktG" a.hasBoard),
  .fact "Die Gesellschaft ist Investmentvermögen" a.fund]

def Ausschuss.rule_324_1_1 (a : Ausschuss) : Guard := .all [
  a.base src_324_1_1,
  .fact "Die Kapitalgesellschaft ist ein Unternehmen von öffentlichem Interesse" a.publicInterest,
  .neg (.fact "Die Gesellschaft hat einen Aufsichts- oder Verwaltungsrat nach § 100 Absatz 5 AktG" a.hasBoard),
  .any [a.rule_324_1_2_1,
    a.rule_324_1_2_2,
    a.rule_324_1_2_3,
    .check "Der Prüfungsausschuss ist eingerichtet" (a.committeeSet)]]

def Ausschuss.rule_324_1_3 (a : Ausschuss) : Guard := .all [
  a.base src_324_1_3,
  .fact "Der Fall des Satzes 2 Nummer 1 liegt vor" a.abs,
  .check "Der Anhang legt es dar" (a.annexExplains)]

def Ausschuss.rule_324_2_1 (a : Ausschuss) : Guard := .all [
  a.base src_324_2_1,
  .check "Die Gesellschafter haben gewählt" (a.electedByShareholders)]

def Ausschuss.rule_324_2_2 (a : Ausschuss) : Guard := .all [
  a.base src_324_2_2,
  .check "Mehr als die Hälfte der Mitglieder ist unabhängig" (2 * a.independent > a.total),
  .check "Der Vorsitzende ist unabhängig" (a.chairIndependent)]

def Ausschuss.rule_324_2_3 (a : Ausschuss) : Guard := .all [
  a.base src_324_2_3,
  .check "Der Vorsitzende führt nicht die Geschäfte" (!a.chairManaging)]

def Ausschuss.rule_324_2_5 (a : Ausschuss) : Guard := .all [
  a.base src_324_2_5,
  .fact "Es gibt keinen zuständigen Aufsichts- oder Verwaltungsrat" a.noBoardCompetent,
  .check "Der Vorschlag ist gemacht" (a.proposalMade)]

def Ausschuss.findings (a : Ausschuss) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "exemption-for-asset-backed-issuers" [src_324_1_2_1] "Die Gesellschaft gibt ausschließlich besicherte Wertpapiere aus und ist befreit" a.rule_324_1_2_1,
   b "exemption-for-credit-institutions-with-small-debt-issues" [src_324_1_2_2] "Ein Kreditinstitut mit Schuldtiteln bis 100 Millionen Euro und ohne Prospektpflicht ist befreit" a.rule_324_1_2_2,
   b "exemption-for-investment-funds" [src_324_1_2_3] "Die Gesellschaft ist ein Investmentvermögen und befreit" a.rule_324_1_2_3,
   b "public-interest-entities-without-a-board-need-a-committee" [src_324_1_1] "Ein Prüfungsausschuss ist eingerichtet, oder die Gesellschaft ist befreit" a.rule_324_1_1,
   b "annex-explains-the-missing-committee" [src_324_1_3] "Der Anhang legt dar, warum kein Prüfungsausschuss eingerichtet wird" a.rule_324_1_3,
   b "members-are-elected-by-the-shareholders" [src_324_2_1] "Die Mitglieder sind von den Gesellschaftern gewählt" a.rule_324_2_1,
   b "majority-and-chair-are-independent" [src_324_2_2] "Die Mehrheit der Mitglieder und der Vorsitzende sind unabhängig" a.rule_324_2_2,
   b "chair-is-not-entrusted-with-management" [src_324_2_3] "Der Vorsitzende ist nicht mit der Geschäftsführung betraut" a.rule_324_2_3,
   b "committee-proposes-the-auditor" [src_324_2_5] "Der Prüfungsausschuss hat den Wahlvorschlag gemacht" a.rule_324_2_5]


namespace Examples

def evaluation : Moment := ⟨date("2026-12-15"), 0⟩

def ctx : Ctx :=
  { name := "Jahresabschluss 2025", atTime := evaluation, pinnedVersionApplies := .yes }

def pf : Pflicht :=
  { ctx with
    size := .gross, capCompany := .yes, annualAudited := true, annualAdopted := true, groupDue := .yes, groupAudited := true, groupApproved := true,
    changedAfterReport := .yes, reaudited := true, reported := true, certSupplemented := true, issuer := .yes, capCompany327a := .no,
    reproductionReaudited := true, separateDue := .yes, separateRulesApplied := true, separateAudited := true, separateApproved := true,
    sameAuditor := true, reportsCombined := true }

def au : Auswahl :=
  { ctx with
    kind := .wp, size := .gross, form := .ag, extractAtAcceptance := true, deletion := .no, bias := .no, byOwnOrPartner := .yes,
    interestInClient := .no, holdingInRelated := .no, positionInClient := .no, positionInRelated := .no, bookkeeping := .no, internalAudit := .no,
    management := .no, valuation := .no, serviceMinor := .no, firmRole := .no, employsExcluded := .no, revenueShares := [10, 12, 8, 9, 11],
    expectedCurrent := .no, hardship := .no, spouseNr1 := .no, spouseNr2 := .no, spouseNr3 := .no, firmOwn := .no, firmLegalRep := .no,
    firmBigShareholder := .no, firmAffiliated := .no, firmResponsible := .no, firmInfluencer := .no, boardGround := .no, groupedGround := .no,
    networkGround := .no, networkNr3 := .no, cannotInfluence := .no, commonInterests := .no, someDuration := .no }

def md : Mandat :=
  { ctx with
    groupAudit := false, elector := .gesellschafter, form := .ag, contractDeviates := false, electedBeforeYearEnd := true, mandateGiven := true,
    mandatePrompt := .yes, revoked := false, otherByCourt := false, restriction := false, restrictionApplied := false, otherAppointed := false,
    isParentAuditor := false, applicant := .vertreter, personGround := .yes, procedureBreach := .no, courtAppointed := true, applicationDays := 10,
    isStockholder := false, objected := false, laterGround := .no, daysAfterKnowledge := 0, holdingMonths := 0, stateSupervised := .no,
    afterCertificate := false, declined := .no, replacementElected := false, applicationFiled := true }

def um : Umfang :=
  { ctx with
    bookkeepingIncluded := true, coversLaw := true, coversStatutes := true, planDetects := true, reportExamined := true, risksExamined := true,
    separateReportPath := .yes, supplementMonths := 4, groupAudit := true, includedChecked := true, otherAuditor := .yes, reviewed := true,
    documented := true, listedAG := .yes, riskSystemAssessed := true, standardsApplied := true }

def vl : Vorlage :=
  { ctx with
    promptly := .yes, docsSubmitted := true, accessGranted := true, necessary := .yes, provided := true, preparation := .yes, rightBefore := true,
    affiliatesProvided := true, groupDocsSubmitted := true, auditHeld := .yes, reportsSubmitted := true, writtenRequest := true,
    predecessorReported := true, thirdCountryParent := .yes, necessaryForGroup := true, forwarded := true }

def bd : Bericht :=
  { ctx with
    reportsOnScope := true, written := true, clear := true, positionFirst := true, irregularities := .yes, irregularitiesReported := true,
    mainPartStates := true, scopeSection := true, independenceConfirmed := true, signedDated := true, submittedToReps := true,
    boardMandate := .yes, toBoard := true, committeeExists := .yes, simultaneous := true }

def is : Insolvenz :=
  { ctx with
    procedure := .yes, requester := .glaeubiger, yearsRequested := 3, holderClaim := true, stockCorp := false, holdingPermille := 0, holdingValue := 0,
    explained := true, disadvantage := .yes, objectionRaised := true, confidentialityPreserved := true, secrecyKept := true,
    groupDue := .yes, groupRulesApplied := true }

def vm : Vermerk :=
  { ctx with
    written := true, outcomeStated := true, outcome := .uneingeschraenkt, objections := .no, fairViewMaterial := .yes, unableAfterAll := .no,
    signedPlaceDate := true, isFirm := true, signedByResponsible := true }

def hf : Haftung :=
  { ctx with
    breach := .yes, intent := .fahrlaessig, cat := .sonstige, damage := 5000000, awarded := 1500000, multiple := false, isFirm := true,
    confidentialToBoard := true, clause := false, clauseApplied := false }

def ac : Ausschuss :=
  { ctx with
    publicInterest := .yes, hasBoard := .no, committeeSet := true, abs := .no, creditInst := .no, debtOnly := .no, nominalValue := 0,
    prospectus := .yes, fund := .no, annexExplains := false, electedByShareholders := true, independent := 2, total := 3,
    chairIndependent := true, chairManaging := false, noBoardCompetent := .yes, proposalMade := true }


private def mkCase (note id description : String) (findings : List (Branch String)) (t : Option Tick) : PackageCase :=
  ⟨"hgb-statutory-audit-" ++ id, description, findings, t, [], [note]⟩

def in_pflicht_full : Pflicht := pf
def case_pflicht_full : PackageCase := mkCase "Geprüft ist die Prüfungspflicht nach § 316 und ihre Anwendung auf den Einzelabschluss nach § 324a; die Größenklasse ist Eingabe, Verfahrensstände sind Eingaben." "pflicht-full" "Eine große Kapitalgesellschaft ist geprüft, Konzern- und Einzelabschluss ebenfalls, nachträgliche Änderungen sind erneut geprüft." (in_pflicht_full.findings) in_pflicht_full.atTime.tick?
def in_pflicht_small_unaudited : Pflicht := ({ pf with size := .klein, annualAudited := false } : Pflicht)
def case_pflicht_small_unaudited : PackageCase := mkCase "Geprüft ist die Prüfungspflicht nach § 316 und ihre Anwendung auf den Einzelabschluss nach § 324a; die Größenklasse ist Eingabe, Verfahrensstände sind Eingaben." "pflicht-small-unaudited" "Eine kleine Gesellschaft ist nicht geprüft; eine Prüfungspflicht besteht nicht." (in_pflicht_small_unaudited.findings) in_pflicht_small_unaudited.atTime.tick?
def in_pflicht_medium_unaudited_adopted : Pflicht := ({ pf with size := .mittel, annualAudited := false } : Pflicht)
def case_pflicht_medium_unaudited_adopted : PackageCase := mkCase "Geprüft ist die Prüfungspflicht nach § 316 und ihre Anwendung auf den Einzelabschluss nach § 324a; die Größenklasse ist Eingabe, Verfahrensstände sind Eingaben." "pflicht-medium-unaudited-adopted" "Eine mittelgroße Gesellschaft ist ungeprüft und der Jahresabschluss festgestellt." (in_pflicht_medium_unaudited_adopted.findings) in_pflicht_medium_unaudited_adopted.atTime.tick?
def in_pflicht_medium_unaudited_not_adopted : Pflicht := ({ pf with size := .mittel, annualAudited := false, annualAdopted := false } : Pflicht)
def case_pflicht_medium_unaudited_not_adopted : PackageCase := mkCase "Geprüft ist die Prüfungspflicht nach § 316 und ihre Anwendung auf den Einzelabschluss nach § 324a; die Größenklasse ist Eingabe, Verfahrensstände sind Eingaben." "pflicht-medium-unaudited-not-adopted" "Eine mittelgroße Gesellschaft ist ungeprüft; der Jahresabschluss ist nicht festgestellt." (in_pflicht_medium_unaudited_not_adopted.findings) in_pflicht_medium_unaudited_not_adopted.atTime.tick?
def in_pflicht_not_a_capital_company : Pflicht := ({ pf with capCompany := .no } : Pflicht)
def case_pflicht_not_a_capital_company : PackageCase := mkCase "Geprüft ist die Prüfungspflicht nach § 316 und ihre Anwendung auf den Einzelabschluss nach § 324a; die Größenklasse ist Eingabe, Verfahrensstände sind Eingaben." "pflicht-not-a-capital-company" "Es handelt sich nicht um eine Kapitalgesellschaft." (in_pflicht_not_a_capital_company.findings) in_pflicht_not_a_capital_company.atTime.tick?
def in_pflicht_capital_company_unknown : Pflicht := ({ pf with capCompany := .unknown } : Pflicht)
def case_pflicht_capital_company_unknown : PackageCase := mkCase "Geprüft ist die Prüfungspflicht nach § 316 und ihre Anwendung auf den Einzelabschluss nach § 324a; die Größenklasse ist Eingabe, Verfahrensstände sind Eingaben." "pflicht-capital-company-unknown" "Ob eine Kapitalgesellschaft vorliegt, ist nicht festgestellt." (in_pflicht_capital_company_unknown.findings) in_pflicht_capital_company_unknown.atTime.tick?
def in_pflicht_group_unaudited_approved : Pflicht := ({ pf with groupAudited := false } : Pflicht)
def case_pflicht_group_unaudited_approved : PackageCase := mkCase "Geprüft ist die Prüfungspflicht nach § 316 und ihre Anwendung auf den Einzelabschluss nach § 324a; die Größenklasse ist Eingabe, Verfahrensstände sind Eingaben." "pflicht-group-unaudited-approved" "Der Konzernabschluss ist ungeprüft und gebilligt." (in_pflicht_group_unaudited_approved.findings) in_pflicht_group_unaudited_approved.atTime.tick?
def in_pflicht_group_unaudited_not_approved : Pflicht := ({ pf with groupAudited := false, groupApproved := false } : Pflicht)
def case_pflicht_group_unaudited_not_approved : PackageCase := mkCase "Geprüft ist die Prüfungspflicht nach § 316 und ihre Anwendung auf den Einzelabschluss nach § 324a; die Größenklasse ist Eingabe, Verfahrensstände sind Eingaben." "pflicht-group-unaudited-not-approved" "Der Konzernabschluss ist ungeprüft und nicht gebilligt." (in_pflicht_group_unaudited_not_approved.findings) in_pflicht_group_unaudited_not_approved.atTime.tick?
def in_pflicht_group_accounts_not_due : Pflicht := ({ pf with groupDue := .no } : Pflicht)
def case_pflicht_group_accounts_not_due : PackageCase := mkCase "Geprüft ist die Prüfungspflicht nach § 316 und ihre Anwendung auf den Einzelabschluss nach § 324a; die Größenklasse ist Eingabe, Verfahrensstände sind Eingaben." "pflicht-group-accounts-not-due" "Es ist kein Konzernabschluss aufzustellen." (in_pflicht_group_accounts_not_due.findings) in_pflicht_group_accounts_not_due.atTime.tick?
def in_pflicht_changed_not_audited_again : Pflicht := ({ pf with reaudited := false } : Pflicht)
def case_pflicht_changed_not_audited_again : PackageCase := mkCase "Geprüft ist die Prüfungspflicht nach § 316 und ihre Anwendung auf den Einzelabschluss nach § 324a; die Größenklasse ist Eingabe, Verfahrensstände sind Eingaben." "pflicht-changed-not-audited-again" "Die Unterlagen sind nach dem Bericht geändert und nicht erneut geprüft." (in_pflicht_changed_not_audited_again.findings) in_pflicht_changed_not_audited_again.atTime.tick?
def in_pflicht_changed_without_supplement : Pflicht := ({ pf with certSupplemented := false } : Pflicht)
def case_pflicht_changed_without_supplement : PackageCase := mkCase "Geprüft ist die Prüfungspflicht nach § 316 und ihre Anwendung auf den Einzelabschluss nach § 324a; die Größenklasse ist Eingabe, Verfahrensstände sind Eingaben." "pflicht-changed-without-supplement" "Der Bestätigungsvermerk ist nach der Änderung nicht ergänzt." (in_pflicht_changed_without_supplement.findings) in_pflicht_changed_without_supplement.atTime.tick?
def in_pflicht_unchanged : Pflicht := ({ pf with changedAfterReport := .no, reaudited := false, reported := false, certSupplemented := false, reproductionReaudited := false } : Pflicht)
def case_pflicht_unchanged : PackageCase := mkCase "Geprüft ist die Prüfungspflicht nach § 316 und ihre Anwendung auf den Einzelabschluss nach § 324a; die Größenklasse ist Eingabe, Verfahrensstände sind Eingaben." "pflicht-unchanged" "Die Unterlagen sind nach dem Bericht nicht geändert." (in_pflicht_unchanged.findings) in_pflicht_unchanged.atTime.tick?
def in_pflicht_change_unknown : Pflicht := ({ pf with changedAfterReport := .unknown, reaudited := false, reported := false, reproductionReaudited := false } : Pflicht)
def case_pflicht_change_unknown : PackageCase := mkCase "Geprüft ist die Prüfungspflicht nach § 316 und ihre Anwendung auf den Einzelabschluss nach § 324a; die Größenklasse ist Eingabe, Verfahrensstände sind Eingaben." "pflicht-change-unknown" "Ob die Unterlagen geändert sind, ist nicht festgestellt." (in_pflicht_change_unknown.findings) in_pflicht_change_unknown.atTime.tick?
def in_pflicht_reproduction_not_audited_again : Pflicht := ({ pf with reproductionReaudited := false } : Pflicht)
def case_pflicht_reproduction_not_audited_again : PackageCase := mkCase "Geprüft ist die Prüfungspflicht nach § 316 und ihre Anwendung auf den Einzelabschluss nach § 324a; die Größenklasse ist Eingabe, Verfahrensstände sind Eingaben." "pflicht-reproduction-not-audited-again" "Die Wiedergabe für die Offenlegung ist nicht erneut geprüft." (in_pflicht_reproduction_not_audited_again.findings) in_pflicht_reproduction_not_audited_again.atTime.tick?
def in_pflicht_issuer_under_327a : Pflicht := ({ pf with capCompany327a := .yes } : Pflicht)
def case_pflicht_issuer_under_327a : PackageCase := mkCase "Geprüft ist die Prüfungspflicht nach § 316 und ihre Anwendung auf den Einzelabschluss nach § 324a; die Größenklasse ist Eingabe, Verfahrensstände sind Eingaben." "pflicht-issuer-under-327a" "Der Emittent ist Kapitalgesellschaft im Sinne des § 327a." (in_pflicht_issuer_under_327a.findings) in_pflicht_issuer_under_327a.atTime.tick?
def in_pflicht_not_an_issuer : Pflicht := ({ pf with issuer := .no } : Pflicht)
def case_pflicht_not_an_issuer : PackageCase := mkCase "Geprüft ist die Prüfungspflicht nach § 316 und ihre Anwendung auf den Einzelabschluss nach § 324a; die Größenklasse ist Eingabe, Verfahrensstände sind Eingaben." "pflicht-not-an-issuer" "Die Gesellschaft ist kein Inlandsemittent." (in_pflicht_not_an_issuer.findings) in_pflicht_not_an_issuer.atTime.tick?
def in_pflicht_separate_accounts_not_due : Pflicht := ({ pf with separateDue := .no } : Pflicht)
def case_pflicht_separate_accounts_not_due : PackageCase := mkCase "Geprüft ist die Prüfungspflicht nach § 316 und ihre Anwendung auf den Einzelabschluss nach § 324a; die Größenklasse ist Eingabe, Verfahrensstände sind Eingaben." "pflicht-separate-accounts-not-due" "Es ist kein Einzelabschluss nach § 325 Absatz 2a aufzustellen." (in_pflicht_separate_accounts_not_due.findings) in_pflicht_separate_accounts_not_due.atTime.tick?
def in_pflicht_separate_rules_not_applied : Pflicht := ({ pf with separateRulesApplied := false } : Pflicht)
def case_pflicht_separate_rules_not_applied : PackageCase := mkCase "Geprüft ist die Prüfungspflicht nach § 316 und ihre Anwendung auf den Einzelabschluss nach § 324a; die Größenklasse ist Eingabe, Verfahrensstände sind Eingaben." "pflicht-separate-rules-not-applied" "Die Prüfungsvorschriften sind auf den Einzelabschluss nicht angewandt." (in_pflicht_separate_rules_not_applied.findings) in_pflicht_separate_rules_not_applied.atTime.tick?
def in_pflicht_separate_unaudited_approved : Pflicht := ({ pf with separateAudited := false } : Pflicht)
def case_pflicht_separate_unaudited_approved : PackageCase := mkCase "Geprüft ist die Prüfungspflicht nach § 316 und ihre Anwendung auf den Einzelabschluss nach § 324a; die Größenklasse ist Eingabe, Verfahrensstände sind Eingaben." "pflicht-separate-unaudited-approved" "Der Einzelabschluss ist ungeprüft und gebilligt." (in_pflicht_separate_unaudited_approved.findings) in_pflicht_separate_unaudited_approved.atTime.tick?
def in_pflicht_separate_unaudited_not_approved : Pflicht := ({ pf with separateAudited := false, separateApproved := false } : Pflicht)
def case_pflicht_separate_unaudited_not_approved : PackageCase := mkCase "Geprüft ist die Prüfungspflicht nach § 316 und ihre Anwendung auf den Einzelabschluss nach § 324a; die Größenklasse ist Eingabe, Verfahrensstände sind Eingaben." "pflicht-separate-unaudited-not-approved" "Der Einzelabschluss ist ungeprüft und nicht gebilligt." (in_pflicht_separate_unaudited_not_approved.findings) in_pflicht_separate_unaudited_not_approved.atTime.tick?
def in_pflicht_different_auditor : Pflicht := ({ pf with sameAuditor := false } : Pflicht)
def case_pflicht_different_auditor : PackageCase := mkCase "Geprüft ist die Prüfungspflicht nach § 316 und ihre Anwendung auf den Einzelabschluss nach § 324a; die Größenklasse ist Eingabe, Verfahrensstände sind Eingaben." "pflicht-different-auditor" "Der Einzelabschluss hat einen anderen Prüfer als der Jahresabschluss." (in_pflicht_different_auditor.findings) in_pflicht_different_auditor.atTime.tick?
def in_pflicht_reports_separate : Pflicht := ({ pf with reportsCombined := false } : Pflicht)
def case_pflicht_reports_separate : PackageCase := mkCase "Geprüft ist die Prüfungspflicht nach § 316 und ihre Anwendung auf den Einzelabschluss nach § 324a; die Größenklasse ist Eingabe, Verfahrensstände sind Eingaben." "pflicht-reports-separate" "Die Prüfungsberichte sind nicht zusammengefasst." (in_pflicht_reports_separate.findings) in_pflicht_reports_separate.atTime.tick?
def in_pflicht_other_version : Pflicht := ({ pf with pinnedVersionApplies := .no } : Pflicht)
def case_pflicht_other_version : PackageCase := mkCase "Geprüft ist die Prüfungspflicht nach § 316 und ihre Anwendung auf den Einzelabschluss nach § 324a; die Größenklasse ist Eingabe, Verfahrensstände sind Eingaben." "pflicht-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_pflicht_other_version.findings) in_pflicht_other_version.atTime.tick?

def in_auswahl_clean_auditor : Auswahl := au
def case_auswahl_clean_auditor : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-clean-auditor" "Ein Wirtschaftsprüfer mit Registerauszug ohne jeden Ausschlussgrund." (in_auswahl_clean_auditor.findings) in_auswahl_clean_auditor.atTime.tick?
def in_auswahl_sworn_auditor_medium_gmbh : Auswahl := ({ au with kind := .vbp, size := .mittel, form := .gmbh } : Auswahl)
def case_auswahl_sworn_auditor_medium_gmbh : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-sworn-auditor-medium-gmbh" "Ein vereidigter Buchprüfer prüft eine mittelgroße GmbH." (in_auswahl_sworn_auditor_medium_gmbh.findings) in_auswahl_sworn_auditor_medium_gmbh.atTime.tick?
def in_auswahl_sworn_auditor_large_company : Auswahl := ({ au with kind := .vbp } : Auswahl)
def case_auswahl_sworn_auditor_large_company : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-sworn-auditor-large-company" "Ein vereidigter Buchprüfer prüft eine große Gesellschaft." (in_auswahl_sworn_auditor_large_company.findings) in_auswahl_sworn_auditor_large_company.atTime.tick?
def in_auswahl_sworn_auditor_medium_stock_corporation : Auswahl := ({ au with kind := .vbp, size := .mittel, form := .ag } : Auswahl)
def case_auswahl_sworn_auditor_medium_stock_corporation : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-sworn-auditor-medium-stock-corporation" "Ein vereidigter Buchprüfer prüft eine mittelgroße Aktiengesellschaft." (in_auswahl_sworn_auditor_medium_stock_corporation.findings) in_auswahl_sworn_auditor_medium_stock_corporation.atTime.tick?
def in_auswahl_not_an_auditor : Auswahl := ({ au with kind := .sonstige } : Auswahl)
def case_auswahl_not_an_auditor : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-not-an-auditor" "Der Prüfer ist weder Wirtschaftsprüfer noch Buchprüfer." (in_auswahl_not_an_auditor.findings) in_auswahl_not_an_auditor.atTime.tick?
def in_auswahl_extract_42_days_after_first_audit : Auswahl := ({ au with extractAtAcceptance := false, firstAudit := true, extractAfterDays := some 42 } : Auswahl)
def case_auswahl_extract_42_days_after_first_audit : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-extract-42-days-after-first-audit" "Erstprüfung: Der Auszug liegt 42 Tage nach Annahme vor." (in_auswahl_extract_42_days_after_first_audit.findings) in_auswahl_extract_42_days_after_first_audit.atTime.tick?
def in_auswahl_extract_43_days_after_first_audit : Auswahl := ({ au with extractAtAcceptance := false, firstAudit := true, extractAfterDays := some 43 } : Auswahl)
def case_auswahl_extract_43_days_after_first_audit : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-extract-43-days-after-first-audit" "Erstprüfung: Der Auszug liegt 43 Tage nach Annahme vor." (in_auswahl_extract_43_days_after_first_audit.findings) in_auswahl_extract_43_days_after_first_audit.atTime.tick?
def in_auswahl_extract_late_in_repeat_audit : Auswahl := ({ au with extractAtAcceptance := false, firstAudit := false, extractAfterDays := some 10 } : Auswahl)
def case_auswahl_extract_late_in_repeat_audit : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-extract-late-in-repeat-audit" "Keine Erstprüfung: Der Auszug liegt nicht bei Annahme vor." (in_auswahl_extract_late_in_repeat_audit.findings) in_auswahl_extract_late_in_repeat_audit.atTime.tick?
def in_auswahl_deletion_notified : Auswahl := ({ au with deletion := .yes, deletionNotified := true } : Auswahl)
def case_auswahl_deletion_notified : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-deletion-notified" "Die Eintragung ist gelöscht; die Löschung ist angezeigt." (in_auswahl_deletion_notified.findings) in_auswahl_deletion_notified.atTime.tick?
def in_auswahl_deletion_not_notified : Auswahl := ({ au with deletion := .yes, deletionNotified := false } : Auswahl)
def case_auswahl_deletion_not_notified : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-deletion-not-notified" "Die Eintragung ist gelöscht; die Löschung ist nicht angezeigt." (in_auswahl_deletion_not_notified.findings) in_auswahl_deletion_not_notified.atTime.tick?
def in_auswahl_deletion_unknown : Auswahl := ({ au with deletion := .unknown } : Auswahl)
def case_auswahl_deletion_unknown : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-deletion-unknown" "Ob die Eintragung gelöscht ist, ist nicht festgestellt." (in_auswahl_deletion_unknown.findings) in_auswahl_deletion_unknown.atTime.tick?
def in_auswahl_bias : Auswahl := ({ au with bias := .yes } : Auswahl)
def case_auswahl_bias : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-bias" "Es besteht die Besorgnis der Befangenheit." (in_auswahl_bias.findings) in_auswahl_bias.atTime.tick?
def in_auswahl_bias_unknown : Auswahl := ({ au with bias := .unknown } : Auswahl)
def case_auswahl_bias_unknown : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-bias-unknown" "Ob Besorgnis der Befangenheit besteht, ist nicht festgestellt." (in_auswahl_bias_unknown.findings) in_auswahl_bias_unknown.atTime.tick?
def in_auswahl_interest_in_the_client : Auswahl := ({ au with interestInClient := .yes } : Auswahl)
def case_auswahl_interest_in_the_client : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-interest-in-the-client" "Der Prüfer hält Anteile an der geprüften Gesellschaft." (in_auswahl_interest_in_the_client.findings) in_auswahl_interest_in_the_client.atTime.tick?
def in_auswahl_holding_in_an_affiliate : Auswahl := ({ au with holdingInRelated := .yes, relatedAffiliate := true } : Auswahl)
def case_auswahl_holding_in_an_affiliate : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-holding-in-an-affiliate" "Der Prüfer ist an einem verbundenen Unternehmen beteiligt." (in_auswahl_holding_in_an_affiliate.findings) in_auswahl_holding_in_an_affiliate.atTime.tick?
def in_auswahl_holding_in_a_company_with_21_percent : Auswahl := ({ au with holdingInRelated := .yes, clientStakePercent := 21 } : Auswahl)
def case_auswahl_holding_in_a_company_with_21_percent : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-holding-in-a-company-with-21-percent" "Der Prüfer ist an einem Unternehmen beteiligt, an dem die Gesellschaft 21 vom Hundert hält." (in_auswahl_holding_in_a_company_with_21_percent.findings) in_auswahl_holding_in_a_company_with_21_percent.atTime.tick?
def in_auswahl_holding_in_a_company_with_20_percent : Auswahl := ({ au with holdingInRelated := .yes, clientStakePercent := 20 } : Auswahl)
def case_auswahl_holding_in_a_company_with_20_percent : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-holding-in-a-company-with-20-percent" "Die Gesellschaft hält nur 20 vom Hundert am Unternehmen des Prüfers." (in_auswahl_holding_in_a_company_with_20_percent.findings) in_auswahl_holding_in_a_company_with_20_percent.atTime.tick?
def in_auswahl_officer_of_the_client : Auswahl := ({ au with positionInClient := .yes } : Auswahl)
def case_auswahl_officer_of_the_client : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-officer-of-the-client" "Der Prüfer ist Aufsichtsratsmitglied der geprüften Gesellschaft." (in_auswahl_officer_of_the_client.findings) in_auswahl_officer_of_the_client.atTime.tick?
def in_auswahl_employee_of_a_company_with_25_percent : Auswahl := ({ au with positionInRelated := .yes, clientStakePercent := 25 } : Auswahl)
def case_auswahl_employee_of_a_company_with_25_percent : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-employee-of-a-company-with-25-percent" "Der Prüfer ist Arbeitnehmer eines Unternehmens, an dem die Gesellschaft 25 vom Hundert hält." (in_auswahl_employee_of_a_company_with_25_percent.findings) in_auswahl_employee_of_a_company_with_25_percent.atTime.tick?
def in_auswahl_ground_not_with_the_auditor_or_partner : Auswahl := ({ au with byOwnOrPartner := .no, interestInClient := .yes } : Auswahl)
def case_auswahl_ground_not_with_the_auditor_or_partner : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-ground-not-with-the-auditor-or-partner" "Der Anteilsbesitz liegt weder beim Prüfer noch bei einem Berufsgenossen." (in_auswahl_ground_not_with_the_auditor_or_partner.findings) in_auswahl_ground_not_with_the_auditor_or_partner.atTime.tick?
def in_auswahl_bookkeeping_service : Auswahl := ({ au with bookkeeping := .yes } : Auswahl)
def case_auswahl_bookkeeping_service : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-bookkeeping-service" "Der Prüfer hat bei der Buchführung mitgewirkt." (in_auswahl_bookkeeping_service.findings) in_auswahl_bookkeeping_service.atTime.tick?
def in_auswahl_internal_audit_service : Auswahl := ({ au with internalAudit := .yes } : Auswahl)
def case_auswahl_internal_audit_service : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-internal-audit-service" "Der Prüfer hat die interne Revision verantwortlich geleitet." (in_auswahl_internal_audit_service.findings) in_auswahl_internal_audit_service.atTime.tick?
def in_auswahl_management_service : Auswahl := ({ au with management := .yes } : Auswahl)
def case_auswahl_management_service : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-management-service" "Der Prüfer hat Unternehmensleitungsleistungen erbracht." (in_auswahl_management_service.findings) in_auswahl_management_service.atTime.tick?
def in_auswahl_valuation_service : Auswahl := ({ au with valuation := .yes } : Auswahl)
def case_auswahl_valuation_service : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-valuation-service" "Der Prüfer hat eigenständige Bewertungsleistungen erbracht." (in_auswahl_valuation_service.findings) in_auswahl_valuation_service.atTime.tick?
def in_auswahl_minor_bookkeeping_service : Auswahl := ({ au with bookkeeping := .yes, serviceMinor := .yes } : Auswahl)
def case_auswahl_minor_bookkeeping_service : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-minor-bookkeeping-service" "Die Mitwirkung an der Buchführung ist von untergeordneter Bedeutung." (in_auswahl_minor_bookkeeping_service.findings) in_auswahl_minor_bookkeeping_service.atTime.tick?
def in_auswahl_service_through_a_firm_with_a_role : Auswahl := ({ au with bookkeeping := .yes, viaFirm := true, firmRole := .yes } : Auswahl)
def case_auswahl_service_through_a_firm_with_a_role : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-service-through-a-firm-with-a-role" "Die Buchführung hat ein Unternehmen erbracht, bei dem der Prüfer gesetzlicher Vertreter ist." (in_auswahl_service_through_a_firm_with_a_role.findings) in_auswahl_service_through_a_firm_with_a_role.atTime.tick?
def in_auswahl_service_through_a_firm_with_20_percent : Auswahl := ({ au with bookkeeping := .yes, viaFirm := true, firmVotePercent := 20 } : Auswahl)
def case_auswahl_service_through_a_firm_with_20_percent : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-service-through-a-firm-with-20-percent" "Das Unternehmen gehört dem Prüfer zu 20 vom Hundert der Stimmrechte." (in_auswahl_service_through_a_firm_with_20_percent.findings) in_auswahl_service_through_a_firm_with_20_percent.atTime.tick?
def in_auswahl_service_through_a_firm_with_21_percent : Auswahl := ({ au with bookkeeping := .yes, viaFirm := true, firmVotePercent := 21 } : Auswahl)
def case_auswahl_service_through_a_firm_with_21_percent : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-service-through-a-firm-with-21-percent" "Das Unternehmen gehört dem Prüfer zu 21 vom Hundert der Stimmrechte." (in_auswahl_service_through_a_firm_with_21_percent.findings) in_auswahl_service_through_a_firm_with_21_percent.atTime.tick?
def in_auswahl_service_unknown : Auswahl := ({ au with bookkeeping := .unknown } : Auswahl)
def case_auswahl_service_unknown : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-service-unknown" "Ob der Prüfer bei der Buchführung mitgewirkt hat, ist nicht festgestellt." (in_auswahl_service_unknown.findings) in_auswahl_service_unknown.atTime.tick?
def in_auswahl_employs_an_excluded_person : Auswahl := ({ au with employsExcluded := .yes } : Auswahl)
def case_auswahl_employs_an_excluded_person : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-employs-an-excluded-person" "Der Prüfer beschäftigt eine ausgeschlossene Person bei der Prüfung." (in_auswahl_employs_an_excluded_person.findings) in_auswahl_employs_an_excluded_person.atTime.tick?
def in_auswahl_revenue_dependence : Auswahl := ({ au with revenueShares := [31, 35, 40, 45, 50], expectedCurrent := .yes } : Auswahl)
def case_auswahl_revenue_dependence : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-revenue-dependence" "Fünf Jahre lang mehr als 30 vom Hundert der Einnahmen; weiterhin zu erwarten." (in_auswahl_revenue_dependence.findings) in_auswahl_revenue_dependence.atTime.tick?
def in_auswahl_revenue_exactly_30_percent : Auswahl := ({ au with revenueShares := [31, 31, 31, 31, 30], expectedCurrent := .yes } : Auswahl)
def case_auswahl_revenue_exactly_30_percent : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-revenue-exactly-30-percent" "In einem Jahr genau 30 vom Hundert." (in_auswahl_revenue_exactly_30_percent.findings) in_auswahl_revenue_exactly_30_percent.atTime.tick?
def in_auswahl_revenue_four_years : Auswahl := ({ au with revenueShares := [40, 40, 40, 40], expectedCurrent := .yes } : Auswahl)
def case_auswahl_revenue_four_years : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-revenue-four-years" "Nur vier Jahre mit mehr als 30 vom Hundert." (in_auswahl_revenue_four_years.findings) in_auswahl_revenue_four_years.atTime.tick?
def in_auswahl_revenue_not_expected : Auswahl := ({ au with revenueShares := [40, 40, 40, 40, 40], expectedCurrent := .no } : Auswahl)
def case_auswahl_revenue_not_expected : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-revenue-not-expected" "Die Abhängigkeit ist im laufenden Jahr nicht zu erwarten." (in_auswahl_revenue_not_expected.findings) in_auswahl_revenue_not_expected.atTime.tick?
def in_auswahl_revenue_with_exemption : Auswahl := ({ au with revenueShares := [40, 40, 40, 40, 40], expectedCurrent := .yes, hardship := .yes, exemptionGranted := true } : Auswahl)
def case_auswahl_revenue_with_exemption : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-revenue-with-exemption" "Die Wirtschaftsprüferkammer hat eine Ausnahme wegen eines Härtefalls erteilt." (in_auswahl_revenue_with_exemption.findings) in_auswahl_revenue_with_exemption.atTime.tick?
def in_auswahl_spouse_holds_interest : Auswahl := ({ au with spouseNr1 := .yes } : Auswahl)
def case_auswahl_spouse_holds_interest : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-spouse-holds-interest" "Der Ehegatte erfüllt den Grund der Nummer 1." (in_auswahl_spouse_holds_interest.findings) in_auswahl_spouse_holds_interest.atTime.tick?
def in_auswahl_spouse_unknown : Auswahl := ({ au with spouseNr1 := .unknown } : Auswahl)
def case_auswahl_spouse_unknown : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-spouse-unknown" "Ob der Ehegatte einen Ausschlussgrund erfüllt, ist nicht festgestellt." (in_auswahl_spouse_unknown.findings) in_auswahl_spouse_unknown.atTime.tick?
def in_auswahl_firm_with_an_excluded_representative : Auswahl := ({ au with kind := .wpg, firmLegalRep := .yes } : Auswahl)
def case_auswahl_firm_with_an_excluded_representative : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-firm-with-an-excluded-representative" "Bei einer Prüfungsgesellschaft ist ein gesetzlicher Vertreter ausgeschlossen." (in_auswahl_firm_with_an_excluded_representative.findings) in_auswahl_firm_with_an_excluded_representative.atTime.tick?
def in_auswahl_natural_person_with_a_firm_ground : Auswahl := ({ au with kind := .wp, firmLegalRep := .yes } : Auswahl)
def case_auswahl_natural_person_with_a_firm_ground : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-natural-person-with-a-firm-ground" "Der Prüfer ist eine natürliche Person; die Regel für Gesellschaften greift nicht." (in_auswahl_natural_person_with_a_firm_ground.findings) in_auswahl_natural_person_with_a_firm_ground.atTime.tick?
def in_auswahl_firm_with_an_excluded_board_member : Auswahl := ({ au with kind := .bpg, boardGround := .yes } : Auswahl)
def case_auswahl_firm_with_an_excluded_board_member : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-firm-with-an-excluded-board-member" "Bei einer Buchprüfungsgesellschaft ist ein Aufsichtsratsmitglied ausgeschlossen." (in_auswahl_firm_with_an_excluded_board_member.findings) in_auswahl_firm_with_an_excluded_board_member.atTime.tick?
def in_auswahl_grouped_shareholders_with_21_percent : Auswahl := ({ au with kind := .wpg, groupedPercent := 21, groupedGround := .yes } : Auswahl)
def case_auswahl_grouped_shareholders_with_21_percent : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-grouped-shareholders-with-21-percent" "Mehrere ausgeschlossene Gesellschafter halten zusammen 21 vom Hundert." (in_auswahl_grouped_shareholders_with_21_percent.findings) in_auswahl_grouped_shareholders_with_21_percent.atTime.tick?
def in_auswahl_grouped_shareholders_with_20_percent : Auswahl := ({ au with kind := .wpg, groupedPercent := 20, groupedGround := .yes } : Auswahl)
def case_auswahl_grouped_shareholders_with_20_percent : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-grouped-shareholders-with-20-percent" "Mehrere ausgeschlossene Gesellschafter halten zusammen 20 vom Hundert." (in_auswahl_grouped_shareholders_with_20_percent.findings) in_auswahl_grouped_shareholders_with_20_percent.atTime.tick?
def in_auswahl_group_auditor_with_bias : Auswahl := ({ au with groupAuditor := true, bias := .yes } : Auswahl)
def case_auswahl_group_auditor_with_bias : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-group-auditor-with-bias" "Der Konzernabschlussprüfer ist befangen." (in_auswahl_group_auditor_with_bias.findings) in_auswahl_group_auditor_with_bias.atTime.tick?
def in_auswahl_group_auditor_without_ground : Auswahl := ({ au with groupAuditor := true } : Auswahl)
def case_auswahl_group_auditor_without_ground : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-group-auditor-without-ground" "Der Konzernabschlussprüfer hat keinen Ausschlussgrund." (in_auswahl_group_auditor_without_ground.findings) in_auswahl_group_auditor_without_ground.atTime.tick?
def in_auswahl_network : Auswahl := ({ au with commonInterests := .yes, someDuration := .yes } : Auswahl)
def case_auswahl_network : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-network" "Mehrere Personen wirken dauerhaft zu gemeinsamen wirtschaftlichen Interessen zusammen." (in_auswahl_network.findings) in_auswahl_network.atTime.tick?
def in_auswahl_network_duration_unknown : Auswahl := ({ au with commonInterests := .yes, someDuration := .unknown } : Auswahl)
def case_auswahl_network_duration_unknown : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-network-duration-unknown" "Ob das Zusammenwirken von Dauer ist, ist nicht festgestellt." (in_auswahl_network_duration_unknown.findings) in_auswahl_network_duration_unknown.atTime.tick?
def in_auswahl_network_member_with_a_ground : Auswahl := ({ au with commonInterests := .yes, someDuration := .yes, networkGround := .yes } : Auswahl)
def case_auswahl_network_member_with_a_ground : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-network-member-with-a-ground" "Ein Netzwerkmitglied erfüllt einen Ausschlussgrund." (in_auswahl_network_member_with_a_ground.findings) in_auswahl_network_member_with_a_ground.atTime.tick?
def in_auswahl_network_member_without_influence : Auswahl := ({ au with commonInterests := .yes, someDuration := .yes, networkGround := .yes, cannotInfluence := .yes } : Auswahl)
def case_auswahl_network_member_without_influence : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-network-member-without-influence" "Das Netzwerkmitglied kann auf das Ergebnis keinen Einfluss nehmen." (in_auswahl_network_member_without_influence.findings) in_auswahl_network_member_without_influence.atTime.tick?
def in_auswahl_network_member_with_a_service_ground : Auswahl := ({ au with commonInterests := .yes, someDuration := .yes, networkNr3 := .yes } : Auswahl)
def case_auswahl_network_member_with_a_service_ground : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-network-member-with-a-service-ground" "Ein Netzwerkmitglied erfüllt den Grund der Nummer 3." (in_auswahl_network_member_with_a_service_ground.findings) in_auswahl_network_member_with_a_service_ground.atTime.tick?
def in_auswahl_ground_without_a_network : Auswahl := ({ au with networkGround := .yes } : Auswahl)
def case_auswahl_ground_without_a_network : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-ground-without-a-network" "Es besteht kein Netzwerk." (in_auswahl_ground_without_a_network.findings) in_auswahl_ground_without_a_network.atTime.tick?
def in_auswahl_group_auditor_with_a_network_ground : Auswahl := ({ au with groupAuditor := true, commonInterests := .yes, someDuration := .yes, networkGround := .yes } : Auswahl)
def case_auswahl_group_auditor_with_a_network_ground : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-group-auditor-with-a-network-ground" "Der Konzernabschlussprüfer hat ein Netzwerkmitglied mit Ausschlussgrund." (in_auswahl_group_auditor_with_a_network_ground.findings) in_auswahl_group_auditor_with_a_network_ground.atTime.tick?
def in_auswahl_other_version : Auswahl := ({ au with pinnedVersionApplies := .no } : Auswahl)
def case_auswahl_other_version : PackageCase := mkCase "Geprüft sind Auswahl und Ausschlussgründe des Abschlussprüfers nach §§ 319 und 319b; Tatbestände sind Belege, Prozentsätze und Fristen werden gerechnet." "auswahl-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_auswahl_other_version.findings) in_auswahl_other_version.atTime.tick?

def in_mandat_full : Mandat := md
def case_mandat_full : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-full" "Die Gesellschafter wählen vor Jahresende, der Auftrag ist unverzüglich erteilt, auf Antrag der Vertreter bestellt das Gericht einen anderen Prüfer." (in_mandat_full.findings) in_mandat_full.atTime.tick?
def in_mandat_limited_company_with_deviating_contract : Mandat := ({ md with form := .gmbh, contractDeviates := true, elector := .sonstige } : Mandat)
def case_mandat_limited_company_with_deviating_contract : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-limited-company-with-deviating-contract" "Der Gesellschaftsvertrag einer GmbH bestimmt ein anderes Wahlorgan." (in_mandat_limited_company_with_deviating_contract.findings) in_mandat_limited_company_with_deviating_contract.atTime.tick?
def in_mandat_elected_by_another_body : Mandat := ({ md with elector := .sonstige } : Mandat)
def case_mandat_elected_by_another_body : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-elected-by-another-body" "Ein anderes Organ wählt den Prüfer." (in_mandat_elected_by_another_body.findings) in_mandat_elected_by_another_body.atTime.tick?
def in_mandat_group_auditor_elected_by_parent : Mandat := ({ md with groupAudit := true, elector := .muttergesellschafter } : Mandat)
def case_mandat_group_auditor_elected_by_parent : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-group-auditor-elected-by-parent" "Die Gesellschafter des Mutterunternehmens wählen den Konzernabschlussprüfer." (in_mandat_group_auditor_elected_by_parent.findings) in_mandat_group_auditor_elected_by_parent.atTime.tick?
def in_mandat_group_auditor_elected_by_the_subsidiary : Mandat := ({ md with groupAudit := true, elector := .gesellschafter } : Mandat)
def case_mandat_group_auditor_elected_by_the_subsidiary : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-group-auditor-elected-by-the-subsidiary" "Die Gesellschafter des Tochterunternehmens wählen den Konzernabschlussprüfer." (in_mandat_group_auditor_elected_by_the_subsidiary.findings) in_mandat_group_auditor_elected_by_the_subsidiary.atTime.tick?
def in_mandat_elected_after_year_end : Mandat := ({ md with electedBeforeYearEnd := false } : Mandat)
def case_mandat_elected_after_year_end : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-elected-after-year-end" "Der Prüfer wird erst nach Ablauf des Geschäftsjahrs gewählt." (in_mandat_elected_after_year_end.findings) in_mandat_elected_after_year_end.atTime.tick?
def in_mandat_mandate_not_prompt : Mandat := ({ md with mandatePrompt := .no } : Mandat)
def case_mandat_mandate_not_prompt : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-mandate-not-prompt" "Der Auftrag folgt nicht unverzüglich auf die Wahl." (in_mandat_mandate_not_prompt.findings) in_mandat_mandate_not_prompt.atTime.tick?
def in_mandat_mandate_timing_unknown : Mandat := ({ md with mandatePrompt := .unknown } : Mandat)
def case_mandat_mandate_timing_unknown : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-mandate-timing-unknown" "Ob der Auftrag unverzüglich erteilt ist, ist nicht festgestellt." (in_mandat_mandate_timing_unknown.findings) in_mandat_mandate_timing_unknown.atTime.tick?
def in_mandat_revoked_without_court_appointment : Mandat := ({ md with revoked := true } : Mandat)
def case_mandat_revoked_without_court_appointment : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-revoked-without-court-appointment" "Der Auftrag ist widerrufen, ohne dass das Gericht einen anderen Prüfer bestellt hat." (in_mandat_revoked_without_court_appointment.findings) in_mandat_revoked_without_court_appointment.atTime.tick?
def in_mandat_revoked_after_court_appointment : Mandat := ({ md with revoked := true, otherByCourt := true } : Mandat)
def case_mandat_revoked_after_court_appointment : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-revoked-after-court-appointment" "Der Auftrag ist widerrufen, nachdem das Gericht einen anderen Prüfer bestellt hat." (in_mandat_revoked_after_court_appointment.findings) in_mandat_revoked_after_court_appointment.atTime.tick?
def in_mandat_restriction_void : Mandat := ({ md with restriction := true, restrictionApplied := false } : Mandat)
def case_mandat_restriction_void : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-restriction-void" "Eine Vereinbarung beschränkt die Wahl, wird aber nicht angewandt." (in_mandat_restriction_void.findings) in_mandat_restriction_void.atTime.tick?
def in_mandat_restriction_applied : Mandat := ({ md with restriction := true, restrictionApplied := true } : Mandat)
def case_mandat_restriction_applied : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-restriction-applied" "Eine Vereinbarung beschränkt die Wahl und wird angewandt." (in_mandat_restriction_applied.findings) in_mandat_restriction_applied.atTime.tick?
def in_mandat_group_auditor_is_the_parents_auditor : Mandat := ({ md with groupAudit := true, isParentAuditor := true } : Mandat)
def case_mandat_group_auditor_is_the_parents_auditor : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-group-auditor-is-the-parents-auditor" "Der Prüfer des Mutterunternehmens gilt als Konzernabschlussprüfer." (in_mandat_group_auditor_is_the_parents_auditor.findings) in_mandat_group_auditor_is_the_parents_auditor.atTime.tick?
def in_mandat_group_auditor_another_appointed : Mandat := ({ md with groupAudit := true, otherAppointed := true } : Mandat)
def case_mandat_group_auditor_another_appointed : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-group-auditor-another-appointed" "Für den Konzernabschluss ist ein anderer Prüfer bestellt." (in_mandat_group_auditor_another_appointed.findings) in_mandat_group_auditor_another_appointed.atTime.tick?
def in_mandat_group_auditor_undetermined : Mandat := ({ md with groupAudit := true } : Mandat)
def case_mandat_group_auditor_undetermined : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-group-auditor-undetermined" "Weder ein anderer Prüfer ist bestellt noch gilt der des Mutterunternehmens." (in_mandat_group_auditor_undetermined.findings) in_mandat_group_auditor_undetermined.atTime.tick?
def in_mandat_shareholders_with_5_percent : Mandat := ({ md with applicant := .gesellschafter, sharePermille := 50 } : Mandat)
def case_mandat_shareholders_with_5_percent : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-shareholders-with-5-percent" "Gesellschafter mit fünf vom Hundert der Stimmrechte beantragen die Bestellung." (in_mandat_shareholders_with_5_percent.findings) in_mandat_shareholders_with_5_percent.atTime.tick?
def in_mandat_shareholders_with_4_9_percent : Mandat := ({ md with applicant := .gesellschafter, sharePermille := 49 } : Mandat)
def case_mandat_shareholders_with_4_9_percent : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-shareholders-with-4-9-percent" "Gesellschafter mit 4,9 vom Hundert beantragen die Bestellung." (in_mandat_shareholders_with_4_9_percent.findings) in_mandat_shareholders_with_4_9_percent.atTime.tick?
def in_mandat_shareholders_with_500000_euro : Mandat := ({ md with applicant := .gesellschafter, marketValue := 500000 } : Mandat)
def case_mandat_shareholders_with_500000_euro : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-shareholders-with-500000-euro" "Gesellschafter mit 500 000 Euro Börsenwert beantragen die Bestellung." (in_mandat_shareholders_with_500000_euro.findings) in_mandat_shareholders_with_500000_euro.atTime.tick?
def in_mandat_shareholders_with_499999_euro : Mandat := ({ md with applicant := .gesellschafter, marketValue := 499999 } : Mandat)
def case_mandat_shareholders_with_499999_euro : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-shareholders-with-499999-euro" "Gesellschafter mit 499 999 Euro Börsenwert beantragen die Bestellung." (in_mandat_shareholders_with_499999_euro.findings) in_mandat_shareholders_with_499999_euro.atTime.tick?
def in_mandat_authority_applies_under_sentence_6 : Mandat := ({ md with applicant := .behoerde, stateSupervised := .yes } : Mandat)
def case_mandat_authority_applies_under_sentence_6 : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-authority-applies-under-sentence-6" "Die Aufsichtsbehörde stellt den Antrag." (in_mandat_authority_applies_under_sentence_6.findings) in_mandat_authority_applies_under_sentence_6.atTime.tick?
def in_mandat_ground_is_a_breach_of_the_appointment_rules : Mandat := ({ md with personGround := .no, procedureBreach := .yes } : Mandat)
def case_mandat_ground_is_a_breach_of_the_appointment_rules : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-ground-is-a-breach-of-the-appointment-rules" "Die Vorschriften zur Bestellung sind nicht eingehalten." (in_mandat_ground_is_a_breach_of_the_appointment_rules.findings) in_mandat_ground_is_a_breach_of_the_appointment_rules.atTime.tick?
def in_mandat_no_ground : Mandat := ({ md with personGround := .no, procedureBreach := .no } : Mandat)
def case_mandat_no_ground : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-no-ground" "Es besteht kein Grund für eine andere Bestellung." (in_mandat_no_ground.findings) in_mandat_no_ground.atTime.tick?
def in_mandat_court_has_not_appointed : Mandat := ({ md with courtAppointed := false } : Mandat)
def case_mandat_court_has_not_appointed : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-court-has-not-appointed" "Das Gericht hat keinen anderen Prüfer bestellt." (in_mandat_court_has_not_appointed.findings) in_mandat_court_has_not_appointed.atTime.tick?
def in_mandat_application_on_day_14 : Mandat := ({ md with applicationDays := 14 } : Mandat)
def case_mandat_application_on_day_14 : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-application-on-day-14" "Der Antrag geht am vierzehnten Tag nach der Wahl ein." (in_mandat_application_on_day_14.findings) in_mandat_application_on_day_14.atTime.tick?
def in_mandat_application_on_day_15 : Mandat := ({ md with applicationDays := 15 } : Mandat)
def case_mandat_application_on_day_15 : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-application-on-day-15" "Der Antrag geht am fünfzehnten Tag nach der Wahl ein." (in_mandat_application_on_day_15.findings) in_mandat_application_on_day_15.atTime.tick?
def in_mandat_stockholder_without_objection : Mandat := ({ md with isStockholder := true, objected := false } : Mandat)
def case_mandat_stockholder_without_objection : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-stockholder-without-objection" "Ein Aktionär stellt den Antrag ohne Widerspruch bei der Wahl." (in_mandat_stockholder_without_objection.findings) in_mandat_stockholder_without_objection.atTime.tick?
def in_mandat_stockholder_with_objection : Mandat := ({ md with isStockholder := true, objected := true } : Mandat)
def case_mandat_stockholder_with_objection : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-stockholder-with-objection" "Ein Aktionär stellt den Antrag nach Widerspruch bei der Wahl." (in_mandat_stockholder_with_objection.findings) in_mandat_stockholder_with_objection.atTime.tick?
def in_mandat_later_ground_on_day_14 : Mandat := ({ md with laterGround := .yes, daysAfterKnowledge := 14 } : Mandat)
def case_mandat_later_ground_on_day_14 : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-later-ground-on-day-14" "Der Grund ist später bekannt geworden; der Antrag geht am vierzehnten Tag nach Kenntnis ein." (in_mandat_later_ground_on_day_14.findings) in_mandat_later_ground_on_day_14.atTime.tick?
def in_mandat_later_ground_on_day_15 : Mandat := ({ md with laterGround := .yes, daysAfterKnowledge := 15 } : Mandat)
def case_mandat_later_ground_on_day_15 : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-later-ground-on-day-15" "Der Antrag geht am fünfzehnten Tag nach Kenntnis ein." (in_mandat_later_ground_on_day_15.findings) in_mandat_later_ground_on_day_15.atTime.tick?
def in_mandat_stockholder_for_three_months : Mandat := ({ md with isStockholder := true, holdingMonths := 3 } : Mandat)
def case_mandat_stockholder_for_three_months : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-stockholder-for-three-months" "Der Aktionär hält die Aktien seit drei Monaten." (in_mandat_stockholder_for_three_months.findings) in_mandat_stockholder_for_three_months.atTime.tick?
def in_mandat_stockholder_for_two_months : Mandat := ({ md with isStockholder := true, holdingMonths := 2 } : Mandat)
def case_mandat_stockholder_for_two_months : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-stockholder-for-two-months" "Der Aktionär hält die Aktien seit zwei Monaten." (in_mandat_stockholder_for_two_months.findings) in_mandat_stockholder_for_two_months.atTime.tick?
def in_mandat_application_after_the_certificate : Mandat := ({ md with afterCertificate := true } : Mandat)
def case_mandat_application_after_the_certificate : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-application-after-the-certificate" "Der Antrag wird nach Erteilung des Bestätigungsvermerks gestellt." (in_mandat_application_after_the_certificate.findings) in_mandat_application_after_the_certificate.atTime.tick?
def in_mandat_nobody_elected_by_year_end : Mandat := ({ md with electedBeforeYearEnd := false, applicant := .gesellschafter } : Mandat)
def case_mandat_nobody_elected_by_year_end : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-nobody-elected-by-year-end" "Bis Ablauf des Geschäftsjahrs ist kein Prüfer gewählt; Gesellschafter beantragen die Bestellung." (in_mandat_nobody_elected_by_year_end.findings) in_mandat_nobody_elected_by_year_end.atTime.tick?
def in_mandat_representatives_fail_to_apply : Mandat := ({ md with electedBeforeYearEnd := false, applicationFiled := false } : Mandat)
def case_mandat_representatives_fail_to_apply : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-representatives-fail-to-apply" "Kein Prüfer ist gewählt, die Vertreter stellen den Antrag nicht." (in_mandat_representatives_fail_to_apply.findings) in_mandat_representatives_fail_to_apply.atTime.tick?
def in_mandat_authority_cannot_apply_under_paragraph_4 : Mandat := ({ md with electedBeforeYearEnd := false, applicant := .behoerde } : Mandat)
def case_mandat_authority_cannot_apply_under_paragraph_4 : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-authority-cannot-apply-under-paragraph-4" "Kein Prüfer ist gewählt; die Aufsichtsbehörde beantragt die Bestellung." (in_mandat_authority_cannot_apply_under_paragraph_4.findings) in_mandat_authority_cannot_apply_under_paragraph_4.atTime.tick?
def in_mandat_elected_auditor_declined : Mandat := ({ md with declined := .yes } : Mandat)
def case_mandat_elected_auditor_declined : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-elected-auditor-declined" "Der gewählte Prüfer hat abgelehnt; kein anderer ist gewählt." (in_mandat_elected_auditor_declined.findings) in_mandat_elected_auditor_declined.atTime.tick?
def in_mandat_elected_auditor_replaced : Mandat := ({ md with declined := .yes, replacementElected := true } : Mandat)
def case_mandat_elected_auditor_replaced : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-elected-auditor-replaced" "Der gewählte Prüfer ist weggefallen; ein anderer ist gewählt." (in_mandat_elected_auditor_replaced.findings) in_mandat_elected_auditor_replaced.atTime.tick?
def in_mandat_other_version : Mandat := ({ md with pinnedVersionApplies := .no } : Mandat)
def case_mandat_other_version : PackageCase := mkCase "Geprüft sind Wahl, Bestellung und gerichtliche Ersetzung des Abschlussprüfers nach § 318; Fristen und Schwellen werden gerechnet." "mandat-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_mandat_other_version.findings) in_mandat_other_version.atTime.tick?

def in_umfang_full : Umfang := um
def case_umfang_full : PackageCase := mkCase "Geprüft sind Gegenstand und Umfang der Prüfung nach § 317." "umfang-full" "Die Prüfung umfasst Buchführung, Vorschriften, Lagebericht, zusammengefasste Abschlüsse und Überwachungssystem." (in_umfang_full.findings) in_umfang_full.atTime.tick?
def in_umfang_bookkeeping_left_out : Umfang := ({ um with bookkeepingIncluded := false } : Umfang)
def case_umfang_bookkeeping_left_out : PackageCase := mkCase "Geprüft sind Gegenstand und Umfang der Prüfung nach § 317." "umfang-bookkeeping-left-out" "Die Buchführung ist nicht einbezogen." (in_umfang_bookkeeping_left_out.findings) in_umfang_bookkeeping_left_out.atTime.tick?
def in_umfang_articles_not_examined : Umfang := ({ um with coversStatutes := false } : Umfang)
def case_umfang_articles_not_examined : PackageCase := mkCase "Geprüft sind Gegenstand und Umfang der Prüfung nach § 317." "umfang-articles-not-examined" "Die Satzungsbestimmungen sind nicht geprüft." (in_umfang_articles_not_examined.findings) in_umfang_articles_not_examined.atTime.tick?
def in_umfang_audit_plan_misses_misstatements : Umfang := ({ um with planDetects := false } : Umfang)
def case_umfang_audit_plan_misses_misstatements : PackageCase := mkCase "Geprüft sind Gegenstand und Umfang der Prüfung nach § 317." "umfang-audit-plan-misses-misstatements" "Die Prüfung ist nicht auf das Erkennen wesentlicher Unrichtigkeiten angelegt." (in_umfang_audit_plan_misses_misstatements.findings) in_umfang_audit_plan_misses_misstatements.atTime.tick?
def in_umfang_management_report_not_examined : Umfang := ({ um with reportExamined := false } : Umfang)
def case_umfang_management_report_not_examined : PackageCase := mkCase "Geprüft sind Gegenstand und Umfang der Prüfung nach § 317." "umfang-management-report-not-examined" "Der Lagebericht ist nicht geprüft." (in_umfang_management_report_not_examined.findings) in_umfang_management_report_not_examined.atTime.tick?
def in_umfang_risks_not_examined : Umfang := ({ um with risksExamined := false } : Umfang)
def case_umfang_risks_not_examined : PackageCase := mkCase "Geprüft sind Gegenstand und Umfang der Prüfung nach § 317." "umfang-risks-not-examined" "Die Darstellung der Chancen und Risiken ist nicht geprüft." (in_umfang_risks_not_examined.findings) in_umfang_risks_not_examined.atTime.tick?
def in_umfang_supplement_after_five_months : Umfang := ({ um with supplementMonths := 5 } : Umfang)
def case_umfang_supplement_after_five_months : PackageCase := mkCase "Geprüft sind Gegenstand und Umfang der Prüfung nach § 317." "umfang-supplement-after-five-months" "Die ergänzende Prüfung erfolgt erst nach fünf Monaten." (in_umfang_supplement_after_five_months.findings) in_umfang_supplement_after_five_months.atTime.tick?
def in_umfang_no_separate_report : Umfang := ({ um with separateReportPath := .no } : Umfang)
def case_umfang_no_separate_report : PackageCase := mkCase "Geprüft sind Gegenstand und Umfang der Prüfung nach § 317." "umfang-no-separate-report" "Es gibt keinen gesonderten nichtfinanziellen Bericht." (in_umfang_no_separate_report.findings) in_umfang_no_separate_report.atTime.tick?
def in_umfang_separate_report_unknown : Umfang := ({ um with separateReportPath := .unknown } : Umfang)
def case_umfang_separate_report_unknown : PackageCase := mkCase "Geprüft sind Gegenstand und Umfang der Prüfung nach § 317." "umfang-separate-report-unknown" "Ob ein gesonderter Bericht vorgelegt wird, ist nicht festgestellt." (in_umfang_separate_report_unknown.findings) in_umfang_separate_report_unknown.atTime.tick?
def in_umfang_single_company_audit : Umfang := ({ um with groupAudit := false } : Umfang)
def case_umfang_single_company_audit : PackageCase := mkCase "Geprüft sind Gegenstand und Umfang der Prüfung nach § 317." "umfang-single-company-audit" "Es handelt sich nicht um eine Konzernprüfung." (in_umfang_single_company_audit.findings) in_umfang_single_company_audit.atTime.tick?
def in_umfang_included_accounts_not_checked : Umfang := ({ um with includedChecked := false } : Umfang)
def case_umfang_included_accounts_not_checked : PackageCase := mkCase "Geprüft sind Gegenstand und Umfang der Prüfung nach § 317." "umfang-included-accounts-not-checked" "Die zusammengefassten Jahresabschlüsse sind nicht geprüft." (in_umfang_included_accounts_not_checked.findings) in_umfang_included_accounts_not_checked.atTime.tick?
def in_umfang_other_auditors_work_not_documented : Umfang := ({ um with documented := false } : Umfang)
def case_umfang_other_auditors_work_not_documented : PackageCase := mkCase "Geprüft sind Gegenstand und Umfang der Prüfung nach § 317." "umfang-other-auditors-work-not-documented" "Die Arbeit des anderen Prüfers ist nicht dokumentiert." (in_umfang_other_auditors_work_not_documented.findings) in_umfang_other_auditors_work_not_documented.atTime.tick?
def in_umfang_no_other_auditor : Umfang := ({ um with otherAuditor := .no } : Umfang)
def case_umfang_no_other_auditor : PackageCase := mkCase "Geprüft sind Gegenstand und Umfang der Prüfung nach § 317." "umfang-no-other-auditor" "Es gibt keinen anderen Prüfer." (in_umfang_no_other_auditor.findings) in_umfang_no_other_auditor.atTime.tick?
def in_umfang_risk_system_not_assessed : Umfang := ({ um with riskSystemAssessed := false } : Umfang)
def case_umfang_risk_system_not_assessed : PackageCase := mkCase "Geprüft sind Gegenstand und Umfang der Prüfung nach § 317." "umfang-risk-system-not-assessed" "Das Überwachungssystem ist nicht beurteilt." (in_umfang_risk_system_not_assessed.findings) in_umfang_risk_system_not_assessed.atTime.tick?
def in_umfang_not_a_listed_stock_corporation : Umfang := ({ um with listedAG := .no } : Umfang)
def case_umfang_not_a_listed_stock_corporation : PackageCase := mkCase "Geprüft sind Gegenstand und Umfang der Prüfung nach § 317." "umfang-not-a-listed-stock-corporation" "Es handelt sich nicht um eine börsennotierte Aktiengesellschaft." (in_umfang_not_a_listed_stock_corporation.findings) in_umfang_not_a_listed_stock_corporation.atTime.tick?
def in_umfang_standards_not_applied : Umfang := ({ um with standardsApplied := false } : Umfang)
def case_umfang_standards_not_applied : PackageCase := mkCase "Geprüft sind Gegenstand und Umfang der Prüfung nach § 317." "umfang-standards-not-applied" "Die internationalen Prüfungsstandards sind nicht angewandt." (in_umfang_standards_not_applied.findings) in_umfang_standards_not_applied.atTime.tick?
def in_umfang_other_version : Umfang := ({ um with pinnedVersionApplies := .no } : Umfang)
def case_umfang_other_version : PackageCase := mkCase "Geprüft sind Gegenstand und Umfang der Prüfung nach § 317." "umfang-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_umfang_other_version.findings) in_umfang_other_version.atTime.tick?

def in_vorlage_full : Vorlage := vl
def case_vorlage_full : PackageCase := mkCase "Geprüft sind Vorlagepflicht und Auskunftsrecht nach § 320." "vorlage-full" "Alle Unterlagen sind unverzüglich vorgelegt, Aufklärungen erbracht und der Konzernprüfer unterrichtet." (in_vorlage_full.findings) in_vorlage_full.atTime.tick?
def in_vorlage_submitted_late : Vorlage := ({ vl with promptly := .no } : Vorlage)
def case_vorlage_submitted_late : PackageCase := mkCase "Geprüft sind Vorlagepflicht und Auskunftsrecht nach § 320." "vorlage-submitted-late" "Die Unterlagen sind nicht unverzüglich vorgelegt." (in_vorlage_submitted_late.findings) in_vorlage_submitted_late.atTime.tick?
def in_vorlage_promptness_unknown : Vorlage := ({ vl with promptly := .unknown } : Vorlage)
def case_vorlage_promptness_unknown : PackageCase := mkCase "Geprüft sind Vorlagepflicht und Auskunftsrecht nach § 320." "vorlage-promptness-unknown" "Ob die Vorlage unverzüglich war, ist nicht festgestellt." (in_vorlage_promptness_unknown.findings) in_vorlage_promptness_unknown.atTime.tick?
def in_vorlage_not_submitted : Vorlage := ({ vl with docsSubmitted := false } : Vorlage)
def case_vorlage_not_submitted : PackageCase := mkCase "Geprüft sind Vorlagepflicht und Auskunftsrecht nach § 320." "vorlage-not-submitted" "Die Unterlagen sind nicht vorgelegt." (in_vorlage_not_submitted.findings) in_vorlage_not_submitted.atTime.tick?
def in_vorlage_access_refused : Vorlage := ({ vl with accessGranted := false } : Vorlage)
def case_vorlage_access_refused : PackageCase := mkCase "Geprüft sind Vorlagepflicht und Auskunftsrecht nach § 320." "vorlage-access-refused" "Der Zugang zu Büchern und Vermögensgegenständen ist verweigert." (in_vorlage_access_refused.findings) in_vorlage_access_refused.atTime.tick?
def in_vorlage_explanations_withheld : Vorlage := ({ vl with provided := false } : Vorlage)
def case_vorlage_explanations_withheld : PackageCase := mkCase "Geprüft sind Vorlagepflicht und Auskunftsrecht nach § 320." "vorlage-explanations-withheld" "Notwendige Aufklärungen sind nicht erbracht." (in_vorlage_explanations_withheld.findings) in_vorlage_explanations_withheld.atTime.tick?
def in_vorlage_explanations_not_necessary : Vorlage := ({ vl with necessary := .no } : Vorlage)
def case_vorlage_explanations_not_necessary : PackageCase := mkCase "Geprüft sind Vorlagepflicht und Auskunftsrecht nach § 320." "vorlage-explanations-not-necessary" "Die verlangten Aufklärungen sind nicht notwendig." (in_vorlage_explanations_not_necessary.findings) in_vorlage_explanations_not_necessary.atTime.tick?
def in_vorlage_no_preparation_need : Vorlage := ({ vl with preparation := .no } : Vorlage)
def case_vorlage_no_preparation_need : PackageCase := mkCase "Geprüft sind Vorlagepflicht und Auskunftsrecht nach § 320." "vorlage-no-preparation-need" "Die Vorbereitung erfordert keine Rechte vor Aufstellung." (in_vorlage_no_preparation_need.findings) in_vorlage_no_preparation_need.atTime.tick?
def in_vorlage_affiliates_refuse : Vorlage := ({ vl with affiliatesProvided := false } : Vorlage)
def case_vorlage_affiliates_refuse : PackageCase := mkCase "Geprüft sind Vorlagepflicht und Auskunftsrecht nach § 320." "vorlage-affiliates-refuse" "Mutter- und Tochterunternehmen erbringen keine Auskünfte." (in_vorlage_affiliates_refuse.findings) in_vorlage_affiliates_refuse.atTime.tick?
def in_vorlage_audit_reports_missing : Vorlage := ({ vl with reportsSubmitted := false } : Vorlage)
def case_vorlage_audit_reports_missing : PackageCase := mkCase "Geprüft sind Vorlagepflicht und Auskunftsrecht nach § 320." "vorlage-audit-reports-missing" "Die Prüfungsberichte der Tochterunternehmen fehlen." (in_vorlage_audit_reports_missing.findings) in_vorlage_audit_reports_missing.atTime.tick?
def in_vorlage_no_audit_no_reports : Vorlage := ({ vl with auditHeld := .no, reportsSubmitted := false } : Vorlage)
def case_vorlage_no_audit_no_reports : PackageCase := mkCase "Geprüft sind Vorlagepflicht und Auskunftsrecht nach § 320." "vorlage-no-audit-no-reports" "Bei den Tochterunternehmen hat keine Prüfung stattgefunden." (in_vorlage_no_audit_no_reports.findings) in_vorlage_no_audit_no_reports.atTime.tick?
def in_vorlage_no_written_request : Vorlage := ({ vl with writtenRequest := false } : Vorlage)
def case_vorlage_no_written_request : PackageCase := mkCase "Geprüft sind Vorlagepflicht und Auskunftsrecht nach § 320." "vorlage-no-written-request" "Der neue Prüfer hat nicht schriftlich angefragt." (in_vorlage_no_written_request.findings) in_vorlage_no_written_request.atTime.tick?
def in_vorlage_former_auditor_silent : Vorlage := ({ vl with predecessorReported := false } : Vorlage)
def case_vorlage_former_auditor_silent : PackageCase := mkCase "Geprüft sind Vorlagepflicht und Auskunftsrecht nach § 320." "vorlage-former-auditor-silent" "Der bisherige Prüfer hat nicht berichtet." (in_vorlage_former_auditor_silent.findings) in_vorlage_former_auditor_silent.atTime.tick?
def in_vorlage_parent_in_the_union : Vorlage := ({ vl with thirdCountryParent := .no } : Vorlage)
def case_vorlage_parent_in_the_union : PackageCase := mkCase "Geprüft sind Vorlagepflicht und Auskunftsrecht nach § 320." "vorlage-parent-in-the-union" "Das Mutterunternehmen hat seinen Sitz in der Union." (in_vorlage_parent_in_the_union.findings) in_vorlage_parent_in_the_union.atTime.tick?
def in_vorlage_forwarding_not_necessary : Vorlage := ({ vl with necessaryForGroup := false } : Vorlage)
def case_vorlage_forwarding_not_necessary : PackageCase := mkCase "Geprüft sind Vorlagepflicht und Auskunftsrecht nach § 320." "vorlage-forwarding-not-necessary" "Die Weitergabe ist für die Konzernprüfung nicht erforderlich." (in_vorlage_forwarding_not_necessary.findings) in_vorlage_forwarding_not_necessary.atTime.tick?
def in_vorlage_other_version : Vorlage := ({ vl with pinnedVersionApplies := .no } : Vorlage)
def case_vorlage_other_version : PackageCase := mkCase "Geprüft sind Vorlagepflicht und Auskunftsrecht nach § 320." "vorlage-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_vorlage_other_version.findings) in_vorlage_other_version.atTime.tick?

def in_bericht_full : Bericht := bd
def case_bericht_full : PackageCase := mkCase "Geprüft ist der Prüfungsbericht nach § 321." "bericht-full" "Der Prüfungsbericht ist vollständig, datiert unterzeichnet und gleichzeitig dem Aufsichtsrat und dem Ausschuss vorgelegt." (in_bericht_full.findings) in_bericht_full.atTime.tick?
def in_bericht_no_report : Bericht := ({ bd with reportsOnScope := false } : Bericht)
def case_bericht_no_report : PackageCase := mkCase "Geprüft ist der Prüfungsbericht nach § 321." "bericht-no-report" "Es liegt kein Bericht über Art, Umfang und Ergebnis vor." (in_bericht_no_report.findings) in_bericht_no_report.atTime.tick?
def in_bericht_unclear_report : Bericht := ({ bd with clear := false } : Bericht)
def case_bericht_unclear_report : PackageCase := mkCase "Geprüft ist der Prüfungsbericht nach § 321." "bericht-unclear-report" "Der Bericht ist nicht klar abgefasst." (in_bericht_unclear_report.findings) in_bericht_unclear_report.atTime.tick?
def in_bericht_position_not_first : Bericht := ({ bd with positionFirst := false } : Bericht)
def case_bericht_position_not_first : PackageCase := mkCase "Geprüft ist der Prüfungsbericht nach § 321." "bericht-position-not-first" "Die Stellungnahme zur Lage steht nicht vorweg." (in_bericht_position_not_first.findings) in_bericht_position_not_first.atTime.tick?
def in_bericht_irregularities_not_reported : Bericht := ({ bd with irregularitiesReported := false } : Bericht)
def case_bericht_irregularities_not_reported : PackageCase := mkCase "Geprüft ist der Prüfungsbericht nach § 321." "bericht-irregularities-not-reported" "Festgestellte Unrichtigkeiten sind nicht berichtet." (in_bericht_irregularities_not_reported.findings) in_bericht_irregularities_not_reported.atTime.tick?
def in_bericht_no_irregularities : Bericht := ({ bd with irregularities := .no, irregularitiesReported := false } : Bericht)
def case_bericht_no_irregularities : PackageCase := mkCase "Geprüft ist der Prüfungsbericht nach § 321." "bericht-no-irregularities" "Es wurden keine Unrichtigkeiten festgestellt." (in_bericht_no_irregularities.findings) in_bericht_no_irregularities.atTime.tick?
def in_bericht_irregularities_unknown : Bericht := ({ bd with irregularities := .unknown, irregularitiesReported := false } : Bericht)
def case_bericht_irregularities_unknown : PackageCase := mkCase "Geprüft ist der Prüfungsbericht nach § 321." "bericht-irregularities-unknown" "Ob Unrichtigkeiten festgestellt wurden, ist nicht festgestellt." (in_bericht_irregularities_unknown.findings) in_bericht_irregularities_unknown.atTime.tick?
def in_bericht_main_part_missing : Bericht := ({ bd with mainPartStates := false } : Bericht)
def case_bericht_main_part_missing : PackageCase := mkCase "Geprüft ist der Prüfungsbericht nach § 321." "bericht-main-part-missing" "Der Hauptteil enthält die Feststellung nicht." (in_bericht_main_part_missing.findings) in_bericht_main_part_missing.atTime.tick?
def in_bericht_scope_section_missing : Bericht := ({ bd with scopeSection := false } : Bericht)
def case_bericht_scope_section_missing : PackageCase := mkCase "Geprüft ist der Prüfungsbericht nach § 321." "bericht-scope-section-missing" "Ein besonderer Abschnitt zu Gegenstand, Art und Umfang fehlt." (in_bericht_scope_section_missing.findings) in_bericht_scope_section_missing.atTime.tick?
def in_bericht_independence_not_confirmed : Bericht := ({ bd with independenceConfirmed := false } : Bericht)
def case_bericht_independence_not_confirmed : PackageCase := mkCase "Geprüft ist der Prüfungsbericht nach § 321." "bericht-independence-not-confirmed" "Die Unabhängigkeit ist nicht bestätigt." (in_bericht_independence_not_confirmed.findings) in_bericht_independence_not_confirmed.atTime.tick?
def in_bericht_unsigned : Bericht := ({ bd with signedDated := false } : Bericht)
def case_bericht_unsigned : PackageCase := mkCase "Geprüft ist der Prüfungsbericht nach § 321." "bericht-unsigned" "Der Bericht ist nicht datiert unterzeichnet." (in_bericht_unsigned.findings) in_bericht_unsigned.atTime.tick?
def in_bericht_not_submitted : Bericht := ({ bd with submittedToReps := false } : Bericht)
def case_bericht_not_submitted : PackageCase := mkCase "Geprüft ist der Prüfungsbericht nach § 321." "bericht-not-submitted" "Der Bericht ist den gesetzlichen Vertretern nicht vorgelegt." (in_bericht_not_submitted.findings) in_bericht_not_submitted.atTime.tick?
def in_bericht_mandate_by_the_representatives : Bericht := ({ bd with boardMandate := .no } : Bericht)
def case_bericht_mandate_by_the_representatives : PackageCase := mkCase "Geprüft ist der Prüfungsbericht nach § 321." "bericht-mandate-by-the-representatives" "Der Auftrag ist nicht vom Aufsichtsrat erteilt." (in_bericht_mandate_by_the_representatives.findings) in_bericht_mandate_by_the_representatives.atTime.tick?
def in_bericht_no_committee : Bericht := ({ bd with committeeExists := .no, simultaneous := false } : Bericht)
def case_bericht_no_committee : PackageCase := mkCase "Geprüft ist der Prüfungsbericht nach § 321." "bericht-no-committee" "Der Aufsichtsrat hat den Auftrag erteilt; ein Prüfungsausschuss besteht nicht." (in_bericht_no_committee.findings) in_bericht_no_committee.atTime.tick?
def in_bericht_committee_served_later : Bericht := ({ bd with simultaneous := false } : Bericht)
def case_bericht_committee_served_later : PackageCase := mkCase "Geprüft ist der Prüfungsbericht nach § 321." "bericht-committee-served-later" "Der Bericht geht dem Ausschuss erst später zu." (in_bericht_committee_served_later.findings) in_bericht_committee_served_later.atTime.tick?
def in_bericht_board_not_served : Bericht := ({ bd with toBoard := false } : Bericht)
def case_bericht_board_not_served : PackageCase := mkCase "Geprüft ist der Prüfungsbericht nach § 321." "bericht-board-not-served" "Der Aufsichtsrat erhält den Bericht nicht." (in_bericht_board_not_served.findings) in_bericht_board_not_served.atTime.tick?
def in_bericht_other_version : Bericht := ({ bd with pinnedVersionApplies := .no } : Bericht)
def case_bericht_other_version : PackageCase := mkCase "Geprüft ist der Prüfungsbericht nach § 321." "bericht-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_bericht_other_version.findings) in_bericht_other_version.atTime.tick?

def in_insolvenz_full : Insolvenz := is
def case_insolvenz_full : PackageCase := mkCase "Geprüft ist die Einsicht in Prüfungsberichte bei Insolvenz nach § 321a; Jahre und Schwellen werden gerechnet." "insolvenz-full" "Nach Insolvenzeröffnung nimmt ein Gläubiger Einsicht in die Berichte dreier Jahre." (in_insolvenz_full.findings) in_insolvenz_full.atTime.tick?
def in_insolvenz_stock_corporation_shareholder_with_1_percent : Insolvenz := ({ is with stockCorp := true, requester := .gesellschafter, holdingPermille := 10 } : Insolvenz)
def case_insolvenz_stock_corporation_shareholder_with_1_percent : PackageCase := mkCase "Geprüft ist die Einsicht in Prüfungsberichte bei Insolvenz nach § 321a; Jahre und Schwellen werden gerechnet." "insolvenz-stock-corporation-shareholder-with-1-percent" "Ein Aktionär mit einem Hundertstel des Grundkapitals verlangt Einsicht." (in_insolvenz_stock_corporation_shareholder_with_1_percent.findings) in_insolvenz_stock_corporation_shareholder_with_1_percent.atTime.tick?
def in_insolvenz_stock_corporation_shareholder_with_0_9_percent : Insolvenz := ({ is with stockCorp := true, requester := .gesellschafter, holdingPermille := 9 } : Insolvenz)
def case_insolvenz_stock_corporation_shareholder_with_0_9_percent : PackageCase := mkCase "Geprüft ist die Einsicht in Prüfungsberichte bei Insolvenz nach § 321a; Jahre und Schwellen werden gerechnet." "insolvenz-stock-corporation-shareholder-with-0-9-percent" "Ein Aktionär mit 0,9 vom Hundert verlangt Einsicht." (in_insolvenz_stock_corporation_shareholder_with_0_9_percent.findings) in_insolvenz_stock_corporation_shareholder_with_0_9_percent.atTime.tick?
def in_insolvenz_stock_corporation_shareholder_with_100000_euro : Insolvenz := ({ is with stockCorp := true, requester := .gesellschafter, holdingValue := 100000 } : Insolvenz)
def case_insolvenz_stock_corporation_shareholder_with_100000_euro : PackageCase := mkCase "Geprüft ist die Einsicht in Prüfungsberichte bei Insolvenz nach § 321a; Jahre und Schwellen werden gerechnet." "insolvenz-stock-corporation-shareholder-with-100000-euro" "Ein Aktionär mit 100 000 Euro Börsenwert verlangt Einsicht." (in_insolvenz_stock_corporation_shareholder_with_100000_euro.findings) in_insolvenz_stock_corporation_shareholder_with_100000_euro.atTime.tick?
def in_insolvenz_stock_corporation_shareholder_with_99999_euro : Insolvenz := ({ is with stockCorp := true, requester := .gesellschafter, holdingValue := 99999 } : Insolvenz)
def case_insolvenz_stock_corporation_shareholder_with_99999_euro : PackageCase := mkCase "Geprüft ist die Einsicht in Prüfungsberichte bei Insolvenz nach § 321a; Jahre und Schwellen werden gerechnet." "insolvenz-stock-corporation-shareholder-with-99999-euro" "Ein Aktionär mit 99 999 Euro Börsenwert verlangt Einsicht." (in_insolvenz_stock_corporation_shareholder_with_99999_euro.findings) in_insolvenz_stock_corporation_shareholder_with_99999_euro.atTime.tick?
def in_insolvenz_creditor_of_a_stock_corporation : Insolvenz := ({ is with stockCorp := true, holdingPermille := 10 } : Insolvenz)
def case_insolvenz_creditor_of_a_stock_corporation : PackageCase := mkCase "Geprüft ist die Einsicht in Prüfungsberichte bei Insolvenz nach § 321a; Jahre und Schwellen werden gerechnet." "insolvenz-creditor-of-a-stock-corporation" "Ein Gläubiger einer Aktiengesellschaft verlangt Einsicht." (in_insolvenz_creditor_of_a_stock_corporation.findings) in_insolvenz_creditor_of_a_stock_corporation.atTime.tick?
def in_insolvenz_no_proceeding : Insolvenz := ({ is with procedure := .no } : Insolvenz)
def case_insolvenz_no_proceeding : PackageCase := mkCase "Geprüft ist die Einsicht in Prüfungsberichte bei Insolvenz nach § 321a; Jahre und Schwellen werden gerechnet." "insolvenz-no-proceeding" "Ein Insolvenzverfahren ist nicht eröffnet." (in_insolvenz_no_proceeding.findings) in_insolvenz_no_proceeding.atTime.tick?
def in_insolvenz_proceeding_unknown : Insolvenz := ({ is with procedure := .unknown } : Insolvenz)
def case_insolvenz_proceeding_unknown : PackageCase := mkCase "Geprüft ist die Einsicht in Prüfungsberichte bei Insolvenz nach § 321a; Jahre und Schwellen werden gerechnet." "insolvenz-proceeding-unknown" "Ob ein Insolvenzverfahren eröffnet ist, ist nicht festgestellt." (in_insolvenz_proceeding_unknown.findings) in_insolvenz_proceeding_unknown.atTime.tick?
def in_insolvenz_four_years_requested : Insolvenz := ({ is with yearsRequested := 4 } : Insolvenz)
def case_insolvenz_four_years_requested : PackageCase := mkCase "Geprüft ist die Einsicht in Prüfungsberichte bei Insolvenz nach § 321a; Jahre und Schwellen werden gerechnet." "insolvenz-four-years-requested" "Einsicht wird für vier Geschäftsjahre verlangt." (in_insolvenz_four_years_requested.findings) in_insolvenz_four_years_requested.atTime.tick?
def in_insolvenz_no_year_requested : Insolvenz := ({ is with yearsRequested := 0 } : Insolvenz)
def case_insolvenz_no_year_requested : PackageCase := mkCase "Geprüft ist die Einsicht in Prüfungsberichte bei Insolvenz nach § 321a; Jahre und Schwellen werden gerechnet." "insolvenz-no-year-requested" "Es wird kein Geschäftsjahr bezeichnet." (in_insolvenz_no_year_requested.findings) in_insolvenz_no_year_requested.atTime.tick?
def in_insolvenz_other_requester : Insolvenz := ({ is with requester := .sonstige } : Insolvenz)
def case_insolvenz_other_requester : PackageCase := mkCase "Geprüft ist die Einsicht in Prüfungsberichte bei Insolvenz nach § 321a; Jahre und Schwellen werden gerechnet." "insolvenz-other-requester" "Der Antragsteller ist weder Gläubiger noch Gesellschafter." (in_insolvenz_other_requester.findings) in_insolvenz_other_requester.atTime.tick?
def in_insolvenz_claim_against_a_non_holder : Insolvenz := ({ is with holderClaim := false } : Insolvenz)
def case_insolvenz_claim_against_a_non_holder : PackageCase := mkCase "Geprüft ist die Einsicht in Prüfungsberichte bei Insolvenz nach § 321a; Jahre und Schwellen werden gerechnet." "insolvenz-claim-against-a-non-holder" "Der Anspruch richtet sich nicht gegen den Besitzer." (in_insolvenz_claim_against_a_non_holder.findings) in_insolvenz_claim_against_a_non_holder.atTime.tick?
def in_insolvenz_not_explained : Insolvenz := ({ is with explained := false } : Insolvenz)
def case_insolvenz_not_explained : PackageCase := mkCase "Geprüft ist die Einsicht in Prüfungsberichte bei Insolvenz nach § 321a; Jahre und Schwellen werden gerechnet." "insolvenz-not-explained" "Der Prüfer hat den Bericht nicht erläutert." (in_insolvenz_not_explained.findings) in_insolvenz_not_explained.atTime.tick?
def in_insolvenz_no_disadvantage : Insolvenz := ({ is with disadvantage := .no } : Insolvenz)
def case_insolvenz_no_disadvantage : PackageCase := mkCase "Geprüft ist die Einsicht in Prüfungsberichte bei Insolvenz nach § 321a; Jahre und Schwellen werden gerechnet." "insolvenz-no-disadvantage" "Die Offenlegung bringt keinen erheblichen Nachteil." (in_insolvenz_no_disadvantage.findings) in_insolvenz_no_disadvantage.atTime.tick?
def in_insolvenz_objection_not_raised : Insolvenz := ({ is with objectionRaised := false } : Insolvenz)
def case_insolvenz_objection_not_raised : PackageCase := mkCase "Geprüft ist die Einsicht in Prüfungsberichte bei Insolvenz nach § 321a; Jahre und Schwellen werden gerechnet." "insolvenz-objection-not-raised" "Der Verwalter hat nicht widersprochen." (in_insolvenz_objection_not_raised.findings) in_insolvenz_objection_not_raised.atTime.tick?
def in_insolvenz_secrecy_not_preserved : Insolvenz := ({ is with confidentialityPreserved := false } : Insolvenz)
def case_insolvenz_secrecy_not_preserved : PackageCase := mkCase "Geprüft ist die Einsicht in Prüfungsberichte bei Insolvenz nach § 321a; Jahre und Schwellen werden gerechnet." "insolvenz-secrecy-not-preserved" "Die Verschwiegenheit nach § 323 ist nicht gewahrt." (in_insolvenz_secrecy_not_preserved.findings) in_insolvenz_secrecy_not_preserved.atTime.tick?
def in_insolvenz_inspector_breaks_secrecy : Insolvenz := ({ is with secrecyKept := false } : Insolvenz)
def case_insolvenz_inspector_breaks_secrecy : PackageCase := mkCase "Geprüft ist die Einsicht in Prüfungsberichte bei Insolvenz nach § 321a; Jahre und Schwellen werden gerechnet." "insolvenz-inspector-breaks-secrecy" "Der Einsehende wahrt die Verschwiegenheit nicht." (in_insolvenz_inspector_breaks_secrecy.findings) in_insolvenz_inspector_breaks_secrecy.atTime.tick?
def in_insolvenz_group_accounts_not_due : Insolvenz := ({ is with groupDue := .no } : Insolvenz)
def case_insolvenz_group_accounts_not_due : PackageCase := mkCase "Geprüft ist die Einsicht in Prüfungsberichte bei Insolvenz nach § 321a; Jahre und Schwellen werden gerechnet." "insolvenz-group-accounts-not-due" "Es ist kein Konzernabschluss aufzustellen." (in_insolvenz_group_accounts_not_due.findings) in_insolvenz_group_accounts_not_due.atTime.tick?
def in_insolvenz_group_rules_not_applied : Insolvenz := ({ is with groupRulesApplied := false } : Insolvenz)
def case_insolvenz_group_rules_not_applied : PackageCase := mkCase "Geprüft ist die Einsicht in Prüfungsberichte bei Insolvenz nach § 321a; Jahre und Schwellen werden gerechnet." "insolvenz-group-rules-not-applied" "Die Absätze 1 bis 3 sind für den Konzern nicht angewandt." (in_insolvenz_group_rules_not_applied.findings) in_insolvenz_group_rules_not_applied.atTime.tick?
def in_insolvenz_other_version : Insolvenz := ({ is with pinnedVersionApplies := .no } : Insolvenz)
def case_insolvenz_other_version : PackageCase := mkCase "Geprüft ist die Einsicht in Prüfungsberichte bei Insolvenz nach § 321a; Jahre und Schwellen werden gerechnet." "insolvenz-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_insolvenz_other_version.findings) in_insolvenz_other_version.atTime.tick?

def in_vermerk_unqualified : Vermerk := vm
def case_vermerk_unqualified : PackageCase := mkCase "Geprüft ist der Bestätigungsvermerk nach § 322; der Ausgang ist Eingabe, Einwendungen sind Belege." "vermerk-unqualified" "Ein uneingeschränkter Bestätigungsvermerk ist schriftlich erteilt und von der Gesellschaft durch den verantwortlichen Prüfer unterzeichnet." (in_vermerk_unqualified.findings) in_vermerk_unqualified.atTime.tick?
def in_vermerk_qualified : Vermerk := ({ vm with outcome := .eingeschraenkt, objections := .yes } : Vermerk)
def case_vermerk_qualified : PackageCase := mkCase "Geprüft ist der Bestätigungsvermerk nach § 322; der Ausgang ist Eingabe, Einwendungen sind Belege." "vermerk-qualified" "Der Vermerk ist wegen Einwendungen eingeschränkt." (in_vermerk_qualified.findings) in_vermerk_qualified.atTime.tick?
def in_vermerk_qualified_with_an_unfair_picture : Vermerk := ({ vm with outcome := .eingeschraenkt, objections := .yes, fairViewMaterial := .no } : Vermerk)
def case_vermerk_qualified_with_an_unfair_picture : PackageCase := mkCase "Geprüft ist der Bestätigungsvermerk nach § 322; der Ausgang ist Eingabe, Einwendungen sind Belege." "vermerk-qualified-with-an-unfair-picture" "Der Vermerk ist eingeschränkt, obwohl das Bild nicht im Wesentlichen zutrifft." (in_vermerk_qualified_with_an_unfair_picture.findings) in_vermerk_qualified_with_an_unfair_picture.atTime.tick?
def in_vermerk_qualified_picture_unknown : Vermerk := ({ vm with outcome := .eingeschraenkt, objections := .yes, fairViewMaterial := .unknown } : Vermerk)
def case_vermerk_qualified_picture_unknown : PackageCase := mkCase "Geprüft ist der Bestätigungsvermerk nach § 322; der Ausgang ist Eingabe, Einwendungen sind Belege." "vermerk-qualified-picture-unknown" "Ob das Bild im Wesentlichen zutrifft, ist nicht festgestellt." (in_vermerk_qualified_picture_unknown.findings) in_vermerk_qualified_picture_unknown.atTime.tick?
def in_vermerk_refused_on_objections : Vermerk := ({ vm with outcome := .versagtEinwendungen, objections := .yes } : Vermerk)
def case_vermerk_refused_on_objections : PackageCase := mkCase "Geprüft ist der Bestätigungsvermerk nach § 322; der Ausgang ist Eingabe, Einwendungen sind Belege." "vermerk-refused-on-objections" "Der Vermerk ist wegen Einwendungen versagt." (in_vermerk_refused_on_objections.findings) in_vermerk_refused_on_objections.atTime.tick?
def in_vermerk_refused_without_an_opinion : Vermerk := ({ vm with outcome := .versagtOhneUrteil, unableAfterAll := .yes } : Vermerk)
def case_vermerk_refused_without_an_opinion : PackageCase := mkCase "Geprüft ist der Bestätigungsvermerk nach § 322; der Ausgang ist Eingabe, Einwendungen sind Belege." "vermerk-refused-without-an-opinion" "Der Vermerk ist versagt, weil kein Urteil möglich ist." (in_vermerk_refused_without_an_opinion.findings) in_vermerk_refused_without_an_opinion.atTime.tick?
def in_vermerk_unqualified_despite_objections : Vermerk := ({ vm with objections := .yes } : Vermerk)
def case_vermerk_unqualified_despite_objections : PackageCase := mkCase "Geprüft ist der Bestätigungsvermerk nach § 322; der Ausgang ist Eingabe, Einwendungen sind Belege." "vermerk-unqualified-despite-objections" "Trotz Einwendungen ist ein uneingeschränkter Vermerk erteilt." (in_vermerk_unqualified_despite_objections.findings) in_vermerk_unqualified_despite_objections.atTime.tick?
def in_vermerk_objections_unknown : Vermerk := ({ vm with objections := .unknown } : Vermerk)
def case_vermerk_objections_unknown : PackageCase := mkCase "Geprüft ist der Bestätigungsvermerk nach § 322; der Ausgang ist Eingabe, Einwendungen sind Belege." "vermerk-objections-unknown" "Ob Einwendungen zu erheben sind, ist nicht festgestellt." (in_vermerk_objections_unknown.findings) in_vermerk_objections_unknown.atTime.tick?
def in_vermerk_unqualified_although_no_opinion_possible : Vermerk := ({ vm with unableAfterAll := .yes } : Vermerk)
def case_vermerk_unqualified_although_no_opinion_possible : PackageCase := mkCase "Geprüft ist der Bestätigungsvermerk nach § 322; der Ausgang ist Eingabe, Einwendungen sind Belege." "vermerk-unqualified-although-no-opinion-possible" "Trotz fehlender Urteilsmöglichkeit ist ein uneingeschränkter Vermerk erteilt." (in_vermerk_unqualified_although_no_opinion_possible.findings) in_vermerk_unqualified_although_no_opinion_possible.atTime.tick?
def in_vermerk_outcome_unclear : Vermerk := ({ vm with outcomeStated := false } : Vermerk)
def case_vermerk_outcome_unclear : PackageCase := mkCase "Geprüft ist der Bestätigungsvermerk nach § 322; der Ausgang ist Eingabe, Einwendungen sind Belege." "vermerk-outcome-unclear" "Die Beurteilung lässt das Ergebnis nicht zweifelsfrei erkennen." (in_vermerk_outcome_unclear.findings) in_vermerk_outcome_unclear.atTime.tick?
def in_vermerk_unwritten : Vermerk := ({ vm with written := false } : Vermerk)
def case_vermerk_unwritten : PackageCase := mkCase "Geprüft ist der Bestätigungsvermerk nach § 322; der Ausgang ist Eingabe, Einwendungen sind Belege." "vermerk-unwritten" "Der Vermerk ist nicht schriftlich erteilt." (in_vermerk_unwritten.findings) in_vermerk_unwritten.atTime.tick?
def in_vermerk_no_place_and_date : Vermerk := ({ vm with signedPlaceDate := false } : Vermerk)
def case_vermerk_no_place_and_date : PackageCase := mkCase "Geprüft ist der Bestätigungsvermerk nach § 322; der Ausgang ist Eingabe, Einwendungen sind Belege." "vermerk-no-place-and-date" "Ort und Tag der Unterzeichnung fehlen." (in_vermerk_no_place_and_date.findings) in_vermerk_no_place_and_date.atTime.tick?
def in_vermerk_firm_signed_by_another_person : Vermerk := ({ vm with signedByResponsible := false } : Vermerk)
def case_vermerk_firm_signed_by_another_person : PackageCase := mkCase "Geprüft ist der Bestätigungsvermerk nach § 322; der Ausgang ist Eingabe, Einwendungen sind Belege." "vermerk-firm-signed-by-another-person" "Für die Prüfungsgesellschaft hat nicht der verantwortliche Prüfer unterzeichnet." (in_vermerk_firm_signed_by_another_person.findings) in_vermerk_firm_signed_by_another_person.atTime.tick?
def in_vermerk_natural_person_auditor : Vermerk := ({ vm with isFirm := false } : Vermerk)
def case_vermerk_natural_person_auditor : PackageCase := mkCase "Geprüft ist der Bestätigungsvermerk nach § 322; der Ausgang ist Eingabe, Einwendungen sind Belege." "vermerk-natural-person-auditor" "Der Prüfer ist keine Prüfungsgesellschaft." (in_vermerk_natural_person_auditor.findings) in_vermerk_natural_person_auditor.atTime.tick?
def in_vermerk_other_version : Vermerk := ({ vm with pinnedVersionApplies := .no } : Vermerk)
def case_vermerk_other_version : PackageCase := mkCase "Geprüft ist der Bestätigungsvermerk nach § 322; der Ausgang ist Eingabe, Einwendungen sind Belege." "vermerk-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_vermerk_other_version.findings) in_vermerk_other_version.atTime.tick?

def in_haftung_negligence_other_company : Haftung := hf
def case_haftung_negligence_other_company : PackageCase := mkCase "Geprüft ist die Verantwortlichkeit des Abschlussprüfers nach § 323; Haftungshöchstgrenzen werden in Euro gerechnet." "haftung-negligence-other-company" "Einfache Fahrlässigkeit bei einer sonstigen Gesellschaft: der Ersatz ist auf 1,5 Millionen Euro beschränkt." (in_haftung_negligence_other_company.findings) in_haftung_negligence_other_company.atTime.tick?
def in_haftung_negligence_number_1 : Haftung := ({ hf with cat := .nummer1, damage := 20000000, awarded := 16000000 } : Haftung)
def case_haftung_negligence_number_1 : PackageCase := mkCase "Geprüft ist die Verantwortlichkeit des Abschlussprüfers nach § 323; Haftungshöchstgrenzen werden in Euro gerechnet." "haftung-negligence-number-1" "Einfache Fahrlässigkeit bei einem Unternehmen nach Nummer 1: Ersatz in Höhe von 16 Millionen Euro." (in_haftung_negligence_number_1.findings) in_haftung_negligence_number_1.atTime.tick?
def in_haftung_number_1_above_the_cap : Haftung := ({ hf with cat := .nummer1, damage := 20000000, awarded := 17000000 } : Haftung)
def case_haftung_number_1_above_the_cap : PackageCase := mkCase "Geprüft ist die Verantwortlichkeit des Abschlussprüfers nach § 323; Haftungshöchstgrenzen werden in Euro gerechnet." "haftung-number-1-above-the-cap" "Dem Geschädigten sind 17 Millionen Euro zuerkannt." (in_haftung_number_1_above_the_cap.findings) in_haftung_number_1_above_the_cap.atTime.tick?
def in_haftung_number_1_damage_below_the_cap : Haftung := ({ hf with cat := .nummer1, damage := 10000000, awarded := 10000000 } : Haftung)
def case_haftung_number_1_damage_below_the_cap : PackageCase := mkCase "Geprüft ist die Verantwortlichkeit des Abschlussprüfers nach § 323; Haftungshöchstgrenzen werden in Euro gerechnet." "haftung-number-1-damage-below-the-cap" "Der Schaden beträgt 10 Millionen Euro und ist voll ersetzt." (in_haftung_number_1_damage_below_the_cap.findings) in_haftung_number_1_damage_below_the_cap.atTime.tick?
def in_haftung_negligence_numbers_2_and_3 : Haftung := ({ hf with cat := .nummer23, damage := 9000000, awarded := 4000000 } : Haftung)
def case_haftung_negligence_numbers_2_and_3 : PackageCase := mkCase "Geprüft ist die Verantwortlichkeit des Abschlussprüfers nach § 323; Haftungshöchstgrenzen werden in Euro gerechnet." "haftung-negligence-numbers-2-and-3" "Einfache Fahrlässigkeit bei einem Unternehmen nach Nummer 2 oder 3: Ersatz in Höhe von 4 Millionen Euro." (in_haftung_negligence_numbers_2_and_3.findings) in_haftung_negligence_numbers_2_and_3.atTime.tick?
def in_haftung_numbers_2_and_3_above_the_cap : Haftung := ({ hf with cat := .nummer23, damage := 9000000, awarded := 4000001 } : Haftung)
def case_haftung_numbers_2_and_3_above_the_cap : PackageCase := mkCase "Geprüft ist die Verantwortlichkeit des Abschlussprüfers nach § 323; Haftungshöchstgrenzen werden in Euro gerechnet." "haftung-numbers-2-and-3-above-the-cap" "Zuerkannt sind 4 000 001 Euro." (in_haftung_numbers_2_and_3_above_the_cap.findings) in_haftung_numbers_2_and_3_above_the_cap.atTime.tick?
def in_haftung_other_company_above_the_cap : Haftung := ({ hf with awarded := 1500001 } : Haftung)
def case_haftung_other_company_above_the_cap : PackageCase := mkCase "Geprüft ist die Verantwortlichkeit des Abschlussprüfers nach § 323; Haftungshöchstgrenzen werden in Euro gerechnet." "haftung-other-company-above-the-cap" "Zuerkannt sind 1 500 001 Euro." (in_haftung_other_company_above_the_cap.findings) in_haftung_other_company_above_the_cap.atTime.tick?
def in_haftung_intent_without_a_cap : Haftung := ({ hf with intent := .vorsaetzlich, damage := 20000000, awarded := 20000000 } : Haftung)
def case_haftung_intent_without_a_cap : PackageCase := mkCase "Geprüft ist die Verantwortlichkeit des Abschlussprüfers nach § 323; Haftungshöchstgrenzen werden in Euro gerechnet." "haftung-intent-without-a-cap" "Bei Vorsatz ist der volle Schaden ersetzt." (in_haftung_intent_without_a_cap.findings) in_haftung_intent_without_a_cap.atTime.tick?
def in_haftung_intent_capped_wrongly : Haftung := ({ hf with intent := .vorsaetzlich, damage := 20000000, awarded := 1500000 } : Haftung)
def case_haftung_intent_capped_wrongly : PackageCase := mkCase "Geprüft ist die Verantwortlichkeit des Abschlussprüfers nach § 323; Haftungshöchstgrenzen werden in Euro gerechnet." "haftung-intent-capped-wrongly" "Bei Vorsatz ist der Ersatz dennoch beschränkt." (in_haftung_intent_capped_wrongly.findings) in_haftung_intent_capped_wrongly.atTime.tick?
def in_haftung_gross_negligence_number_1 : Haftung := ({ hf with intent := .grobFahrlaessig, cat := .nummer1, damage := 50000000, awarded := 50000000 } : Haftung)
def case_haftung_gross_negligence_number_1 : PackageCase := mkCase "Geprüft ist die Verantwortlichkeit des Abschlussprüfers nach § 323; Haftungshöchstgrenzen werden in Euro gerechnet." "haftung-gross-negligence-number-1" "Bei grober Fahrlässigkeit nach Nummer 1 ist der volle Schaden ersetzt." (in_haftung_gross_negligence_number_1.findings) in_haftung_gross_negligence_number_1.atTime.tick?
def in_haftung_gross_negligence_numbers_2_and_3 : Haftung := ({ hf with intent := .grobFahrlaessig, cat := .nummer23, damage := 50000000, awarded := 32000000 } : Haftung)
def case_haftung_gross_negligence_numbers_2_and_3 : PackageCase := mkCase "Geprüft ist die Verantwortlichkeit des Abschlussprüfers nach § 323; Haftungshöchstgrenzen werden in Euro gerechnet." "haftung-gross-negligence-numbers-2-and-3" "Bei grober Fahrlässigkeit nach Nummer 2 sind 32 Millionen Euro ersetzt." (in_haftung_gross_negligence_numbers_2_and_3.findings) in_haftung_gross_negligence_numbers_2_and_3.atTime.tick?
def in_haftung_gross_negligence_numbers_2_and_3_above_the_cap : Haftung := ({ hf with intent := .grobFahrlaessig, cat := .nummer23, damage := 50000000, awarded := 33000000 } : Haftung)
def case_haftung_gross_negligence_numbers_2_and_3_above_the_cap : PackageCase := mkCase "Geprüft ist die Verantwortlichkeit des Abschlussprüfers nach § 323; Haftungshöchstgrenzen werden in Euro gerechnet." "haftung-gross-negligence-numbers-2-and-3-above-the-cap" "Zuerkannt sind 33 Millionen Euro." (in_haftung_gross_negligence_numbers_2_and_3_above_the_cap.findings) in_haftung_gross_negligence_numbers_2_and_3_above_the_cap.atTime.tick?
def in_haftung_gross_negligence_other_company : Haftung := ({ hf with intent := .grobFahrlaessig, damage := 20000000, awarded := 12000000 } : Haftung)
def case_haftung_gross_negligence_other_company : PackageCase := mkCase "Geprüft ist die Verantwortlichkeit des Abschlussprüfers nach § 323; Haftungshöchstgrenzen werden in Euro gerechnet." "haftung-gross-negligence-other-company" "Bei grober Fahrlässigkeit sind 12 Millionen Euro ersetzt." (in_haftung_gross_negligence_other_company.findings) in_haftung_gross_negligence_other_company.atTime.tick?
def in_haftung_several_persons_within_the_cap : Haftung := ({ hf with multiple := true } : Haftung)
def case_haftung_several_persons_within_the_cap : PackageCase := mkCase "Geprüft ist die Verantwortlichkeit des Abschlussprüfers nach § 323; Haftungshöchstgrenzen werden in Euro gerechnet." "haftung-several-persons-within-the-cap" "An der Prüfung waren mehrere Personen beteiligt; insgesamt sind 1,5 Millionen Euro ersetzt." (in_haftung_several_persons_within_the_cap.findings) in_haftung_several_persons_within_the_cap.atTime.tick?
def in_haftung_several_persons_above_the_cap : Haftung := ({ hf with multiple := true, awarded := 3000000 } : Haftung)
def case_haftung_several_persons_above_the_cap : PackageCase := mkCase "Geprüft ist die Verantwortlichkeit des Abschlussprüfers nach § 323; Haftungshöchstgrenzen werden in Euro gerechnet." "haftung-several-persons-above-the-cap" "An der Prüfung waren mehrere Personen beteiligt; insgesamt sind 3 Millionen Euro zuerkannt." (in_haftung_several_persons_above_the_cap.findings) in_haftung_several_persons_above_the_cap.atTime.tick?
def in_haftung_no_breach : Haftung := ({ hf with breach := .no } : Haftung)
def case_haftung_no_breach : PackageCase := mkCase "Geprüft ist die Verantwortlichkeit des Abschlussprüfers nach § 323; Haftungshöchstgrenzen werden in Euro gerechnet." "haftung-no-breach" "Eine Pflichtverletzung liegt nicht vor." (in_haftung_no_breach.findings) in_haftung_no_breach.atTime.tick?
def in_haftung_breach_unknown : Haftung := ({ hf with breach := .unknown } : Haftung)
def case_haftung_breach_unknown : PackageCase := mkCase "Geprüft ist die Verantwortlichkeit des Abschlussprüfers nach § 323; Haftungshöchstgrenzen werden in Euro gerechnet." "haftung-breach-unknown" "Ob eine Pflichtverletzung vorliegt, ist nicht festgestellt." (in_haftung_breach_unknown.findings) in_haftung_breach_unknown.atTime.tick?
def in_haftung_no_damage : Haftung := ({ hf with damage := 0, awarded := 0 } : Haftung)
def case_haftung_no_damage : PackageCase := mkCase "Geprüft ist die Verantwortlichkeit des Abschlussprüfers nach § 323; Haftungshöchstgrenzen werden in Euro gerechnet." "haftung-no-damage" "Ein Schaden ist nicht entstanden." (in_haftung_no_damage.findings) in_haftung_no_damage.atTime.tick?
def in_haftung_secrecy_not_towards_the_firms_board : Haftung := ({ hf with confidentialToBoard := false } : Haftung)
def case_haftung_secrecy_not_towards_the_firms_board : PackageCase := mkCase "Geprüft ist die Verantwortlichkeit des Abschlussprüfers nach § 323; Haftungshöchstgrenzen werden in Euro gerechnet." "haftung-secrecy-not-towards-the-firms-board" "Die Verschwiegenheit gilt nicht gegenüber dem Aufsichtsrat der Prüfungsgesellschaft." (in_haftung_secrecy_not_towards_the_firms_board.findings) in_haftung_secrecy_not_towards_the_firms_board.atTime.tick?
def in_haftung_natural_person_auditor : Haftung := ({ hf with isFirm := false } : Haftung)
def case_haftung_natural_person_auditor : PackageCase := mkCase "Geprüft ist die Verantwortlichkeit des Abschlussprüfers nach § 323; Haftungshöchstgrenzen werden in Euro gerechnet." "haftung-natural-person-auditor" "Der Prüfer ist keine Prüfungsgesellschaft." (in_haftung_natural_person_auditor.findings) in_haftung_natural_person_auditor.atTime.tick?
def in_haftung_liability_excluded_by_contract : Haftung := ({ hf with clause := true, clauseApplied := true } : Haftung)
def case_haftung_liability_excluded_by_contract : PackageCase := mkCase "Geprüft ist die Verantwortlichkeit des Abschlussprüfers nach § 323; Haftungshöchstgrenzen werden in Euro gerechnet." "haftung-liability-excluded-by-contract" "Eine Haftungsbeschränkung ist vereinbart und wird angewandt." (in_haftung_liability_excluded_by_contract.findings) in_haftung_liability_excluded_by_contract.atTime.tick?
def in_haftung_contract_clause_void : Haftung := ({ hf with clause := true, clauseApplied := false } : Haftung)
def case_haftung_contract_clause_void : PackageCase := mkCase "Geprüft ist die Verantwortlichkeit des Abschlussprüfers nach § 323; Haftungshöchstgrenzen werden in Euro gerechnet." "haftung-contract-clause-void" "Eine Haftungsbeschränkung ist vereinbart, wird aber nicht angewandt." (in_haftung_contract_clause_void.findings) in_haftung_contract_clause_void.atTime.tick?
def in_haftung_other_version : Haftung := ({ hf with pinnedVersionApplies := .no } : Haftung)
def case_haftung_other_version : PackageCase := mkCase "Geprüft ist die Verantwortlichkeit des Abschlussprüfers nach § 323; Haftungshöchstgrenzen werden in Euro gerechnet." "haftung-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_haftung_other_version.findings) in_haftung_other_version.atTime.tick?

def in_ausschuss_committee_established : Ausschuss := ac
def case_ausschuss_committee_established : PackageCase := mkCase "Geprüft ist der Prüfungsausschuss nach § 324; die Nominalwertgrenze von 100 Millionen Euro und die Mehrheit werden gerechnet." "ausschuss-committee-established" "Ein Unternehmen von öffentlichem Interesse ohne Aufsichtsrat hat einen ordnungsgemäß besetzten Prüfungsausschuss." (in_ausschuss_committee_established.findings) in_ausschuss_committee_established.atTime.tick?
def in_ausschuss_no_committee : Ausschuss := ({ ac with committeeSet := false } : Ausschuss)
def case_ausschuss_no_committee : PackageCase := mkCase "Geprüft ist der Prüfungsausschuss nach § 324; die Nominalwertgrenze von 100 Millionen Euro und die Mehrheit werden gerechnet." "ausschuss-no-committee" "Es besteht kein Prüfungsausschuss und keine Ausnahme." (in_ausschuss_no_committee.findings) in_ausschuss_no_committee.atTime.tick?
def in_ausschuss_asset_backed_issuer : Ausschuss := ({ ac with committeeSet := false, abs := .yes, annexExplains := true } : Ausschuss)
def case_ausschuss_asset_backed_issuer : PackageCase := mkCase "Geprüft ist der Prüfungsausschuss nach § 324; die Nominalwertgrenze von 100 Millionen Euro und die Mehrheit werden gerechnet." "ausschuss-asset-backed-issuer" "Die Gesellschaft gibt ausschließlich besicherte Wertpapiere aus; der Anhang begründet den fehlenden Ausschuss." (in_ausschuss_asset_backed_issuer.findings) in_ausschuss_asset_backed_issuer.atTime.tick?
def in_ausschuss_asset_backed_issuer_without_annex : Ausschuss := ({ ac with committeeSet := false, abs := .yes, annexExplains := false } : Ausschuss)
def case_ausschuss_asset_backed_issuer_without_annex : PackageCase := mkCase "Geprüft ist der Prüfungsausschuss nach § 324; die Nominalwertgrenze von 100 Millionen Euro und die Mehrheit werden gerechnet." "ausschuss-asset-backed-issuer-without-annex" "Der Anhang begründet den fehlenden Ausschuss nicht." (in_ausschuss_asset_backed_issuer_without_annex.findings) in_ausschuss_asset_backed_issuer_without_annex.atTime.tick?
def in_ausschuss_credit_institution_with_small_debt : Ausschuss := ({ ac with committeeSet := false, creditInst := .yes, debtOnly := .yes, nominalValue := 100000000, prospectus := .no } : Ausschuss)
def case_ausschuss_credit_institution_with_small_debt : PackageCase := mkCase "Geprüft ist der Prüfungsausschuss nach § 324; die Nominalwertgrenze von 100 Millionen Euro und die Mehrheit werden gerechnet." "ausschuss-credit-institution-with-small-debt" "Ein Kreditinstitut hat Schuldtitel mit 100 Millionen Euro Nominalwert ohne Prospektpflicht." (in_ausschuss_credit_institution_with_small_debt.findings) in_ausschuss_credit_institution_with_small_debt.atTime.tick?
def in_ausschuss_credit_institution_above_100_million : Ausschuss := ({ ac with committeeSet := false, creditInst := .yes, debtOnly := .yes, nominalValue := 100000001, prospectus := .no } : Ausschuss)
def case_ausschuss_credit_institution_above_100_million : PackageCase := mkCase "Geprüft ist der Prüfungsausschuss nach § 324; die Nominalwertgrenze von 100 Millionen Euro und die Mehrheit werden gerechnet." "ausschuss-credit-institution-above-100-million" "Der Nominalwert beträgt 100 000 001 Euro." (in_ausschuss_credit_institution_above_100_million.findings) in_ausschuss_credit_institution_above_100_million.atTime.tick?
def in_ausschuss_credit_institution_with_a_prospectus : Ausschuss := ({ ac with committeeSet := false, creditInst := .yes, debtOnly := .yes, nominalValue := 1000, prospectus := .yes } : Ausschuss)
def case_ausschuss_credit_institution_with_a_prospectus : PackageCase := mkCase "Geprüft ist der Prüfungsausschuss nach § 324; die Nominalwertgrenze von 100 Millionen Euro und die Mehrheit werden gerechnet." "ausschuss-credit-institution-with-a-prospectus" "Eine Prospektpflicht besteht." (in_ausschuss_credit_institution_with_a_prospectus.findings) in_ausschuss_credit_institution_with_a_prospectus.atTime.tick?
def in_ausschuss_investment_fund : Ausschuss := ({ ac with committeeSet := false, fund := .yes } : Ausschuss)
def case_ausschuss_investment_fund : PackageCase := mkCase "Geprüft ist der Prüfungsausschuss nach § 324; die Nominalwertgrenze von 100 Millionen Euro und die Mehrheit werden gerechnet." "ausschuss-investment-fund" "Die Gesellschaft ist ein Investmentvermögen." (in_ausschuss_investment_fund.findings) in_ausschuss_investment_fund.atTime.tick?
def in_ausschuss_not_a_public_interest_entity : Ausschuss := ({ ac with publicInterest := .no, committeeSet := false } : Ausschuss)
def case_ausschuss_not_a_public_interest_entity : PackageCase := mkCase "Geprüft ist der Prüfungsausschuss nach § 324; die Nominalwertgrenze von 100 Millionen Euro und die Mehrheit werden gerechnet." "ausschuss-not-a-public-interest-entity" "Die Gesellschaft ist kein Unternehmen von öffentlichem Interesse." (in_ausschuss_not_a_public_interest_entity.findings) in_ausschuss_not_a_public_interest_entity.atTime.tick?
def in_ausschuss_board_present : Ausschuss := ({ ac with hasBoard := .yes, committeeSet := false } : Ausschuss)
def case_ausschuss_board_present : PackageCase := mkCase "Geprüft ist der Prüfungsausschuss nach § 324; die Nominalwertgrenze von 100 Millionen Euro und die Mehrheit werden gerechnet." "ausschuss-board-present" "Die Gesellschaft hat einen Aufsichtsrat, der § 100 Absatz 5 AktG erfüllen muss." (in_ausschuss_board_present.findings) in_ausschuss_board_present.atTime.tick?
def in_ausschuss_board_unknown : Ausschuss := ({ ac with hasBoard := .unknown, committeeSet := false } : Ausschuss)
def case_ausschuss_board_unknown : PackageCase := mkCase "Geprüft ist der Prüfungsausschuss nach § 324; die Nominalwertgrenze von 100 Millionen Euro und die Mehrheit werden gerechnet." "ausschuss-board-unknown" "Ob ein solcher Aufsichtsrat besteht, ist nicht festgestellt." (in_ausschuss_board_unknown.findings) in_ausschuss_board_unknown.atTime.tick?
def in_ausschuss_members_not_elected_by_shareholders : Ausschuss := ({ ac with electedByShareholders := false } : Ausschuss)
def case_ausschuss_members_not_elected_by_shareholders : PackageCase := mkCase "Geprüft ist der Prüfungsausschuss nach § 324; die Nominalwertgrenze von 100 Millionen Euro und die Mehrheit werden gerechnet." "ausschuss-members-not-elected-by-shareholders" "Die Mitglieder sind nicht von den Gesellschaftern gewählt." (in_ausschuss_members_not_elected_by_shareholders.findings) in_ausschuss_members_not_elected_by_shareholders.atTime.tick?
def in_ausschuss_independent_half_of_the_members : Ausschuss := ({ ac with independent := 2, total := 4 } : Ausschuss)
def case_ausschuss_independent_half_of_the_members : PackageCase := mkCase "Geprüft ist der Prüfungsausschuss nach § 324; die Nominalwertgrenze von 100 Millionen Euro und die Mehrheit werden gerechnet." "ausschuss-independent-half-of-the-members" "Zwei von vier Mitgliedern sind unabhängig." (in_ausschuss_independent_half_of_the_members.findings) in_ausschuss_independent_half_of_the_members.atTime.tick?
def in_ausschuss_chair_not_independent : Ausschuss := ({ ac with chairIndependent := false } : Ausschuss)
def case_ausschuss_chair_not_independent : PackageCase := mkCase "Geprüft ist der Prüfungsausschuss nach § 324; die Nominalwertgrenze von 100 Millionen Euro und die Mehrheit werden gerechnet." "ausschuss-chair-not-independent" "Der Vorsitzende ist nicht unabhängig." (in_ausschuss_chair_not_independent.findings) in_ausschuss_chair_not_independent.atTime.tick?
def in_ausschuss_chair_manages_the_company : Ausschuss := ({ ac with chairManaging := true } : Ausschuss)
def case_ausschuss_chair_manages_the_company : PackageCase := mkCase "Geprüft ist der Prüfungsausschuss nach § 324; die Nominalwertgrenze von 100 Millionen Euro und die Mehrheit werden gerechnet." "ausschuss-chair-manages-the-company" "Der Vorsitzende ist mit der Geschäftsführung betraut." (in_ausschuss_chair_manages_the_company.findings) in_ausschuss_chair_manages_the_company.atTime.tick?
def in_ausschuss_a_competent_board_exists : Ausschuss := ({ ac with noBoardCompetent := .no } : Ausschuss)
def case_ausschuss_a_competent_board_exists : PackageCase := mkCase "Geprüft ist der Prüfungsausschuss nach § 324; die Nominalwertgrenze von 100 Millionen Euro und die Mehrheit werden gerechnet." "ausschuss-a-competent-board-exists" "Ein zuständiger Aufsichtsrat besteht." (in_ausschuss_a_competent_board_exists.findings) in_ausschuss_a_competent_board_exists.atTime.tick?
def in_ausschuss_no_proposal : Ausschuss := ({ ac with proposalMade := false } : Ausschuss)
def case_ausschuss_no_proposal : PackageCase := mkCase "Geprüft ist der Prüfungsausschuss nach § 324; die Nominalwertgrenze von 100 Millionen Euro und die Mehrheit werden gerechnet." "ausschuss-no-proposal" "Der Prüfungsausschuss hat keinen Wahlvorschlag gemacht." (in_ausschuss_no_proposal.findings) in_ausschuss_no_proposal.atTime.tick?
def in_ausschuss_other_version : Ausschuss := ({ ac with pinnedVersionApplies := .no } : Ausschuss)
def case_ausschuss_other_version : PackageCase := mkCase "Geprüft ist der Prüfungsausschuss nach § 324; die Nominalwertgrenze von 100 Millionen Euro und die Mehrheit werden gerechnet." "ausschuss-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_ausschuss_other_version.findings) in_ausschuss_other_version.atTime.tick?

def cases : List PackageCase := [
  case_pflicht_full,
  case_pflicht_small_unaudited,
  case_pflicht_medium_unaudited_adopted,
  case_pflicht_medium_unaudited_not_adopted,
  case_pflicht_not_a_capital_company,
  case_pflicht_capital_company_unknown,
  case_pflicht_group_unaudited_approved,
  case_pflicht_group_unaudited_not_approved,
  case_pflicht_group_accounts_not_due,
  case_pflicht_changed_not_audited_again,
  case_pflicht_changed_without_supplement,
  case_pflicht_unchanged,
  case_pflicht_change_unknown,
  case_pflicht_reproduction_not_audited_again,
  case_pflicht_issuer_under_327a,
  case_pflicht_not_an_issuer,
  case_pflicht_separate_accounts_not_due,
  case_pflicht_separate_rules_not_applied,
  case_pflicht_separate_unaudited_approved,
  case_pflicht_separate_unaudited_not_approved,
  case_pflicht_different_auditor,
  case_pflicht_reports_separate,
  case_pflicht_other_version,
  case_auswahl_clean_auditor,
  case_auswahl_sworn_auditor_medium_gmbh,
  case_auswahl_sworn_auditor_large_company,
  case_auswahl_sworn_auditor_medium_stock_corporation,
  case_auswahl_not_an_auditor,
  case_auswahl_extract_42_days_after_first_audit,
  case_auswahl_extract_43_days_after_first_audit,
  case_auswahl_extract_late_in_repeat_audit,
  case_auswahl_deletion_notified,
  case_auswahl_deletion_not_notified,
  case_auswahl_deletion_unknown,
  case_auswahl_bias,
  case_auswahl_bias_unknown,
  case_auswahl_interest_in_the_client,
  case_auswahl_holding_in_an_affiliate,
  case_auswahl_holding_in_a_company_with_21_percent,
  case_auswahl_holding_in_a_company_with_20_percent,
  case_auswahl_officer_of_the_client,
  case_auswahl_employee_of_a_company_with_25_percent,
  case_auswahl_ground_not_with_the_auditor_or_partner,
  case_auswahl_bookkeeping_service,
  case_auswahl_internal_audit_service,
  case_auswahl_management_service,
  case_auswahl_valuation_service,
  case_auswahl_minor_bookkeeping_service,
  case_auswahl_service_through_a_firm_with_a_role,
  case_auswahl_service_through_a_firm_with_20_percent,
  case_auswahl_service_through_a_firm_with_21_percent,
  case_auswahl_service_unknown,
  case_auswahl_employs_an_excluded_person,
  case_auswahl_revenue_dependence,
  case_auswahl_revenue_exactly_30_percent,
  case_auswahl_revenue_four_years,
  case_auswahl_revenue_not_expected,
  case_auswahl_revenue_with_exemption,
  case_auswahl_spouse_holds_interest,
  case_auswahl_spouse_unknown,
  case_auswahl_firm_with_an_excluded_representative,
  case_auswahl_natural_person_with_a_firm_ground,
  case_auswahl_firm_with_an_excluded_board_member,
  case_auswahl_grouped_shareholders_with_21_percent,
  case_auswahl_grouped_shareholders_with_20_percent,
  case_auswahl_group_auditor_with_bias,
  case_auswahl_group_auditor_without_ground,
  case_auswahl_network,
  case_auswahl_network_duration_unknown,
  case_auswahl_network_member_with_a_ground,
  case_auswahl_network_member_without_influence,
  case_auswahl_network_member_with_a_service_ground,
  case_auswahl_ground_without_a_network,
  case_auswahl_group_auditor_with_a_network_ground,
  case_auswahl_other_version,
  case_mandat_full,
  case_mandat_limited_company_with_deviating_contract,
  case_mandat_elected_by_another_body,
  case_mandat_group_auditor_elected_by_parent,
  case_mandat_group_auditor_elected_by_the_subsidiary,
  case_mandat_elected_after_year_end,
  case_mandat_mandate_not_prompt,
  case_mandat_mandate_timing_unknown,
  case_mandat_revoked_without_court_appointment,
  case_mandat_revoked_after_court_appointment,
  case_mandat_restriction_void,
  case_mandat_restriction_applied,
  case_mandat_group_auditor_is_the_parents_auditor,
  case_mandat_group_auditor_another_appointed,
  case_mandat_group_auditor_undetermined,
  case_mandat_shareholders_with_5_percent,
  case_mandat_shareholders_with_4_9_percent,
  case_mandat_shareholders_with_500000_euro,
  case_mandat_shareholders_with_499999_euro,
  case_mandat_authority_applies_under_sentence_6,
  case_mandat_ground_is_a_breach_of_the_appointment_rules,
  case_mandat_no_ground,
  case_mandat_court_has_not_appointed,
  case_mandat_application_on_day_14,
  case_mandat_application_on_day_15,
  case_mandat_stockholder_without_objection,
  case_mandat_stockholder_with_objection,
  case_mandat_later_ground_on_day_14,
  case_mandat_later_ground_on_day_15,
  case_mandat_stockholder_for_three_months,
  case_mandat_stockholder_for_two_months,
  case_mandat_application_after_the_certificate,
  case_mandat_nobody_elected_by_year_end,
  case_mandat_representatives_fail_to_apply,
  case_mandat_authority_cannot_apply_under_paragraph_4,
  case_mandat_elected_auditor_declined,
  case_mandat_elected_auditor_replaced,
  case_mandat_other_version,
  case_umfang_full,
  case_umfang_bookkeeping_left_out,
  case_umfang_articles_not_examined,
  case_umfang_audit_plan_misses_misstatements,
  case_umfang_management_report_not_examined,
  case_umfang_risks_not_examined,
  case_umfang_supplement_after_five_months,
  case_umfang_no_separate_report,
  case_umfang_separate_report_unknown,
  case_umfang_single_company_audit,
  case_umfang_included_accounts_not_checked,
  case_umfang_other_auditors_work_not_documented,
  case_umfang_no_other_auditor,
  case_umfang_risk_system_not_assessed,
  case_umfang_not_a_listed_stock_corporation,
  case_umfang_standards_not_applied,
  case_umfang_other_version,
  case_vorlage_full,
  case_vorlage_submitted_late,
  case_vorlage_promptness_unknown,
  case_vorlage_not_submitted,
  case_vorlage_access_refused,
  case_vorlage_explanations_withheld,
  case_vorlage_explanations_not_necessary,
  case_vorlage_no_preparation_need,
  case_vorlage_affiliates_refuse,
  case_vorlage_audit_reports_missing,
  case_vorlage_no_audit_no_reports,
  case_vorlage_no_written_request,
  case_vorlage_former_auditor_silent,
  case_vorlage_parent_in_the_union,
  case_vorlage_forwarding_not_necessary,
  case_vorlage_other_version,
  case_bericht_full,
  case_bericht_no_report,
  case_bericht_unclear_report,
  case_bericht_position_not_first,
  case_bericht_irregularities_not_reported,
  case_bericht_no_irregularities,
  case_bericht_irregularities_unknown,
  case_bericht_main_part_missing,
  case_bericht_scope_section_missing,
  case_bericht_independence_not_confirmed,
  case_bericht_unsigned,
  case_bericht_not_submitted,
  case_bericht_mandate_by_the_representatives,
  case_bericht_no_committee,
  case_bericht_committee_served_later,
  case_bericht_board_not_served,
  case_bericht_other_version,
  case_insolvenz_full,
  case_insolvenz_stock_corporation_shareholder_with_1_percent,
  case_insolvenz_stock_corporation_shareholder_with_0_9_percent,
  case_insolvenz_stock_corporation_shareholder_with_100000_euro,
  case_insolvenz_stock_corporation_shareholder_with_99999_euro,
  case_insolvenz_creditor_of_a_stock_corporation,
  case_insolvenz_no_proceeding,
  case_insolvenz_proceeding_unknown,
  case_insolvenz_four_years_requested,
  case_insolvenz_no_year_requested,
  case_insolvenz_other_requester,
  case_insolvenz_claim_against_a_non_holder,
  case_insolvenz_not_explained,
  case_insolvenz_no_disadvantage,
  case_insolvenz_objection_not_raised,
  case_insolvenz_secrecy_not_preserved,
  case_insolvenz_inspector_breaks_secrecy,
  case_insolvenz_group_accounts_not_due,
  case_insolvenz_group_rules_not_applied,
  case_insolvenz_other_version,
  case_vermerk_unqualified,
  case_vermerk_qualified,
  case_vermerk_qualified_with_an_unfair_picture,
  case_vermerk_qualified_picture_unknown,
  case_vermerk_refused_on_objections,
  case_vermerk_refused_without_an_opinion,
  case_vermerk_unqualified_despite_objections,
  case_vermerk_objections_unknown,
  case_vermerk_unqualified_although_no_opinion_possible,
  case_vermerk_outcome_unclear,
  case_vermerk_unwritten,
  case_vermerk_no_place_and_date,
  case_vermerk_firm_signed_by_another_person,
  case_vermerk_natural_person_auditor,
  case_vermerk_other_version,
  case_haftung_negligence_other_company,
  case_haftung_negligence_number_1,
  case_haftung_number_1_above_the_cap,
  case_haftung_number_1_damage_below_the_cap,
  case_haftung_negligence_numbers_2_and_3,
  case_haftung_numbers_2_and_3_above_the_cap,
  case_haftung_other_company_above_the_cap,
  case_haftung_intent_without_a_cap,
  case_haftung_intent_capped_wrongly,
  case_haftung_gross_negligence_number_1,
  case_haftung_gross_negligence_numbers_2_and_3,
  case_haftung_gross_negligence_numbers_2_and_3_above_the_cap,
  case_haftung_gross_negligence_other_company,
  case_haftung_several_persons_within_the_cap,
  case_haftung_several_persons_above_the_cap,
  case_haftung_no_breach,
  case_haftung_breach_unknown,
  case_haftung_no_damage,
  case_haftung_secrecy_not_towards_the_firms_board,
  case_haftung_natural_person_auditor,
  case_haftung_liability_excluded_by_contract,
  case_haftung_contract_clause_void,
  case_haftung_other_version,
  case_ausschuss_committee_established,
  case_ausschuss_no_committee,
  case_ausschuss_asset_backed_issuer,
  case_ausschuss_asset_backed_issuer_without_annex,
  case_ausschuss_credit_institution_with_small_debt,
  case_ausschuss_credit_institution_above_100_million,
  case_ausschuss_credit_institution_with_a_prospectus,
  case_ausschuss_investment_fund,
  case_ausschuss_not_a_public_interest_entity,
  case_ausschuss_board_present,
  case_ausschuss_board_unknown,
  case_ausschuss_members_not_elected_by_shareholders,
  case_ausschuss_independent_half_of_the_members,
  case_ausschuss_chair_not_independent,
  case_ausschuss_chair_manages_the_company,
  case_ausschuss_a_competent_board_exists,
  case_ausschuss_no_proposal,
  case_ausschuss_other_version]

/-! #### Nachweise -/

theorem audit_duty_depends_on_size_class_and_missing_audit_blocks_adoption :
    (in_pflicht_full.rule_316_1_1.established &&
    in_pflicht_full.rule_316_1_2.established &&
    in_pflicht_full.rule_316_2_1.established &&
    in_pflicht_full.rule_316_2_2.established &&
    in_pflicht_full.rule_316_3_1.established &&
    in_pflicht_full.rule_316_3_2.established &&
    in_pflicht_full.rule_316_3_3.established &&
    in_pflicht_full.rule_324a_1_1.established &&
    in_pflicht_full.rule_324a_1_2.established &&
    in_pflicht_full.rule_324a_2_1.established &&
    in_pflicht_full.rule_324a_2_2.established &&
    in_pflicht_small_unaudited.rule_316_1_1.established &&
    in_pflicht_small_unaudited.rule_316_1_2.established &&
    in_pflicht_medium_unaudited_adopted.rule_316_1_1.established false &&
    in_pflicht_medium_unaudited_adopted.rule_316_1_2.established false &&
    in_pflicht_medium_unaudited_not_adopted.rule_316_1_1.established false &&
    in_pflicht_medium_unaudited_not_adopted.rule_316_1_2.established &&
    in_pflicht_not_a_capital_company.rule_316_1_1.established false &&
    in_pflicht_not_a_capital_company.rule_316_1_2.established false &&
    !(in_pflicht_capital_company_unknown.rule_316_1_1.established) &&
    !(in_pflicht_capital_company_unknown.rule_316_1_2.established) &&
    in_pflicht_group_unaudited_approved.rule_316_2_1.established false &&
    in_pflicht_group_unaudited_approved.rule_316_2_2.established false &&
    in_pflicht_group_unaudited_not_approved.rule_316_2_1.established false &&
    in_pflicht_group_unaudited_not_approved.rule_316_2_2.established &&
    in_pflicht_group_accounts_not_due.rule_316_2_1.established false &&
    in_pflicht_group_accounts_not_due.rule_316_2_2.established false &&
    in_pflicht_changed_not_audited_again.rule_316_3_1.established false &&
    in_pflicht_changed_not_audited_again.rule_316_3_2.established &&
    in_pflicht_changed_without_supplement.rule_316_3_2.established false &&
    in_pflicht_unchanged.rule_316_3_1.established &&
    in_pflicht_unchanged.rule_316_3_2.established &&
    in_pflicht_unchanged.rule_316_3_3.established &&
    !(in_pflicht_change_unknown.rule_316_3_1.established) &&
    !(in_pflicht_change_unknown.rule_316_3_2.established) &&
    !(in_pflicht_change_unknown.rule_316_3_3.established) &&
    in_pflicht_reproduction_not_audited_again.rule_316_3_3.established false &&
    in_pflicht_issuer_under_327a.rule_316_3_3.established false &&
    in_pflicht_not_an_issuer.rule_316_3_3.established false &&
    in_pflicht_separate_accounts_not_due.rule_324a_1_1.established false) = true := by
  decide +kernel

theorem audit_duty_depends_on_size_class_and_missing_audit_blocks_adoption_part_2 :
    (in_pflicht_separate_accounts_not_due.rule_324a_2_1.established false &&
    in_pflicht_separate_accounts_not_due.rule_324a_2_2.established false &&
    in_pflicht_separate_rules_not_applied.rule_324a_1_1.established false &&
    in_pflicht_separate_unaudited_approved.rule_324a_1_2.established false &&
    in_pflicht_separate_unaudited_not_approved.rule_324a_1_2.established &&
    in_pflicht_different_auditor.rule_324a_2_1.established false &&
    in_pflicht_reports_separate.rule_324a_2_2.established false &&
    in_pflicht_other_version.rule_316_1_1.established false) = true := by
  decide +kernel

theorem auditor_exclusion_grounds_are_established_only_on_their_own_facts_and_thresholds :
    (in_auswahl_clean_auditor.rule_319_1_1.established &&
    in_auswahl_clean_auditor.rule_319_1_2.established false &&
    in_auswahl_clean_auditor.rule_319_1_3.established &&
    in_auswahl_clean_auditor.rule_319_1_4.established &&
    in_auswahl_clean_auditor.rule_319_2_1.established false &&
    in_auswahl_clean_auditor.rule_319_3_1.established false &&
    in_auswahl_clean_auditor.rule_319_3_2.established false &&
    in_auswahl_clean_auditor.rule_319_4_1.established false &&
    in_auswahl_clean_auditor.rule_319_5_1.established false &&
    in_auswahl_clean_auditor.rule_319b_1_3.established false &&
    in_auswahl_clean_auditor.rule_319b_1_1.established false &&
    in_auswahl_sworn_auditor_medium_gmbh.rule_319_1_1.established false &&
    in_auswahl_sworn_auditor_medium_gmbh.rule_319_1_2.established &&
    in_auswahl_sworn_auditor_large_company.rule_319_1_2.established false &&
    in_auswahl_sworn_auditor_medium_stock_corporation.rule_319_1_2.established false &&
    in_auswahl_not_an_auditor.rule_319_1_1.established false &&
    in_auswahl_not_an_auditor.rule_319_1_3.established false &&
    in_auswahl_extract_42_days_after_first_audit.rule_319_1_3.established &&
    in_auswahl_extract_43_days_after_first_audit.rule_319_1_3.established false &&
    in_auswahl_extract_late_in_repeat_audit.rule_319_1_3.established false &&
    in_auswahl_deletion_notified.rule_319_1_4.established &&
    in_auswahl_deletion_not_notified.rule_319_1_4.established false &&
    !(in_auswahl_deletion_unknown.rule_319_1_4.established) &&
    in_auswahl_bias.rule_319_2_1.established &&
    !(in_auswahl_bias_unknown.rule_319_2_1.established) &&
    in_auswahl_interest_in_the_client.rule_319_3_1_1.established &&
    in_auswahl_interest_in_the_client.rule_319_3_1.established &&
    in_auswahl_holding_in_an_affiliate.rule_319_3_1_1.established &&
    in_auswahl_holding_in_a_company_with_21_percent.rule_319_3_1_1.established &&
    in_auswahl_holding_in_a_company_with_20_percent.rule_319_3_1_1.established false &&
    in_auswahl_officer_of_the_client.rule_319_3_1_2.established &&
    in_auswahl_employee_of_a_company_with_25_percent.rule_319_3_1_2.established &&
    in_auswahl_ground_not_with_the_auditor_or_partner.rule_319_3_1_1.established false &&
    in_auswahl_ground_not_with_the_auditor_or_partner.rule_319_3_1.established false &&
    in_auswahl_bookkeeping_service.rule_319_3_1_3_a.established &&
    in_auswahl_bookkeeping_service.rule_319_3_1_3.established &&
    in_auswahl_bookkeeping_service.rule_319_3_1_3_b.established false &&
    in_auswahl_bookkeeping_service.rule_319_3_1.established &&
    in_auswahl_internal_audit_service.rule_319_3_1_3_b.established &&
    in_auswahl_internal_audit_service.rule_319_3_1_3.established) = true := by
  decide +kernel

theorem auditor_exclusion_grounds_are_established_only_on_their_own_facts_and_thresholds_part_2 :
    (in_auswahl_management_service.rule_319_3_1_3_c.established &&
    in_auswahl_valuation_service.rule_319_3_1_3_d.established &&
    in_auswahl_minor_bookkeeping_service.rule_319_3_1_3_a.established false &&
    in_auswahl_minor_bookkeeping_service.rule_319_3_1_3.established false &&
    in_auswahl_service_through_a_firm_with_a_role.rule_319_3_1_3_a.established &&
    in_auswahl_service_through_a_firm_with_20_percent.rule_319_3_1_3_a.established false &&
    in_auswahl_service_through_a_firm_with_21_percent.rule_319_3_1_3_a.established &&
    !(in_auswahl_service_unknown.rule_319_3_1_3_a.established) &&
    in_auswahl_employs_an_excluded_person.rule_319_3_1_4.established &&
    in_auswahl_employs_an_excluded_person.rule_319_3_1.established &&
    in_auswahl_revenue_dependence.rule_319_3_1_5.established &&
    in_auswahl_revenue_dependence.rule_319_3_1_5_exemption.established false &&
    in_auswahl_revenue_dependence.rule_319_3_1.established &&
    in_auswahl_revenue_exactly_30_percent.rule_319_3_1_5.established false &&
    in_auswahl_revenue_four_years.rule_319_3_1_5.established false &&
    in_auswahl_revenue_not_expected.rule_319_3_1_5.established false &&
    in_auswahl_revenue_with_exemption.rule_319_3_1_5.established false &&
    in_auswahl_revenue_with_exemption.rule_319_3_1_5_exemption.established &&
    in_auswahl_spouse_holds_interest.rule_319_3_2.established &&
    !(in_auswahl_spouse_unknown.rule_319_3_2.established) &&
    in_auswahl_firm_with_an_excluded_representative.rule_319_4_1.established &&
    in_auswahl_natural_person_with_a_firm_ground.rule_319_4_1.established false &&
    in_auswahl_firm_with_an_excluded_board_member.rule_319_4_2.established &&
    in_auswahl_grouped_shareholders_with_21_percent.rule_319_4_2.established &&
    in_auswahl_grouped_shareholders_with_20_percent.rule_319_4_2.established false &&
    in_auswahl_group_auditor_with_bias.rule_319_5_1.established &&
    in_auswahl_group_auditor_without_ground.rule_319_5_1.established false &&
    in_auswahl_network.rule_319b_1_3.established &&
    !(in_auswahl_network_duration_unknown.rule_319b_1_3.established) &&
    in_auswahl_network_member_with_a_ground.rule_319b_1_1.established &&
    in_auswahl_network_member_without_influence.rule_319b_1_1.established false &&
    in_auswahl_network_member_with_a_service_ground.rule_319b_1_2.established &&
    in_auswahl_ground_without_a_network.rule_319b_1_1.established false &&
    in_auswahl_group_auditor_with_a_network_ground.rule_319b_2_1.established &&
    in_auswahl_other_version.rule_319_1_1.established false) = true := by
  decide +kernel

theorem appointment_follows_election_court_substitution_and_deadline_and_threshold_checks :
    (in_mandat_full.rule_318_1_1.established &&
    in_mandat_full.rule_318_1_2.established false &&
    in_mandat_full.rule_318_1_3.established &&
    in_mandat_full.rule_318_1_4.established &&
    in_mandat_full.rule_318_1_5.established &&
    in_mandat_full.rule_318_1a_1.established &&
    in_mandat_full.rule_318_2_1.established false &&
    in_mandat_full.rule_318_3_1.established &&
    in_mandat_full.rule_318_3_1_1.established &&
    in_mandat_full.rule_318_3_1_2.established false &&
    in_mandat_full.rule_318_3_2.established &&
    in_mandat_full.rule_318_3_3.established false &&
    in_mandat_full.rule_318_3_4.established false &&
    in_mandat_full.rule_318_3_6.established false &&
    in_mandat_full.rule_318_3_7.established &&
    in_mandat_full.rule_318_4_1.established false &&
    in_mandat_full.rule_318_4_2.established false &&
    in_mandat_full.rule_318_4_3.established false &&
    in_mandat_limited_company_with_deviating_contract.rule_318_1_1.established false &&
    in_mandat_limited_company_with_deviating_contract.rule_318_1_2.established &&
    in_mandat_elected_by_another_body.rule_318_1_1.established false &&
    in_mandat_group_auditor_elected_by_parent.rule_318_1_1.established &&
    in_mandat_group_auditor_elected_by_the_subsidiary.rule_318_1_1.established false &&
    in_mandat_elected_after_year_end.rule_318_1_3.established false &&
    in_mandat_mandate_not_prompt.rule_318_1_4.established false &&
    !(in_mandat_mandate_timing_unknown.rule_318_1_4.established) &&
    in_mandat_revoked_without_court_appointment.rule_318_1_5.established false &&
    in_mandat_revoked_after_court_appointment.rule_318_1_5.established &&
    in_mandat_restriction_void.rule_318_1a_1.established &&
    in_mandat_restriction_applied.rule_318_1a_1.established false &&
    in_mandat_group_auditor_is_the_parents_auditor.rule_318_2_1.established &&
    in_mandat_group_auditor_another_appointed.rule_318_2_1.established &&
    in_mandat_group_auditor_undetermined.rule_318_2_1.established false &&
    in_mandat_shareholders_with_5_percent.rule_318_3_1.established &&
    in_mandat_shareholders_with_4_9_percent.rule_318_3_1.established false &&
    in_mandat_shareholders_with_500000_euro.rule_318_3_1.established &&
    in_mandat_shareholders_with_499999_euro.rule_318_3_1.established false &&
    in_mandat_authority_applies_under_sentence_6.rule_318_3_1.established false &&
    in_mandat_authority_applies_under_sentence_6.rule_318_3_6.established &&
    in_mandat_ground_is_a_breach_of_the_appointment_rules.rule_318_3_1.established) = true := by
  decide +kernel

theorem appointment_follows_election_court_substitution_and_deadline_and_threshold_checks_part_2 :
    (in_mandat_ground_is_a_breach_of_the_appointment_rules.rule_318_3_1_1.established false &&
    in_mandat_ground_is_a_breach_of_the_appointment_rules.rule_318_3_1_2.established &&
    in_mandat_no_ground.rule_318_3_1.established false &&
    in_mandat_court_has_not_appointed.rule_318_3_1.established false &&
    in_mandat_application_on_day_14.rule_318_3_2.established &&
    in_mandat_application_on_day_15.rule_318_3_2.established false &&
    in_mandat_stockholder_without_objection.rule_318_3_2.established false &&
    in_mandat_stockholder_with_objection.rule_318_3_2.established &&
    in_mandat_later_ground_on_day_14.rule_318_3_3.established &&
    in_mandat_later_ground_on_day_15.rule_318_3_3.established false &&
    in_mandat_stockholder_for_three_months.rule_318_3_4.established &&
    in_mandat_stockholder_for_two_months.rule_318_3_4.established false &&
    in_mandat_application_after_the_certificate.rule_318_3_7.established false &&
    in_mandat_nobody_elected_by_year_end.rule_318_4_1.established &&
    in_mandat_nobody_elected_by_year_end.rule_318_4_3.established &&
    in_mandat_representatives_fail_to_apply.rule_318_4_3.established false &&
    in_mandat_authority_cannot_apply_under_paragraph_4.rule_318_4_1.established false &&
    in_mandat_elected_auditor_declined.rule_318_4_2.established &&
    in_mandat_elected_auditor_replaced.rule_318_4_2.established false &&
    in_mandat_other_version.rule_318_1_1.established false) = true := by
  decide +kernel

theorem audit_scope_covers_books_report_group_accounts_and_supervision :
    (in_umfang_full.rule_317_1_1.established &&
    in_umfang_full.rule_317_1_2.established &&
    in_umfang_full.rule_317_1_3.established &&
    in_umfang_full.rule_317_2_1.established &&
    in_umfang_full.rule_317_2_2.established &&
    in_umfang_full.rule_317_2_5.established &&
    in_umfang_full.rule_317_3_1.established &&
    in_umfang_full.rule_317_3_2.established &&
    in_umfang_full.rule_317_4_1.established &&
    in_umfang_full.rule_317_5_1.established &&
    in_umfang_bookkeeping_left_out.rule_317_1_1.established false &&
    in_umfang_articles_not_examined.rule_317_1_2.established false &&
    in_umfang_audit_plan_misses_misstatements.rule_317_1_3.established false &&
    in_umfang_management_report_not_examined.rule_317_2_1.established false &&
    in_umfang_risks_not_examined.rule_317_2_2.established false &&
    in_umfang_supplement_after_five_months.rule_317_2_5.established false &&
    in_umfang_no_separate_report.rule_317_2_5.established false &&
    !(in_umfang_separate_report_unknown.rule_317_2_5.established) &&
    in_umfang_single_company_audit.rule_317_3_1.established false &&
    in_umfang_included_accounts_not_checked.rule_317_3_1.established false &&
    in_umfang_other_auditors_work_not_documented.rule_317_3_2.established false &&
    in_umfang_no_other_auditor.rule_317_3_2.established false &&
    in_umfang_risk_system_not_assessed.rule_317_4_1.established false &&
    in_umfang_not_a_listed_stock_corporation.rule_317_4_1.established false &&
    in_umfang_standards_not_applied.rule_317_5_1.established false &&
    in_umfang_other_version.rule_317_1_1.established false) = true := by
  decide +kernel

theorem documents_and_explanations_are_owed_to_the_auditor :
    (in_vorlage_full.rule_320_1_1.established &&
    in_vorlage_full.rule_320_1_2.established &&
    in_vorlage_full.rule_320_2_1.established &&
    in_vorlage_full.rule_320_2_2.established &&
    in_vorlage_full.rule_320_2_3.established &&
    in_vorlage_full.rule_320_3_1.established &&
    in_vorlage_full.rule_320_4_1.established &&
    in_vorlage_full.rule_320_5_1.established &&
    in_vorlage_submitted_late.rule_320_1_1.established false &&
    !(in_vorlage_promptness_unknown.rule_320_1_1.established) &&
    in_vorlage_not_submitted.rule_320_1_1.established false &&
    in_vorlage_access_refused.rule_320_1_2.established false &&
    in_vorlage_explanations_withheld.rule_320_2_1.established false &&
    in_vorlage_explanations_not_necessary.rule_320_2_1.established false &&
    in_vorlage_explanations_not_necessary.rule_320_2_3.established false &&
    in_vorlage_no_preparation_need.rule_320_2_2.established false &&
    in_vorlage_affiliates_refuse.rule_320_2_3.established false &&
    in_vorlage_audit_reports_missing.rule_320_3_1.established false &&
    in_vorlage_no_audit_no_reports.rule_320_3_1.established &&
    in_vorlage_no_written_request.rule_320_4_1.established false &&
    in_vorlage_former_auditor_silent.rule_320_4_1.established false &&
    in_vorlage_parent_in_the_union.rule_320_5_1.established false &&
    in_vorlage_forwarding_not_necessary.rule_320_5_1.established false &&
    in_vorlage_other_version.rule_320_1_1.established false) = true := by
  decide +kernel

theorem audit_report_needs_written_clear_independent_and_timely_submission :
    (in_bericht_full.rule_321_1_1.established &&
    in_bericht_full.rule_321_1_2.established &&
    in_bericht_full.rule_321_1_3.established &&
    in_bericht_full.rule_321_2_1.established &&
    in_bericht_full.rule_321_3_1.established &&
    in_bericht_full.rule_321_4a_1.established &&
    in_bericht_full.rule_321_5_1.established &&
    in_bericht_full.rule_321_5_2.established &&
    in_bericht_no_report.rule_321_1_1.established false &&
    in_bericht_unclear_report.rule_321_1_2.established false &&
    in_bericht_position_not_first.rule_321_1_2.established false &&
    in_bericht_irregularities_not_reported.rule_321_1_3.established false &&
    in_bericht_no_irregularities.rule_321_1_3.established &&
    !(in_bericht_irregularities_unknown.rule_321_1_3.established) &&
    in_bericht_main_part_missing.rule_321_2_1.established false &&
    in_bericht_scope_section_missing.rule_321_3_1.established false &&
    in_bericht_independence_not_confirmed.rule_321_4a_1.established false &&
    in_bericht_unsigned.rule_321_5_1.established false &&
    in_bericht_not_submitted.rule_321_5_1.established false &&
    in_bericht_mandate_by_the_representatives.rule_321_5_2.established false &&
    in_bericht_no_committee.rule_321_5_2.established &&
    in_bericht_committee_served_later.rule_321_5_2.established false &&
    in_bericht_board_not_served.rule_321_5_2.established false &&
    in_bericht_other_version.rule_321_1_1.established false) = true := by
  decide +kernel

theorem insolvency_inspection_needs_three_years_and_the_stock_corporation_threshold :
    (in_insolvenz_full.rule_321a_1_1.established &&
    in_insolvenz_full.rule_321a_1_2.established &&
    in_insolvenz_full.rule_321a_2_1.established false &&
    in_insolvenz_full.rule_321a_2_2.established &&
    in_insolvenz_full.rule_321a_3_1.established &&
    in_insolvenz_full.rule_321a_3_2.established &&
    in_insolvenz_full.rule_321a_3_3.established &&
    in_insolvenz_full.rule_321a_4_1.established &&
    in_insolvenz_stock_corporation_shareholder_with_1_percent.rule_321a_2_1.established &&
    in_insolvenz_stock_corporation_shareholder_with_0_9_percent.rule_321a_2_1.established false &&
    in_insolvenz_stock_corporation_shareholder_with_100000_euro.rule_321a_2_1.established &&
    in_insolvenz_stock_corporation_shareholder_with_99999_euro.rule_321a_2_1.established false &&
    in_insolvenz_creditor_of_a_stock_corporation.rule_321a_2_1.established false &&
    in_insolvenz_no_proceeding.rule_321a_1_1.established false &&
    !(in_insolvenz_proceeding_unknown.rule_321a_1_1.established) &&
    in_insolvenz_four_years_requested.rule_321a_1_1.established false &&
    in_insolvenz_no_year_requested.rule_321a_1_1.established false &&
    in_insolvenz_other_requester.rule_321a_1_1.established false &&
    in_insolvenz_other_requester.rule_321a_2_2.established false &&
    in_insolvenz_other_requester.rule_321a_3_3.established false &&
    in_insolvenz_claim_against_a_non_holder.rule_321a_1_2.established false &&
    in_insolvenz_not_explained.rule_321a_2_2.established false &&
    in_insolvenz_no_disadvantage.rule_321a_3_1.established false &&
    in_insolvenz_objection_not_raised.rule_321a_3_1.established false &&
    in_insolvenz_secrecy_not_preserved.rule_321a_3_2.established false &&
    in_insolvenz_inspector_breaks_secrecy.rule_321a_3_3.established false &&
    in_insolvenz_group_accounts_not_due.rule_321a_4_1.established false &&
    in_insolvenz_group_rules_not_applied.rule_321a_4_1.established false &&
    in_insolvenz_other_version.rule_321a_1_1.established false) = true := by
  decide +kernel

theorem certificate_outcome_matches_objections_and_ability_to_judge :
    (in_vermerk_unqualified.rule_322_1_1.established &&
    in_vermerk_unqualified.rule_322_2_1.established &&
    in_vermerk_unqualified.rule_322_2_1_1.established &&
    in_vermerk_unqualified.rule_322_2_1_2.established false &&
    in_vermerk_unqualified.rule_322_2_1_3.established false &&
    in_vermerk_unqualified.rule_322_2_1_4.established false &&
    in_vermerk_unqualified.rule_322_4_1.established &&
    in_vermerk_unqualified.rule_322_4_4.established false &&
    in_vermerk_unqualified.rule_322_5_1.established false &&
    in_vermerk_unqualified.rule_322_7_1.established &&
    in_vermerk_unqualified.rule_322_7_3.established &&
    in_vermerk_qualified.rule_322_2_1_2.established &&
    in_vermerk_qualified.rule_322_2_1_1.established false &&
    in_vermerk_qualified.rule_322_4_1.established &&
    in_vermerk_qualified.rule_322_4_4.established &&
    in_vermerk_qualified_with_an_unfair_picture.rule_322_4_4.established false &&
    !(in_vermerk_qualified_picture_unknown.rule_322_4_4.established) &&
    in_vermerk_refused_on_objections.rule_322_2_1_3.established &&
    in_vermerk_refused_on_objections.rule_322_4_1.established &&
    in_vermerk_refused_without_an_opinion.rule_322_2_1_4.established &&
    in_vermerk_refused_without_an_opinion.rule_322_5_1.established &&
    in_vermerk_unqualified_despite_objections.rule_322_4_1.established false &&
    !(in_vermerk_objections_unknown.rule_322_4_1.established) &&
    in_vermerk_unqualified_although_no_opinion_possible.rule_322_5_1.established false &&
    in_vermerk_outcome_unclear.rule_322_2_1.established false &&
    in_vermerk_outcome_unclear.rule_322_2_1_1.established false &&
    in_vermerk_unwritten.rule_322_1_1.established false &&
    in_vermerk_no_place_and_date.rule_322_7_1.established false &&
    in_vermerk_firm_signed_by_another_person.rule_322_7_3.established false &&
    in_vermerk_natural_person_auditor.rule_322_7_3.established false &&
    in_vermerk_other_version.rule_322_1_1.established false) = true := by
  decide +kernel

theorem liability_caps_follow_category_and_degree_of_fault :
    (in_haftung_negligence_other_company.rule_323_1_3.established &&
    in_haftung_negligence_other_company.rule_323_2_1_1.established false &&
    in_haftung_negligence_other_company.rule_323_2_1_2.established false &&
    in_haftung_negligence_other_company.rule_323_2_1_3.established &&
    in_haftung_negligence_other_company.rule_323_2_2.established false &&
    in_haftung_negligence_other_company.rule_323_2_3.established false &&
    in_haftung_negligence_other_company.rule_323_2_4.established false &&
    in_haftung_negligence_other_company.rule_323_2_5.established false &&
    in_haftung_negligence_other_company.rule_323_3_1.established &&
    in_haftung_negligence_other_company.rule_323_4_1.established &&
    in_haftung_negligence_number_1.rule_323_2_1_1.established &&
    in_haftung_negligence_number_1.rule_323_2_1_3.established false &&
    in_haftung_number_1_above_the_cap.rule_323_2_1_1.established false &&
    in_haftung_number_1_damage_below_the_cap.rule_323_2_1_1.established &&
    in_haftung_negligence_numbers_2_and_3.rule_323_2_1_2.established &&
    in_haftung_numbers_2_and_3_above_the_cap.rule_323_2_1_2.established false &&
    in_haftung_other_company_above_the_cap.rule_323_2_1_3.established false &&
    in_haftung_intent_without_a_cap.rule_323_2_2.established &&
    in_haftung_intent_without_a_cap.rule_323_2_1_3.established false &&
    in_haftung_intent_capped_wrongly.rule_323_2_2.established false &&
    in_haftung_gross_negligence_number_1.rule_323_2_2.established &&
    in_haftung_gross_negligence_numbers_2_and_3.rule_323_2_3.established &&
    in_haftung_gross_negligence_numbers_2_and_3_above_the_cap.rule_323_2_3.established false &&
    in_haftung_gross_negligence_other_company.rule_323_2_4.established &&
    in_haftung_several_persons_within_the_cap.rule_323_2_5.established &&
    in_haftung_several_persons_above_the_cap.rule_323_2_5.established false &&
    in_haftung_no_breach.rule_323_1_3.established false &&
    !(in_haftung_breach_unknown.rule_323_1_3.established) &&
    in_haftung_no_damage.rule_323_1_3.established false &&
    in_haftung_secrecy_not_towards_the_firms_board.rule_323_3_1.established false &&
    in_haftung_natural_person_auditor.rule_323_3_1.established false &&
    in_haftung_liability_excluded_by_contract.rule_323_4_1.established false &&
    in_haftung_contract_clause_void.rule_323_4_1.established &&
    in_haftung_other_version.rule_323_1_3.established false) = true := by
  decide +kernel

theorem committee_duty_has_three_exemptions_and_an_independent_majority :
    (in_ausschuss_committee_established.rule_324_1_1.established &&
    in_ausschuss_committee_established.rule_324_1_2_1.established false &&
    in_ausschuss_committee_established.rule_324_1_2_2.established false &&
    in_ausschuss_committee_established.rule_324_1_2_3.established false &&
    in_ausschuss_committee_established.rule_324_1_3.established false &&
    in_ausschuss_committee_established.rule_324_2_1.established &&
    in_ausschuss_committee_established.rule_324_2_2.established &&
    in_ausschuss_committee_established.rule_324_2_3.established &&
    in_ausschuss_committee_established.rule_324_2_5.established &&
    in_ausschuss_no_committee.rule_324_1_1.established false &&
    in_ausschuss_asset_backed_issuer.rule_324_1_1.established &&
    in_ausschuss_asset_backed_issuer.rule_324_1_2_1.established &&
    in_ausschuss_asset_backed_issuer.rule_324_1_3.established &&
    in_ausschuss_asset_backed_issuer_without_annex.rule_324_1_3.established false &&
    in_ausschuss_credit_institution_with_small_debt.rule_324_1_1.established &&
    in_ausschuss_credit_institution_with_small_debt.rule_324_1_2_2.established &&
    in_ausschuss_credit_institution_above_100_million.rule_324_1_2_2.established false &&
    in_ausschuss_credit_institution_above_100_million.rule_324_1_1.established false &&
    in_ausschuss_credit_institution_with_a_prospectus.rule_324_1_2_2.established false &&
    in_ausschuss_investment_fund.rule_324_1_1.established &&
    in_ausschuss_investment_fund.rule_324_1_2_3.established &&
    in_ausschuss_not_a_public_interest_entity.rule_324_1_1.established false &&
    in_ausschuss_board_present.rule_324_1_1.established false &&
    !(in_ausschuss_board_unknown.rule_324_1_1.established) &&
    in_ausschuss_members_not_elected_by_shareholders.rule_324_2_1.established false &&
    in_ausschuss_independent_half_of_the_members.rule_324_2_2.established false &&
    in_ausschuss_chair_not_independent.rule_324_2_2.established false &&
    in_ausschuss_chair_manages_the_company.rule_324_2_3.established false &&
    in_ausschuss_a_competent_board_exists.rule_324_2_5.established false &&
    in_ausschuss_no_proposal.rule_324_2_5.established false &&
    in_ausschuss_other_version.rule_324_1_1.established false) = true := by
  decide +kernel

end Examples

def package : Package :=
  ⟨"statutory-audit", "Abschlussprüfung: Pflicht, Gegenstand, Bestellung, Auswahl und Ausschluss, Vorlage, Bericht, Bestätigungsvermerk, Verantwortlichkeit und Prüfungsausschuss nach §§ 316 bis 324a HGB", Examples.cases⟩

end GermanLegalLean.HGB.StatutoryAudit
