import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.HGB.CreditInstitutionSanctions

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)

abbrev Day := BGB.Deadlines.Date

/-! ### Quellen -/

abbrev src_340k_1_1a := "hgb.340k.1.1.audit-regardless-of-size"
abbrev src_340k_1_1b := "hgb.340k.1.1.section-319-1-sentence-2-not-applied"
abbrev src_340k_1_2 := "hgb.340k.1.2.audit-before-the-end-of-the-fifth-month"
abbrev src_340k_1_3 := "hgb.340k.1.3.adoption-without-delay-after-the-audit"
abbrev src_340k_1_4 := "hgb.340k.1.4.german-audit-rules-only-where-the-eu-regulation-does-not-apply"
abbrev src_340k_2_1 := "hgb.340k.2.1.cooperatives-are-audited-by-their-association"
abbrev src_340k_2_2 := "hgb.340k.2.2.association-with-two-board-members"
abbrev src_340k_2_3a := "hgb.340k.2.3.independence-rules-apply-to-the-association"
abbrev src_340k_2_3b := "hgb.340k.2.3.supervisory-body-members-exempt-where-the-auditor-is-independent"
abbrev src_340k_2_4 := "hgb.340k.2.4.association-needs-a-registration-extract"
abbrev src_340k_2_5 := "hgb.340k.2.5.association-also-audits-the-group-accounts"
abbrev src_340k_2a_1 := "hgb.340k.2a.1.certificate-signed-only-by-auditors"
abbrev src_340k_2a_2 := "hgb.340k.2a.2.auditors-act-independently-and-on-their-own-responsibility"
abbrev src_340k_2a_3 := "hgb.340k.2a.3.reports-are-impartial"
abbrev src_340k_2a_4 := "hgb.340k.2a.4.no-instructions-from-non-auditors"
abbrev src_340k_2a_5 := "hgb.340k.2a.5.enough-auditors-for-responsible-audits"
abbrev src_340k_3_1 := "hgb.340k.3.1.savings-banks-may-be-audited-by-the-audit-office"
abbrev src_340k_3_2a := "hgb.340k.3.2.head-of-the-audit-office-is-qualified"
abbrev src_340k_3_2b := "hgb.340k.3.2.independence-rules-apply-to-the-staff-of-the-savings-bank-association"
abbrev src_340k_3_3 := "hgb.340k.3.3.article-5-does-not-apply-to-audit-offices"
abbrev src_340k_3_4 := "hgb.340k.3.4.auditor-independent-of-the-bodies-of-the-association"
abbrev src_340k_3_5 := "hgb.340k.3.5.audit-office-needs-a-registration-extract"
abbrev src_340k_4_1 := "hgb.340k.4.1.savings-banks-excluded-from-articles-4-16-17-19"
abbrev src_340k_4_2 := "hgb.340k.4.2.articles-4-and-10-apply-to-the-staff"
abbrev src_340k_4_3 := "hgb.340k.4.3.articles-4-and-10-do-not-apply-to-audit-offices"
abbrev src_340k_5_1 := "hgb.340k.5.1.public-interest-institutions-apply-section-324"
abbrev src_340k_5_2 := "hgb.340k.5.2.savings-banks-and-public-law-institutions-only-where-state-law-permits"
abbrev src_340k_5_3 := "hgb.340k.5.3.cooperatives-act-provisions-remain"
abbrev src_340k_5_4 := "hgb.340k.5.4.section-324-3-not-applicable-to-cooperatives-and-public-law-institutions"
abbrev src_340l_1_1a := "hgb.340l.1.1.disclosure-in-german-under-section-325"
abbrev src_340l_1_1b := "hgb.340l.1.1.section-329-applies"
abbrev src_340l_1_2 := "hgb.340l.1.2.disclosure-in-the-states-with-a-branch"
abbrev src_340l_1_3 := "hgb.340l.1.3.foreign-disclosure-follows-the-law-of-that-state"
abbrev src_340l_2_1a := "hgb.340l.2.1.branches-disclose-the-accounts-of-the-head-office"
abbrev src_340l_2_1b := "hgb.340l.2.1.section-329-applies-to-branches"
abbrev src_340l_2_2 := "hgb.340l.2.2.third-country-companies-disclose-the-chamber-certificate"
abbrev src_340l_2_3 := "hgb.340l.2.3.certificate-not-required-for-debt-securities"
abbrev src_340l_2_3_1 := "hgb.340l.2.3.1.debt-securities-of-at-least-100000-euro"
abbrev src_340l_2_3_2 := "hgb.340l.2.3.2.debt-securities-of-at-least-50000-euro-issued-before-2011"
abbrev src_340l_2_4 := "hgb.340l.2.4.no-separate-accounts-for-third-country-branches"
abbrev src_340l_2_5 := "hgb.340l.2.5.documents-transmitted-in-german"
abbrev src_340l_2_6 := "hgb.340l.2.6.documents-of-the-head-office-in-other-forms"
abbrev src_340l_2_6_1 := "hgb.340l.2.6.1.in-english"
abbrev src_340l_2_6_2 := "hgb.340l.2.6.2.in-a-copy-certified-by-the-register"
abbrev src_340l_2_6_3 := "hgb.340l.2.6.3.in-a-copy-certified-by-an-auditor"
abbrev src_340l_2_6_4 := "hgb.340l.2.6.certified-translation-of-the-register-certification"
abbrev src_340l_3_1 := "hgb.340l.3.1.section-339-not-applicable-to-cooperatives"
abbrev src_340l_4_0 := "hgb.340l.4.1.choice-of-an-individual-ifrs-statement"
abbrev src_340l_4_1 := "hgb.340l.4.1.1.first-subsection-also-applies-to-other-legal-forms"
abbrev src_340l_4_2 := "hgb.340l.4.1.2.personnel-expenses-by-the-bank-layout"
abbrev src_340l_4_3 := "hgb.340l.4.1.3.krefv-replaces-section-285-9-c"
abbrev src_340l_4_4 := "hgb.340l.4.1.4.section-340a-4-applies-to-the-notes"
abbrev src_340l_4_5 := "hgb.340l.4.1.5.remaining-provisions-do-not-apply"
abbrev src_340m_1_1 := "hgb.340m.1.1.criminal-provisions-extended-to-other-institutions"
abbrev src_340m_1_2 := "hgb.340m.1.2.section-331-extended-to-managers-and-owners"
abbrev src_340m_1_2_1 := "hgb.340m.1.2.1.manager-of-a-credit-or-financial-services-institution"
abbrev src_340m_1_2_1a := "hgb.340m.1.2.1a.manager-of-a-securities-institution"
abbrev src_340m_1_2_2 := "hgb.340m.1.2.2.manager-of-a-payment-institution"
abbrev src_340m_1_2_3 := "hgb.340m.1.2.3.owner-of-a-sole-trader-institution"
abbrev src_340m_1_2_4 := "hgb.340m.1.2.4.manager-of-a-branch-under-section-53-kwg"
abbrev src_340m_2_1 := "hgb.340m.2.1.punishment-up-to-one-year"
abbrev src_340m_2_1_1 := "hgb.340m.2.1.1.act-for-an-advantage"
abbrev src_340m_2_1_2 := "hgb.340m.2.1.2.persistent-repetition"
abbrev src_340m_3 := "hgb.340m.3.1.notification-under-section-335c-2"
abbrev src_340n_1_1 := "hgb.340n.1.1.misconduct-in-accounting-by-managers-owners-and-supervisory-board-members"
abbrev src_340n_1_1_1 := "hgb.340n.1.1.1.annual-accounts-and-interim-accounts"
abbrev src_340n_1_1_1_a := "hgb.340n.1.1.1.a.form-or-content"
abbrev src_340n_1_1_1_b := "hgb.340n.1.1.1.b.valuation"
abbrev src_340n_1_1_1_c := "hgb.340n.1.1.1.c.layout"
abbrev src_340n_1_1_1_d := "hgb.340n.1.1.1.d.notes"
abbrev src_340n_1_1_2 := "hgb.340n.1.1.2.group-accounts-and-interim-group-accounts"
abbrev src_340n_1_1_2_a := "hgb.340n.1.1.2.a.scope-of-consolidation"
abbrev src_340n_1_1_2_b := "hgb.340n.1.1.2.b.form-or-content-of-the-group-accounts"
abbrev src_340n_1_1_2_c := "hgb.340n.1.1.2.c.consolidation-principles"
abbrev src_340n_1_1_2_d := "hgb.340n.1.1.2.d.valuation-in-the-group-accounts"
abbrev src_340n_1_1_2_e := "hgb.340n.1.1.2.e.associated-undertakings"
abbrev src_340n_1_1_2_f := "hgb.340n.1.1.2.f.notes-to-the-group-accounts"
abbrev src_340n_1_1_3 := "hgb.340n.1.1.3.management-report-and-non-financial-report"
abbrev src_340n_1_1_4 := "hgb.340n.1.1.4.group-management-report-and-non-financial-group-report"
abbrev src_340n_1_1_5 := "hgb.340n.1.1.5.disclosure-publication-or-reproduction"
abbrev src_340n_1_1_6 := "hgb.340n.1.1.6.regulation-under-section-330"
abbrev src_340n_1_2 := "hgb.340n.1.2.missing-determinations-do-not-exclude-section-289f"
abbrev src_340n_1_3 := "hgb.340n.1.3.missing-determinations-do-not-exclude-section-315d"
abbrev src_340n_2_1 := "hgb.340n.2.1.certificate-for-an-institution"
abbrev src_340n_2_1_1 := "hgb.340n.2.1.1.institution-of-public-interest"
abbrev src_340n_2_1_2 := "hgb.340n.2.1.2.other-institution"
abbrev src_340n_2_1_3 := "hgb.340n.2.1.although-excluded-as-auditor"
abbrev src_340n_2_2 := "hgb.340n.2.2.certificate-for-a-public-interest-institution-despite-the-regulation"
abbrev src_340n_2_2_1 := "hgb.340n.2.2.1.breach-of-article-5-of-the-regulation"
abbrev src_340n_2_2_2 := "hgb.340n.2.2.2.article-17-3-of-the-regulation"
abbrev src_340n_2_3 := "hgb.340n.2.3.definition-of-the-accounts"
abbrev src_340n_2_4 := "hgb.340n.2.4.definition-of-the-institution"
abbrev src_340n_2a_1 := "hgb.340n.2a.1.audit-committee-members"
abbrev src_340n_2a_1_1 := "hgb.340n.2a.1.1.committee-of-an-institution-that-is-not-a-savings-bank"
abbrev src_340n_2a_1_1_a := "hgb.340n.2a.1.1.a.independence-not-monitored"
abbrev src_340n_2a_1_1_b := "hgb.340n.2a.1.1.b.defective-recommendation"
abbrev src_340n_2a_1_1_c := "hgb.340n.2a.1.1.c.defective-proposal"
abbrev src_340n_2a_1_2 := "hgb.340n.2a.1.2.committee-of-a-savings-bank"
abbrev src_340n_3_1_a := "hgb.340n.3.1.up-to-500000-euro"
abbrev src_340n_3_1_b := "hgb.340n.3.1.up-to-50000-euro"
abbrev src_340n_3_2_1 := "hgb.340n.3.2.1.two-million-euro"
abbrev src_340n_3_2_2 := "hgb.340n.3.2.2.twice-the-economic-advantage"
abbrev src_340n_3_2 := "hgb.340n.3.2.capital-market-institutions-the-higher-of-two-amounts"
abbrev src_340n_3a_1_1 := "hgb.340n.3a.1.1.ten-million-euro"
abbrev src_340n_3a_1_2 := "hgb.340n.3a.1.2.five-percent-of-annual-turnover"
abbrev src_340n_3a_1_3 := "hgb.340n.3a.1.3.twice-the-economic-advantage-of-the-association"
abbrev src_340n_3a_1 := "hgb.340n.3a.1.association-fine-the-highest-of-three-amounts"
abbrev src_340n_3a_2 := "hgb.340n.3a.2.section-30-owig-applies-in-the-certificate-cases"
abbrev src_340n_3b_1_1 := "hgb.340n.3b.1.1.total-of-the-items-under-directive-86-635"
abbrev src_340n_3b_1_2 := "hgb.340n.3b.1.2.turnover-under-national-accounting-rules"
abbrev src_340n_3b_2 := "hgb.340n.3b.2.group-turnover-of-the-largest-group"
abbrev src_340n_3b_3_1 := "hgb.340n.3b.3.preceding-year-where-the-current-accounts-are-unavailable"
abbrev src_340n_3b_3_2 := "hgb.340n.3b.3.estimate-where-no-accounts-are-available"
abbrev src_340n_4_1 := "hgb.340n.4.1.financial-supervisory-authority"
abbrev src_340n_4_2 := "hgb.340n.4.1.auditor-oversight-body"
abbrev src_340n_5_1 := "hgb.340n.5.1.decisions-forwarded-to-the-oversight-body"
abbrev src_340o_1_1 := "hgb.340o.1.1.1.managers-and-owners-who-do-not-disclose"
abbrev src_340o_1_2 := "hgb.340o.1.1.2.branch-managers-who-do-not-disclose"
abbrev src_340o_1_3 := "hgb.340o.1.1.federal-office-of-justice-sets-the-fine"
abbrev src_340o_2_1 := "hgb.340o.2.1.sections-335-to-335b-apply"
abbrev src_340o_2_1_1 := "hgb.340o.2.1.1.total-of-the-items-under-directive-86-635"
abbrev src_340o_2_1_2 := "hgb.340o.2.1.2.turnover-under-national-accounting-rules"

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


/-! ### § 340k: Prüfung -/

inductive Rechtsform where
  | sonstige | genossenschaft | verein | sparkasse | oeffentlichRechtlich
  deriving BEq, DecidableEq

inductive Pruefer where
  | wirtschaftspruefer | verband | pruefungsstelle
  deriving BEq, DecidableEq

/-- Prüfung der Kreditinstitute (§ 340k). Fristen sind Nat-Eingaben: Monat der Prüfung im folgenden Geschäftsjahr, Tage seit Prüfungsbeginn. -/
structure Pruefung extends Ctx where
  institution : Evidence := .unknown
  form : Rechtsform := .sonstige
  pie : Evidence := .unknown
  auditor : Pruefer := .wirtschaftspruefer
  audited : Bool := false
  claimsSizeExemption : Bool := false
  s319Abs1S2Applied : Bool := false
  auditMonth : Nat := 0
  adoptedAfterAudit : Bool := false
  adoptedPromptly : Evidence := .unknown
  euRegApplies : Evidence := .unknown
  germanRulesApplied : Bool := false
  memberOfVerband : Evidence := .unknown
  boardMembers : Nat := 0
  boardAuditors : Nat := 0
  independenceApplied : Bool := false
  supervisoryIndependent : Evidence := .unknown
  s319Abs3Nr2Applied : Bool := false
  hasExtract : Bool := false
  firstAudit : Bool := false
  extractDays : Nat := 0
  parentCooperative : Bool := false
  groupAuditedByVerband : Bool := false
  signedOnlyByAuditors : Bool := false
  conductIndependent : Evidence := .unknown
  impartialReports : Evidence := .unknown
  instructedByNonAuditor : Bool := false
  enoughAuditors : Evidence := .unknown
  headQualified : Evidence := .unknown
  staffIndependenceApplied : Bool := false
  art5Applied : Bool := false
  independentFromBodies : Evidence := .unknown
  stateLawDiffers : Bool := false
  euArt16Applied : Bool := false
  euStaffArtsApplied : Bool := false
  euStelleArtsApplied : Bool := false
  boardWithoutQualified : Bool := false
  s324Applied : Bool := false
  gengKept : Bool := false
  s324Abs3Applied : Bool := false

def Pruefung.inst (a : Pruefung) : Guard := .fact "Das Unternehmen ist ein Kreditinstitut" a.institution

def Pruefung.coop (a : Pruefung) : Guard := .all [a.inst,
  .check "Das Kreditinstitut ist eine Genossenschaft oder ein rechtsfähiger wirtschaftlicher Verein" (a.form == .genossenschaft || a.form == .verein)]

def Pruefung.byVerband (a : Pruefung) : Guard := .all [a.coop, .check "Die Prüfung führt der Prüfungsverband durch" (a.auditor == .verband)]

def Pruefung.savings (a : Pruefung) : Guard := .all [a.inst, .check "Das Kreditinstitut ist eine Sparkasse" (a.form == .sparkasse)]

def Pruefung.byStelle (a : Pruefung) : Guard := .all [a.savings, .check "Die Prüfung führt die Prüfungsstelle des Sparkassen- und Giroverbands durch" (a.auditor == .pruefungsstelle)]

def Pruefung.extractOk (a : Pruefung) : Guard := .all [
  .check "Der Auszug über die Eintragung nach § 40a der Wirtschaftsprüferordnung liegt vor" a.hasExtract,
  .check "Bei erstmaliger Prüfung liegt er spätestens sechs Wochen (42 Tage) nach deren Beginn vor" (!a.firstAudit || decide (a.extractDays ≤ 42))]

def Pruefung.rule_340k_1_1a (a : Pruefung) : Guard := .all [
  a.base src_340k_1_1a, a.inst, .check "Jahresabschluss, Lagebericht, Konzernabschluss und Konzernlagebericht sind prüfen zu lassen und geprüft" (a.audited), .check "Das Kreditinstitut beansprucht keine größenabhängige Befreiung von der Prüfung" (!a.claimsSizeExemption)]

def Pruefung.rule_340k_1_1b (a : Pruefung) : Guard := .all [
  a.base src_340k_1_1b, a.inst, .check "§ 319 Absatz 1 Satz 2 ist nicht angewandt" (!a.s319Abs1S2Applied)]

def Pruefung.rule_340k_1_2 (a : Pruefung) : Guard := .all [
  a.base src_340k_1_2, a.inst, .check "Jahresabschluss, Lagebericht, Konzernabschluss und Konzernlagebericht sind prüfen zu lassen und geprüft" (a.audited), .check "Die Prüfung ist spätestens im fünften Monat des folgenden Geschäftsjahrs vorgenommen" (1 ≤ a.auditMonth && a.auditMonth ≤ 5)]

def Pruefung.rule_340k_1_3 (a : Pruefung) : Guard := .all [
  a.base src_340k_1_3, a.inst, .check "Jahresabschluss, Lagebericht, Konzernabschluss und Konzernlagebericht sind prüfen zu lassen und geprüft" (a.audited), .check "Der Jahresabschluss ist nach der Prüfung festgestellt" (a.adoptedAfterAudit), .fact "Die Feststellung erfolgt unverzüglich" a.adoptedPromptly]

def Pruefung.rule_340k_1_4 (a : Pruefung) : Guard := .all [
  a.base src_340k_1_4, a.inst, .fact "Das Kreditinstitut ist ein Unternehmen von öffentlichem Interesse nach § 316a Satz 2 Nummer 1 oder 2" a.pie, .any [.neg (.fact "Die Verordnung (EU) Nr. 537/2014 ist anzuwenden" a.euRegApplies), .check "Die Vorschriften des Dritten Unterabschnitts werden nicht angewandt" (!a.germanRulesApplied)]]

def Pruefung.rule_340k_2_1 (a : Pruefung) : Guard := .all [
  a.base src_340k_2_1, a.byVerband, .fact "Das Kreditinstitut gehört dem Prüfungsverband als Mitglied an" a.memberOfVerband, .check "Mehr als die Hälfte der geschäftsführenden Vorstandsmitglieder des Verbands sind Wirtschaftsprüfer (bei zwei Mitgliedern genügt einer)" ((2 * a.boardAuditors > a.boardMembers) || (a.boardMembers == 2 && 1 ≤ a.boardAuditors))]

def Pruefung.rule_340k_2_2 (a : Pruefung) : Guard := .all [
  a.base src_340k_2_2, a.byVerband, .check "Der Verband hat nur zwei Vorstandsmitglieder" (a.boardMembers == 2), .check "Mindestens eines der beiden Vorstandsmitglieder ist Wirtschaftsprüfer" (1 ≤ a.boardAuditors)]

def Pruefung.rule_340k_2_3a (a : Pruefung) : Guard := .all [
  a.base src_340k_2_3a, a.byVerband, .check "§ 319 Absätze 2 und 3 sind entsprechend angewandt" (a.independenceApplied)]

def Pruefung.rule_340k_2_3b (a : Pruefung) : Guard := .all [
  a.base src_340k_2_3b, a.byVerband, .fact "Die Unabhängigkeit des Abschlussprüfers von Weisungen des Aufsichtsorgans ist sichergestellt" a.supervisoryIndependent, .check "§ 319 Absatz 3 Satz 1 Nummer 2 ist auf Aufsichtsorgan-Mitglieder nicht angewandt" (!a.s319Abs3Nr2Applied)]

def Pruefung.rule_340k_2_4 (a : Pruefung) : Guard := .all [
  a.base src_340k_2_4, a.byVerband, a.extractOk]

def Pruefung.rule_340k_2_5 (a : Pruefung) : Guard := .all [
  a.base src_340k_2_5, a.byVerband, .check "Das Mutterunternehmen ist eine Genossenschaft" (a.parentCooperative), .check "Der Prüfungsverband prüft auch Konzernabschluss und Konzernlagebericht" (a.groupAuditedByVerband), a.rule_340k_2_1]

def Pruefung.rule_340k_2a_1 (a : Pruefung) : Guard := .all [
  a.base src_340k_2a_1, a.byVerband, .check "Der Bestätigungsvermerk ist nur von Wirtschaftsprüfern unterzeichnet" (a.signedOnlyByAuditors)]

def Pruefung.rule_340k_2a_2 (a : Pruefung) : Guard := .all [
  a.base src_340k_2a_2, a.byVerband, .fact "Die Wirtschaftsprüfer üben die Prüfungstätigkeit unabhängig, gewissenhaft, verschwiegen und eigenverantwortlich aus" a.conductIndependent]

def Pruefung.rule_340k_2a_3 (a : Pruefung) : Guard := .all [
  a.base src_340k_2a_3, a.byVerband, .fact "Die Wirtschaftsprüfer verhalten sich bei der Erstattung von Prüfungsberichten unparteiisch" a.impartialReports]

def Pruefung.rule_340k_2a_4 (a : Pruefung) : Guard := .all [
  a.base src_340k_2a_4, a.byVerband, .check "Nichtprüfer haben keine Weisungen zur Prüfungstätigkeit erteilt" (!a.instructedByNonAuditor)]

def Pruefung.rule_340k_2a_5 (a : Pruefung) : Guard := .all [
  a.base src_340k_2a_5, a.byVerband, .fact "Die Zahl der Wirtschaftsprüfer ist so bemessen, dass die Prüfung verantwortlich durchgeführt werden kann" a.enoughAuditors]

def Pruefung.rule_340k_3_1 (a : Pruefung) : Guard := .all [
  a.base src_340k_3_1, a.byStelle, .check "Jahresabschluss, Lagebericht, Konzernabschluss und Konzernlagebericht sind prüfen zu lassen und geprüft" (a.audited)]

def Pruefung.rule_340k_3_2a (a : Pruefung) : Guard := .all [
  a.base src_340k_3_2a, a.byStelle, .fact "Der Leiter der Prüfungsstelle erfüllt die Voraussetzungen des § 319 Absatz 1 Satz 1 und 2" a.headQualified]

def Pruefung.rule_340k_3_2b (a : Pruefung) : Guard := .all [
  a.base src_340k_3_2b, a.byStelle, .check "Die genannten Unabhängigkeitsvorschriften sind auf die Beschäftigten entsprechend angewandt" (a.staffIndependenceApplied)]

def Pruefung.rule_340k_3_3 (a : Pruefung) : Guard := .all [
  a.base src_340k_3_3, a.byStelle, .check "Artikel 5 der Verordnung (EU) Nr. 537/2014 ist auf die Prüfungsstelle nicht angewandt" (!a.art5Applied)]

def Pruefung.rule_340k_3_4 (a : Pruefung) : Guard := .all [
  a.base src_340k_3_4, a.byStelle, .fact "Der Abschlussprüfer kann die Prüfung unabhängig von Weisungen der Verbandsorgane durchführen" a.independentFromBodies]

def Pruefung.rule_340k_3_5 (a : Pruefung) : Guard := .all [
  a.base src_340k_3_5, a.byStelle, .check "Das Landesrecht sieht nichts anderes vor" (!a.stateLawDiffers), a.extractOk]

def Pruefung.rule_340k_4_1 (a : Pruefung) : Guard := .all [
  a.base src_340k_4_1, a.savings, .check "Die genannten Artikel der Verordnung (EU) Nr. 537/2014 sind auf die Sparkasse nicht angewandt" (!a.euArt16Applied)]

def Pruefung.rule_340k_4_2 (a : Pruefung) : Guard := .all [
  a.base src_340k_4_2, a.savings, .check "Die genannten Artikel sind auf die Beschäftigten entsprechend angewandt" (a.euStaffArtsApplied)]

def Pruefung.rule_340k_4_3 (a : Pruefung) : Guard := .all [
  a.base src_340k_4_3, a.byStelle, .check "Die genannten Artikel sind auf die Prüfungsstelle nicht angewandt" (!a.euStelleArtsApplied)]

def Pruefung.rule_340k_5_1 (a : Pruefung) : Guard := .all [
  a.base src_340k_5_1, a.inst, .fact "Das Kreditinstitut ist ein Unternehmen von öffentlichem Interesse nach § 316a Satz 2 Nummer 1 oder 2" a.pie, .check "Das Kreditinstitut hat keinen Aufsichts- oder Verwaltungsrat, der die Voraussetzungen des § 100 Absatz 5 des Aktiengesetzes erfüllen muss" (a.boardWithoutQualified), .check "§ 324 ist angewandt" (a.s324Applied)]

def Pruefung.rule_340k_5_2 (a : Pruefung) : Guard := .all [
  a.base src_340k_5_2, a.inst, .check "Das Kreditinstitut ist eine Sparkasse oder ein landesrechtliches öffentlich-rechtliches Kreditinstitut" (a.form == .sparkasse || a.form == .oeffentlichRechtlich), .check "Das Landesrecht sieht nichts anderes vor" (!a.stateLawDiffers), .check "§ 324 ist angewandt" (a.s324Applied)]

def Pruefung.rule_340k_5_3 (a : Pruefung) : Guard := .all [
  a.base src_340k_5_3, a.coop, .check "Die Vorschriften des Genossenschaftsgesetzes sind beachtet" (a.gengKept)]

def Pruefung.rule_340k_5_4 (a : Pruefung) : Guard := .all [
  a.base src_340k_5_4, a.inst, .check "Das Kreditinstitut ist Genossenschaft, Sparkasse oder landesrechtliches öffentlich-rechtliches Kreditinstitut" (a.form == .genossenschaft || a.form == .sparkasse || a.form == .oeffentlichRechtlich), .check "§ 324 Absatz 3 Satz 1 ist nicht angewandt" (!a.s324Abs3Applied)]

def Pruefung.findings (a : Pruefung) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "audit-regardless-of-size" [src_340k_1_1a] "Das Kreditinstitut lässt die Abschlüsse und Lageberichte unabhängig von der Größe prüfen" a.rule_340k_1_1a,
   b "section-319-1-sentence-2-not-applied" [src_340k_1_1b] "§ 319 Absatz 1 Satz 2 ist nicht angewandt" a.rule_340k_1_1b,
   b "audit-before-the-end-of-the-fifth-month" [src_340k_1_2] "Die Prüfung ist spätestens im fünften Monat nach dem Abschlussstichtag abgeschlossen" a.rule_340k_1_2,
   b "adoption-without-delay-after-the-audit" [src_340k_1_3] "Der Jahresabschluss ist nach der Prüfung unverzüglich festgestellt" a.rule_340k_1_3,
   b "german-audit-rules-only-where-the-eu-regulation-does-not-apply" [src_340k_1_4] "Die Vorschriften des Dritten Unterabschnitts gelten nur, soweit die Verordnung (EU) Nr. 537/2014 nicht anzuwenden ist" a.rule_340k_1_4,
   b "cooperatives-are-audited-by-their-association" [src_340k_2_1] "Genossenschaften und Vereine werden von ihrem Prüfungsverband geprüft, wenn mehr als die Hälfte der Vorstandsmitglieder Wirtschaftsprüfer sind" a.rule_340k_2_1,
   b "association-with-two-board-members" [src_340k_2_2] "Hat der Prüfungsverband nur zwei Vorstandsmitglieder, ist einer von ihnen Wirtschaftsprüfer" a.rule_340k_2_2,
   b "independence-rules-apply-to-the-association" [src_340k_2_3a] "§ 319 Absätze 2 und 3 sind auf die Vertreter und Beschäftigten des Verbands entsprechend angewandt" a.rule_340k_2_3a,
   b "supervisory-body-members-exempt-where-the-auditor-is-independent" [src_340k_2_3b] "Mitglieder des Aufsichtsorgans sind ausgenommen, wenn die Unabhängigkeit des Prüfers gesichert ist" a.rule_340k_2_3b,
   b "association-needs-a-registration-extract" [src_340k_2_4] "Der Prüfungsverband verfügt über den Auszug, bei der ersten Prüfung spätestens sechs Wochen nach Beginn" a.rule_340k_2_4,
   b "association-also-audits-the-group-accounts" [src_340k_2_5] "Der Prüfungsverband prüft auch den Konzernabschluss der Mutter-Genossenschaft" a.rule_340k_2_5,
   b "certificate-signed-only-by-auditors" [src_340k_2a_1] "Der Bestätigungsvermerk ist nur von Wirtschaftsprüfern unterzeichnet" a.rule_340k_2a_1,
   b "auditors-act-independently-and-on-their-own-responsibility" [src_340k_2a_2] "Die Wirtschaftsprüfer üben ihre Tätigkeit unabhängig, gewissenhaft, verschwiegen und eigenverantwortlich aus" a.rule_340k_2a_2,
   b "reports-are-impartial" [src_340k_2a_3] "Die Wirtschaftsprüfer verhalten sich bei Prüfungsberichten unparteiisch" a.rule_340k_2a_3,
   b "no-instructions-from-non-auditors" [src_340k_2a_4] "Nichtprüfer erteilen den Wirtschaftsprüfern keine Weisungen" a.rule_340k_2a_4,
   b "enough-auditors-for-responsible-audits" [src_340k_2a_5] "Die Zahl der Wirtschaftsprüfer genügt für eine verantwortliche Prüfung" a.rule_340k_2a_5,
   b "savings-banks-may-be-audited-by-the-audit-office" [src_340k_3_1] "Sparkassen dürfen von der Prüfungsstelle des Sparkassen- und Giroverbands geprüft werden" a.rule_340k_3_1,
   b "head-of-the-audit-office-is-qualified" [src_340k_3_2a] "Der Leiter der Prüfungsstelle erfüllt die Voraussetzungen des § 319 Absatz 1 Sätze 1 und 2" a.rule_340k_3_2a,
   b "independence-rules-apply-to-the-staff-of-the-savings-bank-association" [src_340k_3_2b] "Die Unabhängigkeitsvorschriften sind auf die Beschäftigten des Verbands entsprechend angewandt" a.rule_340k_3_2b,
   b "article-5-does-not-apply-to-audit-offices" [src_340k_3_3] "Artikel 5 der Verordnung (EU) Nr. 537/2014 ist auf die Prüfungsstelle nicht angewandt" a.rule_340k_3_3,
   b "auditor-independent-of-the-bodies-of-the-association" [src_340k_3_4] "Der Abschlussprüfer ist von Weisungen der Verbandsorgane unabhängig" a.rule_340k_3_4,
   b "audit-office-needs-a-registration-extract" [src_340k_3_5] "Die Prüfungsstelle verfügt über den Auszug, bei der ersten Prüfung spätestens sechs Wochen nach Beginn" a.rule_340k_3_5,
   b "savings-banks-excluded-from-articles-4-16-17-19" [src_340k_4_1] "Auf die Sparkasse sind Artikel 4 Absatz 3 Unterabsatz 2 und die Artikel 16, 17 und 19 nicht angewandt" a.rule_340k_4_1,
   b "articles-4-and-10-apply-to-the-staff" [src_340k_4_2] "Artikel 4 Absatz 3 Unterabsatz 1 und Artikel 10 Absatz 2 Buchstabe g sind auf die Beschäftigten entsprechend angewandt" a.rule_340k_4_2,
   b "articles-4-and-10-do-not-apply-to-audit-offices" [src_340k_4_3] "Auf die Prüfungsstellen sind Artikel 4 Absätze 2 und 3 und Artikel 10 Absatz 2 Buchstabe g nicht angewandt" a.rule_340k_4_3,
   b "public-interest-institutions-apply-section-324" [src_340k_5_1] "Kreditinstitute von öffentlichem Interesse ohne qualifizierten Aufsichtsrat wenden § 324 an" a.rule_340k_5_1,
   b "savings-banks-and-public-law-institutions-only-where-state-law-permits" [src_340k_5_2] "Für Sparkassen und öffentlich-rechtliche Institute gilt § 324 nur, soweit das Landesrecht nichts anderes vorsieht" a.rule_340k_5_2,
   b "cooperatives-act-provisions-remain" [src_340k_5_3] "§ 36 Absatz 4 und § 53 Absatz 3 des Genossenschaftsgesetzes bleiben unberührt" a.rule_340k_5_3,
   b "section-324-3-not-applicable-to-cooperatives-and-public-law-institutions" [src_340k_5_4] "§ 324 Absatz 3 Satz 1 ist auf Genossenschaften, Sparkassen und öffentlich-rechtliche Institute nicht angewandt" a.rule_340k_5_4]


/-! ### § 340l: Offenlegung -/

inductive Sitz where
  | inland | eeaStaat | drittstaat
  deriving BEq, DecidableEq

inductive Fassung where
  | deutsch | englisch | abschriftRegister | abschriftWp
  deriving BEq, DecidableEq

/-- Offenlegung der Kreditinstitute und ihrer Zweigniederlassungen (§ 340l). Stückelung in Euro, Begebung als Datum JJJJMMTT. -/
structure Offenlegung extends Ctx where
  institution : Evidence := .unknown
  isBranch : Bool := false
  seat : Sitz := .inland
  cooperative : Bool := false
  inGerman : Bool := false
  by325 : Bool := false
  s329Applied : Bool := false
  branchInOtherState : Evidence := .unknown
  disclosedAbroad : Bool := false
  abroadByLocalLaw : Bool := false
  listedRegulated : Evidence := .unknown
  certificate : Bool := false
  onlyDebt : Bool := false
  minDenomination : Nat := 0
  issuedOn : Nat := 0
  equivalentAccounts : Evidence := .unknown
  transmittedGerman : Bool := false
  germanOfficial : Bool := false
  version : Fassung := .deutsch
  translationCertified : Bool := false
  registerGap : Evidence := .unknown
  wpDeclaration : Bool := false
  s339Applied : Bool := false
  elected2a : Bool := false
  capCompany : Bool := true
  firstSubsectionApplied : Bool := false
  s285Nr8bApplied : Bool := false
  personnelInNotes : Bool := false
  personnelInIncomeStatement : Bool := false
  krefvReplaces : Bool := false
  s340a4Applied : Bool := false
  otherTitlesApplied : Bool := false

def Offenlegung.inst (a : Offenlegung) : Guard := .fact "Das Unternehmen ist ein Kreditinstitut" a.institution

def Offenlegung.zweig (a : Offenlegung) : Guard := .all [a.inst,
  .check "Es handelt sich um eine Zweigniederlassung im Inland" a.isBranch,
  .check "Das Unternehmen hat seinen Sitz in einem anderen Staat" (a.seat != .inland)]

def Offenlegung.thirdBranch (a : Offenlegung) : Guard := .all [a.zweig,
  .check "Das Unternehmen hat seinen Sitz in einem Drittstaat" (a.seat == .drittstaat),
  .fact "Die Wertpapiere sind an einer inländischen Börse zum Handel am regulierten Markt zugelassen" a.listedRegulated]

def Offenlegung.exemptNr1 (a : Offenlegung) : Bool := a.onlyDebt && decide (100000 ≤ a.minDenomination)
def Offenlegung.exemptNr2 (a : Offenlegung) : Bool := a.onlyDebt && decide (50000 ≤ a.minDenomination) && decide (a.issuedOn < 20101231)

def Offenlegung.langOk (a : Offenlegung) : Guard := .all [a.zweig,
  .check "Die Amtssprache am Sitz der Hauptniederlassung ist nicht Deutsch" (!a.germanOfficial)]

def Offenlegung.elected (a : Offenlegung) : Guard := .all [a.inst,
  .check "Das Kreditinstitut macht von dem Wahlrecht nach § 325 Absatz 2a Satz 1 Gebrauch" a.elected2a]

def Offenlegung.rule_340l_1_1a (a : Offenlegung) : Guard := .all [
  a.base src_340l_1_1a, a.inst, .check "Die Unterlagen sind in deutscher Sprache offengelegt" (a.inGerman), .check "Die Offenlegung folgt § 325 Absatz 1 Satz 2 und Absatz 1a bis 5 sowie den §§ 327a und 328" (a.by325)]

def Offenlegung.rule_340l_1_1b (a : Offenlegung) : Guard := .all [
  a.base src_340l_1_1b, a.inst, .check "§ 329 Absatz 1, 2 und 4 ist entsprechend angewandt" (a.s329Applied)]

def Offenlegung.rule_340l_1_2 (a : Offenlegung) : Guard := .all [
  a.base src_340l_1_2, a.inst, .check "Das Kreditinstitut ist nicht selbst Zweigniederlassung" (!a.isBranch), .fact "Das Kreditinstitut hat in einem anderen Mitglied- oder Vertragsstaat eine Zweigniederlassung errichtet" a.branchInOtherState, .check "Die Unterlagen sind in diesem Staat offengelegt" (a.disclosedAbroad)]

def Offenlegung.rule_340l_1_3 (a : Offenlegung) : Guard := .all [
  a.base src_340l_1_3, a.inst, .check "Das Kreditinstitut ist nicht selbst Zweigniederlassung" (!a.isBranch), .fact "Das Kreditinstitut hat in einem anderen Mitglied- oder Vertragsstaat eine Zweigniederlassung errichtet" a.branchInOtherState, .check "Die Offenlegung folgt dem Recht des jeweiligen Staates" (a.abroadByLocalLaw)]

def Offenlegung.rule_340l_2_1a (a : Offenlegung) : Guard := .all [
  a.base src_340l_2_1a, a.zweig, .check "Die Unterlagen der Hauptniederlassung sind nach § 325 Absatz 1 Satz 2 und Absatz 1a bis 5 sowie den §§ 327a und 328 offengelegt" (a.by325)]

def Offenlegung.rule_340l_2_1b (a : Offenlegung) : Guard := .all [
  a.base src_340l_2_1b, a.zweig, .check "§ 329 ist entsprechend angewandt" (a.s329Applied)]

def Offenlegung.rule_340l_2_2 (a : Offenlegung) : Guard := .all [
  a.base src_340l_2_2, a.thirdBranch, .check "Die Befreiung nach Satz 3 greift nicht ein" (!(a.exemptNr1 || a.exemptNr2)), .check "Die Bescheinigung oder Bestätigung der Wirtschaftsprüferkammer ist offengelegt" (a.certificate)]

def Offenlegung.rule_340l_2_3_1 (a : Offenlegung) : Guard := .all [
  a.base src_340l_2_3_1, a.thirdBranch, .check "Es sind ausschließlich Schuldtitel mit einer Mindeststückelung von 100 000 Euro zugelassen" (a.exemptNr1)]

def Offenlegung.rule_340l_2_3_2 (a : Offenlegung) : Guard := .all [
  a.base src_340l_2_3_2, a.thirdBranch, .check "Es sind ausschließlich Schuldtitel mit einer Mindeststückelung von 50 000 Euro zugelassen, die vor dem 31. Dezember 2010 begeben wurden" (a.exemptNr2)]

def Offenlegung.rule_340l_2_3 (a : Offenlegung) : Guard := .all [
  a.base src_340l_2_3, a.thirdBranch, .any [a.rule_340l_2_3_1, a.rule_340l_2_3_2]]

def Offenlegung.rule_340l_2_4 (a : Offenlegung) : Guard := .all [
  a.base src_340l_2_4, a.zweig, .check "Das Unternehmen hat seinen Sitz in einem Staat außerhalb der Europäischen Gemeinschaft und des Europäischen Wirtschaftsraums" (a.seat == .drittstaat), .fact "Die offenzulegenden Unterlagen sind nach einem an die Richtlinie 86/635/EWG angepassten Recht aufgestellt und geprüft oder gleichwertig" a.equivalentAccounts]

def Offenlegung.rule_340l_2_5 (a : Offenlegung) : Guard := .all [
  a.base src_340l_2_5, a.zweig, .check "Die Unterlagen sind in deutscher Sprache übermittelt" (a.transmittedGerman)]

def Offenlegung.rule_340l_2_6_1 (a : Offenlegung) : Guard := .all [
  a.base src_340l_2_6_1, a.langOk, .check "Die Unterlagen sind in englischer Sprache übermittelt" (a.version == .englisch)]

def Offenlegung.rule_340l_2_6_2 (a : Offenlegung) : Guard := .all [
  a.base src_340l_2_6_2, a.langOk, .check "Die Unterlagen sind in einer vom Register der Hauptniederlassung beglaubigten Abschrift übermittelt" (a.version == .abschriftRegister)]

def Offenlegung.rule_340l_2_6_3 (a : Offenlegung) : Guard := .all [
  a.base src_340l_2_6_3, a.langOk, .fact "Eine dem Register vergleichbare Einrichtung ist nicht vorhanden oder nicht zur Beglaubigung befugt" a.registerGap, .check "Die Unterlagen sind in einer von einem Wirtschaftsprüfer bescheinigten Abschrift mit der Erklärung übermittelt" (a.version == .abschriftWp && a.wpDeclaration)]

def Offenlegung.rule_340l_2_6 (a : Offenlegung) : Guard := .all [
  a.base src_340l_2_6, a.langOk, .any [a.rule_340l_2_6_1, a.rule_340l_2_6_2, a.rule_340l_2_6_3]]

def Offenlegung.rule_340l_2_6_4 (a : Offenlegung) : Guard := .all [
  a.base src_340l_2_6_4, a.langOk, .check "Es wird eine vom Register beglaubigte Abschrift übermittelt" (a.version == .abschriftRegister), .check "Eine beglaubigte Übersetzung der Beglaubigung in deutscher Sprache ist übermittelt" (a.translationCertified)]

def Offenlegung.rule_340l_3_1 (a : Offenlegung) : Guard := .all [
  a.base src_340l_3_1, a.inst, .check "Das Kreditinstitut ist eine Genossenschaft" (a.cooperative), .check "§ 339 ist nicht angewandt" (!a.s339Applied)]

def Offenlegung.rule_340l_4_1 (a : Offenlegung) : Guard := .all [
  a.base src_340l_4_1, a.elected, .check "Die Vorschriften des Ersten Unterabschnitts sind auch auf das nicht als Kapitalgesellschaft betriebene Kreditinstitut angewandt (für Kapitalgesellschaften gelten sie ohnehin)" (a.capCompany || a.firstSubsectionApplied)]

def Offenlegung.rule_340l_4_2 (a : Offenlegung) : Guard := .all [
  a.base src_340l_4_2, a.elected, .check "§ 285 Nummer 8 Buchstabe b ist nicht angewandt" (!a.s285Nr8bApplied), .check "Der Personalaufwand ist im Anhang nach Formblatt 3 angegeben oder erscheint in der Gewinn- und Verlustrechnung" (a.personnelInNotes || a.personnelInIncomeStatement)]

def Offenlegung.rule_340l_4_3 (a : Offenlegung) : Guard := .all [
  a.base src_340l_4_3, a.elected, .check "§ 34 Absatz 2 Nummer 2 der Kreditinstituts-Rechnungslegungsverordnung ist an Stelle des § 285 Nummer 9 Buchstabe c angewandt" (a.krefvReplaces)]

def Offenlegung.rule_340l_4_4 (a : Offenlegung) : Guard := .all [
  a.base src_340l_4_4, a.elected, .check "§ 340a Absatz 4 ist auf den Anhang angewandt" (a.s340a4Applied)]

def Offenlegung.rule_340l_4_5 (a : Offenlegung) : Guard := .all [
  a.base src_340l_4_5, a.elected, .check "Die übrigen Bestimmungen des Zweiten bis Vierten Titels und der Verordnung sind nicht angewandt" (!a.otherTitlesApplied)]

def Offenlegung.rule_340l_4_0 (a : Offenlegung) : Guard := .all [
  a.base src_340l_4_0, a.elected, a.rule_340l_4_1, a.rule_340l_4_2, a.rule_340l_4_3, a.rule_340l_4_4, a.rule_340l_4_5]

def Offenlegung.findings (a : Offenlegung) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "disclosure-in-german-under-section-325" [src_340l_1_1a] "Das Kreditinstitut legt die Unterlagen in deutscher Sprache nach § 325 offen" a.rule_340l_1_1a,
   b "section-329-applies" [src_340l_1_1b] "§ 329 Absätze 1, 2 und 4 sind entsprechend angewandt" a.rule_340l_1_1b,
   b "disclosure-in-the-states-with-a-branch" [src_340l_1_2] "Das Kreditinstitut legt die Unterlagen auch in den Staaten offen, in denen es eine Zweigniederlassung errichtet hat" a.rule_340l_1_2,
   b "foreign-disclosure-follows-the-law-of-that-state" [src_340l_1_3] "Die Offenlegung im anderen Staat folgt dessen Recht" a.rule_340l_1_3,
   b "branches-disclose-the-accounts-of-the-head-office" [src_340l_2_1a] "Die Zweigniederlassung legt die Unterlagen der Hauptniederlassung nach § 325 offen" a.rule_340l_2_1a,
   b "section-329-applies-to-branches" [src_340l_2_1b] "§ 329 ist auf die Zweigniederlassung entsprechend angewandt" a.rule_340l_2_1b,
   b "third-country-companies-disclose-the-chamber-certificate" [src_340l_2_2] "Das Drittstaatsunternehmen legt zudem die Bescheinigung der Wirtschaftsprüferkammer offen" a.rule_340l_2_2,
   b "certificate-not-required-for-debt-securities" [src_340l_2_3] "Satz 2 ist nicht anzuwenden, soweit nur bestimmte Schuldtitel zugelassen sind" a.rule_340l_2_3,
   b "debt-securities-of-at-least-100000-euro" [src_340l_2_3_1] "Zugelassen sind ausschließlich Schuldtitel mit einer Mindeststückelung von 100 000 Euro" a.rule_340l_2_3_1,
   b "debt-securities-of-at-least-50000-euro-issued-before-2011" [src_340l_2_3_2] "Zugelassen sind ausschließlich vor dem 31. Dezember 2010 begebene Schuldtitel mit einer Mindeststückelung von 50 000 Euro" a.rule_340l_2_3_2,
   b "no-separate-accounts-for-third-country-branches" [src_340l_2_4] "Die Zweigniederlassung braucht keine gesonderten Unterlagen zu ihrer eigenen Geschäftstätigkeit offenzulegen" a.rule_340l_2_4,
   b "documents-transmitted-in-german" [src_340l_2_5] "Die Unterlagen sind in deutscher Sprache übermittelt" a.rule_340l_2_5,
   b "documents-of-the-head-office-in-other-forms" [src_340l_2_6] "Die Unterlagen der Hauptniederlassung dürfen in englischer Sprache oder als beglaubigte oder bescheinigte Abschrift übermittelt werden" a.rule_340l_2_6,
   b "in-english" [src_340l_2_6_1] "Die Unterlagen sind in englischer Sprache übermittelt" a.rule_340l_2_6_1,
   b "in-a-copy-certified-by-the-register" [src_340l_2_6_2] "Die Unterlagen sind in einer vom Register beglaubigten Abschrift übermittelt" a.rule_340l_2_6_2,
   b "in-a-copy-certified-by-an-auditor" [src_340l_2_6_3] "Die Unterlagen sind in einer von einem Wirtschaftsprüfer bescheinigten Abschrift mit Erklärung übermittelt" a.rule_340l_2_6_3,
   b "certified-translation-of-the-register-certification" [src_340l_2_6_4] "Von der Beglaubigung des Registers ist eine beglaubigte deutsche Übersetzung übermittelt" a.rule_340l_2_6_4,
   b "section-339-not-applicable-to-cooperatives" [src_340l_3_1] "§ 339 ist auf die Genossenschaft nicht angewandt" a.rule_340l_3_1,
   b "choice-of-an-individual-ifrs-statement" [src_340l_4_0] "Das Kreditinstitut übt das Wahlrecht nach § 325 Absatz 2a Satz 1 aus und wendet § 325 Absatz 2a Satz 3 und 5 mit den Maßgaben an" a.rule_340l_4_0,
   b "first-subsection-also-applies-to-other-legal-forms" [src_340l_4_1] "Die Vorschriften des Ersten Unterabschnitts gelten auch für Kreditinstitute anderer Rechtsform" a.rule_340l_4_1,
   b "personnel-expenses-by-the-bank-layout" [src_340l_4_2] "§ 285 Nummer 8 Buchstabe b gilt nicht; der Personalaufwand ist nach Formblatt 3 angegeben" a.rule_340l_4_2,
   b "krefv-replaces-section-285-9-c" [src_340l_4_3] "An Stelle des § 285 Nummer 9 Buchstabe c gilt § 34 Absatz 2 Nummer 2 der Kreditinstituts-Rechnungslegungsverordnung" a.rule_340l_4_3,
   b "section-340a-4-applies-to-the-notes" [src_340l_4_4] "Für den Anhang gilt zusätzlich § 340a Absatz 4" a.rule_340l_4_4,
   b "remaining-provisions-do-not-apply" [src_340l_4_5] "Im Übrigen sind der Zweite bis Vierte Titel und die Kreditinstituts-Rechnungslegungsverordnung nicht angewandt" a.rule_340l_4_5]


/-! ### § 340m: Strafvorschriften -/

inductive Schuld where
  | keine | vorsatz | leichtfertig
  deriving BEq, DecidableEq

inductive Art where
  | kredit | fdl | wertpapier | zahlung | sonstige
  deriving BEq, DecidableEq

inductive Taeter where
  | geschaeftsleiterKwg | geschaeftsleiterWpig | geschaeftsleiterZag | inhaber | geschaeftsleiter53 | ausschuss | sonstige
  deriving BEq, DecidableEq

inductive Tat where
  | s331 | s332 | s333 | ausschuss | sonstige
  deriving BEq, DecidableEq

/-- Strafvorschriften für Institute (§ 340m). Schuldform und verhängte Freiheitsstrafe in Monaten sind Eingaben. -/
structure Strafe extends Ctx where
  unternehmen : Art := .sonstige
  capCompany : Bool := false
  soleTrader : Bool := false
  taeter : Taeter := .sonstige
  tat : Tat := .sonstige
  applied : Bool := false
  breach : Evidence := .unknown
  member : Evidence := .unknown
  act2a : Evidence := .unknown
  advantage : Bool := false
  repeated : Bool := false
  mens : Schuld := .keine
  imposedMonths : Nat := 0
  notified : Bool := false

def Strafe.covered (a : Strafe) : Bool :=
  (a.unternehmen == .kredit && !a.capCompany) || a.unternehmen == .fdl || a.unternehmen == .wertpapier || a.unternehmen == .zahlung

def Strafe.core (a : Strafe) : Guard := .all [
  .check "Es handelt sich um eine Tat nach Absatz 2" (a.tat == .ausschuss),
  .check "Der Täter ist Mitglied eines Prüfungsausschusses eines Kreditinstituts, Finanzdienstleistungs-, Wertpapier- oder Zahlungsinstituts" (a.unternehmen != .sonstige),
  .fact "Der Täter ist Mitglied eines nach § 340k Absatz 5 Satz 1 in Verbindung mit § 324 Absatz 1 Satz 1 eingerichteten Prüfungsausschusses" a.member,
  .fact "Der Täter begeht eine in § 340n Absatz 2a bezeichnete Handlung" a.act2a,
  .check "Der Täter handelt vorsätzlich" (a.mens == .vorsatz)]

def Strafe.dutyBreach (a : Strafe) : Guard := .all [
  .check "Es handelt sich um eine Tat nach § 331" (a.tat == .s331),
  .fact "Der Täter verletzt Pflichten im Sinne des § 331" a.breach]

def Strafe.rule_340m_1_1 (a : Strafe) : Guard := .all [
  a.base src_340m_1_1, .check "Das Unternehmen ist ein nicht als Kapitalgesellschaft betriebenes Kreditinstitut, ein Finanzdienstleistungs-, Wertpapier- oder Zahlungsinstitut" (a.covered), .check "Es handelt sich um eine Tat nach den §§ 331 bis 333" (a.tat == .s331 || a.tat == .s332 || a.tat == .s333), .check "Die Strafvorschriften sind angewandt" (a.applied)]

def Strafe.rule_340m_1_2_1 (a : Strafe) : Guard := .all [
  a.base src_340m_1_2_1, a.dutyBreach, .check "Der Täter ist Geschäftsleiter im Sinne des § 1 Absatz 2 des Kreditwesengesetzes eines nicht als Kapitalgesellschaft betriebenen Kreditinstituts oder Finanzdienstleistungsinstituts" (a.taeter == .geschaeftsleiterKwg && (a.unternehmen == .kredit || a.unternehmen == .fdl) && !a.capCompany)]

def Strafe.rule_340m_1_2_1a (a : Strafe) : Guard := .all [
  a.base src_340m_1_2_1a, a.dutyBreach, .check "Der Täter ist Geschäftsleiter im Sinne des § 2 Absatz 36 des Wertpapierinstitutsgesetzes eines nicht als Kapitalgesellschaft betriebenen Wertpapierinstituts" (a.taeter == .geschaeftsleiterWpig && a.unternehmen == .wertpapier && !a.capCompany)]

def Strafe.rule_340m_1_2_2 (a : Strafe) : Guard := .all [
  a.base src_340m_1_2_2, a.dutyBreach, .check "Der Täter ist Geschäftsleiter im Sinne des § 1 Absatz 8 des Zahlungsdiensteaufsichtsgesetzes eines nicht als Kapitalgesellschaft betriebenen Instituts" (a.taeter == .geschaeftsleiterZag && a.unternehmen == .zahlung && !a.capCompany)]

def Strafe.rule_340m_1_2_3 (a : Strafe) : Guard := .all [
  a.base src_340m_1_2_3, a.dutyBreach, .check "Der Täter ist Inhaber eines als Einzelkaufmann betriebenen Finanzdienstleistungs- oder Wertpapierinstituts" (a.taeter == .inhaber && a.soleTrader && (a.unternehmen == .fdl || a.unternehmen == .wertpapier))]

def Strafe.rule_340m_1_2_4 (a : Strafe) : Guard := .all [
  a.base src_340m_1_2_4, a.dutyBreach, .check "Der Täter ist Geschäftsleiter im Sinne des § 53 Absatz 2 Nummer 1 des Kreditwesengesetzes" (a.taeter == .geschaeftsleiter53)]

def Strafe.rule_340m_1_2 (a : Strafe) : Guard := .all [
  a.base src_340m_1_2, a.dutyBreach, .check "Die Strafvorschrift ist angewandt" (a.applied), .any [a.rule_340m_1_2_1, a.rule_340m_1_2_1a, a.rule_340m_1_2_2, a.rule_340m_1_2_3, a.rule_340m_1_2_4]]

def Strafe.rule_340m_2_1 (a : Strafe) : Guard := .all [
  a.base src_340m_2_1, a.core, .check "Der Täter erhält einen Vermögensvorteil oder wiederholt die Handlung beharrlich" (a.advantage || a.repeated), .check "Die verhängte Freiheitsstrafe beträgt höchstens 12 Monate" (a.imposedMonths ≤ 12)]

def Strafe.rule_340m_2_1_1 (a : Strafe) : Guard := .all [
  a.base src_340m_2_1_1, a.core, .check "Der Täter erhält einen Vermögensvorteil oder lässt ihn sich versprechen" (a.advantage)]

def Strafe.rule_340m_2_1_2 (a : Strafe) : Guard := .all [
  a.base src_340m_2_1_2, a.core, .check "Der Täter wiederholt die Handlung beharrlich" (a.repeated)]

def Strafe.rule_340m_3 (a : Strafe) : Guard := .all [
  a.base src_340m_3, .any [.all [.check "Es handelt sich um eine Tat nach § 332 oder § 333 an einem erfassten Institut" ((a.tat == .s332 || a.tat == .s333) && a.covered), .check "§ 335c Absatz 2 ist entsprechend angewandt" (a.notified)], .all [.check "Es handelt sich um eine Tat nach Absatz 2" (a.tat == .ausschuss), .any [a.rule_340m_2_1_1, a.rule_340m_2_1_2], .check "§ 335c Absatz 2 ist entsprechend angewandt" (a.notified)]]]

def Strafe.findings (a : Strafe) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "criminal-provisions-extended-to-other-institutions" [src_340m_1_1] "Die Strafvorschriften der §§ 331 bis 333 sind auf das Institut angewandt" a.rule_340m_1_1,
   b "section-331-extended-to-managers-and-owners" [src_340m_1_2] "§ 331 ist auf die Pflichtverletzung der genannten Geschäftsleiter und Inhaber angewandt" a.rule_340m_1_2,
   b "manager-of-a-credit-or-financial-services-institution" [src_340m_1_2_1] "Täter ist der Geschäftsleiter eines Kreditinstituts oder Finanzdienstleistungsinstituts anderer Rechtsform" a.rule_340m_1_2_1,
   b "manager-of-a-securities-institution" [src_340m_1_2_1a] "Täter ist der Geschäftsleiter eines Wertpapierinstituts anderer Rechtsform" a.rule_340m_1_2_1a,
   b "manager-of-a-payment-institution" [src_340m_1_2_2] "Täter ist der Geschäftsleiter eines Zahlungsinstituts anderer Rechtsform" a.rule_340m_1_2_2,
   b "owner-of-a-sole-trader-institution" [src_340m_1_2_3] "Täter ist der Inhaber eines als Einzelkaufmann betriebenen Instituts" a.rule_340m_1_2_3,
   b "manager-of-a-branch-under-section-53-kwg" [src_340m_1_2_4] "Täter ist der Geschäftsleiter im Sinne des § 53 Absatz 2 Nummer 1 des Kreditwesengesetzes" a.rule_340m_1_2_4,
   b "punishment-up-to-one-year" [src_340m_2_1] "Die Tat ist mit Freiheitsstrafe bis zu einem Jahr oder Geldstrafe bedroht" a.rule_340m_2_1,
   b "act-for-an-advantage" [src_340m_2_1_1] "Die Handlung ist gegen einen erhaltenen oder versprochenen Vermögensvorteil begangen" a.rule_340m_2_1_1,
   b "persistent-repetition" [src_340m_2_1_2] "Die Handlung ist beharrlich wiederholt" a.rule_340m_2_1_2,
   b "notification-under-section-335c-2" [src_340m_3] "§ 335c Absatz 2 ist entsprechend angewandt" a.rule_340m_3]


/-! ### § 340n Absätze 1 bis 2a: Ordnungswidrigkeiten -/

inductive BTaeter where
  | geschaeftsleiterKwg | geschaeftsleiter53 | geschaeftsleiterWpig | geschaeftsleiterZag | inhaber | aufsichtsrat | sonstige
  deriving BEq, DecidableEq

inductive Abschluss where
  | jahres | einzel | konzern | sonstige
  deriving BEq, DecidableEq

/-- Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a. Verstoß und Rechtsbegriffe sind Belege; Schuldform ist Eingabe (§ 10 des Gesetzes über Ordnungswidrigkeiten: nur Vorsatz). -/
structure Bussgeld extends Ctx where
  taeter : BTaeter := .sonstige
  unternehmen : Art := .sonstige
  soleTrader : Bool := false
  mens : Schuld := .keine
  v1a : Evidence := .unknown
  v1b : Evidence := .unknown
  v1c : Evidence := .unknown
  v1d : Evidence := .unknown
  v2a : Evidence := .unknown
  v2b : Evidence := .unknown
  v2c : Evidence := .unknown
  v2d : Evidence := .unknown
  v2e : Evidence := .unknown
  v2f : Evidence := .unknown
  v3 : Evidence := .unknown
  v4 : Evidence := .unknown
  v5 : Evidence := .unknown
  v6 : Evidence := .unknown
  v6Refers : Evidence := .unknown
  v289f : Evidence := .unknown
  v315d : Evidence := .unknown
  determinationsOmitted : Bool := false
  confirmation : Evidence := .unknown
  abschluss : Abschluss := .sonstige
  statutory : Evidence := .unknown
  pie : Evidence := .unknown
  excluded : Evidence := .unknown
  euRegViolation : Evidence := .unknown
  art17 : Evidence := .unknown
  committee : Evidence := .unknown
  savingsBank : Bool := false
  f2aA : Evidence := .unknown
  f2aB : Evidence := .unknown
  f2aC : Evidence := .unknown
  f2a2 : Evidence := .unknown

def Bussgeld.taeterKreis (a : Bussgeld) : Bool :=
  ((a.taeter == .geschaeftsleiterKwg || a.taeter == .geschaeftsleiter53) && (a.unternehmen == .kredit || a.unternehmen == .fdl)) ||
  (a.taeter == .geschaeftsleiterWpig && a.unternehmen == .wertpapier) ||
  (a.taeter == .geschaeftsleiterZag && a.unternehmen == .zahlung) ||
  (a.taeter == .inhaber && a.soleTrader && (a.unternehmen == .fdl || a.unternehmen == .wertpapier)) ||
  (a.taeter == .aufsichtsrat && a.unternehmen != .sonstige)

def Bussgeld.actor (a : Bussgeld) : Guard := .all [
  .check "Der Täter ist Geschäftsleiter, Inhaber oder Aufsichtsratsmitglied eines erfassten Instituts" a.taeterKreis,
  .check "Der Täter handelt vorsätzlich" (a.mens == .vorsatz)]

def Bussgeld.pruefer (a : Bussgeld) : Guard := .all [
  .check "Der Täter handelt vorsätzlich" (a.mens == .vorsatz),
  .fact "Der Täter erteilt einen Bestätigungsvermerk nach § 322 Absatz 1" a.confirmation,
  .check "Es handelt sich um den Abschluss eines Kreditinstituts, Finanzdienstleistungs-, Wertpapier- oder Zahlungsinstituts" (a.unternehmen != .sonstige),
  .check "Der Abschluss ist ein Jahres-, Einzel- oder Konzernabschluss" (a.abschluss != .sonstige),
  .fact "Der Abschluss ist aufgrund gesetzlicher Vorschriften zu prüfen" a.statutory]

def Bussgeld.ausschuss (a : Bussgeld) : Guard := .all [
  .check "Der Täter handelt vorsätzlich" (a.mens == .vorsatz),
  .fact "Der Täter ist Mitglied eines nach § 324 Absatz 1 Satz 1 eingerichteten Prüfungsausschusses" a.committee,
  .check "Der Ausschuss gehört einem erfassten Institut" (a.unternehmen != .sonstige)]

def Bussgeld.rule_340n_1_1_1_a (a : Bussgeld) : Guard := .all [
  a.base src_340n_1_1_1_a, a.actor, .fact "Der Täter verstößt bei Aufstellung oder Feststellung gegen die genannten Vorschriften über Form oder Inhalt" a.v1a]

def Bussgeld.rule_340n_1_1_1_b (a : Bussgeld) : Guard := .all [
  a.base src_340n_1_1_1_b, a.actor, .fact "Der Täter verstößt bei Aufstellung oder Feststellung gegen die genannten Bewertungsvorschriften" a.v1b]

def Bussgeld.rule_340n_1_1_1_c (a : Bussgeld) : Guard := .all [
  a.base src_340n_1_1_1_c, a.actor, .fact "Der Täter verstößt bei Aufstellung oder Feststellung gegen die genannten Gliederungsvorschriften" a.v1c]

def Bussgeld.rule_340n_1_1_1_d (a : Bussgeld) : Guard := .all [
  a.base src_340n_1_1_1_d, a.actor, .fact "Der Täter verstößt bei Aufstellung oder Feststellung gegen die genannten Vorschriften über Angaben im Anhang" a.v1d]

def Bussgeld.rule_340n_1_1_1 (a : Bussgeld) : Guard := .all [
  a.base src_340n_1_1_1, a.actor, .any [a.rule_340n_1_1_1_a, a.rule_340n_1_1_1_b, a.rule_340n_1_1_1_c, a.rule_340n_1_1_1_d]]

def Bussgeld.rule_340n_1_1_2_a (a : Bussgeld) : Guard := .all [
  a.base src_340n_1_1_2_a, a.actor, .fact "Der Täter verstößt bei der Aufstellung des Konzernabschlusses gegen die genannten Vorschriften" a.v2a]

def Bussgeld.rule_340n_1_1_2_b (a : Bussgeld) : Guard := .all [
  a.base src_340n_1_1_2_b, a.actor, .fact "Der Täter verstößt bei der Aufstellung des Konzernabschlusses gegen die genannten Vorschriften" a.v2b]

def Bussgeld.rule_340n_1_1_2_c (a : Bussgeld) : Guard := .all [
  a.base src_340n_1_1_2_c, a.actor, .fact "Der Täter verstößt bei der Aufstellung des Konzernabschlusses gegen die genannten Vorschriften" a.v2c]

def Bussgeld.rule_340n_1_1_2_d (a : Bussgeld) : Guard := .all [
  a.base src_340n_1_1_2_d, a.actor, .fact "Der Täter verstößt bei der Aufstellung des Konzernabschlusses gegen die genannten Vorschriften" a.v2d]

def Bussgeld.rule_340n_1_1_2_e (a : Bussgeld) : Guard := .all [
  a.base src_340n_1_1_2_e, a.actor, .fact "Der Täter verstößt bei der Aufstellung des Konzernabschlusses gegen die genannten Vorschriften" a.v2e]

def Bussgeld.rule_340n_1_1_2_f (a : Bussgeld) : Guard := .all [
  a.base src_340n_1_1_2_f, a.actor, .fact "Der Täter verstößt bei der Aufstellung des Konzernabschlusses gegen die genannten Vorschriften" a.v2f]

def Bussgeld.rule_340n_1_1_2 (a : Bussgeld) : Guard := .all [
  a.base src_340n_1_1_2, a.actor, .any [a.rule_340n_1_1_2_a, a.rule_340n_1_1_2_b, a.rule_340n_1_1_2_c, a.rule_340n_1_1_2_d, a.rule_340n_1_1_2_e, a.rule_340n_1_1_2_f]]

def Bussgeld.rule_340n_1_1_3 (a : Bussgeld) : Guard := .all [
  a.base src_340n_1_1_3, a.actor, .fact "Der Täter verstößt bei Aufstellung des Lageberichts oder des nichtfinanziellen Berichts gegen die genannten Vorschriften über den Inhalt" a.v3]

def Bussgeld.rule_340n_1_1_4 (a : Bussgeld) : Guard := .all [
  a.base src_340n_1_1_4, a.actor, .fact "Der Täter verstößt bei Aufstellung des Konzernlageberichts oder des nichtfinanziellen Konzernberichts gegen die genannten Vorschriften über den Inhalt" a.v4]

def Bussgeld.rule_340n_1_1_5 (a : Bussgeld) : Guard := .all [
  a.base src_340n_1_1_5, a.actor, .fact "Der Täter verstößt bei Offenlegung, Veröffentlichung oder Vervielfältigung gegen § 328" a.v5]

def Bussgeld.rule_340n_1_1_6 (a : Bussgeld) : Guard := .all [
  a.base src_340n_1_1_6, a.actor, .fact "Der Täter verstößt gegen eine Rechtsverordnung nach § 330 Absatz 2 in Verbindung mit Absatz 1 Satz 1" a.v6, .fact "Die Rechtsverordnung verweist für den Tatbestand auf diese Bußgeldvorschrift" a.v6Refers]

def Bussgeld.rule_340n_1_1 (a : Bussgeld) : Guard := .all [
  a.base src_340n_1_1, a.actor, .any [a.rule_340n_1_1_1, a.rule_340n_1_1_2, a.rule_340n_1_1_3, a.rule_340n_1_1_4, a.rule_340n_1_1_5, a.rule_340n_1_1_6]]

def Bussgeld.rule_340n_1_2 (a : Bussgeld) : Guard := .all [
  a.base src_340n_1_2, a.actor, .fact "Der Täter verstößt gegen § 289f Absatz 2 Nummer 4" a.v289f, .check "Die Festlegungen oder Begründungen nach den gesellschaftsrechtlichen Vorschriften sind ganz oder zum Teil unterblieben" (a.determinationsOmitted)]

def Bussgeld.rule_340n_1_3 (a : Bussgeld) : Guard := .all [
  a.base src_340n_1_3, a.actor, .fact "Der Täter verstößt gegen § 315d in Verbindung mit § 289f Absatz 2 Nummer 4" a.v315d, .check "Die Festlegungen oder Begründungen nach dem Aktiengesetz sind ganz oder zum Teil unterblieben" (a.determinationsOmitted)]

def Bussgeld.rule_340n_2_1 (a : Bussgeld) : Guard := .all [
  a.base src_340n_2_1, a.pruefer]

def Bussgeld.rule_340n_2_1_1 (a : Bussgeld) : Guard := .all [
  a.base src_340n_2_1_1, a.pruefer, .fact "Das Institut ist ein Unternehmen von öffentlichem Interesse nach § 316a Satz 2 Nummer 1 oder 2" a.pie, .fact "Der Täter, die Prüfungsgesellschaft oder der Verband darf nach den Ausschlussvorschriften nicht Abschlussprüfer sein" a.excluded]

def Bussgeld.rule_340n_2_1_2 (a : Bussgeld) : Guard := .all [
  a.base src_340n_2_1_2, a.pruefer, .neg (.fact "Das Institut ist ein Unternehmen von öffentlichem Interesse nach § 316a Satz 2 Nummer 1 oder 2" a.pie), .fact "Der Täter, die Prüfungsgesellschaft oder der Verband darf nach den Ausschlussvorschriften nicht Abschlussprüfer sein" a.excluded]

def Bussgeld.rule_340n_2_1_3 (a : Bussgeld) : Guard := .all [
  a.base src_340n_2_1_3, a.pruefer, .fact "Der Täter, die Prüfungsgesellschaft oder der Verband darf nach den Ausschlussvorschriften nicht Abschlussprüfer sein" a.excluded]

def Bussgeld.rule_340n_2_2_1 (a : Bussgeld) : Guard := .all [
  a.base src_340n_2_2_1, a.pruefer, .fact "Das Institut ist ein Unternehmen von öffentlichem Interesse nach § 316a Satz 2 Nummer 1 oder 2" a.pie, .fact "Der Täter, die Prüfungsgesellschaft oder ein Netzwerkmitglied verstößt gegen Artikel 5 Absatz 4 Unterabsatz 1 Satz 1 oder Absatz 5 Unterabsatz 2 Satz 2 der Verordnung (EU) Nr. 537/2014" a.euRegViolation]

def Bussgeld.rule_340n_2_2_2 (a : Bussgeld) : Guard := .all [
  a.base src_340n_2_2_2, a.pruefer, .fact "Das Institut ist ein Unternehmen von öffentlichem Interesse nach § 316a Satz 2 Nummer 1 oder 2" a.pie, .fact "Der Täter oder die Prüfungsgesellschaft darf nach Artikel 17 Absatz 3 der Verordnung (EU) Nr. 537/2014 nicht prüfen" a.art17]

def Bussgeld.rule_340n_2_2 (a : Bussgeld) : Guard := .all [
  a.base src_340n_2_2, a.pruefer, .fact "Das Institut ist ein Unternehmen von öffentlichem Interesse nach § 316a Satz 2 Nummer 1 oder 2" a.pie, .any [a.rule_340n_2_2_1, a.rule_340n_2_2_2]]

def Bussgeld.rule_340n_2_3 (a : Bussgeld) : Guard := .all [
  a.base src_340n_2_3, .check "Der Abschluss ist ein Jahresabschluss, Einzelabschluss nach § 325 Absatz 2a oder Konzernabschluss" (a.abschluss != .sonstige), .fact "Der Abschluss ist aufgrund gesetzlicher Vorschriften zu prüfen" a.statutory]

def Bussgeld.rule_340n_2_4 (a : Bussgeld) : Guard := .all [
  a.base src_340n_2_4, .check "Das Unternehmen ist ein Kreditinstitut, Finanzdienstleistungsinstitut, Wertpapierinstitut oder Zahlungsinstitut" (a.unternehmen != .sonstige)]

def Bussgeld.rule_340n_2a_1_1_a (a : Bussgeld) : Guard := .all [
  a.base src_340n_2a_1_1_a, a.ausschuss, .check "Das Institut ist keine Sparkasse" (!a.savingsBank), .fact "Das Mitglied überwacht die Unabhängigkeit des Abschlussprüfers nicht nach Maßgabe der Verordnung (EU) Nr. 537/2014" a.f2aA]

def Bussgeld.rule_340n_2a_1_1_b (a : Bussgeld) : Guard := .all [
  a.base src_340n_2a_1_1_b, a.ausschuss, .check "Das Institut ist keine Sparkasse" (!a.savingsBank), .fact "Die vorgelegte Empfehlung entspricht nicht Artikel 16 Absatz 2 oder es ging kein Auswahlverfahren voraus" a.f2aB]

def Bussgeld.rule_340n_2a_1_1_c (a : Bussgeld) : Guard := .all [
  a.base src_340n_2a_1_1_c, a.ausschuss, .check "Das Institut ist keine Sparkasse" (!a.savingsBank), .fact "Der vorgelegte Vorschlag entspricht nicht Artikel 16 Absatz 5 Unterabsatz 1" a.f2aC]

def Bussgeld.rule_340n_2a_1_1 (a : Bussgeld) : Guard := .all [
  a.base src_340n_2a_1_1, a.ausschuss, .check "Das Institut ist keine Sparkasse" (!a.savingsBank), .any [a.rule_340n_2a_1_1_a, a.rule_340n_2a_1_1_b, a.rule_340n_2a_1_1_c]]

def Bussgeld.rule_340n_2a_1_2 (a : Bussgeld) : Guard := .all [
  a.base src_340n_2a_1_2, a.ausschuss, .check "Das Institut ist eine Sparkasse" (a.savingsBank), .fact "Das Mitglied überwacht die Unabhängigkeit der in § 340k Absatz 3 Satz 2 genannten Personen nicht nach Maßgabe der Verordnung" a.f2a2]

def Bussgeld.rule_340n_2a_1 (a : Bussgeld) : Guard := .all [
  a.base src_340n_2a_1, a.ausschuss, .any [a.rule_340n_2a_1_1, a.rule_340n_2a_1_2]]

def Bussgeld.findings (a : Bussgeld) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "misconduct-in-accounting-by-managers-owners-and-supervisory-board-members" [src_340n_1_1] "Ein Geschäftsleiter, Inhaber oder Aufsichtsratsmitglied verstößt gegen die genannten Rechnungslegungsvorschriften" a.rule_340n_1_1,
   b "annual-accounts-and-interim-accounts" [src_340n_1_1_1] "Verstoß bei der Aufstellung oder Feststellung des Jahresabschlusses oder des Zwischenabschlusses" a.rule_340n_1_1_1,
   b "form-or-content" [src_340n_1_1_1_a] "Verstoß gegen Vorschriften über Form oder Inhalt des Jahresabschlusses" a.rule_340n_1_1_1_a,
   b "valuation" [src_340n_1_1_1_b] "Verstoß gegen Bewertungsvorschriften des Jahresabschlusses" a.rule_340n_1_1_1_b,
   b "layout" [src_340n_1_1_1_c] "Verstoß gegen Gliederungsvorschriften des Jahresabschlusses" a.rule_340n_1_1_1_c,
   b "notes" [src_340n_1_1_1_d] "Verstoß gegen Vorschriften über die Angaben im Anhang" a.rule_340n_1_1_1_d,
   b "group-accounts-and-interim-group-accounts" [src_340n_1_1_2] "Verstoß bei der Aufstellung des Konzernabschlusses oder des Konzernzwischenabschlusses" a.rule_340n_1_1_2,
   b "scope-of-consolidation" [src_340n_1_1_2_a] "Verstoß gegen die Vorschrift über den Konsolidierungskreis" a.rule_340n_1_1_2_a,
   b "form-or-content-of-the-group-accounts" [src_340n_1_1_2_b] "Verstoß gegen Vorschriften über Form oder Inhalt des Konzernabschlusses" a.rule_340n_1_1_2_b,
   b "consolidation-principles" [src_340n_1_1_2_c] "Verstoß gegen die Konsolidierungsgrundsätze oder das Vollständigkeitsgebot" a.rule_340n_1_1_2_c,
   b "valuation-in-the-group-accounts" [src_340n_1_1_2_d] "Verstoß gegen Bewertungsvorschriften im Konzernabschluss" a.rule_340n_1_1_2_d,
   b "associated-undertakings" [src_340n_1_1_2_e] "Verstoß gegen die Vorschriften über assoziierte Unternehmen" a.rule_340n_1_1_2_e,
   b "notes-to-the-group-accounts" [src_340n_1_1_2_f] "Verstoß gegen Vorschriften über Angaben im Konzernanhang" a.rule_340n_1_1_2_f,
   b "management-report-and-non-financial-report" [src_340n_1_1_3] "Verstoß bei der Aufstellung des Lageberichts oder eines gesonderten nichtfinanziellen Berichts" a.rule_340n_1_1_3,
   b "group-management-report-and-non-financial-group-report" [src_340n_1_1_4] "Verstoß bei der Aufstellung des Konzernlageberichts oder eines gesonderten nichtfinanziellen Konzernberichts" a.rule_340n_1_1_4,
   b "disclosure-publication-or-reproduction" [src_340n_1_1_5] "Verstoß bei der Offenlegung, Veröffentlichung oder Vervielfältigung gegen § 328" a.rule_340n_1_1_5,
   b "regulation-under-section-330" [src_340n_1_1_6] "Verstoß gegen eine Rechtsverordnung nach § 330, die auf diese Bußgeldvorschrift verweist" a.rule_340n_1_1_6,
   b "missing-determinations-do-not-exclude-section-289f" [src_340n_1_2] "Eine Zuwiderhandlung gegen § 289f Absatz 2 Nummer 4 ist nicht dadurch ausgeschlossen, dass Festlegungen oder Begründungen unterblieben sind" a.rule_340n_1_2,
   b "missing-determinations-do-not-exclude-section-315d" [src_340n_1_3] "Eine Zuwiderhandlung gegen § 315d in Verbindung mit § 289f Absatz 2 Nummer 4 ist nicht dadurch ausgeschlossen, dass Festlegungen unterblieben sind" a.rule_340n_1_3,
   b "certificate-for-an-institution" [src_340n_2_1] "Der Täter erteilt einen Bestätigungsvermerk zum Abschluss eines Instituts" a.rule_340n_2_1,
   b "institution-of-public-interest" [src_340n_2_1_1] "Der Bestätigungsvermerk betrifft ein Institut von öffentlichem Interesse, obwohl der Täter nicht Abschlussprüfer sein darf" a.rule_340n_2_1_1,
   b "other-institution" [src_340n_2_1_2] "Der Bestätigungsvermerk betrifft ein anderes Institut, obwohl der Täter nicht Abschlussprüfer sein darf" a.rule_340n_2_1_2,
   b "although-excluded-as-auditor" [src_340n_2_1_3] "Der Täter erteilt den Bestätigungsvermerk, obwohl er, die Gesellschaft oder der Verband nicht Abschlussprüfer sein darf" a.rule_340n_2_1_3,
   b "certificate-for-a-public-interest-institution-despite-the-regulation" [src_340n_2_2] "Der Täter erteilt einen Bestätigungsvermerk zum Abschluss eines Instituts von öffentlichem Interesse unter Verstoß gegen die Verordnung" a.rule_340n_2_2,
   b "breach-of-article-5-of-the-regulation" [src_340n_2_2_1] "Der Täter, die Prüfungsgesellschaft oder ein Netzwerkmitglied verstößt gegen Artikel 5 der Verordnung (EU) Nr. 537/2014" a.rule_340n_2_2_1,
   b "article-17-3-of-the-regulation" [src_340n_2_2_2] "Der Täter oder die Prüfungsgesellschaft darf nach Artikel 17 Absatz 3 der Verordnung (EU) Nr. 537/2014 die Abschlussprüfung nicht durchführen" a.rule_340n_2_2_2,
   b "definition-of-the-accounts" [src_340n_2_3] "Der Abschluss ist ein gesetzlich zu prüfender Jahresabschluss, Einzelabschluss oder Konzernabschluss" a.rule_340n_2_3,
   b "definition-of-the-institution" [src_340n_2_4] "Das Institut ist ein Kreditinstitut, Finanzdienstleistungsinstitut, Wertpapierinstitut oder Zahlungsinstitut" a.rule_340n_2_4,
   b "audit-committee-members" [src_340n_2a_1] "Ein Mitglied des Prüfungsausschusses verletzt seine Pflichten" a.rule_340n_2a_1,
   b "committee-of-an-institution-that-is-not-a-savings-bank" [src_340n_2a_1_1] "Ein Ausschussmitglied eines Instituts, das keine Sparkasse ist, verletzt seine Pflichten" a.rule_340n_2a_1_1,
   b "independence-not-monitored" [src_340n_2a_1_1_a] "Das Ausschussmitglied überwacht die Unabhängigkeit des Abschlussprüfers nicht" a.rule_340n_2a_1_1_a,
   b "defective-recommendation" [src_340n_2a_1_1_b] "Das Ausschussmitglied legt eine Empfehlung vor, die den Anforderungen nicht entspricht" a.rule_340n_2a_1_1_b,
   b "defective-proposal" [src_340n_2a_1_1_c] "Das Ausschussmitglied legt einen Vorschlag vor, der den Anforderungen nicht entspricht" a.rule_340n_2a_1_1_c,
   b "committee-of-a-savings-bank" [src_340n_2a_1_2] "Ein Ausschussmitglied einer Sparkasse überwacht die Unabhängigkeit der genannten Personen nicht" a.rule_340n_2a_1_2]


/-! ### § 340n Absätze 3 bis 5: Höhe der Geldbuße, Gesamtumsatz, Verwaltungsbehörde und Übermittlung -/

inductive GTat where
  | abs1 | abs2n1 | abs2n2 | abs2s2 | abs2a
  deriving BEq, DecidableEq

inductive Umsatzbasis where
  | posten86635 | umsatzerloese | konzernGroessterKreis | vorjahr | geschaetzt
  deriving BEq, DecidableEq

inductive Behoerde where
  | bafin | apas | sonstige
  deriving BEq, DecidableEq

/-- Höhe der Geldbuße (§ 340n Absätze 3, 3a, 3b), zuständige Verwaltungsbehörde (Absatz 4) und Übermittlung (Absatz 5); Beträge in Euro. -/
structure Geldbusse extends Ctx where
  tat : GTat := .abs1
  capMarket : Evidence := .unknown
  fineEuro : Nat := 0
  advantageEuro : Nat := 0
  turnoverEuro : Nat := 0
  verbandsgeldbusse : Bool := false
  owig30Applied : Bool := false
  directive86635 : Bool := false
  groupRelation : Bool := false
  currentAvailable : Bool := true
  priorAvailable : Bool := true
  basis : Umsatzbasis := .posten86635
  authority : Behoerde := .sonstige
  forwarded : Bool := false

def Geldbusse.natural (a : Geldbusse) (src : String) : Guard := .all [
  a.base src, .check "Die Geldbuße trifft den Täter, nicht den Verband nach § 30 des Gesetzes über Ordnungswidrigkeiten" (!a.verbandsgeldbusse)]

def Geldbusse.association (a : Geldbusse) (src : String) : Guard := .all [
  a.base src,
  .check "Die Geldbuße wird nach § 30 des Gesetzes über Ordnungswidrigkeiten gegen das Kreditinstitut verhängt" a.verbandsgeldbusse,
  .fact "Das Kreditinstitut ist kapitalmarktorientiert im Sinne des § 264d" a.capMarket,
  .check "Es handelt sich um einen Fall des Absatzes 1" (a.tat == .abs1)]

def Geldbusse.rule_340n_3_1_a (a : Geldbusse) : Guard := .all [
  a.natural src_340n_3_1_a, .check "Es handelt sich um einen Fall des Absatzes 2 Satz 1 Nummer 1, Absatz 2 Satz 2 oder Absatz 2a" (a.tat == .abs2n1 || a.tat == .abs2s2 || a.tat == .abs2a), .check "Die Geldbuße beträgt höchstens 500 000 Euro" (a.fineEuro ≤ 500000)]

def Geldbusse.rule_340n_3_1_b (a : Geldbusse) : Guard := .all [
  a.natural src_340n_3_1_b, .any [.check "Es handelt sich um einen Fall des Absatzes 2 Satz 1 Nummer 2" (a.tat == .abs2n2), .all [.check "Es handelt sich um einen Fall des Absatzes 1" (a.tat == .abs1), .neg (.fact "Das Kreditinstitut ist kapitalmarktorientiert im Sinne des § 264d" a.capMarket)]], .check "Die Geldbuße beträgt höchstens 50 000 Euro" (a.fineEuro ≤ 50000)]

def Geldbusse.rule_340n_3_2_1 (a : Geldbusse) : Guard := .all [
  a.natural src_340n_3_2_1, .check "Es handelt sich um einen Fall des Absatzes 1" (a.tat == .abs1), .fact "Das Kreditinstitut ist kapitalmarktorientiert im Sinne des § 264d" a.capMarket, .check "Die Geldbuße beträgt höchstens 2 000 000 Euro" (a.fineEuro ≤ 2000000)]

def Geldbusse.rule_340n_3_2_2 (a : Geldbusse) : Guard := .all [
  a.natural src_340n_3_2_2, .check "Es handelt sich um einen Fall des Absatzes 1" (a.tat == .abs1), .fact "Das Kreditinstitut ist kapitalmarktorientiert im Sinne des § 264d" a.capMarket, .check "Die Geldbuße beträgt höchstens das Zweifache des wirtschaftlichen Vorteils" (a.fineEuro ≤ 2 * a.advantageEuro)]

def Geldbusse.rule_340n_3_2 (a : Geldbusse) : Guard := .all [
  a.natural src_340n_3_2, .check "Es handelt sich um einen Fall des Absatzes 1" (a.tat == .abs1), .fact "Das Kreditinstitut ist kapitalmarktorientiert im Sinne des § 264d" a.capMarket, .any [a.rule_340n_3_2_1, a.rule_340n_3_2_2]]

def Geldbusse.rule_340n_3a_1_1 (a : Geldbusse) : Guard := .all [
  a.association src_340n_3a_1_1, .check "Die Geldbuße beträgt höchstens 10 000 000 Euro" (a.fineEuro ≤ 10000000)]

def Geldbusse.rule_340n_3a_1_2 (a : Geldbusse) : Guard := .all [
  a.association src_340n_3a_1_2, .check "Die Geldbuße beträgt höchstens 5 vom Hundert des Gesamtumsatzes" (a.fineEuro * 100 ≤ 5 * a.turnoverEuro)]

def Geldbusse.rule_340n_3a_1_3 (a : Geldbusse) : Guard := .all [
  a.association src_340n_3a_1_3, .check "Die Geldbuße beträgt höchstens das Zweifache des wirtschaftlichen Vorteils" (a.fineEuro ≤ 2 * a.advantageEuro)]

def Geldbusse.rule_340n_3a_1 (a : Geldbusse) : Guard := .all [
  a.association src_340n_3a_1, .any [a.rule_340n_3a_1_1, a.rule_340n_3a_1_2, a.rule_340n_3a_1_3]]

def Geldbusse.rule_340n_3a_2 (a : Geldbusse) : Guard := .all [
  a.base src_340n_3a_2, .check "Es handelt sich um einen Fall des Absatzes 2 Satz 1 Nummer 1 oder Satz 2" (a.tat == .abs2n1 || a.tat == .abs2s2), .check "Die Geldbuße wird nach § 30 des Gesetzes über Ordnungswidrigkeiten gegen das Kreditinstitut verhängt" (a.verbandsgeldbusse), .check "§ 30 Absatz 2 Satz 3 des Gesetzes über Ordnungswidrigkeiten ist angewandt" (a.owig30Applied)]

def Geldbusse.rule_340n_3b_1_1 (a : Geldbusse) : Guard := .all [
  a.base src_340n_3b_1_1, .check "Der Jahresabschluss ist im Einklang mit der Richtlinie 86/635/EWG aufgestellt" (a.directive86635), .check "Das Kreditinstitut ist weder Mutter- noch Tochterunternehmen" (!a.groupRelation), .check "Maßgeblich ist der Gesamtbetrag der Posten nach Artikel 27 Nummer 1, 3, 4, 6 und 7 und Artikel 28 Buchstabe B Nummer 1 bis 4 und 7" (a.basis == .posten86635)]

def Geldbusse.rule_340n_3b_1_2 (a : Geldbusse) : Guard := .all [
  a.base src_340n_3b_1_2, .check "Der Jahresabschluss ist nicht im Einklang mit der Richtlinie 86/635/EWG aufgestellt" (!a.directive86635), .check "Das Kreditinstitut ist weder Mutter- noch Tochterunternehmen" (!a.groupRelation), .check "Maßgeblich ist der Umsatz nach nationalen Rechnungslegungsgrundsätzen" (a.basis == .umsatzerloese)]

def Geldbusse.rule_340n_3b_2 (a : Geldbusse) : Guard := .all [
  a.base src_340n_3b_2, .check "Das Kreditinstitut ist Mutter- oder Tochterunternehmen" (a.groupRelation), .check "Maßgeblich ist der Gesamtbetrag des größten Konzernkreises" (a.basis == .konzernGroessterKreis)]

def Geldbusse.rule_340n_3b_3_1 (a : Geldbusse) : Guard := .all [
  a.base src_340n_3b_3_1, .check "Der Abschluss des maßgeblichen Geschäftsjahrs ist nicht verfügbar" (!a.currentAvailable), .check "Der Abschluss des Vorjahrs ist verfügbar" (a.priorAvailable), .check "Maßgeblich ist der Abschluss des Vorjahrs" (a.basis == .vorjahr)]

def Geldbusse.rule_340n_3b_3_2 (a : Geldbusse) : Guard := .all [
  a.base src_340n_3b_3_2, .check "Der Abschluss des maßgeblichen Geschäftsjahrs ist nicht verfügbar" (!a.currentAvailable), .check "Der Abschluss des Vorjahrs ist nicht verfügbar" (!a.priorAvailable), .check "Der Gesamtumsatz ist geschätzt" (a.basis == .geschaetzt)]

def Geldbusse.rule_340n_4_1 (a : Geldbusse) : Guard := .all [
  a.base src_340n_4_1, .check "Es handelt sich um einen Fall des Absatzes 1 oder 2a" (a.tat == .abs1 || a.tat == .abs2a), .check "Die Bundesanstalt für Finanzdienstleistungsaufsicht führt das Verfahren" (a.authority == .bafin)]

def Geldbusse.rule_340n_4_2 (a : Geldbusse) : Guard := .all [
  a.base src_340n_4_2, .check "Es handelt sich um einen Fall des Absatzes 2" (a.tat == .abs2n1 || a.tat == .abs2n2 || a.tat == .abs2s2), .check "Die Abschlussprüferaufsichtsstelle führt das Verfahren" (a.authority == .apas)]

def Geldbusse.rule_340n_5_1 (a : Geldbusse) : Guard := .all [
  a.base src_340n_5_1, .check "Es handelt sich um eine Bußgeldentscheidung nach Absatz 2a" (a.tat == .abs2a), .check "Die Bundesanstalt für Finanzdienstleistungsaufsicht führt das Verfahren" (a.authority == .bafin), .check "Die Entscheidung ist an die Abschlussprüferaufsichtsstelle übermittelt" (a.forwarded)]

def Geldbusse.findings (a : Geldbusse) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "up-to-500000-euro" [src_340n_3_1_a] "Die Geldbuße beträgt höchstens 500 000 Euro" a.rule_340n_3_1_a,
   b "up-to-50000-euro" [src_340n_3_1_b] "Die Geldbuße beträgt höchstens 50 000 Euro" a.rule_340n_3_1_b,
   b "two-million-euro" [src_340n_3_2_1] "Die Geldbuße beträgt höchstens 2 Millionen Euro" a.rule_340n_3_2_1,
   b "twice-the-economic-advantage" [src_340n_3_2_2] "Die Geldbuße beträgt höchstens das Zweifache des wirtschaftlichen Vorteils" a.rule_340n_3_2_2,
   b "capital-market-institutions-the-higher-of-two-amounts" [src_340n_3_2] "Bei kapitalmarktorientierten Kreditinstituten beträgt die Geldbuße höchstens den höheren von zwei Millionen Euro und dem Zweifachen des Vorteils" a.rule_340n_3_2,
   b "ten-million-euro" [src_340n_3a_1_1] "Die Verbandsgeldbuße beträgt höchstens 10 Millionen Euro" a.rule_340n_3a_1_1,
   b "five-percent-of-annual-turnover" [src_340n_3a_1_2] "Die Verbandsgeldbuße beträgt höchstens 5 Prozent des Gesamtumsatzes" a.rule_340n_3a_1_2,
   b "twice-the-economic-advantage-of-the-association" [src_340n_3a_1_3] "Die Verbandsgeldbuße beträgt höchstens das Zweifache des wirtschaftlichen Vorteils" a.rule_340n_3a_1_3,
   b "association-fine-the-highest-of-three-amounts" [src_340n_3a_1] "Die Verbandsgeldbuße beträgt höchstens den höchsten von drei Beträgen" a.rule_340n_3a_1,
   b "section-30-owig-applies-in-the-certificate-cases" [src_340n_3a_2] "In den Fällen des Bestätigungsvermerks ist § 30 Absatz 2 Satz 3 des Gesetzes über Ordnungswidrigkeiten angewandt" a.rule_340n_3a_2,
   b "total-of-the-items-under-directive-86-635" [src_340n_3b_1_1] "Maßgeblich ist der Gesamtbetrag der Posten nach Artikel 27 und 28 der Richtlinie 86/635/EWG" a.rule_340n_3b_1_1,
   b "turnover-under-national-accounting-rules" [src_340n_3b_1_2] "Maßgeblich ist der Umsatz nach den nationalen Rechnungslegungsgrundsätzen" a.rule_340n_3b_1_2,
   b "group-turnover-of-the-largest-group" [src_340n_3b_2] "Maßgeblich ist der Gesamtbetrag im Konzernabschluss des größten Kreises" a.rule_340n_3b_2,
   b "preceding-year-where-the-current-accounts-are-unavailable" [src_340n_3b_3_1] "Fehlt der Abschluss des Geschäftsjahrs, ist der des Vorjahrs maßgeblich" a.rule_340n_3b_3_1,
   b "estimate-where-no-accounts-are-available" [src_340n_3b_3_2] "Fehlt auch der Abschluss des Vorjahrs, kann der Gesamtumsatz geschätzt werden" a.rule_340n_3b_3_2,
   b "financial-supervisory-authority" [src_340n_4_1] "Verwaltungsbehörde ist die Bundesanstalt für Finanzdienstleistungsaufsicht" a.rule_340n_4_1,
   b "auditor-oversight-body" [src_340n_4_2] "Verwaltungsbehörde ist die Abschlussprüferaufsichtsstelle in den Fällen des Absatzes 2" a.rule_340n_4_2,
   b "decisions-forwarded-to-the-oversight-body" [src_340n_5_1] "Die Bundesanstalt übermittelt die Bußgeldentscheidungen nach Absatz 2a an die Abschlussprüferaufsichtsstelle" a.rule_340n_5_1]


/-! ### § 340o: Festsetzung von Ordnungsgeld -/

inductive OTaeter where
  | geschaeftsleiterKwg | geschaeftsleiterWpig | geschaeftsleiterZag | inhaber | geschaeftsleiterZweig | sonstige
  deriving BEq, DecidableEq

/-- Ordnungsgeldverfahren bei Kreditinstituten (§ 340o); Gesamtumsatz in Euro. -/
structure Ordnungsgeld extends Ctx where
  taeter : OTaeter := .sonstige
  unternehmen : Art := .sonstige
  soleTrader : Bool := false
  notFollowed1 : Evidence := .unknown
  notFollowed2 : Evidence := .unknown
  bfj : Bool := false
  fineSet : Bool := false
  applied335 : Bool := false
  directive86635 : Evidence := .unknown
  turnoverEuro : Nat := 0
  postenEuro : Nat := 0
  erloeseEuro : Nat := 0

def Ordnungsgeld.person (a : Ordnungsgeld) : Bool :=
  ((a.taeter == .geschaeftsleiterKwg) && (a.unternehmen == .kredit || a.unternehmen == .fdl)) ||
  (a.taeter == .geschaeftsleiterWpig && a.unternehmen == .wertpapier) ||
  (a.taeter == .geschaeftsleiterZag && a.unternehmen == .zahlung) ||
  (a.taeter == .inhaber && a.soleTrader && (a.unternehmen == .fdl || a.unternehmen == .wertpapier))

def Ordnungsgeld.rule_340o_1_1 (a : Ordnungsgeld) : Guard := .all [
  a.base src_340o_1_1, .check "Die Person ist Geschäftsleiter oder Inhaber eines erfassten Instituts" (a.person), .fact "Die Offenlegungspflicht nach § 340l Absatz 1 Satz 1 in Verbindung mit § 325 wird nicht befolgt" a.notFollowed1]

def Ordnungsgeld.rule_340o_1_2 (a : Ordnungsgeld) : Guard := .all [
  a.base src_340o_1_2, .check "Die Person ist Geschäftsleiter einer Zweigniederlassung im Sinne des § 53 Absatz 1 des Kreditwesengesetzes" (a.taeter == .geschaeftsleiterZweig), .fact "Die Pflicht zur Offenlegung nach § 340l Absatz 1 oder 2 wird nicht befolgt" a.notFollowed2]

def Ordnungsgeld.rule_340o_1_3 (a : Ordnungsgeld) : Guard := .all [
  a.base src_340o_1_3, .any [a.rule_340o_1_1, a.rule_340o_1_2], .check "Das Bundesamt für Justiz führt das Verfahren" (a.bfj), .check "Ordnungsgeld ist festgesetzt" (a.fineSet)]

def Ordnungsgeld.rule_340o_2_1_1 (a : Ordnungsgeld) : Guard := .all [
  a.base src_340o_2_1_1, .check "Die §§ 335 bis 335b sind entsprechend angewandt" (a.applied335), .fact "Der Jahresabschluss ist im Einklang mit der Richtlinie 86/635/EWG aufgestellt" a.directive86635, .check "Der angesetzte Gesamtumsatz entspricht dem Gesamtbetrag der Posten" (a.turnoverEuro == a.postenEuro)]

def Ordnungsgeld.rule_340o_2_1_2 (a : Ordnungsgeld) : Guard := .all [
  a.base src_340o_2_1_2, .check "Die §§ 335 bis 335b sind entsprechend angewandt" (a.applied335), .neg (.fact "Der Jahresabschluss ist im Einklang mit der Richtlinie 86/635/EWG aufgestellt" a.directive86635), .check "Der angesetzte Gesamtumsatz entspricht dem Betrag der Umsatzerlöse" (a.turnoverEuro == a.erloeseEuro)]

def Ordnungsgeld.rule_340o_2_1 (a : Ordnungsgeld) : Guard := .all [
  a.base src_340o_2_1, .check "Die §§ 335 bis 335b sind entsprechend angewandt" (a.applied335), .any [a.rule_340o_2_1_1, a.rule_340o_2_1_2]]

def Ordnungsgeld.findings (a : Ordnungsgeld) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "managers-and-owners-who-do-not-disclose" [src_340o_1_1] "Geschäftsleiter oder Inhaber befolgen die Pflicht zur Offenlegung nach § 340l Absatz 1 Satz 1 nicht" a.rule_340o_1_1,
   b "branch-managers-who-do-not-disclose" [src_340o_1_2] "Der Geschäftsleiter einer Zweigniederlassung befolgt § 340l Absatz 1 oder 2 nicht" a.rule_340o_1_2,
   b "federal-office-of-justice-sets-the-fine" [src_340o_1_3] "Das Bundesamt für Justiz hält die Person durch Festsetzung von Ordnungsgeld zur Offenlegung an" a.rule_340o_1_3,
   b "sections-335-to-335b-apply" [src_340o_2_1] "Die §§ 335 bis 335b sind mit der Maßgabe des Gesamtumsatzes entsprechend angewandt" a.rule_340o_2_1,
   b "total-of-the-items-under-directive-86-635" [src_340o_2_1_1] "Gesamtumsatz ist der Gesamtbetrag der Posten nach der Richtlinie 86/635/EWG" a.rule_340o_2_1_1,
   b "turnover-under-national-accounting-rules" [src_340o_2_1_2] "Gesamtumsatz ist der Betrag der Umsatzerlöse nach den nationalen Rechnungslegungsgrundsätzen" a.rule_340o_2_1_2]


namespace Examples

def evaluation : Moment := ⟨date("2026-12-15"), 0⟩

def ctx : Ctx :=
  { name := "Jahresabschluss 2025", atTime := evaluation, pinnedVersionApplies := .yes }

def b_pru : Pruefung :=
  { ctx with
    institution := .yes, form := .sonstige, pie := .yes, auditor := .wirtschaftspruefer, audited := true, claimsSizeExemption := false,
    s319Abs1S2Applied := false, auditMonth := 4, adoptedAfterAudit := true, adoptedPromptly := .yes, euRegApplies := .yes, germanRulesApplied := false,
    memberOfVerband := .yes, boardMembers := 3, boardAuditors := 2, independenceApplied := true, supervisoryIndependent := .yes, s319Abs3Nr2Applied := false,
    hasExtract := true, firstAudit := true, extractDays := 42, parentCooperative := true, groupAuditedByVerband := true, signedOnlyByAuditors := true,
    conductIndependent := .yes, impartialReports := .yes, instructedByNonAuditor := false, enoughAuditors := .yes, headQualified := .yes,
    staffIndependenceApplied := true, art5Applied := false, independentFromBodies := .yes, stateLawDiffers := false, euArt16Applied := false,
    euStaffArtsApplied := true, euStelleArtsApplied := false, boardWithoutQualified := true, s324Applied := true, gengKept := true, s324Abs3Applied := false }

def b_off : Offenlegung :=
  { ctx with
    institution := .yes, isBranch := false, seat := .inland, cooperative := false, inGerman := true, by325 := true, s329Applied := true,
    branchInOtherState := .yes, disclosedAbroad := true, abroadByLocalLaw := true, listedRegulated := .yes, certificate := true, onlyDebt := false,
    minDenomination := 0, issuedOn := 20150101, equivalentAccounts := .yes, transmittedGerman := true, germanOfficial := false, version := .englisch,
    translationCertified := true, registerGap := .yes, wpDeclaration := true, s339Applied := false, elected2a := true, capCompany := false,
    firstSubsectionApplied := true, s285Nr8bApplied := false, personnelInNotes := true, personnelInIncomeStatement := false, krefvReplaces := true,
    s340a4Applied := true, otherTitlesApplied := false }

def b_str : Strafe :=
  { ctx with
    unternehmen := .kredit, capCompany := false, soleTrader := false, taeter := .geschaeftsleiterKwg, tat := .s331, applied := true, breach := .yes,
    member := .yes, act2a := .yes, advantage := true, repeated := true, mens := .vorsatz, imposedMonths := 12, notified := true }

def b_bus : Bussgeld :=
  { ctx with
    taeter := .geschaeftsleiterKwg, unternehmen := .kredit, soleTrader := false, mens := .vorsatz,
    v1a := .yes, v1b := .yes, v1c := .yes, v1d := .yes, v2a := .yes, v2b := .yes, v2c := .yes, v2d := .yes, v2e := .yes, v2f := .yes,
    v3 := .yes, v4 := .yes, v5 := .yes, v6 := .yes, v6Refers := .yes, v289f := .yes, v315d := .yes, determinationsOmitted := true,
    confirmation := .yes, abschluss := .jahres, statutory := .yes, pie := .yes, excluded := .yes, euRegViolation := .yes, art17 := .yes,
    committee := .yes, savingsBank := false, f2aA := .yes, f2aB := .yes, f2aC := .yes, f2a2 := .yes }

def b_geld : Geldbusse :=
  { ctx with
    tat := .abs1, capMarket := .yes, fineEuro := 1500000, advantageEuro := 1000000, turnoverEuro := 100000000, verbandsgeldbusse := false,
    owig30Applied := false, directive86635 := true, groupRelation := false, currentAvailable := true, priorAvailable := true, basis := .posten86635, authority := .bafin, forwarded := true }

def b_ord : Ordnungsgeld :=
  { ctx with
    taeter := .geschaeftsleiterKwg, unternehmen := .kredit, soleTrader := false, notFollowed1 := .yes, notFollowed2 := .yes, bfj := true, fineSet := true,
    applied335 := true, directive86635 := .yes, turnoverEuro := 800000, postenEuro := 800000, erloeseEuro := 700000 }


private def mkCase (note id description : String) (findings : List (Branch String)) (t : Option Tick) : PackageCase :=
  ⟨"hgb-credit-institution-sanctions-" ++ id, description, findings, t, [], [note]⟩

def in_pru_commercial_bank : Pruefung := b_pru
def case_pru_commercial_bank : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-commercial-bank" "Eine Bank in anderer Rechtsform lässt Abschluss und Lagebericht im vierten Monat durch einen Wirtschaftsprüfer prüfen." (in_pru_commercial_bank.findings) in_pru_commercial_bank.atTime.tick?
def in_pru_cooperative_audited_by_its_association : Pruefung := ({ b_pru with form := .genossenschaft, auditor := .verband } : Pruefung)
def case_pru_cooperative_audited_by_its_association : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-cooperative-audited-by-its-association" "Eine Genossenschaft wird von ihrem Prüfungsverband geprüft; drei Vorstandsmitglieder, davon zwei Wirtschaftsprüfer." (in_pru_cooperative_audited_by_its_association.findings) in_pru_cooperative_audited_by_its_association.atTime.tick?
def in_pru_association_with_two_board_members_one_auditor : Pruefung := ({ b_pru with form := .verein, auditor := .verband, boardMembers := 2, boardAuditors := 1 } : Pruefung)
def case_pru_association_with_two_board_members_one_auditor : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-association-with-two-board-members-one-auditor" "Der Verband hat zwei Vorstandsmitglieder, eines davon ist Wirtschaftsprüfer." (in_pru_association_with_two_board_members_one_auditor.findings) in_pru_association_with_two_board_members_one_auditor.atTime.tick?
def in_pru_association_with_two_board_members_no_auditor : Pruefung := ({ b_pru with form := .genossenschaft, auditor := .verband, boardMembers := 2, boardAuditors := 0 } : Pruefung)
def case_pru_association_with_two_board_members_no_auditor : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-association-with-two-board-members-no-auditor" "Der Verband hat zwei Vorstandsmitglieder, keines ist Wirtschaftsprüfer." (in_pru_association_with_two_board_members_no_auditor.findings) in_pru_association_with_two_board_members_no_auditor.atTime.tick?
def in_pru_association_with_exactly_half_auditors : Pruefung := ({ b_pru with form := .genossenschaft, auditor := .verband, boardMembers := 4, boardAuditors := 2 } : Pruefung)
def case_pru_association_with_exactly_half_auditors : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-association-with-exactly-half-auditors" "Von vier Vorstandsmitgliedern sind zwei Wirtschaftsprüfer, also nicht mehr als die Hälfte." (in_pru_association_with_exactly_half_auditors.findings) in_pru_association_with_exactly_half_auditors.atTime.tick?
def in_pru_association_with_three_of_five_auditors : Pruefung := ({ b_pru with form := .genossenschaft, auditor := .verband, boardMembers := 5, boardAuditors := 3 } : Pruefung)
def case_pru_association_with_three_of_five_auditors : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-association-with-three-of-five-auditors" "Von fünf Vorstandsmitgliedern sind drei Wirtschaftsprüfer." (in_pru_association_with_three_of_five_auditors.findings) in_pru_association_with_three_of_five_auditors.atTime.tick?
def in_pru_not_a_member_of_the_association : Pruefung := ({ b_pru with form := .genossenschaft, auditor := .verband, memberOfVerband := .no } : Pruefung)
def case_pru_not_a_member_of_the_association : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-not-a-member-of-the-association" "Das Kreditinstitut gehört dem Prüfungsverband nicht als Mitglied an." (in_pru_not_a_member_of_the_association.findings) in_pru_not_a_member_of_the_association.atTime.tick?
def in_pru_cooperative_audited_by_an_auditor_not_the_association : Pruefung := ({ b_pru with form := .genossenschaft } : Pruefung)
def case_pru_cooperative_audited_by_an_auditor_not_the_association : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-cooperative-audited-by-an-auditor-not-the-association" "Die Genossenschaft lässt durch einen Wirtschaftsprüfer prüfen, nicht durch den Verband." (in_pru_cooperative_audited_by_an_auditor_not_the_association.findings) in_pru_cooperative_audited_by_an_auditor_not_the_association.atTime.tick?
def in_pru_supervisory_body_without_independence : Pruefung := ({ b_pru with form := .genossenschaft, auditor := .verband, supervisoryIndependent := .unknown } : Pruefung)
def case_pru_supervisory_body_without_independence : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-supervisory-body-without-independence" "Die Weisungsfreiheit gegenüber dem Aufsichtsorgan ist nicht belegt." (in_pru_supervisory_body_without_independence.findings) in_pru_supervisory_body_without_independence.atTime.tick?
def in_pru_supervisory_body_rule_applied_anyway : Pruefung := ({ b_pru with form := .genossenschaft, auditor := .verband, s319Abs3Nr2Applied := true } : Pruefung)
def case_pru_supervisory_body_rule_applied_anyway : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-supervisory-body-rule-applied-anyway" "§ 319 Absatz 3 Satz 1 Nummer 2 wird auf das Aufsichtsorgan angewandt." (in_pru_supervisory_body_rule_applied_anyway.findings) in_pru_supervisory_body_rule_applied_anyway.atTime.tick?
def in_pru_extract_after_42_days_for_the_first_audit : Pruefung := ({ b_pru with form := .genossenschaft, auditor := .verband, firstAudit := true, extractDays := 42 } : Pruefung)
def case_pru_extract_after_42_days_for_the_first_audit : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-extract-after-42-days-for-the-first-audit" "Erste Prüfung; der Auszug liegt nach genau 42 Tagen vor." (in_pru_extract_after_42_days_for_the_first_audit.findings) in_pru_extract_after_42_days_for_the_first_audit.atTime.tick?
def in_pru_extract_after_43_days_for_the_first_audit : Pruefung := ({ b_pru with form := .genossenschaft, auditor := .verband, firstAudit := true, extractDays := 43 } : Pruefung)
def case_pru_extract_after_43_days_for_the_first_audit : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-extract-after-43-days-for-the-first-audit" "Erste Prüfung; der Auszug liegt erst nach 43 Tagen vor." (in_pru_extract_after_43_days_for_the_first_audit.findings) in_pru_extract_after_43_days_for_the_first_audit.atTime.tick?
def in_pru_extract_late_but_not_the_first_audit : Pruefung := ({ b_pru with form := .genossenschaft, auditor := .verband, firstAudit := false, extractDays := 100 } : Pruefung)
def case_pru_extract_late_but_not_the_first_audit : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-extract-late-but-not-the-first-audit" "Spätere Prüfung; der Auszug ist nicht an die Sechswochenfrist gebunden." (in_pru_extract_late_but_not_the_first_audit.findings) in_pru_extract_late_but_not_the_first_audit.atTime.tick?
def in_pru_no_extract : Pruefung := ({ b_pru with form := .genossenschaft, auditor := .verband, hasExtract := false } : Pruefung)
def case_pru_no_extract : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-no-extract" "Der Auszug liegt nicht vor." (in_pru_no_extract.findings) in_pru_no_extract.atTime.tick?
def in_pru_parent_cooperative_group_not_audited_by_the_association : Pruefung := ({ b_pru with form := .genossenschaft, auditor := .verband, groupAuditedByVerband := false } : Pruefung)
def case_pru_parent_cooperative_group_not_audited_by_the_association : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-parent-cooperative-group-not-audited-by-the-association" "Der Verband prüft den Konzernabschluss nicht." (in_pru_parent_cooperative_group_not_audited_by_the_association.findings) in_pru_parent_cooperative_group_not_audited_by_the_association.atTime.tick?
def in_pru_certificate_signed_by_a_non_auditor : Pruefung := ({ b_pru with form := .genossenschaft, auditor := .verband, signedOnlyByAuditors := false } : Pruefung)
def case_pru_certificate_signed_by_a_non_auditor : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-certificate-signed-by-a-non-auditor" "Der Bestätigungsvermerk ist auch von einem Nichtprüfer unterzeichnet." (in_pru_certificate_signed_by_a_non_auditor.findings) in_pru_certificate_signed_by_a_non_auditor.atTime.tick?
def in_pru_instructions_by_a_non_auditor : Pruefung := ({ b_pru with form := .genossenschaft, auditor := .verband, instructedByNonAuditor := true } : Pruefung)
def case_pru_instructions_by_a_non_auditor : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-instructions-by-a-non-auditor" "Ein Nichtprüfer weist die Wirtschaftsprüfer an." (in_pru_instructions_by_a_non_auditor.findings) in_pru_instructions_by_a_non_auditor.atTime.tick?
def in_pru_too_few_auditors : Pruefung := ({ b_pru with form := .genossenschaft, auditor := .verband, enoughAuditors := .unknown, conductIndependent := .no, impartialReports := .no } : Pruefung)
def case_pru_too_few_auditors : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-too-few-auditors" "Die Zahl der Wirtschaftsprüfer ist nicht belegt ausreichend." (in_pru_too_few_auditors.findings) in_pru_too_few_auditors.atTime.tick?
def in_pru_savings_bank_audited_by_the_audit_office : Pruefung := ({ b_pru with form := .sparkasse, auditor := .pruefungsstelle } : Pruefung)
def case_pru_savings_bank_audited_by_the_audit_office : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-savings-bank-audited-by-the-audit-office" "Eine Sparkasse wird von der Prüfungsstelle des Sparkassen- und Giroverbands geprüft." (in_pru_savings_bank_audited_by_the_audit_office.findings) in_pru_savings_bank_audited_by_the_audit_office.atTime.tick?
def in_pru_savings_bank_audited_by_an_auditor : Pruefung := ({ b_pru with form := .sparkasse } : Pruefung)
def case_pru_savings_bank_audited_by_an_auditor : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-savings-bank-audited-by-an-auditor" "Die Sparkasse lässt durch einen Wirtschaftsprüfer prüfen." (in_pru_savings_bank_audited_by_an_auditor.findings) in_pru_savings_bank_audited_by_an_auditor.atTime.tick?
def in_pru_audit_office_head_not_qualified : Pruefung := ({ b_pru with form := .sparkasse, auditor := .pruefungsstelle, headQualified := .no } : Pruefung)
def case_pru_audit_office_head_not_qualified : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-audit-office-head-not-qualified" "Der Leiter der Prüfungsstelle erfüllt die Voraussetzungen nicht." (in_pru_audit_office_head_not_qualified.findings) in_pru_audit_office_head_not_qualified.atTime.tick?
def in_pru_audit_office_applies_article_5 : Pruefung := ({ b_pru with form := .sparkasse, auditor := .pruefungsstelle, art5Applied := true } : Pruefung)
def case_pru_audit_office_applies_article_5 : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-audit-office-applies-article-5" "Artikel 5 der Verordnung wird auf die Prüfungsstelle angewandt." (in_pru_audit_office_applies_article_5.findings) in_pru_audit_office_applies_article_5.atTime.tick?
def in_pru_audit_office_not_independent_of_the_bodies : Pruefung := ({ b_pru with form := .sparkasse, auditor := .pruefungsstelle, independentFromBodies := .unknown } : Pruefung)
def case_pru_audit_office_not_independent_of_the_bodies : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-audit-office-not-independent-of-the-bodies" "Die Unabhängigkeit von den Verbandsorganen ist nicht belegt." (in_pru_audit_office_not_independent_of_the_bodies.findings) in_pru_audit_office_not_independent_of_the_bodies.atTime.tick?
def in_pru_state_law_differs : Pruefung := ({ b_pru with form := .sparkasse, auditor := .pruefungsstelle, stateLawDiffers := true } : Pruefung)
def case_pru_state_law_differs : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-state-law-differs" "Das Landesrecht sieht etwas anderes vor." (in_pru_state_law_differs.findings) in_pru_state_law_differs.atTime.tick?
def in_pru_audit_office_extract_after_43_days : Pruefung := ({ b_pru with form := .sparkasse, auditor := .pruefungsstelle, extractDays := 43 } : Pruefung)
def case_pru_audit_office_extract_after_43_days : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-audit-office-extract-after-43-days" "Erste Prüfung der Prüfungsstelle; der Auszug liegt nach 43 Tagen vor." (in_pru_audit_office_extract_after_43_days.findings) in_pru_audit_office_extract_after_43_days.atTime.tick?
def in_pru_savings_bank_applies_article_16 : Pruefung := ({ b_pru with form := .sparkasse, euArt16Applied := true } : Pruefung)
def case_pru_savings_bank_applies_article_16 : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-savings-bank-applies-article-16" "Auf die Sparkasse werden die Artikel 16, 17 und 19 angewandt." (in_pru_savings_bank_applies_article_16.findings) in_pru_savings_bank_applies_article_16.atTime.tick?
def in_pru_audit_office_applies_article_4 : Pruefung := ({ b_pru with form := .sparkasse, auditor := .pruefungsstelle, euStelleArtsApplied := true } : Pruefung)
def case_pru_audit_office_applies_article_4 : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-audit-office-applies-article-4" "Auf die Prüfungsstelle wird Artikel 4 Absatz 2 angewandt." (in_pru_audit_office_applies_article_4.findings) in_pru_audit_office_applies_article_4.atTime.tick?
def in_pru_staff_rules_not_applied : Pruefung := ({ b_pru with form := .sparkasse, auditor := .pruefungsstelle, staffIndependenceApplied := false, euStaffArtsApplied := false } : Pruefung)
def case_pru_staff_rules_not_applied : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-staff-rules-not-applied" "Die Unabhängigkeitsregeln sind auf die Beschäftigten nicht angewandt." (in_pru_staff_rules_not_applied.findings) in_pru_staff_rules_not_applied.atTime.tick?
def in_pru_small_institution_claims_an_exemption : Pruefung := ({ b_pru with claimsSizeExemption := true } : Pruefung)
def case_pru_small_institution_claims_an_exemption : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-small-institution-claims-an-exemption" "Das Kreditinstitut beansprucht eine Befreiung wegen geringer Größe." (in_pru_small_institution_claims_an_exemption.findings) in_pru_small_institution_claims_an_exemption.atTime.tick?
def in_pru_not_audited : Pruefung := ({ b_pru with audited := false, adoptedAfterAudit := false } : Pruefung)
def case_pru_not_audited : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-not-audited" "Der Abschluss wird nicht geprüft." (in_pru_not_audited.findings) in_pru_not_audited.atTime.tick?
def in_pru_section_319_1_sentence_2_applied : Pruefung := ({ b_pru with s319Abs1S2Applied := true } : Pruefung)
def case_pru_section_319_1_sentence_2_applied : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-section-319-1-sentence-2-applied" "§ 319 Absatz 1 Satz 2 wird angewandt." (in_pru_section_319_1_sentence_2_applied.findings) in_pru_section_319_1_sentence_2_applied.atTime.tick?
def in_pru_audit_in_the_fifth_month : Pruefung := ({ b_pru with auditMonth := 5 } : Pruefung)
def case_pru_audit_in_the_fifth_month : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-audit-in-the-fifth-month" "Die Prüfung endet im fünften Monat." (in_pru_audit_in_the_fifth_month.findings) in_pru_audit_in_the_fifth_month.atTime.tick?
def in_pru_audit_in_the_sixth_month : Pruefung := ({ b_pru with auditMonth := 6 } : Pruefung)
def case_pru_audit_in_the_sixth_month : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-audit-in-the-sixth-month" "Die Prüfung endet im sechsten Monat." (in_pru_audit_in_the_sixth_month.findings) in_pru_audit_in_the_sixth_month.atTime.tick?
def in_pru_audit_month_not_set : Pruefung := ({ b_pru with auditMonth := 0 } : Pruefung)
def case_pru_audit_month_not_set : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-audit-month-not-set" "Der Prüfmonat ist nicht angegeben." (in_pru_audit_month_not_set.findings) in_pru_audit_month_not_set.atTime.tick?
def in_pru_adoption_before_the_audit : Pruefung := ({ b_pru with adoptedAfterAudit := false } : Pruefung)
def case_pru_adoption_before_the_audit : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-adoption-before-the-audit" "Der Jahresabschluss ist vor der Prüfung festgestellt." (in_pru_adoption_before_the_audit.findings) in_pru_adoption_before_the_audit.atTime.tick?
def in_pru_adoption_with_delay : Pruefung := ({ b_pru with adoptedPromptly := .no } : Pruefung)
def case_pru_adoption_with_delay : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-adoption-with-delay" "Die Feststellung erfolgt nicht unverzüglich." (in_pru_adoption_with_delay.findings) in_pru_adoption_with_delay.atTime.tick?
def in_pru_adoption_promptness_unknown : Pruefung := ({ b_pru with adoptedPromptly := .unknown } : Pruefung)
def case_pru_adoption_promptness_unknown : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-adoption-promptness-unknown" "Ob die Feststellung unverzüglich erfolgt, ist nicht belegt." (in_pru_adoption_promptness_unknown.findings) in_pru_adoption_promptness_unknown.atTime.tick?
def in_pru_german_rules_applied_where_the_eu_regulation_applies : Pruefung := ({ b_pru with germanRulesApplied := true } : Pruefung)
def case_pru_german_rules_applied_where_the_eu_regulation_applies : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-german-rules-applied-where-the-eu-regulation-applies" "Die deutschen Vorschriften werden angewandt, obwohl die Verordnung gilt." (in_pru_german_rules_applied_where_the_eu_regulation_applies.findings) in_pru_german_rules_applied_where_the_eu_regulation_applies.atTime.tick?
def in_pru_german_rules_applied_where_the_eu_regulation_does_not_apply : Pruefung := ({ b_pru with germanRulesApplied := true, euRegApplies := .no } : Pruefung)
def case_pru_german_rules_applied_where_the_eu_regulation_does_not_apply : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-german-rules-applied-where-the-eu-regulation-does-not-apply" "Die Verordnung ist nicht anzuwenden; die deutschen Vorschriften gelten." (in_pru_german_rules_applied_where_the_eu_regulation_does_not_apply.findings) in_pru_german_rules_applied_where_the_eu_regulation_does_not_apply.atTime.tick?
def in_pru_not_of_public_interest : Pruefung := ({ b_pru with pie := .no } : Pruefung)
def case_pru_not_of_public_interest : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-not-of-public-interest" "Das Kreditinstitut ist kein Unternehmen von öffentlichem Interesse." (in_pru_not_of_public_interest.findings) in_pru_not_of_public_interest.atTime.tick?
def in_pru_section_324_not_applied : Pruefung := ({ b_pru with s324Applied := false } : Pruefung)
def case_pru_section_324_not_applied : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-section-324-not-applied" "§ 324 ist nicht angewandt." (in_pru_section_324_not_applied.findings) in_pru_section_324_not_applied.atTime.tick?
def in_pru_board_with_qualified_members : Pruefung := ({ b_pru with boardWithoutQualified := false } : Pruefung)
def case_pru_board_with_qualified_members : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-board-with-qualified-members" "Der Aufsichtsrat muss die Voraussetzungen des § 100 Absatz 5 erfüllen." (in_pru_board_with_qualified_members.findings) in_pru_board_with_qualified_members.atTime.tick?
def in_pru_cooperatives_act_not_observed : Pruefung := ({ b_pru with form := .genossenschaft, auditor := .verband, gengKept := false } : Pruefung)
def case_pru_cooperatives_act_not_observed : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-cooperatives-act-not-observed" "Das Genossenschaftsgesetz ist nicht beachtet." (in_pru_cooperatives_act_not_observed.findings) in_pru_cooperatives_act_not_observed.atTime.tick?
def in_pru_section_324_3_applied_to_a_cooperative : Pruefung := ({ b_pru with form := .genossenschaft, auditor := .verband, s324Abs3Applied := true } : Pruefung)
def case_pru_section_324_3_applied_to_a_cooperative : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-section-324-3-applied-to-a-cooperative" "§ 324 Absatz 3 Satz 1 wird auf eine Genossenschaft angewandt." (in_pru_section_324_3_applied_to_a_cooperative.findings) in_pru_section_324_3_applied_to_a_cooperative.atTime.tick?
def in_pru_public_law_institution : Pruefung := ({ b_pru with form := .oeffentlichRechtlich } : Pruefung)
def case_pru_public_law_institution : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-public-law-institution" "Ein landesrechtliches öffentlich-rechtliches Kreditinstitut." (in_pru_public_law_institution.findings) in_pru_public_law_institution.atTime.tick?
def in_pru_not_a_credit_institution : Pruefung := ({ b_pru with institution := .no } : Pruefung)
def case_pru_not_a_credit_institution : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-not-a-credit-institution" "Das Unternehmen ist kein Kreditinstitut." (in_pru_not_a_credit_institution.findings) in_pru_not_a_credit_institution.atTime.tick?
def in_pru_credit_institution_status_unknown : Pruefung := ({ b_pru with institution := .unknown } : Pruefung)
def case_pru_credit_institution_status_unknown : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-credit-institution-status-unknown" "Ob ein Kreditinstitut vorliegt, ist nicht belegt." (in_pru_credit_institution_status_unknown.findings) in_pru_credit_institution_status_unknown.atTime.tick?
def in_pru_other_version : Pruefung := ({ b_pru with pinnedVersionApplies := .no } : Pruefung)
def case_pru_other_version : PackageCase := mkCase "Geprüft ist die Prüfung der Kreditinstitute nach § 340k; Rechtsform, Prüfer, Fristen und Zahlen sind Eingaben, Unabhängigkeit und Unverzüglichkeit sind Belege." "pru-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_pru_other_version.findings) in_pru_other_version.atTime.tick?

def in_off_domestic_bank : Offenlegung := b_off
def case_off_domestic_bank : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-domestic-bank" "Ein inländisches Kreditinstitut legt in deutscher Sprache nach § 325 offen und auch in dem Staat, in dem es eine Zweigniederlassung hat." (in_off_domestic_bank.findings) in_off_domestic_bank.atTime.tick?
def in_off_not_disclosed_in_german : Offenlegung := ({ b_off with inGerman := false } : Offenlegung)
def case_off_not_disclosed_in_german : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-not-disclosed-in-german" "Die Unterlagen sind nicht in deutscher Sprache offengelegt." (in_off_not_disclosed_in_german.findings) in_off_not_disclosed_in_german.atTime.tick?
def in_off_not_disclosed_under_section_325 : Offenlegung := ({ b_off with by325 := false } : Offenlegung)
def case_off_not_disclosed_under_section_325 : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-not-disclosed-under-section-325" "Die Offenlegung folgt nicht § 325." (in_off_not_disclosed_under_section_325.findings) in_off_not_disclosed_under_section_325.atTime.tick?
def in_off_section_329_not_applied : Offenlegung := ({ b_off with s329Applied := false } : Offenlegung)
def case_off_section_329_not_applied : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-section-329-not-applied" "§ 329 ist nicht angewandt." (in_off_section_329_not_applied.findings) in_off_section_329_not_applied.atTime.tick?
def in_off_foreign_branch_not_disclosed_abroad : Offenlegung := ({ b_off with disclosedAbroad := false } : Offenlegung)
def case_off_foreign_branch_not_disclosed_abroad : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-foreign-branch-not-disclosed-abroad" "Die Offenlegung in dem anderen Staat unterbleibt." (in_off_foreign_branch_not_disclosed_abroad.findings) in_off_foreign_branch_not_disclosed_abroad.atTime.tick?
def in_off_foreign_disclosure_not_under_local_law : Offenlegung := ({ b_off with abroadByLocalLaw := false } : Offenlegung)
def case_off_foreign_disclosure_not_under_local_law : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-foreign-disclosure-not-under-local-law" "Die Offenlegung im anderen Staat folgt nicht dessen Recht." (in_off_foreign_disclosure_not_under_local_law.findings) in_off_foreign_disclosure_not_under_local_law.atTime.tick?
def in_off_no_branch_in_another_state : Offenlegung := ({ b_off with branchInOtherState := .no } : Offenlegung)
def case_off_no_branch_in_another_state : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-no-branch-in-another-state" "Das Kreditinstitut hat in keinem anderen Staat eine Zweigniederlassung." (in_off_no_branch_in_another_state.findings) in_off_no_branch_in_another_state.atTime.tick?
def in_off_branch_in_another_state_unknown : Offenlegung := ({ b_off with branchInOtherState := .unknown } : Offenlegung)
def case_off_branch_in_another_state_unknown : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-branch-in-another-state-unknown" "Ob eine Zweigniederlassung im Ausland besteht, ist nicht belegt." (in_off_branch_in_another_state_unknown.findings) in_off_branch_in_another_state_unknown.atTime.tick?
def in_off_the_institution_is_itself_a_branch : Offenlegung := ({ b_off with isBranch := true, seat := .eeaStaat } : Offenlegung)
def case_off_the_institution_is_itself_a_branch : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-the-institution-is-itself-a-branch" "Das Unternehmen ist selbst Zweigniederlassung." (in_off_the_institution_is_itself_a_branch.findings) in_off_the_institution_is_itself_a_branch.atTime.tick?
def in_off_third_country_branch : Offenlegung := ({ b_off with isBranch := true, seat := .drittstaat, inGerman := true, by325 := true } : Offenlegung)
def case_off_third_country_branch : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-third-country-branch" "Die Zweigniederlassung eines Drittstaatsunternehmens legt Hauptniederlassungsunterlagen, Bescheinigung und englische Fassung offen." (in_off_third_country_branch.findings) in_off_third_country_branch.atTime.tick?
def in_off_eea_branch : Offenlegung := ({ b_off with isBranch := true, seat := .eeaStaat } : Offenlegung)
def case_off_eea_branch : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-eea-branch" "Die Zweigniederlassung eines Unternehmens mit Sitz im Europäischen Wirtschaftsraum." (in_off_eea_branch.findings) in_off_eea_branch.atTime.tick?
def in_off_branch_of_a_domestic_company : Offenlegung := ({ b_off with isBranch := true, seat := .inland } : Offenlegung)
def case_off_branch_of_a_domestic_company : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-branch-of-a-domestic-company" "Die Zweigniederlassung eines Unternehmens mit Sitz im Inland." (in_off_branch_of_a_domestic_company.findings) in_off_branch_of_a_domestic_company.atTime.tick?
def in_off_third_country_branch_without_certificate : Offenlegung := ({ b_off with isBranch := true, seat := .drittstaat, inGerman := true, by325 := true, certificate := false } : Offenlegung)
def case_off_third_country_branch_without_certificate : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-third-country-branch-without-certificate" "Die Bescheinigung der Wirtschaftsprüferkammer fehlt." (in_off_third_country_branch_without_certificate.findings) in_off_third_country_branch_without_certificate.atTime.tick?
def in_off_third_country_branch_not_listed : Offenlegung := ({ b_off with isBranch := true, seat := .drittstaat, inGerman := true, by325 := true, listedRegulated := .no } : Offenlegung)
def case_off_third_country_branch_not_listed : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-third-country-branch-not-listed" "Die Wertpapiere sind nicht zum regulierten Markt zugelassen." (in_off_third_country_branch_not_listed.findings) in_off_third_country_branch_not_listed.atTime.tick?
def in_off_third_country_branch_listing_unknown : Offenlegung := ({ b_off with isBranch := true, seat := .drittstaat, inGerman := true, by325 := true, listedRegulated := .unknown } : Offenlegung)
def case_off_third_country_branch_listing_unknown : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-third-country-branch-listing-unknown" "Die Zulassung ist nicht belegt." (in_off_third_country_branch_listing_unknown.findings) in_off_third_country_branch_listing_unknown.atTime.tick?
def in_off_debt_securities_of_100000_euro : Offenlegung := ({ b_off with isBranch := true, seat := .drittstaat, inGerman := true, by325 := true, certificate := false, onlyDebt := true, minDenomination := 100000 } : Offenlegung)
def case_off_debt_securities_of_100000_euro : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-debt-securities-of-100000-euro" "Zugelassen sind nur Schuldtitel mit Mindeststückelung 100 000 Euro." (in_off_debt_securities_of_100000_euro.findings) in_off_debt_securities_of_100000_euro.atTime.tick?
def in_off_debt_securities_of_99999_euro : Offenlegung := ({ b_off with isBranch := true, seat := .drittstaat, inGerman := true, by325 := true, certificate := false, onlyDebt := true, minDenomination := 99999, issuedOn := 20150101 } : Offenlegung)
def case_off_debt_securities_of_99999_euro : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-debt-securities-of-99999-euro" "Die Mindeststückelung beträgt 99 999 Euro." (in_off_debt_securities_of_99999_euro.findings) in_off_debt_securities_of_99999_euro.atTime.tick?
def in_off_debt_securities_of_50000_euro_issued_in_2010 : Offenlegung := ({ b_off with isBranch := true, seat := .drittstaat, inGerman := true, by325 := true, certificate := false, onlyDebt := true, minDenomination := 50000, issuedOn := 20101230 } : Offenlegung)
def case_off_debt_securities_of_50000_euro_issued_in_2010 : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-debt-securities-of-50000-euro-issued-in-2010" "Mindeststückelung 50 000 Euro, begeben am 30. Dezember 2010." (in_off_debt_securities_of_50000_euro_issued_in_2010.findings) in_off_debt_securities_of_50000_euro_issued_in_2010.atTime.tick?
def in_off_debt_securities_of_50000_euro_issued_on_31_december_2010 : Offenlegung := ({ b_off with isBranch := true, seat := .drittstaat, inGerman := true, by325 := true, certificate := false, onlyDebt := true, minDenomination := 50000, issuedOn := 20101231 } : Offenlegung)
def case_off_debt_securities_of_50000_euro_issued_on_31_december_2010 : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-debt-securities-of-50000-euro-issued-on-31-december-2010" "Mindeststückelung 50 000 Euro, begeben am 31. Dezember 2010." (in_off_debt_securities_of_50000_euro_issued_on_31_december_2010.findings) in_off_debt_securities_of_50000_euro_issued_on_31_december_2010.atTime.tick?
def in_off_other_securities_besides_debt : Offenlegung := ({ b_off with isBranch := true, seat := .drittstaat, inGerman := true, by325 := true, onlyDebt := false, minDenomination := 100000 } : Offenlegung)
def case_off_other_securities_besides_debt : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-other-securities-besides-debt" "Neben den Schuldtiteln sind andere Wertpapiere zugelassen." (in_off_other_securities_besides_debt.findings) in_off_other_securities_besides_debt.atTime.tick?
def in_off_third_country_branch_with_unequal_accounts : Offenlegung := ({ b_off with isBranch := true, seat := .drittstaat, inGerman := true, by325 := true, equivalentAccounts := .no } : Offenlegung)
def case_off_third_country_branch_with_unequal_accounts : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-third-country-branch-with-unequal-accounts" "Die Unterlagen sind nicht gleichwertig." (in_off_third_country_branch_with_unequal_accounts.findings) in_off_third_country_branch_with_unequal_accounts.atTime.tick?
def in_off_documents_not_transmitted_in_german : Offenlegung := ({ b_off with isBranch := true, seat := .drittstaat, inGerman := true, by325 := true, transmittedGerman := false } : Offenlegung)
def case_off_documents_not_transmitted_in_german : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-documents-not-transmitted-in-german" "Die Unterlagen werden nicht auf Deutsch übermittelt." (in_off_documents_not_transmitted_in_german.findings) in_off_documents_not_transmitted_in_german.atTime.tick?
def in_off_certified_copy_with_translation : Offenlegung := ({ b_off with isBranch := true, seat := .drittstaat, inGerman := true, by325 := true, version := .abschriftRegister, translationCertified := true } : Offenlegung)
def case_off_certified_copy_with_translation : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-certified-copy-with-translation" "Beglaubigte Abschrift mit beglaubigter Übersetzung." (in_off_certified_copy_with_translation.findings) in_off_certified_copy_with_translation.atTime.tick?
def in_off_certified_copy_without_translation : Offenlegung := ({ b_off with isBranch := true, seat := .drittstaat, inGerman := true, by325 := true, version := .abschriftRegister, translationCertified := false } : Offenlegung)
def case_off_certified_copy_without_translation : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-certified-copy-without-translation" "Beglaubigte Abschrift ohne Übersetzung." (in_off_certified_copy_without_translation.findings) in_off_certified_copy_without_translation.atTime.tick?
def in_off_auditor_certified_copy : Offenlegung := ({ b_off with isBranch := true, seat := .drittstaat, inGerman := true, by325 := true, version := .abschriftWp, wpDeclaration := true } : Offenlegung)
def case_off_auditor_certified_copy : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-auditor-certified-copy" "Von einem Wirtschaftsprüfer bescheinigte Abschrift mit Erklärung." (in_off_auditor_certified_copy.findings) in_off_auditor_certified_copy.atTime.tick?
def in_off_auditor_copy_although_a_register_exists : Offenlegung := ({ b_off with isBranch := true, seat := .drittstaat, inGerman := true, by325 := true, version := .abschriftWp, registerGap := .no } : Offenlegung)
def case_off_auditor_copy_although_a_register_exists : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-auditor-copy-although-a-register-exists" "Die Wirtschaftsprüfer-Abschrift wird übermittelt, obwohl ein Register beglaubigen kann." (in_off_auditor_copy_although_a_register_exists.findings) in_off_auditor_copy_although_a_register_exists.atTime.tick?
def in_off_auditor_copy_without_declaration : Offenlegung := ({ b_off with isBranch := true, seat := .drittstaat, inGerman := true, by325 := true, version := .abschriftWp, wpDeclaration := false } : Offenlegung)
def case_off_auditor_copy_without_declaration : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-auditor-copy-without-declaration" "Die Erklärung fehlt." (in_off_auditor_copy_without_declaration.findings) in_off_auditor_copy_without_declaration.atTime.tick?
def in_off_german_is_the_official_language : Offenlegung := ({ b_off with isBranch := true, seat := .drittstaat, inGerman := true, by325 := true, germanOfficial := true } : Offenlegung)
def case_off_german_is_the_official_language : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-german-is-the-official-language" "Die Amtssprache am Sitz ist Deutsch; Sonderformen sind nicht eröffnet." (in_off_german_is_the_official_language.findings) in_off_german_is_the_official_language.atTime.tick?
def in_off_german_version : Offenlegung := ({ b_off with isBranch := true, seat := .drittstaat, inGerman := true, by325 := true, version := .deutsch } : Offenlegung)
def case_off_german_version : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-german-version" "Die Unterlagen werden in deutscher Fassung übermittelt." (in_off_german_version.findings) in_off_german_version.atTime.tick?
def in_off_cooperative_without_section_339 : Offenlegung := ({ b_off with cooperative := true } : Offenlegung)
def case_off_cooperative_without_section_339 : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-cooperative-without-section-339" "§ 339 ist auf die Genossenschaft nicht angewandt." (in_off_cooperative_without_section_339.findings) in_off_cooperative_without_section_339.atTime.tick?
def in_off_cooperative_with_section_339 : Offenlegung := ({ b_off with cooperative := true, s339Applied := true } : Offenlegung)
def case_off_cooperative_with_section_339 : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-cooperative-with-section-339" "§ 339 wird auf die Genossenschaft angewandt." (in_off_cooperative_with_section_339.findings) in_off_cooperative_with_section_339.atTime.tick?
def in_off_not_a_cooperative : Offenlegung := ({ b_off with cooperative := false } : Offenlegung)
def case_off_not_a_cooperative : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-not-a-cooperative" "Das Kreditinstitut ist keine Genossenschaft." (in_off_not_a_cooperative.findings) in_off_not_a_cooperative.atTime.tick?
def in_off_no_election_under_section_325_2a : Offenlegung := ({ b_off with elected2a := false } : Offenlegung)
def case_off_no_election_under_section_325_2a : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-no-election-under-section-325-2a" "Das Wahlrecht wird nicht ausgeübt." (in_off_no_election_under_section_325_2a.findings) in_off_no_election_under_section_325_2a.atTime.tick?
def in_off_capital_company_in_the_election : Offenlegung := ({ b_off with capCompany := true, firstSubsectionApplied := false } : Offenlegung)
def case_off_capital_company_in_the_election : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-capital-company-in-the-election" "Eine Kapitalgesellschaft übt das Wahlrecht aus; die Erweiterung auf andere Rechtsformen ist ohne Bedeutung." (in_off_capital_company_in_the_election.findings) in_off_capital_company_in_the_election.atTime.tick?
def in_off_first_subsection_not_applied : Offenlegung := ({ b_off with firstSubsectionApplied := false } : Offenlegung)
def case_off_first_subsection_not_applied : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-first-subsection-not-applied" "Der Erste Unterabschnitt ist nicht angewandt." (in_off_first_subsection_not_applied.findings) in_off_first_subsection_not_applied.atTime.tick?
def in_off_section_285_8_b_applied : Offenlegung := ({ b_off with s285Nr8bApplied := true } : Offenlegung)
def case_off_section_285_8_b_applied : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-section-285-8-b-applied" "§ 285 Nummer 8 Buchstabe b wird angewandt." (in_off_section_285_8_b_applied.findings) in_off_section_285_8_b_applied.atTime.tick?
def in_off_personnel_expenses_not_stated : Offenlegung := ({ b_off with personnelInNotes := false, personnelInIncomeStatement := false } : Offenlegung)
def case_off_personnel_expenses_not_stated : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-personnel-expenses-not-stated" "Der Personalaufwand ist weder im Anhang noch in der Gewinn- und Verlustrechnung angegeben." (in_off_personnel_expenses_not_stated.findings) in_off_personnel_expenses_not_stated.atTime.tick?
def in_off_personnel_expenses_in_the_income_statement : Offenlegung := ({ b_off with personnelInNotes := false, personnelInIncomeStatement := true } : Offenlegung)
def case_off_personnel_expenses_in_the_income_statement : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-personnel-expenses-in-the-income-statement" "Der Personalaufwand erscheint in der Gewinn- und Verlustrechnung." (in_off_personnel_expenses_in_the_income_statement.findings) in_off_personnel_expenses_in_the_income_statement.atTime.tick?
def in_off_krefv_not_applied : Offenlegung := ({ b_off with krefvReplaces := false } : Offenlegung)
def case_off_krefv_not_applied : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-krefv-not-applied" "Die Kreditinstituts-Rechnungslegungsverordnung ersetzt § 285 Nummer 9 Buchstabe c nicht." (in_off_krefv_not_applied.findings) in_off_krefv_not_applied.atTime.tick?
def in_off_section_340a_4_not_applied : Offenlegung := ({ b_off with s340a4Applied := false } : Offenlegung)
def case_off_section_340a_4_not_applied : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-section-340a-4-not-applied" "§ 340a Absatz 4 ist nicht angewandt." (in_off_section_340a_4_not_applied.findings) in_off_section_340a_4_not_applied.atTime.tick?
def in_off_other_titles_applied : Offenlegung := ({ b_off with otherTitlesApplied := true } : Offenlegung)
def case_off_other_titles_applied : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-other-titles-applied" "Die übrigen Titel werden angewandt." (in_off_other_titles_applied.findings) in_off_other_titles_applied.atTime.tick?
def in_off_not_a_credit_institution : Offenlegung := ({ b_off with institution := .no } : Offenlegung)
def case_off_not_a_credit_institution : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-not-a-credit-institution" "Das Unternehmen ist kein Kreditinstitut." (in_off_not_a_credit_institution.findings) in_off_not_a_credit_institution.atTime.tick?
def in_off_credit_institution_status_unknown : Offenlegung := ({ b_off with institution := .unknown } : Offenlegung)
def case_off_credit_institution_status_unknown : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-credit-institution-status-unknown" "Ob ein Kreditinstitut vorliegt, ist nicht belegt." (in_off_credit_institution_status_unknown.findings) in_off_credit_institution_status_unknown.atTime.tick?
def in_off_other_version : Offenlegung := ({ b_off with pinnedVersionApplies := .no } : Offenlegung)
def case_off_other_version : PackageCase := mkCase "Geprüft ist die Offenlegung der Kreditinstitute nach § 340l; Sitz der Hauptniederlassung, Sprache und Fassung sind Eingaben, Zulassung und Gleichwertigkeit sind Belege." "off-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_off_other_version.findings) in_off_other_version.atTime.tick?

def in_str_credit_institution_other_legal_form : Strafe := b_str
def case_str_credit_institution_other_legal_form : PackageCase := mkCase "Geprüft sind die Strafvorschriften nach § 340m; Art des Unternehmens, Täterstellung, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben, Pflichtverletzung und Handlung sind Belege." "str-credit-institution-other-legal-form" "Der Geschäftsleiter eines nicht als Kapitalgesellschaft betriebenen Kreditinstituts verletzt Pflichten nach § 331." (in_str_credit_institution_other_legal_form.findings) in_str_credit_institution_other_legal_form.atTime.tick?
def in_str_capital_company_bank : Strafe := ({ b_str with capCompany := true } : Strafe)
def case_str_capital_company_bank : PackageCase := mkCase "Geprüft sind die Strafvorschriften nach § 340m; Art des Unternehmens, Täterstellung, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben, Pflichtverletzung und Handlung sind Belege." "str-capital-company-bank" "Das Kreditinstitut ist eine Kapitalgesellschaft." (in_str_capital_company_bank.findings) in_str_capital_company_bank.atTime.tick?
def in_str_securities_institution_manager : Strafe := ({ b_str with unternehmen := .wertpapier, taeter := .geschaeftsleiterWpig } : Strafe)
def case_str_securities_institution_manager : PackageCase := mkCase "Geprüft sind die Strafvorschriften nach § 340m; Art des Unternehmens, Täterstellung, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben, Pflichtverletzung und Handlung sind Belege." "str-securities-institution-manager" "Der Geschäftsleiter eines Wertpapierinstituts anderer Rechtsform." (in_str_securities_institution_manager.findings) in_str_securities_institution_manager.atTime.tick?
def in_str_payment_institution_manager : Strafe := ({ b_str with unternehmen := .zahlung, taeter := .geschaeftsleiterZag } : Strafe)
def case_str_payment_institution_manager : PackageCase := mkCase "Geprüft sind die Strafvorschriften nach § 340m; Art des Unternehmens, Täterstellung, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben, Pflichtverletzung und Handlung sind Belege." "str-payment-institution-manager" "Der Geschäftsleiter eines Zahlungsinstituts anderer Rechtsform." (in_str_payment_institution_manager.findings) in_str_payment_institution_manager.atTime.tick?
def in_str_sole_trader_financial_services_institution : Strafe := ({ b_str with unternehmen := .fdl, taeter := .inhaber, soleTrader := true } : Strafe)
def case_str_sole_trader_financial_services_institution : PackageCase := mkCase "Geprüft sind die Strafvorschriften nach § 340m; Art des Unternehmens, Täterstellung, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben, Pflichtverletzung und Handlung sind Belege." "str-sole-trader-financial-services-institution" "Der Inhaber eines Finanzdienstleistungsinstituts in der Rechtsform des Einzelkaufmanns." (in_str_sole_trader_financial_services_institution.findings) in_str_sole_trader_financial_services_institution.atTime.tick?
def in_str_owner_who_is_not_a_sole_trader : Strafe := ({ b_str with unternehmen := .fdl, taeter := .inhaber, soleTrader := false } : Strafe)
def case_str_owner_who_is_not_a_sole_trader : PackageCase := mkCase "Geprüft sind die Strafvorschriften nach § 340m; Art des Unternehmens, Täterstellung, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben, Pflichtverletzung und Handlung sind Belege." "str-owner-who-is-not-a-sole-trader" "Der Inhaber betreibt das Institut nicht als Einzelkaufmann." (in_str_owner_who_is_not_a_sole_trader.findings) in_str_owner_who_is_not_a_sole_trader.atTime.tick?
def in_str_branch_manager : Strafe := ({ b_str with taeter := .geschaeftsleiter53 } : Strafe)
def case_str_branch_manager : PackageCase := mkCase "Geprüft sind die Strafvorschriften nach § 340m; Art des Unternehmens, Täterstellung, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben, Pflichtverletzung und Handlung sind Belege." "str-branch-manager" "Der Geschäftsleiter nach § 53 Absatz 2 Nummer 1 des Kreditwesengesetzes." (in_str_branch_manager.findings) in_str_branch_manager.atTime.tick?
def in_str_breach_not_established : Strafe := ({ b_str with breach := .unknown } : Strafe)
def case_str_breach_not_established : PackageCase := mkCase "Geprüft sind die Strafvorschriften nach § 340m; Art des Unternehmens, Täterstellung, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben, Pflichtverletzung und Handlung sind Belege." "str-breach-not-established" "Die Pflichtverletzung ist nicht belegt." (in_str_breach_not_established.findings) in_str_breach_not_established.atTime.tick?
def in_str_offence_section_332 : Strafe := ({ b_str with tat := .s332 } : Strafe)
def case_str_offence_section_332 : PackageCase := mkCase "Geprüft sind die Strafvorschriften nach § 340m; Art des Unternehmens, Täterstellung, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben, Pflichtverletzung und Handlung sind Belege." "str-offence-section-332" "Verletzung der Berichtspflicht nach § 332." (in_str_offence_section_332.findings) in_str_offence_section_332.atTime.tick?
def in_str_offence_section_333_without_notification : Strafe := ({ b_str with tat := .s333, notified := false } : Strafe)
def case_str_offence_section_333_without_notification : PackageCase := mkCase "Geprüft sind die Strafvorschriften nach § 340m; Art des Unternehmens, Täterstellung, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben, Pflichtverletzung und Handlung sind Belege." "str-offence-section-333-without-notification" "Verletzung der Geheimhaltungspflicht nach § 333; keine Mitteilung." (in_str_offence_section_333_without_notification.findings) in_str_offence_section_333_without_notification.atTime.tick?
def in_str_another_offence : Strafe := ({ b_str with tat := .sonstige } : Strafe)
def case_str_another_offence : PackageCase := mkCase "Geprüft sind die Strafvorschriften nach § 340m; Art des Unternehmens, Täterstellung, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben, Pflichtverletzung und Handlung sind Belege." "str-another-offence" "Eine Tat außerhalb der §§ 331 bis 333." (in_str_another_offence.findings) in_str_another_offence.atTime.tick?
def in_str_another_undertaking : Strafe := ({ b_str with unternehmen := .sonstige } : Strafe)
def case_str_another_undertaking : PackageCase := mkCase "Geprüft sind die Strafvorschriften nach § 340m; Art des Unternehmens, Täterstellung, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben, Pflichtverletzung und Handlung sind Belege." "str-another-undertaking" "Das Unternehmen ist kein Institut der Vorschrift." (in_str_another_undertaking.findings) in_str_another_undertaking.atTime.tick?
def in_str_criminal_provisions_not_applied : Strafe := ({ b_str with applied := false } : Strafe)
def case_str_criminal_provisions_not_applied : PackageCase := mkCase "Geprüft sind die Strafvorschriften nach § 340m; Art des Unternehmens, Täterstellung, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben, Pflichtverletzung und Handlung sind Belege." "str-criminal-provisions-not-applied" "Die Strafvorschriften werden nicht angewandt." (in_str_criminal_provisions_not_applied.findings) in_str_criminal_provisions_not_applied.atTime.tick?
def in_str_committee_member : Strafe := ({ b_str with tat := .ausschuss, taeter := .ausschuss } : Strafe)
def case_str_committee_member : PackageCase := mkCase "Geprüft sind die Strafvorschriften nach § 340m; Art des Unternehmens, Täterstellung, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben, Pflichtverletzung und Handlung sind Belege." "str-committee-member" "Ein Ausschussmitglied handelt gegen Vorteil und wiederholt beharrlich." (in_str_committee_member.findings) in_str_committee_member.atTime.tick?
def in_str_committee_member_advantage_only : Strafe := ({ b_str with tat := .ausschuss, repeated := false } : Strafe)
def case_str_committee_member_advantage_only : PackageCase := mkCase "Geprüft sind die Strafvorschriften nach § 340m; Art des Unternehmens, Täterstellung, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben, Pflichtverletzung und Handlung sind Belege." "str-committee-member-advantage-only" "Das Mitglied erhält einen Vorteil, wiederholt aber nicht." (in_str_committee_member_advantage_only.findings) in_str_committee_member_advantage_only.atTime.tick?
def in_str_committee_member_repetition_only : Strafe := ({ b_str with tat := .ausschuss, advantage := false } : Strafe)
def case_str_committee_member_repetition_only : PackageCase := mkCase "Geprüft sind die Strafvorschriften nach § 340m; Art des Unternehmens, Täterstellung, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben, Pflichtverletzung und Handlung sind Belege." "str-committee-member-repetition-only" "Das Mitglied wiederholt beharrlich, erhält aber keinen Vorteil." (in_str_committee_member_repetition_only.findings) in_str_committee_member_repetition_only.atTime.tick?
def in_str_committee_member_neither : Strafe := ({ b_str with tat := .ausschuss, advantage := false, repeated := false } : Strafe)
def case_str_committee_member_neither : PackageCase := mkCase "Geprüft sind die Strafvorschriften nach § 340m; Art des Unternehmens, Täterstellung, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben, Pflichtverletzung und Handlung sind Belege." "str-committee-member-neither" "Weder Vorteil noch Wiederholung." (in_str_committee_member_neither.findings) in_str_committee_member_neither.atTime.tick?
def in_str_committee_sentence_of_12_months : Strafe := ({ b_str with tat := .ausschuss, imposedMonths := 12 } : Strafe)
def case_str_committee_sentence_of_12_months : PackageCase := mkCase "Geprüft sind die Strafvorschriften nach § 340m; Art des Unternehmens, Täterstellung, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben, Pflichtverletzung und Handlung sind Belege." "str-committee-sentence-of-12-months" "Verhängt sind genau 12 Monate Freiheitsstrafe." (in_str_committee_sentence_of_12_months.findings) in_str_committee_sentence_of_12_months.atTime.tick?
def in_str_committee_sentence_of_13_months : Strafe := ({ b_str with tat := .ausschuss, imposedMonths := 13 } : Strafe)
def case_str_committee_sentence_of_13_months : PackageCase := mkCase "Geprüft sind die Strafvorschriften nach § 340m; Art des Unternehmens, Täterstellung, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben, Pflichtverletzung und Handlung sind Belege." "str-committee-sentence-of-13-months" "Verhängt sind 13 Monate Freiheitsstrafe." (in_str_committee_sentence_of_13_months.findings) in_str_committee_sentence_of_13_months.atTime.tick?
def in_str_committee_member_negligent : Strafe := ({ b_str with tat := .ausschuss, mens := .leichtfertig } : Strafe)
def case_str_committee_member_negligent : PackageCase := mkCase "Geprüft sind die Strafvorschriften nach § 340m; Art des Unternehmens, Täterstellung, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben, Pflichtverletzung und Handlung sind Belege." "str-committee-member-negligent" "Das Mitglied handelt leichtfertig." (in_str_committee_member_negligent.findings) in_str_committee_member_negligent.atTime.tick?
def in_str_committee_act_unknown : Strafe := ({ b_str with tat := .ausschuss, act2a := .unknown } : Strafe)
def case_str_committee_act_unknown : PackageCase := mkCase "Geprüft sind die Strafvorschriften nach § 340m; Art des Unternehmens, Täterstellung, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben, Pflichtverletzung und Handlung sind Belege." "str-committee-act-unknown" "Ob die Handlung nach § 340n Absatz 2a vorliegt, ist nicht belegt." (in_str_committee_act_unknown.findings) in_str_committee_act_unknown.atTime.tick?
def in_str_not_a_committee_member : Strafe := ({ b_str with tat := .ausschuss, member := .no } : Strafe)
def case_str_not_a_committee_member : PackageCase := mkCase "Geprüft sind die Strafvorschriften nach § 340m; Art des Unternehmens, Täterstellung, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben, Pflichtverletzung und Handlung sind Belege." "str-not-a-committee-member" "Der Täter gehört dem Prüfungsausschuss nicht an." (in_str_not_a_committee_member.findings) in_str_not_a_committee_member.atTime.tick?
def in_str_committee_of_another_undertaking : Strafe := ({ b_str with tat := .ausschuss, unternehmen := .sonstige } : Strafe)
def case_str_committee_of_another_undertaking : PackageCase := mkCase "Geprüft sind die Strafvorschriften nach § 340m; Art des Unternehmens, Täterstellung, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben, Pflichtverletzung und Handlung sind Belege." "str-committee-of-another-undertaking" "Der Ausschuss gehört einem anderen Unternehmen." (in_str_committee_of_another_undertaking.findings) in_str_committee_of_another_undertaking.atTime.tick?
def in_str_other_version : Strafe := ({ b_str with pinnedVersionApplies := .no } : Strafe)
def case_str_other_version : PackageCase := mkCase "Geprüft sind die Strafvorschriften nach § 340m; Art des Unternehmens, Täterstellung, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben, Pflichtverletzung und Handlung sind Belege." "str-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_str_other_version.findings) in_str_other_version.atTime.tick?

def in_bus_full : Bussgeld := b_bus
def case_bus_full : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-full" "Der Geschäftsleiter eines Kreditinstituts verstößt vorsätzlich gegen alle genannten Vorschriften; der Prüfer und das Ausschussmitglied handeln vorsätzlich." (in_bus_full.findings) in_bus_full.atTime.tick?
def in_bus_other_institution_and_savings_bank : Bussgeld := ({ b_bus with pie := .no, savingsBank := true } : Bussgeld)
def case_bus_other_institution_and_savings_bank : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-other-institution-and-savings-bank" "Die Prüfung betrifft ein Institut ohne öffentliches Interesse; das Ausschussmitglied gehört einer Sparkasse an." (in_bus_other_institution_and_savings_bank.findings) in_bus_other_institution_and_savings_bank.atTime.tick?
def in_bus_supervisory_board_member : Bussgeld := ({ b_bus with taeter := .aufsichtsrat, unternehmen := .zahlung } : Bussgeld)
def case_bus_supervisory_board_member : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-supervisory-board-member" "Ein Aufsichtsratsmitglied eines Zahlungsinstituts." (in_bus_supervisory_board_member.findings) in_bus_supervisory_board_member.atTime.tick?
def in_bus_supervisory_board_member_of_another_undertaking : Bussgeld := ({ b_bus with taeter := .aufsichtsrat, unternehmen := .sonstige } : Bussgeld)
def case_bus_supervisory_board_member_of_another_undertaking : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-supervisory-board-member-of-another-undertaking" "Ein Aufsichtsratsmitglied eines Unternehmens außerhalb der Vorschrift." (in_bus_supervisory_board_member_of_another_undertaking.findings) in_bus_supervisory_board_member_of_another_undertaking.atTime.tick?
def in_bus_manager_of_a_securities_institution : Bussgeld := ({ b_bus with taeter := .geschaeftsleiterWpig, unternehmen := .wertpapier } : Bussgeld)
def case_bus_manager_of_a_securities_institution : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-manager-of-a-securities-institution" "Der Geschäftsleiter eines Wertpapierinstituts." (in_bus_manager_of_a_securities_institution.findings) in_bus_manager_of_a_securities_institution.atTime.tick?
def in_bus_manager_of_the_wrong_institution : Bussgeld := ({ b_bus with taeter := .geschaeftsleiterWpig, unternehmen := .kredit } : Bussgeld)
def case_bus_manager_of_the_wrong_institution : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-manager-of-the-wrong-institution" "Der Geschäftsleiter nach dem Wertpapierinstitutsgesetz leitet ein Kreditinstitut." (in_bus_manager_of_the_wrong_institution.findings) in_bus_manager_of_the_wrong_institution.atTime.tick?
def in_bus_manager_of_a_payment_institution : Bussgeld := ({ b_bus with taeter := .geschaeftsleiterZag, unternehmen := .zahlung } : Bussgeld)
def case_bus_manager_of_a_payment_institution : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-manager-of-a-payment-institution" "Der Geschäftsleiter eines Zahlungsinstituts." (in_bus_manager_of_a_payment_institution.findings) in_bus_manager_of_a_payment_institution.atTime.tick?
def in_bus_branch_manager : Bussgeld := ({ b_bus with taeter := .geschaeftsleiter53 } : Bussgeld)
def case_bus_branch_manager : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-branch-manager" "Der Geschäftsleiter nach § 53 Absatz 2 Nummer 1 des Kreditwesengesetzes." (in_bus_branch_manager.findings) in_bus_branch_manager.atTime.tick?
def in_bus_sole_trader_owner : Bussgeld := ({ b_bus with taeter := .inhaber, unternehmen := .fdl, soleTrader := true } : Bussgeld)
def case_bus_sole_trader_owner : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-sole-trader-owner" "Der Inhaber eines als Einzelkaufmann betriebenen Finanzdienstleistungsinstituts." (in_bus_sole_trader_owner.findings) in_bus_sole_trader_owner.atTime.tick?
def in_bus_owner_who_is_not_a_sole_trader : Bussgeld := ({ b_bus with taeter := .inhaber, unternehmen := .fdl, soleTrader := false } : Bussgeld)
def case_bus_owner_who_is_not_a_sole_trader : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-owner-who-is-not-a-sole-trader" "Der Inhaber betreibt das Institut nicht als Einzelkaufmann." (in_bus_owner_who_is_not_a_sole_trader.findings) in_bus_owner_who_is_not_a_sole_trader.atTime.tick?
def in_bus_another_person : Bussgeld := ({ b_bus with taeter := .sonstige } : Bussgeld)
def case_bus_another_person : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-another-person" "Der Täter gehört nicht zum Täterkreis." (in_bus_another_person.findings) in_bus_another_person.atTime.tick?
def in_bus_negligent_conduct : Bussgeld := ({ b_bus with mens := .leichtfertig } : Bussgeld)
def case_bus_negligent_conduct : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-negligent-conduct" "Der Täter handelt leichtfertig, nicht vorsätzlich." (in_bus_negligent_conduct.findings) in_bus_negligent_conduct.atTime.tick?
def in_bus_no_culpability : Bussgeld := ({ b_bus with mens := .keine } : Bussgeld)
def case_bus_no_culpability : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-no-culpability" "Eine Schuldform ist nicht festgestellt." (in_bus_no_culpability.findings) in_bus_no_culpability.atTime.tick?
def in_bus_only_the_form_breach_is_established : Bussgeld := ({ b_bus with v1b := .unknown, v1c := .unknown, v1d := .unknown, v2a := .unknown, v2b := .unknown, v2c := .unknown, v2d := .unknown, v2e := .unknown, v2f := .unknown, v3 := .unknown, v4 := .unknown, v5 := .unknown, v6 := .unknown } : Bussgeld)
def case_bus_only_the_form_breach_is_established : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-only-the-form-breach-is-established" "Nur ein Verstoß gegen Form oder Inhalt des Jahresabschlusses ist belegt." (in_bus_only_the_form_breach_is_established.findings) in_bus_only_the_form_breach_is_established.atTime.tick?
def in_bus_regulation_without_reference : Bussgeld := ({ b_bus with v6Refers := .no } : Bussgeld)
def case_bus_regulation_without_reference : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-regulation-without-reference" "Die Rechtsverordnung verweist nicht auf die Bußgeldvorschrift." (in_bus_regulation_without_reference.findings) in_bus_regulation_without_reference.atTime.tick?
def in_bus_determinations_not_omitted : Bussgeld := ({ b_bus with determinationsOmitted := false } : Bussgeld)
def case_bus_determinations_not_omitted : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-determinations-not-omitted" "Die Festlegungen oder Begründungen sind nicht unterblieben." (in_bus_determinations_not_omitted.findings) in_bus_determinations_not_omitted.atTime.tick?
def in_bus_no_breach_of_section_289f : Bussgeld := ({ b_bus with v289f := .no, v315d := .no } : Bussgeld)
def case_bus_no_breach_of_section_289f : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-no-breach-of-section-289f" "Eine Zuwiderhandlung gegen § 289f liegt nicht vor." (in_bus_no_breach_of_section_289f.findings) in_bus_no_breach_of_section_289f.atTime.tick?
def in_bus_auditor_not_excluded : Bussgeld := ({ b_bus with excluded := .no } : Bussgeld)
def case_bus_auditor_not_excluded : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-auditor-not-excluded" "Der Täter darf Abschlussprüfer sein." (in_bus_auditor_not_excluded.findings) in_bus_auditor_not_excluded.atTime.tick?
def in_bus_certificate_not_issued : Bussgeld := ({ b_bus with confirmation := .no } : Bussgeld)
def case_bus_certificate_not_issued : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-certificate-not-issued" "Ein Bestätigungsvermerk ist nicht erteilt." (in_bus_certificate_not_issued.findings) in_bus_certificate_not_issued.atTime.tick?
def in_bus_accounts_not_statutorily_audited : Bussgeld := ({ b_bus with statutory := .no } : Bussgeld)
def case_bus_accounts_not_statutorily_audited : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-accounts-not-statutorily-audited" "Der Abschluss ist nicht gesetzlich zu prüfen." (in_bus_accounts_not_statutorily_audited.findings) in_bus_accounts_not_statutorily_audited.atTime.tick?
def in_bus_other_kind_of_accounts : Bussgeld := ({ b_bus with abschluss := .sonstige } : Bussgeld)
def case_bus_other_kind_of_accounts : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-other-kind-of-accounts" "Der Abschluss ist kein Jahres-, Einzel- oder Konzernabschluss." (in_bus_other_kind_of_accounts.findings) in_bus_other_kind_of_accounts.atTime.tick?
def in_bus_another_undertaking_as_institution : Bussgeld := ({ b_bus with unternehmen := .sonstige } : Bussgeld)
def case_bus_another_undertaking_as_institution : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-another-undertaking-as-institution" "Das Unternehmen ist kein Institut der Vorschrift." (in_bus_another_undertaking_as_institution.findings) in_bus_another_undertaking_as_institution.atTime.tick?
def in_bus_group_accounts_certificate : Bussgeld := ({ b_bus with abschluss := .konzern } : Bussgeld)
def case_bus_group_accounts_certificate : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-group-accounts-certificate" "Der Bestätigungsvermerk betrifft einen Konzernabschluss." (in_bus_group_accounts_certificate.findings) in_bus_group_accounts_certificate.atTime.tick?
def in_bus_public_interest_unknown : Bussgeld := ({ b_bus with pie := .unknown } : Bussgeld)
def case_bus_public_interest_unknown : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-public-interest-unknown" "Ob ein Unternehmen von öffentlichem Interesse vorliegt, ist nicht belegt." (in_bus_public_interest_unknown.findings) in_bus_public_interest_unknown.atTime.tick?
def in_bus_regulation_breach_only : Bussgeld := ({ b_bus with euRegViolation := .unknown } : Bussgeld)
def case_bus_regulation_breach_only : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-regulation-breach-only" "Nur Artikel 17 Absatz 3 der Verordnung ist verletzt." (in_bus_regulation_breach_only.findings) in_bus_regulation_breach_only.atTime.tick?
def in_bus_article_5_breach_only : Bussgeld := ({ b_bus with art17 := .unknown } : Bussgeld)
def case_bus_article_5_breach_only : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-article-5-breach-only" "Nur Artikel 5 der Verordnung ist verletzt." (in_bus_article_5_breach_only.findings) in_bus_article_5_breach_only.atTime.tick?
def in_bus_no_regulation_breach : Bussgeld := ({ b_bus with euRegViolation := .no, art17 := .no } : Bussgeld)
def case_bus_no_regulation_breach : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-no-regulation-breach" "Keine Verletzung der Verordnung." (in_bus_no_regulation_breach.findings) in_bus_no_regulation_breach.atTime.tick?
def in_bus_committee_member_only_defective_recommendation : Bussgeld := ({ b_bus with f2aA := .no, f2aC := .no } : Bussgeld)
def case_bus_committee_member_only_defective_recommendation : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-committee-member-only-defective-recommendation" "Das Ausschussmitglied legt nur eine fehlerhafte Empfehlung vor." (in_bus_committee_member_only_defective_recommendation.findings) in_bus_committee_member_only_defective_recommendation.atTime.tick?
def in_bus_committee_member_only_defective_proposal : Bussgeld := ({ b_bus with f2aA := .no, f2aB := .no } : Bussgeld)
def case_bus_committee_member_only_defective_proposal : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-committee-member-only-defective-proposal" "Das Ausschussmitglied legt nur einen fehlerhaften Vorschlag vor." (in_bus_committee_member_only_defective_proposal.findings) in_bus_committee_member_only_defective_proposal.atTime.tick?
def in_bus_committee_member_without_breach : Bussgeld := ({ b_bus with f2aA := .no, f2aB := .no, f2aC := .no, f2a2 := .no } : Bussgeld)
def case_bus_committee_member_without_breach : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-committee-member-without-breach" "Das Ausschussmitglied erfüllt alle Pflichten." (in_bus_committee_member_without_breach.findings) in_bus_committee_member_without_breach.atTime.tick?
def in_bus_savings_bank_committee_member_in_good_standing : Bussgeld := ({ b_bus with savingsBank := true, f2a2 := .no } : Bussgeld)
def case_bus_savings_bank_committee_member_in_good_standing : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-savings-bank-committee-member-in-good-standing" "Das Ausschussmitglied der Sparkasse überwacht ordnungsgemäß." (in_bus_savings_bank_committee_member_in_good_standing.findings) in_bus_savings_bank_committee_member_in_good_standing.atTime.tick?
def in_bus_not_a_committee_member : Bussgeld := ({ b_bus with committee := .no } : Bussgeld)
def case_bus_not_a_committee_member : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-not-a-committee-member" "Der Täter gehört dem Prüfungsausschuss nicht an." (in_bus_not_a_committee_member.findings) in_bus_not_a_committee_member.atTime.tick?
def in_bus_other_version : Bussgeld := ({ b_bus with pinnedVersionApplies := .no } : Bussgeld)
def case_bus_other_version : PackageCase := mkCase "Geprüft sind die Ordnungswidrigkeiten nach § 340n Absätze 1 bis 2a; Täterstellung, Art des Instituts und Schuldform sind Eingaben, die Zuwiderhandlung gegen die genannten Vorschriften ist Beleg." "bus-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_bus_other_version.findings) in_bus_other_version.atTime.tick?

def in_geld_full : Geldbusse := b_geld
def case_geld_full : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-full" "Ein kapitalmarktorientiertes Kreditinstitut; Geldbuße 1,5 Millionen Euro bei Vorteil von 1 Million Euro; Bundesanstalt zuständig." (in_geld_full.findings) in_geld_full.atTime.tick?
def in_geld_ordinary_institution_50000 : Geldbusse := ({ b_geld with capMarket := .no, fineEuro := 50000 } : Geldbusse)
def case_geld_ordinary_institution_50000 : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-ordinary-institution-50000" "Ein nicht kapitalmarktorientiertes Kreditinstitut; Geldbuße genau 50 000 Euro." (in_geld_ordinary_institution_50000.findings) in_geld_ordinary_institution_50000.atTime.tick?
def in_geld_ordinary_institution_50001 : Geldbusse := ({ b_geld with capMarket := .no, fineEuro := 50001 } : Geldbusse)
def case_geld_ordinary_institution_50001 : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-ordinary-institution-50001" "Geldbuße 50 001 Euro bei einem nicht kapitalmarktorientierten Kreditinstitut." (in_geld_ordinary_institution_50001.findings) in_geld_ordinary_institution_50001.atTime.tick?
def in_geld_capital_market_institution_40000 : Geldbusse := ({ b_geld with fineEuro := 40000 } : Geldbusse)
def case_geld_capital_market_institution_40000 : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-capital-market-institution-40000" "Das kapitalmarktorientierte Kreditinstitut zahlt 40 000 Euro." (in_geld_capital_market_institution_40000.findings) in_geld_capital_market_institution_40000.atTime.tick?
def in_geld_certificate_public_interest_500000 : Geldbusse := ({ b_geld with tat := .abs2n1, fineEuro := 500000, authority := .apas } : Geldbusse)
def case_geld_certificate_public_interest_500000 : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-certificate-public-interest-500000" "Bestätigungsvermerk bei Unternehmen von öffentlichem Interesse; Geldbuße 500 000 Euro; Aufsichtsstelle zuständig." (in_geld_certificate_public_interest_500000.findings) in_geld_certificate_public_interest_500000.atTime.tick?
def in_geld_certificate_public_interest_500001 : Geldbusse := ({ b_geld with tat := .abs2n1, fineEuro := 500001, authority := .apas } : Geldbusse)
def case_geld_certificate_public_interest_500001 : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-certificate-public-interest-500001" "Geldbuße 500 001 Euro bei Absatz 2 Satz 1 Nummer 1." (in_geld_certificate_public_interest_500001.findings) in_geld_certificate_public_interest_500001.atTime.tick?
def in_geld_certificate_other_institution_50000 : Geldbusse := ({ b_geld with tat := .abs2n2, fineEuro := 50000, authority := .apas } : Geldbusse)
def case_geld_certificate_other_institution_50000 : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-certificate-other-institution-50000" "Bestätigungsvermerk bei anderem Institut; Geldbuße 50 000 Euro." (in_geld_certificate_other_institution_50000.findings) in_geld_certificate_other_institution_50000.atTime.tick?
def in_geld_certificate_other_institution_50001 : Geldbusse := ({ b_geld with tat := .abs2n2, fineEuro := 50001 } : Geldbusse)
def case_geld_certificate_other_institution_50001 : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-certificate-other-institution-50001" "Geldbuße 50 001 Euro bei Absatz 2 Satz 1 Nummer 2." (in_geld_certificate_other_institution_50001.findings) in_geld_certificate_other_institution_50001.atTime.tick?
def in_geld_certificate_regulation_breach_500000 : Geldbusse := ({ b_geld with tat := .abs2s2, fineEuro := 500000, authority := .apas } : Geldbusse)
def case_geld_certificate_regulation_breach_500000 : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-certificate-regulation-breach-500000" "Verstoß gegen die Verordnung (EU) Nr. 537/2014; Geldbuße 500 000 Euro." (in_geld_certificate_regulation_breach_500000.findings) in_geld_certificate_regulation_breach_500000.atTime.tick?
def in_geld_committee_member_500000 : Geldbusse := ({ b_geld with tat := .abs2a, fineEuro := 500000, authority := .bafin, forwarded := true } : Geldbusse)
def case_geld_committee_member_500000 : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-committee-member-500000" "Mitglied des Prüfungsausschusses; Geldbuße 500 000 Euro; Bundesanstalt zuständig; Entscheidung übermittelt." (in_geld_committee_member_500000.findings) in_geld_committee_member_500000.atTime.tick?
def in_geld_committee_member_decision_not_forwarded : Geldbusse := ({ b_geld with tat := .abs2a, authority := .bafin, forwarded := false } : Geldbusse)
def case_geld_committee_member_decision_not_forwarded : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-committee-member-decision-not-forwarded" "Die Bundesanstalt übermittelt die Entscheidung nicht." (in_geld_committee_member_decision_not_forwarded.findings) in_geld_committee_member_decision_not_forwarded.atTime.tick?
def in_geld_committee_member_wrong_authority : Geldbusse := ({ b_geld with tat := .abs2a, authority := .apas } : Geldbusse)
def case_geld_committee_member_wrong_authority : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-committee-member-wrong-authority" "Mitglied des Prüfungsausschusses; die Aufsichtsstelle führt das Verfahren." (in_geld_committee_member_wrong_authority.findings) in_geld_committee_member_wrong_authority.atTime.tick?
def in_geld_forwarding_outside_paragraph_2a : Geldbusse := ({ b_geld with tat := .abs1, forwarded := true } : Geldbusse)
def case_geld_forwarding_outside_paragraph_2a : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-forwarding-outside-paragraph-2a" "Eine Entscheidung nach Absatz 1 wird übermittelt." (in_geld_forwarding_outside_paragraph_2a.findings) in_geld_forwarding_outside_paragraph_2a.atTime.tick?
def in_geld_two_million_euro_without_advantage : Geldbusse := ({ b_geld with fineEuro := 2000000, advantageEuro := 0 } : Geldbusse)
def case_geld_two_million_euro_without_advantage : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-two-million-euro-without-advantage" "Geldbuße genau 2 Millionen Euro, kein Vorteil." (in_geld_two_million_euro_without_advantage.findings) in_geld_two_million_euro_without_advantage.atTime.tick?
def in_geld_above_two_million_without_advantage : Geldbusse := ({ b_geld with fineEuro := 2000001, advantageEuro := 0 } : Geldbusse)
def case_geld_above_two_million_without_advantage : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-above-two-million-without-advantage" "Geldbuße 2 000 001 Euro, kein Vorteil." (in_geld_above_two_million_without_advantage.findings) in_geld_above_two_million_without_advantage.atTime.tick?
def in_geld_above_two_million_with_advantage : Geldbusse := ({ b_geld with fineEuro := 2000001, advantageEuro := 2000000 } : Geldbusse)
def case_geld_above_two_million_with_advantage : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-above-two-million-with-advantage" "Geldbuße 2 000 001 Euro bei einem Vorteil von 2 Millionen Euro." (in_geld_above_two_million_with_advantage.findings) in_geld_above_two_million_with_advantage.atTime.tick?
def in_geld_capital_market_unknown : Geldbusse := ({ b_geld with capMarket := .unknown } : Geldbusse)
def case_geld_capital_market_unknown : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-capital-market-unknown" "Ob das Kreditinstitut kapitalmarktorientiert ist, ist nicht festgestellt." (in_geld_capital_market_unknown.findings) in_geld_capital_market_unknown.atTime.tick?
def in_geld_association_fine_10_million : Geldbusse := ({ b_geld with verbandsgeldbusse := true, fineEuro := 10000000, advantageEuro := 0, turnoverEuro := 0 } : Geldbusse)
def case_geld_association_fine_10_million : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-association-fine-10-million" "Verbandsgeldbuße genau 10 Millionen Euro." (in_geld_association_fine_10_million.findings) in_geld_association_fine_10_million.atTime.tick?
def in_geld_association_fine_above_10_million : Geldbusse := ({ b_geld with verbandsgeldbusse := true, fineEuro := 10000001, advantageEuro := 0, turnoverEuro := 0 } : Geldbusse)
def case_geld_association_fine_above_10_million : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-association-fine-above-10-million" "Verbandsgeldbuße 10 000 001 Euro, ohne Umsatz und Vorteil." (in_geld_association_fine_above_10_million.findings) in_geld_association_fine_above_10_million.atTime.tick?
def in_geld_association_fine_five_percent : Geldbusse := ({ b_geld with verbandsgeldbusse := true, fineEuro := 15000000, advantageEuro := 0, turnoverEuro := 300000000 } : Geldbusse)
def case_geld_association_fine_five_percent : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-association-fine-five-percent" "Verbandsgeldbuße genau 5 Prozent von 300 Millionen Euro Umsatz." (in_geld_association_fine_five_percent.findings) in_geld_association_fine_five_percent.atTime.tick?
def in_geld_association_fine_above_five_percent : Geldbusse := ({ b_geld with verbandsgeldbusse := true, fineEuro := 15000001, advantageEuro := 0, turnoverEuro := 300000000 } : Geldbusse)
def case_geld_association_fine_above_five_percent : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-association-fine-above-five-percent" "Verbandsgeldbuße 15 000 001 Euro bei 300 Millionen Euro Umsatz." (in_geld_association_fine_above_five_percent.findings) in_geld_association_fine_above_five_percent.atTime.tick?
def in_geld_association_fine_twice_the_advantage : Geldbusse := ({ b_geld with verbandsgeldbusse := true, fineEuro := 20000000, advantageEuro := 10000000, turnoverEuro := 100000000 } : Geldbusse)
def case_geld_association_fine_twice_the_advantage : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-association-fine-twice-the-advantage" "Verbandsgeldbuße 20 Millionen Euro bei einem Vorteil von 10 Millionen Euro." (in_geld_association_fine_twice_the_advantage.findings) in_geld_association_fine_twice_the_advantage.atTime.tick?
def in_geld_association_fine_for_the_certificate : Geldbusse := ({ b_geld with tat := .abs2n1, verbandsgeldbusse := true, owig30Applied := true, fineEuro := 500000 } : Geldbusse)
def case_geld_association_fine_for_the_certificate : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-association-fine-for-the-certificate" "Verbandsgeldbuße im Fall des Bestätigungsvermerks mit angewandtem § 30 Absatz 2 Satz 3." (in_geld_association_fine_for_the_certificate.findings) in_geld_association_fine_for_the_certificate.atTime.tick?
def in_geld_association_fine_without_section_30_3 : Geldbusse := ({ b_geld with tat := .abs2s2, verbandsgeldbusse := true, owig30Applied := false } : Geldbusse)
def case_geld_association_fine_without_section_30_3 : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-association-fine-without-section-30-3" "§ 30 Absatz 2 Satz 3 ist nicht angewandt." (in_geld_association_fine_without_section_30_3.findings) in_geld_association_fine_without_section_30_3.atTime.tick?
def in_geld_association_fine_for_another_institution : Geldbusse := ({ b_geld with tat := .abs2n2, verbandsgeldbusse := true, owig30Applied := true } : Geldbusse)
def case_geld_association_fine_for_another_institution : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-association-fine-for-another-institution" "Verbandsgeldbuße im Fall des Absatzes 2 Satz 1 Nummer 2." (in_geld_association_fine_for_another_institution.findings) in_geld_association_fine_for_another_institution.atTime.tick?
def in_geld_turnover_of_an_eu_institution : Geldbusse := b_geld
def case_geld_turnover_of_an_eu_institution : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-turnover-of-an-eu-institution" "Der Jahresabschluss folgt der Richtlinie 86/635/EWG; maßgeblich sind die Posten." (in_geld_turnover_of_an_eu_institution.findings) in_geld_turnover_of_an_eu_institution.atTime.tick?
def in_geld_turnover_national_rules : Geldbusse := ({ b_geld with directive86635 := false, basis := .umsatzerloese } : Geldbusse)
def case_geld_turnover_national_rules : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-turnover-national-rules" "Der Jahresabschluss folgt nicht der Richtlinie; maßgeblich sind die nationalen Grundsätze." (in_geld_turnover_national_rules.findings) in_geld_turnover_national_rules.atTime.tick?
def in_geld_turnover_of_the_group : Geldbusse := ({ b_geld with groupRelation := true, basis := .konzernGroessterKreis } : Geldbusse)
def case_geld_turnover_of_the_group : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-turnover-of-the-group" "Das Kreditinstitut ist Tochterunternehmen; maßgeblich ist der Konzerngesamtbetrag." (in_geld_turnover_of_the_group.findings) in_geld_turnover_of_the_group.atTime.tick?
def in_geld_turnover_of_a_subsidiary_taken_alone : Geldbusse := ({ b_geld with groupRelation := true, basis := .posten86635 } : Geldbusse)
def case_geld_turnover_of_a_subsidiary_taken_alone : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-turnover-of-a-subsidiary-taken-alone" "Das Kreditinstitut ist Tochterunternehmen, es wird aber der eigene Betrag angesetzt." (in_geld_turnover_of_a_subsidiary_taken_alone.findings) in_geld_turnover_of_a_subsidiary_taken_alone.atTime.tick?
def in_geld_turnover_of_the_preceding_year : Geldbusse := ({ b_geld with currentAvailable := false, basis := .vorjahr } : Geldbusse)
def case_geld_turnover_of_the_preceding_year : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-turnover-of-the-preceding-year" "Der Abschluss des Geschäftsjahrs fehlt; der des Vorjahrs liegt vor." (in_geld_turnover_of_the_preceding_year.findings) in_geld_turnover_of_the_preceding_year.atTime.tick?
def in_geld_current_year_used_although_unavailable : Geldbusse := ({ b_geld with currentAvailable := false } : Geldbusse)
def case_geld_current_year_used_although_unavailable : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-current-year-used-although-unavailable" "Der Abschluss fehlt, es wird dennoch der des laufenden Jahres angesetzt." (in_geld_current_year_used_although_unavailable.findings) in_geld_current_year_used_although_unavailable.atTime.tick?
def in_geld_turnover_estimated : Geldbusse := ({ b_geld with currentAvailable := false, priorAvailable := false, basis := .geschaetzt } : Geldbusse)
def case_geld_turnover_estimated : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-turnover-estimated" "Weder Geschäftsjahr noch Vorjahr liegen vor; der Umsatz wird geschätzt." (in_geld_turnover_estimated.findings) in_geld_turnover_estimated.atTime.tick?
def in_geld_estimated_although_prior_year_available : Geldbusse := ({ b_geld with currentAvailable := false, priorAvailable := true, basis := .geschaetzt } : Geldbusse)
def case_geld_estimated_although_prior_year_available : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-estimated-although-prior-year-available" "Der Umsatz wird geschätzt, obwohl der Vorjahresabschluss vorliegt." (in_geld_estimated_although_prior_year_available.findings) in_geld_estimated_although_prior_year_available.atTime.tick?
def in_geld_paragraph_1_wrong_authority : Geldbusse := ({ b_geld with authority := .apas } : Geldbusse)
def case_geld_paragraph_1_wrong_authority : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-paragraph-1-wrong-authority" "Das Verfahren wegen Absatz 1 führt die Aufsichtsstelle." (in_geld_paragraph_1_wrong_authority.findings) in_geld_paragraph_1_wrong_authority.atTime.tick?
def in_geld_other_version : Geldbusse := ({ b_geld with pinnedVersionApplies := .no } : Geldbusse)
def case_geld_other_version : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz, die zuständige Verwaltungsbehörde und die Übermittlung nach § 340n Absätze 3 bis 5; Beträge in Euro werden gerechnet." "geld-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_geld_other_version.findings) in_geld_other_version.atTime.tick?

def in_ord_credit_institution_manager : Ordnungsgeld := b_ord
def case_ord_credit_institution_manager : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 340o; Täterstellung und Art des Instituts sind Eingaben, die Nichtbefolgung der Offenlegung ist Beleg, Gesamtumsatz ist in Euro gerechnet." "ord-credit-institution-manager" "Der Geschäftsleiter eines Kreditinstituts legt nicht offen; das Bundesamt setzt Ordnungsgeld fest; Gesamtumsatz aus den Posten." (in_ord_credit_institution_manager.findings) in_ord_credit_institution_manager.atTime.tick?
def in_ord_branch_manager : Ordnungsgeld := ({ b_ord with taeter := .geschaeftsleiterZweig } : Ordnungsgeld)
def case_ord_branch_manager : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 340o; Täterstellung und Art des Instituts sind Eingaben, die Nichtbefolgung der Offenlegung ist Beleg, Gesamtumsatz ist in Euro gerechnet." "ord-branch-manager" "Der Geschäftsleiter einer Zweigniederlassung legt nicht offen." (in_ord_branch_manager.findings) in_ord_branch_manager.atTime.tick?
def in_ord_securities_institution_manager : Ordnungsgeld := ({ b_ord with taeter := .geschaeftsleiterWpig, unternehmen := .wertpapier } : Ordnungsgeld)
def case_ord_securities_institution_manager : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 340o; Täterstellung und Art des Instituts sind Eingaben, die Nichtbefolgung der Offenlegung ist Beleg, Gesamtumsatz ist in Euro gerechnet." "ord-securities-institution-manager" "Der Geschäftsleiter eines Wertpapierinstituts." (in_ord_securities_institution_manager.findings) in_ord_securities_institution_manager.atTime.tick?
def in_ord_payment_institution_manager : Ordnungsgeld := ({ b_ord with taeter := .geschaeftsleiterZag, unternehmen := .zahlung } : Ordnungsgeld)
def case_ord_payment_institution_manager : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 340o; Täterstellung und Art des Instituts sind Eingaben, die Nichtbefolgung der Offenlegung ist Beleg, Gesamtumsatz ist in Euro gerechnet." "ord-payment-institution-manager" "Der Geschäftsleiter eines Zahlungsinstituts." (in_ord_payment_institution_manager.findings) in_ord_payment_institution_manager.atTime.tick?
def in_ord_sole_trader_owner : Ordnungsgeld := ({ b_ord with taeter := .inhaber, unternehmen := .wertpapier, soleTrader := true } : Ordnungsgeld)
def case_ord_sole_trader_owner : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 340o; Täterstellung und Art des Instituts sind Eingaben, die Nichtbefolgung der Offenlegung ist Beleg, Gesamtumsatz ist in Euro gerechnet." "ord-sole-trader-owner" "Der Inhaber eines als Einzelkaufmann betriebenen Wertpapierinstituts." (in_ord_sole_trader_owner.findings) in_ord_sole_trader_owner.atTime.tick?
def in_ord_owner_who_is_not_a_sole_trader : Ordnungsgeld := ({ b_ord with taeter := .inhaber, unternehmen := .fdl, soleTrader := false } : Ordnungsgeld)
def case_ord_owner_who_is_not_a_sole_trader : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 340o; Täterstellung und Art des Instituts sind Eingaben, die Nichtbefolgung der Offenlegung ist Beleg, Gesamtumsatz ist in Euro gerechnet." "ord-owner-who-is-not-a-sole-trader" "Der Inhaber betreibt das Institut nicht als Einzelkaufmann." (in_ord_owner_who_is_not_a_sole_trader.findings) in_ord_owner_who_is_not_a_sole_trader.atTime.tick?
def in_ord_manager_of_the_wrong_institution : Ordnungsgeld := ({ b_ord with taeter := .geschaeftsleiterWpig, unternehmen := .kredit } : Ordnungsgeld)
def case_ord_manager_of_the_wrong_institution : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 340o; Täterstellung und Art des Instituts sind Eingaben, die Nichtbefolgung der Offenlegung ist Beleg, Gesamtumsatz ist in Euro gerechnet." "ord-manager-of-the-wrong-institution" "Der Geschäftsleiter nach dem Wertpapierinstitutsgesetz leitet ein Kreditinstitut." (in_ord_manager_of_the_wrong_institution.findings) in_ord_manager_of_the_wrong_institution.atTime.tick?
def in_ord_another_person : Ordnungsgeld := ({ b_ord with taeter := .sonstige } : Ordnungsgeld)
def case_ord_another_person : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 340o; Täterstellung und Art des Instituts sind Eingaben, die Nichtbefolgung der Offenlegung ist Beleg, Gesamtumsatz ist in Euro gerechnet." "ord-another-person" "Die Person gehört nicht zum Täterkreis." (in_ord_another_person.findings) in_ord_another_person.atTime.tick?
def in_ord_duty_followed : Ordnungsgeld := ({ b_ord with notFollowed1 := .no, notFollowed2 := .no } : Ordnungsgeld)
def case_ord_duty_followed : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 340o; Täterstellung und Art des Instituts sind Eingaben, die Nichtbefolgung der Offenlegung ist Beleg, Gesamtumsatz ist in Euro gerechnet." "ord-duty-followed" "Die Offenlegungspflicht wird befolgt." (in_ord_duty_followed.findings) in_ord_duty_followed.atTime.tick?
def in_ord_duty_compliance_unknown : Ordnungsgeld := ({ b_ord with notFollowed1 := .unknown } : Ordnungsgeld)
def case_ord_duty_compliance_unknown : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 340o; Täterstellung und Art des Instituts sind Eingaben, die Nichtbefolgung der Offenlegung ist Beleg, Gesamtumsatz ist in Euro gerechnet." "ord-duty-compliance-unknown" "Ob die Pflicht befolgt wird, ist nicht belegt." (in_ord_duty_compliance_unknown.findings) in_ord_duty_compliance_unknown.atTime.tick?
def in_ord_another_authority : Ordnungsgeld := ({ b_ord with bfj := false } : Ordnungsgeld)
def case_ord_another_authority : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 340o; Täterstellung und Art des Instituts sind Eingaben, die Nichtbefolgung der Offenlegung ist Beleg, Gesamtumsatz ist in Euro gerechnet." "ord-another-authority" "Ein anderes Amt führt das Verfahren." (in_ord_another_authority.findings) in_ord_another_authority.atTime.tick?
def in_ord_fine_not_yet_set : Ordnungsgeld := ({ b_ord with fineSet := false } : Ordnungsgeld)
def case_ord_fine_not_yet_set : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 340o; Täterstellung und Art des Instituts sind Eingaben, die Nichtbefolgung der Offenlegung ist Beleg, Gesamtumsatz ist in Euro gerechnet." "ord-fine-not-yet-set" "Ordnungsgeld ist noch nicht festgesetzt." (in_ord_fine_not_yet_set.findings) in_ord_fine_not_yet_set.atTime.tick?
def in_ord_turnover_from_the_revenue : Ordnungsgeld := ({ b_ord with directive86635 := .no, turnoverEuro := 700000 } : Ordnungsgeld)
def case_ord_turnover_from_the_revenue : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 340o; Täterstellung und Art des Instituts sind Eingaben, die Nichtbefolgung der Offenlegung ist Beleg, Gesamtumsatz ist in Euro gerechnet." "ord-turnover-from-the-revenue" "Der Jahresabschluss folgt nicht der Richtlinie; Gesamtumsatz ist der Betrag der Umsatzerlöse." (in_ord_turnover_from_the_revenue.findings) in_ord_turnover_from_the_revenue.atTime.tick?
def in_ord_turnover_neither_items_nor_revenue : Ordnungsgeld := ({ b_ord with turnoverEuro := 900000 } : Ordnungsgeld)
def case_ord_turnover_neither_items_nor_revenue : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 340o; Täterstellung und Art des Instituts sind Eingaben, die Nichtbefolgung der Offenlegung ist Beleg, Gesamtumsatz ist in Euro gerechnet." "ord-turnover-neither-items-nor-revenue" "Der angesetzte Gesamtumsatz stimmt mit keinem Betrag überein." (in_ord_turnover_neither_items_nor_revenue.findings) in_ord_turnover_neither_items_nor_revenue.atTime.tick?
def in_ord_turnover_from_the_items_differs_by_one_euro : Ordnungsgeld := ({ b_ord with turnoverEuro := 800001 } : Ordnungsgeld)
def case_ord_turnover_from_the_items_differs_by_one_euro : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 340o; Täterstellung und Art des Instituts sind Eingaben, die Nichtbefolgung der Offenlegung ist Beleg, Gesamtumsatz ist in Euro gerechnet." "ord-turnover-from-the-items-differs-by-one-euro" "Der angesetzte Umsatz weicht um einen Euro von den Posten ab." (in_ord_turnover_from_the_items_differs_by_one_euro.findings) in_ord_turnover_from_the_items_differs_by_one_euro.atTime.tick?
def in_ord_directive_status_unknown : Ordnungsgeld := ({ b_ord with directive86635 := .unknown } : Ordnungsgeld)
def case_ord_directive_status_unknown : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 340o; Täterstellung und Art des Instituts sind Eingaben, die Nichtbefolgung der Offenlegung ist Beleg, Gesamtumsatz ist in Euro gerechnet." "ord-directive-status-unknown" "Ob nach der Richtlinie aufgestellt wurde, ist nicht belegt." (in_ord_directive_status_unknown.findings) in_ord_directive_status_unknown.atTime.tick?
def in_ord_sections_335_not_applied : Ordnungsgeld := ({ b_ord with applied335 := false } : Ordnungsgeld)
def case_ord_sections_335_not_applied : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 340o; Täterstellung und Art des Instituts sind Eingaben, die Nichtbefolgung der Offenlegung ist Beleg, Gesamtumsatz ist in Euro gerechnet." "ord-sections-335-not-applied" "Die §§ 335 bis 335b werden nicht angewandt." (in_ord_sections_335_not_applied.findings) in_ord_sections_335_not_applied.atTime.tick?
def in_ord_other_version : Ordnungsgeld := ({ b_ord with pinnedVersionApplies := .no } : Ordnungsgeld)
def case_ord_other_version : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 340o; Täterstellung und Art des Instituts sind Eingaben, die Nichtbefolgung der Offenlegung ist Beleg, Gesamtumsatz ist in Euro gerechnet." "ord-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_ord_other_version.findings) in_ord_other_version.atTime.tick?

def cases : List PackageCase := [
  case_pru_commercial_bank,
  case_pru_cooperative_audited_by_its_association,
  case_pru_association_with_two_board_members_one_auditor,
  case_pru_association_with_two_board_members_no_auditor,
  case_pru_association_with_exactly_half_auditors,
  case_pru_association_with_three_of_five_auditors,
  case_pru_not_a_member_of_the_association,
  case_pru_cooperative_audited_by_an_auditor_not_the_association,
  case_pru_supervisory_body_without_independence,
  case_pru_supervisory_body_rule_applied_anyway,
  case_pru_extract_after_42_days_for_the_first_audit,
  case_pru_extract_after_43_days_for_the_first_audit,
  case_pru_extract_late_but_not_the_first_audit,
  case_pru_no_extract,
  case_pru_parent_cooperative_group_not_audited_by_the_association,
  case_pru_certificate_signed_by_a_non_auditor,
  case_pru_instructions_by_a_non_auditor,
  case_pru_too_few_auditors,
  case_pru_savings_bank_audited_by_the_audit_office,
  case_pru_savings_bank_audited_by_an_auditor,
  case_pru_audit_office_head_not_qualified,
  case_pru_audit_office_applies_article_5,
  case_pru_audit_office_not_independent_of_the_bodies,
  case_pru_state_law_differs,
  case_pru_audit_office_extract_after_43_days,
  case_pru_savings_bank_applies_article_16,
  case_pru_audit_office_applies_article_4,
  case_pru_staff_rules_not_applied,
  case_pru_small_institution_claims_an_exemption,
  case_pru_not_audited,
  case_pru_section_319_1_sentence_2_applied,
  case_pru_audit_in_the_fifth_month,
  case_pru_audit_in_the_sixth_month,
  case_pru_audit_month_not_set,
  case_pru_adoption_before_the_audit,
  case_pru_adoption_with_delay,
  case_pru_adoption_promptness_unknown,
  case_pru_german_rules_applied_where_the_eu_regulation_applies,
  case_pru_german_rules_applied_where_the_eu_regulation_does_not_apply,
  case_pru_not_of_public_interest,
  case_pru_section_324_not_applied,
  case_pru_board_with_qualified_members,
  case_pru_cooperatives_act_not_observed,
  case_pru_section_324_3_applied_to_a_cooperative,
  case_pru_public_law_institution,
  case_pru_not_a_credit_institution,
  case_pru_credit_institution_status_unknown,
  case_pru_other_version,
  case_off_domestic_bank,
  case_off_not_disclosed_in_german,
  case_off_not_disclosed_under_section_325,
  case_off_section_329_not_applied,
  case_off_foreign_branch_not_disclosed_abroad,
  case_off_foreign_disclosure_not_under_local_law,
  case_off_no_branch_in_another_state,
  case_off_branch_in_another_state_unknown,
  case_off_the_institution_is_itself_a_branch,
  case_off_third_country_branch,
  case_off_eea_branch,
  case_off_branch_of_a_domestic_company,
  case_off_third_country_branch_without_certificate,
  case_off_third_country_branch_not_listed,
  case_off_third_country_branch_listing_unknown,
  case_off_debt_securities_of_100000_euro,
  case_off_debt_securities_of_99999_euro,
  case_off_debt_securities_of_50000_euro_issued_in_2010,
  case_off_debt_securities_of_50000_euro_issued_on_31_december_2010,
  case_off_other_securities_besides_debt,
  case_off_third_country_branch_with_unequal_accounts,
  case_off_documents_not_transmitted_in_german,
  case_off_certified_copy_with_translation,
  case_off_certified_copy_without_translation,
  case_off_auditor_certified_copy,
  case_off_auditor_copy_although_a_register_exists,
  case_off_auditor_copy_without_declaration,
  case_off_german_is_the_official_language,
  case_off_german_version,
  case_off_cooperative_without_section_339,
  case_off_cooperative_with_section_339,
  case_off_not_a_cooperative,
  case_off_no_election_under_section_325_2a,
  case_off_capital_company_in_the_election,
  case_off_first_subsection_not_applied,
  case_off_section_285_8_b_applied,
  case_off_personnel_expenses_not_stated,
  case_off_personnel_expenses_in_the_income_statement,
  case_off_krefv_not_applied,
  case_off_section_340a_4_not_applied,
  case_off_other_titles_applied,
  case_off_not_a_credit_institution,
  case_off_credit_institution_status_unknown,
  case_off_other_version,
  case_str_credit_institution_other_legal_form,
  case_str_capital_company_bank,
  case_str_securities_institution_manager,
  case_str_payment_institution_manager,
  case_str_sole_trader_financial_services_institution,
  case_str_owner_who_is_not_a_sole_trader,
  case_str_branch_manager,
  case_str_breach_not_established,
  case_str_offence_section_332,
  case_str_offence_section_333_without_notification,
  case_str_another_offence,
  case_str_another_undertaking,
  case_str_criminal_provisions_not_applied,
  case_str_committee_member,
  case_str_committee_member_advantage_only,
  case_str_committee_member_repetition_only,
  case_str_committee_member_neither,
  case_str_committee_sentence_of_12_months,
  case_str_committee_sentence_of_13_months,
  case_str_committee_member_negligent,
  case_str_committee_act_unknown,
  case_str_not_a_committee_member,
  case_str_committee_of_another_undertaking,
  case_str_other_version,
  case_bus_full,
  case_bus_other_institution_and_savings_bank,
  case_bus_supervisory_board_member,
  case_bus_supervisory_board_member_of_another_undertaking,
  case_bus_manager_of_a_securities_institution,
  case_bus_manager_of_the_wrong_institution,
  case_bus_manager_of_a_payment_institution,
  case_bus_branch_manager,
  case_bus_sole_trader_owner,
  case_bus_owner_who_is_not_a_sole_trader,
  case_bus_another_person,
  case_bus_negligent_conduct,
  case_bus_no_culpability,
  case_bus_only_the_form_breach_is_established,
  case_bus_regulation_without_reference,
  case_bus_determinations_not_omitted,
  case_bus_no_breach_of_section_289f,
  case_bus_auditor_not_excluded,
  case_bus_certificate_not_issued,
  case_bus_accounts_not_statutorily_audited,
  case_bus_other_kind_of_accounts,
  case_bus_another_undertaking_as_institution,
  case_bus_group_accounts_certificate,
  case_bus_public_interest_unknown,
  case_bus_regulation_breach_only,
  case_bus_article_5_breach_only,
  case_bus_no_regulation_breach,
  case_bus_committee_member_only_defective_recommendation,
  case_bus_committee_member_only_defective_proposal,
  case_bus_committee_member_without_breach,
  case_bus_savings_bank_committee_member_in_good_standing,
  case_bus_not_a_committee_member,
  case_bus_other_version,
  case_geld_full,
  case_geld_ordinary_institution_50000,
  case_geld_ordinary_institution_50001,
  case_geld_capital_market_institution_40000,
  case_geld_certificate_public_interest_500000,
  case_geld_certificate_public_interest_500001,
  case_geld_certificate_other_institution_50000,
  case_geld_certificate_other_institution_50001,
  case_geld_certificate_regulation_breach_500000,
  case_geld_committee_member_500000,
  case_geld_committee_member_decision_not_forwarded,
  case_geld_committee_member_wrong_authority,
  case_geld_forwarding_outside_paragraph_2a,
  case_geld_two_million_euro_without_advantage,
  case_geld_above_two_million_without_advantage,
  case_geld_above_two_million_with_advantage,
  case_geld_capital_market_unknown,
  case_geld_association_fine_10_million,
  case_geld_association_fine_above_10_million,
  case_geld_association_fine_five_percent,
  case_geld_association_fine_above_five_percent,
  case_geld_association_fine_twice_the_advantage,
  case_geld_association_fine_for_the_certificate,
  case_geld_association_fine_without_section_30_3,
  case_geld_association_fine_for_another_institution,
  case_geld_turnover_of_an_eu_institution,
  case_geld_turnover_national_rules,
  case_geld_turnover_of_the_group,
  case_geld_turnover_of_a_subsidiary_taken_alone,
  case_geld_turnover_of_the_preceding_year,
  case_geld_current_year_used_although_unavailable,
  case_geld_turnover_estimated,
  case_geld_estimated_although_prior_year_available,
  case_geld_paragraph_1_wrong_authority,
  case_geld_other_version,
  case_ord_credit_institution_manager,
  case_ord_branch_manager,
  case_ord_securities_institution_manager,
  case_ord_payment_institution_manager,
  case_ord_sole_trader_owner,
  case_ord_owner_who_is_not_a_sole_trader,
  case_ord_manager_of_the_wrong_institution,
  case_ord_another_person,
  case_ord_duty_followed,
  case_ord_duty_compliance_unknown,
  case_ord_another_authority,
  case_ord_fine_not_yet_set,
  case_ord_turnover_from_the_revenue,
  case_ord_turnover_neither_items_nor_revenue,
  case_ord_turnover_from_the_items_differs_by_one_euro,
  case_ord_directive_status_unknown,
  case_ord_sections_335_not_applied,
  case_ord_other_version]

/-! #### Nachweise -/

theorem audit_duties_follow_legal_form_deadlines_and_independence :
    (in_pru_commercial_bank.rule_340k_1_1a.established &&
    in_pru_commercial_bank.rule_340k_1_1b.established &&
    in_pru_commercial_bank.rule_340k_1_2.established &&
    in_pru_commercial_bank.rule_340k_1_3.established &&
    in_pru_commercial_bank.rule_340k_1_4.established &&
    in_pru_commercial_bank.rule_340k_5_1.established &&
    !(in_pru_commercial_bank.rule_340k_2_1.established) &&
    !(in_pru_commercial_bank.rule_340k_2_3a.established) &&
    !(in_pru_commercial_bank.rule_340k_3_1.established) &&
    !(in_pru_commercial_bank.rule_340k_4_1.established) &&
    !(in_pru_commercial_bank.rule_340k_5_2.established) &&
    !(in_pru_commercial_bank.rule_340k_5_3.established) &&
    !(in_pru_commercial_bank.rule_340k_5_4.established) &&
    in_pru_cooperative_audited_by_its_association.rule_340k_2_1.established &&
    in_pru_cooperative_audited_by_its_association.rule_340k_2_3a.established &&
    in_pru_cooperative_audited_by_its_association.rule_340k_2_3b.established &&
    in_pru_cooperative_audited_by_its_association.rule_340k_2_4.established &&
    in_pru_cooperative_audited_by_its_association.rule_340k_2_5.established &&
    in_pru_cooperative_audited_by_its_association.rule_340k_2a_1.established &&
    in_pru_cooperative_audited_by_its_association.rule_340k_2a_2.established &&
    in_pru_cooperative_audited_by_its_association.rule_340k_2a_3.established &&
    in_pru_cooperative_audited_by_its_association.rule_340k_2a_4.established &&
    in_pru_cooperative_audited_by_its_association.rule_340k_2a_5.established &&
    in_pru_cooperative_audited_by_its_association.rule_340k_5_3.established &&
    in_pru_cooperative_audited_by_its_association.rule_340k_5_4.established &&
    !(in_pru_cooperative_audited_by_its_association.rule_340k_2_2.established) &&
    !(in_pru_cooperative_audited_by_its_association.rule_340k_3_1.established) &&
    !(in_pru_cooperative_audited_by_its_association.rule_340k_3_2a.established) &&
    !(in_pru_cooperative_audited_by_its_association.rule_340k_4_1.established) &&
    !(in_pru_cooperative_audited_by_its_association.rule_340k_5_2.established) &&
    in_pru_association_with_two_board_members_one_auditor.rule_340k_2_1.established &&
    in_pru_association_with_two_board_members_one_auditor.rule_340k_2_2.established &&
    !(in_pru_association_with_two_board_members_no_auditor.rule_340k_2_1.established) &&
    !(in_pru_association_with_two_board_members_no_auditor.rule_340k_2_2.established) &&
    !(in_pru_association_with_exactly_half_auditors.rule_340k_2_1.established) &&
    !(in_pru_association_with_exactly_half_auditors.rule_340k_2_2.established) &&
    in_pru_association_with_three_of_five_auditors.rule_340k_2_1.established &&
    !(in_pru_not_a_member_of_the_association.rule_340k_2_1.established) &&
    !(in_pru_not_a_member_of_the_association.rule_340k_2_5.established) &&
    in_pru_cooperative_audited_by_an_auditor_not_the_association.rule_340k_5_3.established &&
    in_pru_cooperative_audited_by_an_auditor_not_the_association.rule_340k_1_1a.established &&
    !(in_pru_cooperative_audited_by_an_auditor_not_the_association.rule_340k_2_1.established) &&
    !(in_pru_cooperative_audited_by_an_auditor_not_the_association.rule_340k_2_3a.established) &&
    !(in_pru_cooperative_audited_by_an_auditor_not_the_association.rule_340k_2_4.established) &&
    !(in_pru_cooperative_audited_by_an_auditor_not_the_association.rule_340k_2a_1.established) &&
    in_pru_supervisory_body_without_independence.rule_340k_2_3a.established &&
    !(in_pru_supervisory_body_without_independence.rule_340k_2_3b.established) &&
    !(in_pru_supervisory_body_rule_applied_anyway.rule_340k_2_3b.established) &&
    in_pru_extract_after_42_days_for_the_first_audit.rule_340k_2_4.established &&
    !(in_pru_extract_after_43_days_for_the_first_audit.rule_340k_2_4.established) &&
    in_pru_extract_late_but_not_the_first_audit.rule_340k_2_4.established &&
    !(in_pru_no_extract.rule_340k_2_4.established) &&
    in_pru_parent_cooperative_group_not_audited_by_the_association.rule_340k_2_1.established &&
    !(in_pru_parent_cooperative_group_not_audited_by_the_association.rule_340k_2_5.established) &&
    in_pru_certificate_signed_by_a_non_auditor.rule_340k_2a_2.established &&
    !(in_pru_certificate_signed_by_a_non_auditor.rule_340k_2a_1.established) &&
    !(in_pru_instructions_by_a_non_auditor.rule_340k_2a_4.established) &&
    !(in_pru_too_few_auditors.rule_340k_2a_5.established) &&
    !(in_pru_too_few_auditors.rule_340k_2a_2.established) &&
    !(in_pru_too_few_auditors.rule_340k_2a_3.established)) = true := by
  decide +kernel

theorem audit_duties_follow_legal_form_deadlines_and_independence_part_2 :
    (in_pru_savings_bank_audited_by_the_audit_office.rule_340k_3_1.established &&
    in_pru_savings_bank_audited_by_the_audit_office.rule_340k_3_2a.established &&
    in_pru_savings_bank_audited_by_the_audit_office.rule_340k_3_2b.established &&
    in_pru_savings_bank_audited_by_the_audit_office.rule_340k_3_3.established &&
    in_pru_savings_bank_audited_by_the_audit_office.rule_340k_3_4.established &&
    in_pru_savings_bank_audited_by_the_audit_office.rule_340k_3_5.established &&
    in_pru_savings_bank_audited_by_the_audit_office.rule_340k_4_1.established &&
    in_pru_savings_bank_audited_by_the_audit_office.rule_340k_4_2.established &&
    in_pru_savings_bank_audited_by_the_audit_office.rule_340k_4_3.established &&
    in_pru_savings_bank_audited_by_the_audit_office.rule_340k_5_2.established &&
    in_pru_savings_bank_audited_by_the_audit_office.rule_340k_5_4.established &&
    !(in_pru_savings_bank_audited_by_the_audit_office.rule_340k_2_1.established) &&
    !(in_pru_savings_bank_audited_by_the_audit_office.rule_340k_5_3.established) &&
    in_pru_savings_bank_audited_by_an_auditor.rule_340k_4_1.established &&
    in_pru_savings_bank_audited_by_an_auditor.rule_340k_4_2.established &&
    !(in_pru_savings_bank_audited_by_an_auditor.rule_340k_3_1.established) &&
    !(in_pru_savings_bank_audited_by_an_auditor.rule_340k_3_2a.established) &&
    !(in_pru_savings_bank_audited_by_an_auditor.rule_340k_3_3.established) &&
    !(in_pru_savings_bank_audited_by_an_auditor.rule_340k_3_5.established) &&
    !(in_pru_savings_bank_audited_by_an_auditor.rule_340k_4_3.established) &&
    in_pru_audit_office_head_not_qualified.rule_340k_3_1.established &&
    !(in_pru_audit_office_head_not_qualified.rule_340k_3_2a.established) &&
    !(in_pru_audit_office_applies_article_5.rule_340k_3_3.established) &&
    !(in_pru_audit_office_not_independent_of_the_bodies.rule_340k_3_4.established) &&
    in_pru_state_law_differs.rule_340k_3_1.established &&
    !(in_pru_state_law_differs.rule_340k_3_5.established) &&
    !(in_pru_state_law_differs.rule_340k_5_2.established) &&
    !(in_pru_audit_office_extract_after_43_days.rule_340k_3_5.established) &&
    !(in_pru_savings_bank_applies_article_16.rule_340k_4_1.established) &&
    !(in_pru_audit_office_applies_article_4.rule_340k_4_3.established) &&
    !(in_pru_staff_rules_not_applied.rule_340k_3_2b.established) &&
    !(in_pru_staff_rules_not_applied.rule_340k_4_2.established) &&
    in_pru_small_institution_claims_an_exemption.rule_340k_1_1b.established &&
    !(in_pru_small_institution_claims_an_exemption.rule_340k_1_1a.established) &&
    !(in_pru_not_audited.rule_340k_1_1a.established) &&
    !(in_pru_not_audited.rule_340k_1_2.established) &&
    !(in_pru_not_audited.rule_340k_1_3.established) &&
    !(in_pru_not_audited.rule_340k_3_1.established) &&
    in_pru_section_319_1_sentence_2_applied.rule_340k_1_1a.established &&
    !(in_pru_section_319_1_sentence_2_applied.rule_340k_1_1b.established) &&
    in_pru_audit_in_the_fifth_month.rule_340k_1_2.established &&
    !(in_pru_audit_in_the_sixth_month.rule_340k_1_2.established) &&
    !(in_pru_audit_month_not_set.rule_340k_1_2.established) &&
    in_pru_adoption_before_the_audit.rule_340k_1_2.established &&
    !(in_pru_adoption_before_the_audit.rule_340k_1_3.established) &&
    !(in_pru_adoption_with_delay.rule_340k_1_3.established) &&
    !(in_pru_adoption_promptness_unknown.rule_340k_1_3.established) &&
    !(in_pru_german_rules_applied_where_the_eu_regulation_applies.rule_340k_1_4.established) &&
    in_pru_german_rules_applied_where_the_eu_regulation_does_not_apply.rule_340k_1_4.established &&
    !(in_pru_not_of_public_interest.rule_340k_1_4.established) &&
    !(in_pru_not_of_public_interest.rule_340k_5_1.established) &&
    !(in_pru_section_324_not_applied.rule_340k_5_1.established) &&
    !(in_pru_board_with_qualified_members.rule_340k_5_1.established) &&
    !(in_pru_cooperatives_act_not_observed.rule_340k_5_3.established) &&
    !(in_pru_section_324_3_applied_to_a_cooperative.rule_340k_5_4.established) &&
    in_pru_public_law_institution.rule_340k_5_2.established &&
    in_pru_public_law_institution.rule_340k_5_4.established &&
    !(in_pru_not_a_credit_institution.rule_340k_1_1a.established) &&
    !(in_pru_not_a_credit_institution.rule_340k_1_1b.established) &&
    !(in_pru_not_a_credit_institution.rule_340k_1_2.established)) = true := by
  decide +kernel

theorem audit_duties_follow_legal_form_deadlines_and_independence_part_3 :
    (!(in_pru_not_a_credit_institution.rule_340k_1_3.established) &&
    !(in_pru_not_a_credit_institution.rule_340k_1_4.established) &&
    !(in_pru_not_a_credit_institution.rule_340k_5_1.established) &&
    !(in_pru_credit_institution_status_unknown.rule_340k_1_1a.established) &&
    !(in_pru_credit_institution_status_unknown.rule_340k_1_1b.established) &&
    !(in_pru_credit_institution_status_unknown.rule_340k_1_2.established) &&
    !(in_pru_credit_institution_status_unknown.rule_340k_1_3.established) &&
    !(in_pru_credit_institution_status_unknown.rule_340k_1_4.established) &&
    !(in_pru_credit_institution_status_unknown.rule_340k_5_1.established) &&
    !(in_pru_credit_institution_status_unknown.rule_340k_5_4.established) &&
    !(in_pru_other_version.rule_340k_1_1a.established) &&
    !(in_pru_other_version.rule_340k_1_2.established)) = true := by
  decide +kernel

theorem disclosure_duties_follow_seat_language_and_exemptions :
    (in_off_domestic_bank.rule_340l_1_1a.established &&
    in_off_domestic_bank.rule_340l_1_1b.established &&
    in_off_domestic_bank.rule_340l_1_2.established &&
    in_off_domestic_bank.rule_340l_1_3.established &&
    in_off_domestic_bank.rule_340l_4_0.established &&
    in_off_domestic_bank.rule_340l_4_1.established &&
    in_off_domestic_bank.rule_340l_4_2.established &&
    in_off_domestic_bank.rule_340l_4_3.established &&
    in_off_domestic_bank.rule_340l_4_4.established &&
    in_off_domestic_bank.rule_340l_4_5.established &&
    !(in_off_domestic_bank.rule_340l_2_1a.established) &&
    !(in_off_domestic_bank.rule_340l_2_2.established) &&
    !(in_off_domestic_bank.rule_340l_2_4.established) &&
    !(in_off_domestic_bank.rule_340l_2_5.established) &&
    !(in_off_domestic_bank.rule_340l_3_1.established) &&
    in_off_not_disclosed_in_german.rule_340l_1_1b.established &&
    !(in_off_not_disclosed_in_german.rule_340l_1_1a.established) &&
    !(in_off_not_disclosed_under_section_325.rule_340l_1_1a.established) &&
    !(in_off_section_329_not_applied.rule_340l_1_1b.established) &&
    in_off_foreign_branch_not_disclosed_abroad.rule_340l_1_3.established &&
    !(in_off_foreign_branch_not_disclosed_abroad.rule_340l_1_2.established) &&
    in_off_foreign_disclosure_not_under_local_law.rule_340l_1_2.established &&
    !(in_off_foreign_disclosure_not_under_local_law.rule_340l_1_3.established) &&
    !(in_off_no_branch_in_another_state.rule_340l_1_2.established) &&
    !(in_off_no_branch_in_another_state.rule_340l_1_3.established) &&
    !(in_off_branch_in_another_state_unknown.rule_340l_1_2.established) &&
    !(in_off_branch_in_another_state_unknown.rule_340l_1_3.established) &&
    !(in_off_the_institution_is_itself_a_branch.rule_340l_1_2.established) &&
    !(in_off_the_institution_is_itself_a_branch.rule_340l_1_3.established) &&
    in_off_third_country_branch.rule_340l_2_1a.established &&
    in_off_third_country_branch.rule_340l_2_1b.established &&
    in_off_third_country_branch.rule_340l_2_2.established &&
    in_off_third_country_branch.rule_340l_2_4.established &&
    in_off_third_country_branch.rule_340l_2_5.established &&
    in_off_third_country_branch.rule_340l_2_6.established &&
    in_off_third_country_branch.rule_340l_2_6_1.established &&
    !(in_off_third_country_branch.rule_340l_2_3.established) &&
    !(in_off_third_country_branch.rule_340l_2_3_1.established) &&
    !(in_off_third_country_branch.rule_340l_2_3_2.established) &&
    !(in_off_third_country_branch.rule_340l_2_6_2.established) &&
    !(in_off_third_country_branch.rule_340l_2_6_3.established) &&
    !(in_off_third_country_branch.rule_340l_2_6_4.established) &&
    !(in_off_third_country_branch.rule_340l_1_2.established) &&
    in_off_eea_branch.rule_340l_2_1a.established &&
    in_off_eea_branch.rule_340l_2_1b.established &&
    !(in_off_eea_branch.rule_340l_2_2.established) &&
    !(in_off_eea_branch.rule_340l_2_4.established) &&
    !(in_off_branch_of_a_domestic_company.rule_340l_2_1a.established) &&
    !(in_off_branch_of_a_domestic_company.rule_340l_2_1b.established) &&
    !(in_off_branch_of_a_domestic_company.rule_340l_2_5.established) &&
    !(in_off_third_country_branch_without_certificate.rule_340l_2_2.established) &&
    !(in_off_third_country_branch_not_listed.rule_340l_2_2.established) &&
    !(in_off_third_country_branch_not_listed.rule_340l_2_3.established) &&
    !(in_off_third_country_branch_listing_unknown.rule_340l_2_2.established) &&
    in_off_debt_securities_of_100000_euro.rule_340l_2_3.established &&
    in_off_debt_securities_of_100000_euro.rule_340l_2_3_1.established &&
    !(in_off_debt_securities_of_100000_euro.rule_340l_2_2.established) &&
    !(in_off_debt_securities_of_100000_euro.rule_340l_2_3_2.established) &&
    !(in_off_debt_securities_of_99999_euro.rule_340l_2_3.established) &&
    !(in_off_debt_securities_of_99999_euro.rule_340l_2_3_1.established)) = true := by
  decide +kernel

theorem disclosure_duties_follow_seat_language_and_exemptions_part_2 :
    (!(in_off_debt_securities_of_99999_euro.rule_340l_2_3_2.established) &&
    !(in_off_debt_securities_of_99999_euro.rule_340l_2_2.established) &&
    in_off_debt_securities_of_50000_euro_issued_in_2010.rule_340l_2_3.established &&
    in_off_debt_securities_of_50000_euro_issued_in_2010.rule_340l_2_3_2.established &&
    !(in_off_debt_securities_of_50000_euro_issued_in_2010.rule_340l_2_3_1.established) &&
    !(in_off_debt_securities_of_50000_euro_issued_in_2010.rule_340l_2_2.established) &&
    !(in_off_debt_securities_of_50000_euro_issued_on_31_december_2010.rule_340l_2_3.established) &&
    !(in_off_debt_securities_of_50000_euro_issued_on_31_december_2010.rule_340l_2_3_2.established) &&
    !(in_off_debt_securities_of_50000_euro_issued_on_31_december_2010.rule_340l_2_2.established) &&
    in_off_other_securities_besides_debt.rule_340l_2_2.established &&
    !(in_off_other_securities_besides_debt.rule_340l_2_3.established) &&
    !(in_off_other_securities_besides_debt.rule_340l_2_3_1.established) &&
    !(in_off_third_country_branch_with_unequal_accounts.rule_340l_2_4.established) &&
    !(in_off_documents_not_transmitted_in_german.rule_340l_2_5.established) &&
    in_off_certified_copy_with_translation.rule_340l_2_6.established &&
    in_off_certified_copy_with_translation.rule_340l_2_6_2.established &&
    in_off_certified_copy_with_translation.rule_340l_2_6_4.established &&
    !(in_off_certified_copy_with_translation.rule_340l_2_6_1.established) &&
    !(in_off_certified_copy_with_translation.rule_340l_2_6_3.established) &&
    in_off_certified_copy_without_translation.rule_340l_2_6_2.established &&
    !(in_off_certified_copy_without_translation.rule_340l_2_6_4.established) &&
    in_off_auditor_certified_copy.rule_340l_2_6.established &&
    in_off_auditor_certified_copy.rule_340l_2_6_3.established &&
    !(in_off_auditor_certified_copy.rule_340l_2_6_2.established) &&
    !(in_off_auditor_certified_copy.rule_340l_2_6_4.established) &&
    !(in_off_auditor_copy_although_a_register_exists.rule_340l_2_6_3.established) &&
    !(in_off_auditor_copy_although_a_register_exists.rule_340l_2_6.established) &&
    !(in_off_auditor_copy_without_declaration.rule_340l_2_6_3.established) &&
    !(in_off_german_is_the_official_language.rule_340l_2_6.established) &&
    !(in_off_german_is_the_official_language.rule_340l_2_6_1.established) &&
    !(in_off_german_version.rule_340l_2_6_1.established) &&
    !(in_off_german_version.rule_340l_2_6_2.established) &&
    !(in_off_german_version.rule_340l_2_6_3.established) &&
    !(in_off_german_version.rule_340l_2_6.established) &&
    in_off_cooperative_without_section_339.rule_340l_3_1.established &&
    !(in_off_cooperative_with_section_339.rule_340l_3_1.established) &&
    !(in_off_not_a_cooperative.rule_340l_3_1.established) &&
    !(in_off_no_election_under_section_325_2a.rule_340l_4_0.established) &&
    !(in_off_no_election_under_section_325_2a.rule_340l_4_1.established) &&
    !(in_off_no_election_under_section_325_2a.rule_340l_4_2.established) &&
    !(in_off_no_election_under_section_325_2a.rule_340l_4_3.established) &&
    !(in_off_no_election_under_section_325_2a.rule_340l_4_4.established) &&
    !(in_off_no_election_under_section_325_2a.rule_340l_4_5.established) &&
    in_off_capital_company_in_the_election.rule_340l_4_1.established &&
    !(in_off_first_subsection_not_applied.rule_340l_4_1.established) &&
    !(in_off_first_subsection_not_applied.rule_340l_4_0.established) &&
    !(in_off_section_285_8_b_applied.rule_340l_4_2.established) &&
    !(in_off_section_285_8_b_applied.rule_340l_4_0.established) &&
    !(in_off_personnel_expenses_not_stated.rule_340l_4_2.established) &&
    !(in_off_personnel_expenses_not_stated.rule_340l_4_0.established) &&
    in_off_personnel_expenses_in_the_income_statement.rule_340l_4_2.established &&
    !(in_off_krefv_not_applied.rule_340l_4_3.established) &&
    !(in_off_krefv_not_applied.rule_340l_4_0.established) &&
    !(in_off_section_340a_4_not_applied.rule_340l_4_4.established) &&
    !(in_off_section_340a_4_not_applied.rule_340l_4_0.established) &&
    !(in_off_other_titles_applied.rule_340l_4_5.established) &&
    !(in_off_other_titles_applied.rule_340l_4_0.established) &&
    !(in_off_not_a_credit_institution.rule_340l_1_1a.established) &&
    !(in_off_not_a_credit_institution.rule_340l_1_2.established) &&
    !(in_off_not_a_credit_institution.rule_340l_2_1a.established)) = true := by
  decide +kernel

theorem disclosure_duties_follow_seat_language_and_exemptions_part_3 :
    (!(in_off_not_a_credit_institution.rule_340l_3_1.established) &&
    !(in_off_not_a_credit_institution.rule_340l_4_0.established) &&
    !(in_off_credit_institution_status_unknown.rule_340l_1_1a.established) &&
    !(in_off_credit_institution_status_unknown.rule_340l_1_1b.established) &&
    !(in_off_credit_institution_status_unknown.rule_340l_2_1a.established) &&
    !(in_off_other_version.rule_340l_1_1a.established) &&
    !(in_off_other_version.rule_340l_4_0.established)) = true := by
  decide +kernel

theorem criminal_provisions_extend_to_institutes_within_the_sentence_frame :
    (in_str_credit_institution_other_legal_form.rule_340m_1_1.established &&
    in_str_credit_institution_other_legal_form.rule_340m_1_2.established &&
    in_str_credit_institution_other_legal_form.rule_340m_1_2_1.established &&
    !(in_str_credit_institution_other_legal_form.rule_340m_1_2_1a.established) &&
    !(in_str_credit_institution_other_legal_form.rule_340m_1_2_2.established) &&
    !(in_str_credit_institution_other_legal_form.rule_340m_1_2_3.established) &&
    !(in_str_credit_institution_other_legal_form.rule_340m_1_2_4.established) &&
    !(in_str_credit_institution_other_legal_form.rule_340m_2_1.established) &&
    !(in_str_credit_institution_other_legal_form.rule_340m_3.established) &&
    !(in_str_capital_company_bank.rule_340m_1_1.established) &&
    !(in_str_capital_company_bank.rule_340m_1_2_1.established) &&
    !(in_str_capital_company_bank.rule_340m_1_2.established) &&
    in_str_securities_institution_manager.rule_340m_1_1.established &&
    in_str_securities_institution_manager.rule_340m_1_2.established &&
    in_str_securities_institution_manager.rule_340m_1_2_1a.established &&
    !(in_str_securities_institution_manager.rule_340m_1_2_1.established) &&
    in_str_payment_institution_manager.rule_340m_1_2.established &&
    in_str_payment_institution_manager.rule_340m_1_2_2.established &&
    !(in_str_payment_institution_manager.rule_340m_1_2_1a.established) &&
    in_str_sole_trader_financial_services_institution.rule_340m_1_2.established &&
    in_str_sole_trader_financial_services_institution.rule_340m_1_2_3.established &&
    !(in_str_sole_trader_financial_services_institution.rule_340m_1_2_1.established) &&
    !(in_str_owner_who_is_not_a_sole_trader.rule_340m_1_2_3.established) &&
    !(in_str_owner_who_is_not_a_sole_trader.rule_340m_1_2.established) &&
    in_str_branch_manager.rule_340m_1_2.established &&
    in_str_branch_manager.rule_340m_1_2_4.established &&
    !(in_str_branch_manager.rule_340m_1_2_1.established) &&
    in_str_breach_not_established.rule_340m_1_1.established &&
    !(in_str_breach_not_established.rule_340m_1_2.established) &&
    !(in_str_breach_not_established.rule_340m_1_2_1.established) &&
    !(in_str_breach_not_established.rule_340m_1_2_4.established) &&
    in_str_offence_section_332.rule_340m_1_1.established &&
    in_str_offence_section_332.rule_340m_3.established &&
    !(in_str_offence_section_332.rule_340m_1_2.established) &&
    in_str_offence_section_333_without_notification.rule_340m_1_1.established &&
    !(in_str_offence_section_333_without_notification.rule_340m_3.established) &&
    !(in_str_another_offence.rule_340m_1_1.established) &&
    !(in_str_another_offence.rule_340m_1_2.established) &&
    !(in_str_another_offence.rule_340m_3.established) &&
    !(in_str_another_undertaking.rule_340m_1_1.established) &&
    !(in_str_another_undertaking.rule_340m_2_1.established) &&
    !(in_str_criminal_provisions_not_applied.rule_340m_1_1.established) &&
    !(in_str_criminal_provisions_not_applied.rule_340m_1_2.established) &&
    in_str_committee_member.rule_340m_2_1.established &&
    in_str_committee_member.rule_340m_2_1_1.established &&
    in_str_committee_member.rule_340m_2_1_2.established &&
    in_str_committee_member.rule_340m_3.established &&
    !(in_str_committee_member.rule_340m_1_1.established) &&
    !(in_str_committee_member.rule_340m_1_2.established) &&
    in_str_committee_member_advantage_only.rule_340m_2_1.established &&
    in_str_committee_member_advantage_only.rule_340m_2_1_1.established &&
    !(in_str_committee_member_advantage_only.rule_340m_2_1_2.established) &&
    in_str_committee_member_repetition_only.rule_340m_2_1.established &&
    in_str_committee_member_repetition_only.rule_340m_2_1_2.established &&
    !(in_str_committee_member_repetition_only.rule_340m_2_1_1.established) &&
    !(in_str_committee_member_neither.rule_340m_2_1.established) &&
    !(in_str_committee_member_neither.rule_340m_2_1_1.established) &&
    !(in_str_committee_member_neither.rule_340m_2_1_2.established) &&
    !(in_str_committee_member_neither.rule_340m_3.established) &&
    in_str_committee_sentence_of_12_months.rule_340m_2_1.established) = true := by
  decide +kernel

theorem criminal_provisions_extend_to_institutes_within_the_sentence_frame_part_2 :
    (in_str_committee_sentence_of_13_months.rule_340m_2_1_1.established &&
    !(in_str_committee_sentence_of_13_months.rule_340m_2_1.established) &&
    !(in_str_committee_member_negligent.rule_340m_2_1.established) &&
    !(in_str_committee_member_negligent.rule_340m_2_1_1.established) &&
    !(in_str_committee_member_negligent.rule_340m_2_1_2.established) &&
    !(in_str_committee_act_unknown.rule_340m_2_1.established) &&
    !(in_str_committee_act_unknown.rule_340m_2_1_1.established) &&
    !(in_str_committee_act_unknown.rule_340m_2_1_2.established) &&
    !(in_str_committee_act_unknown.rule_340m_3.established) &&
    !(in_str_not_a_committee_member.rule_340m_2_1.established) &&
    !(in_str_not_a_committee_member.rule_340m_2_1_1.established) &&
    !(in_str_not_a_committee_member.rule_340m_2_1_2.established) &&
    !(in_str_committee_of_another_undertaking.rule_340m_2_1.established) &&
    !(in_str_committee_of_another_undertaking.rule_340m_3.established) &&
    !(in_str_other_version.rule_340m_1_1.established) &&
    !(in_str_other_version.rule_340m_2_1.established)) = true := by
  decide +kernel

theorem administrative_offences_need_intent_and_the_listed_violation :
    (in_bus_full.rule_340n_1_1.established &&
    in_bus_full.rule_340n_1_1_1.established &&
    in_bus_full.rule_340n_1_1_1_a.established &&
    in_bus_full.rule_340n_1_1_1_b.established &&
    in_bus_full.rule_340n_1_1_1_c.established &&
    in_bus_full.rule_340n_1_1_1_d.established &&
    in_bus_full.rule_340n_1_1_2.established &&
    in_bus_full.rule_340n_1_1_2_a.established &&
    in_bus_full.rule_340n_1_1_2_b.established &&
    in_bus_full.rule_340n_1_1_2_c.established &&
    in_bus_full.rule_340n_1_1_2_d.established &&
    in_bus_full.rule_340n_1_1_2_e.established &&
    in_bus_full.rule_340n_1_1_2_f.established &&
    in_bus_full.rule_340n_1_1_3.established &&
    in_bus_full.rule_340n_1_1_4.established &&
    in_bus_full.rule_340n_1_1_5.established &&
    in_bus_full.rule_340n_1_1_6.established &&
    in_bus_full.rule_340n_1_2.established &&
    in_bus_full.rule_340n_1_3.established &&
    in_bus_full.rule_340n_2_1.established &&
    in_bus_full.rule_340n_2_1_1.established &&
    in_bus_full.rule_340n_2_1_3.established &&
    in_bus_full.rule_340n_2_2.established &&
    in_bus_full.rule_340n_2_2_1.established &&
    in_bus_full.rule_340n_2_2_2.established &&
    in_bus_full.rule_340n_2a_1.established &&
    in_bus_full.rule_340n_2a_1_1.established &&
    in_bus_full.rule_340n_2a_1_1_a.established &&
    in_bus_full.rule_340n_2a_1_1_b.established &&
    in_bus_full.rule_340n_2a_1_1_c.established &&
    in_bus_full.rule_340n_2_3.established &&
    in_bus_full.rule_340n_2_4.established &&
    !(in_bus_full.rule_340n_2_1_2.established) &&
    !(in_bus_full.rule_340n_2a_1_2.established) &&
    in_bus_other_institution_and_savings_bank.rule_340n_2_1.established &&
    in_bus_other_institution_and_savings_bank.rule_340n_2_1_2.established &&
    in_bus_other_institution_and_savings_bank.rule_340n_2_1_3.established &&
    in_bus_other_institution_and_savings_bank.rule_340n_2a_1.established &&
    in_bus_other_institution_and_savings_bank.rule_340n_2a_1_2.established &&
    !(in_bus_other_institution_and_savings_bank.rule_340n_2_1_1.established) &&
    !(in_bus_other_institution_and_savings_bank.rule_340n_2_2.established) &&
    !(in_bus_other_institution_and_savings_bank.rule_340n_2_2_1.established) &&
    !(in_bus_other_institution_and_savings_bank.rule_340n_2_2_2.established) &&
    !(in_bus_other_institution_and_savings_bank.rule_340n_2a_1_1.established) &&
    !(in_bus_other_institution_and_savings_bank.rule_340n_2a_1_1_a.established) &&
    in_bus_supervisory_board_member.rule_340n_1_1.established &&
    in_bus_supervisory_board_member.rule_340n_1_1_1.established &&
    in_bus_supervisory_board_member.rule_340n_1_1_1_a.established &&
    !(in_bus_supervisory_board_member_of_another_undertaking.rule_340n_1_1.established) &&
    !(in_bus_supervisory_board_member_of_another_undertaking.rule_340n_1_1_1_a.established) &&
    !(in_bus_supervisory_board_member_of_another_undertaking.rule_340n_2_1.established) &&
    !(in_bus_supervisory_board_member_of_another_undertaking.rule_340n_2a_1.established) &&
    in_bus_manager_of_a_securities_institution.rule_340n_1_1.established &&
    !(in_bus_manager_of_the_wrong_institution.rule_340n_1_1.established) &&
    !(in_bus_manager_of_the_wrong_institution.rule_340n_1_1_1_a.established) &&
    in_bus_manager_of_a_payment_institution.rule_340n_1_1.established &&
    in_bus_branch_manager.rule_340n_1_1.established &&
    in_bus_sole_trader_owner.rule_340n_1_1.established &&
    !(in_bus_owner_who_is_not_a_sole_trader.rule_340n_1_1.established) &&
    !(in_bus_owner_who_is_not_a_sole_trader.rule_340n_1_1_1_a.established)) = true := by
  decide +kernel

theorem administrative_offences_need_intent_and_the_listed_violation_part_2 :
    (!(in_bus_another_person.rule_340n_1_1.established) &&
    !(in_bus_another_person.rule_340n_1_1_1_a.established) &&
    !(in_bus_another_person.rule_340n_1_2.established) &&
    !(in_bus_negligent_conduct.rule_340n_1_1.established) &&
    !(in_bus_negligent_conduct.rule_340n_1_1_1.established) &&
    !(in_bus_negligent_conduct.rule_340n_1_1_1_a.established) &&
    !(in_bus_negligent_conduct.rule_340n_1_1_1_b.established) &&
    !(in_bus_negligent_conduct.rule_340n_1_1_1_c.established) &&
    !(in_bus_negligent_conduct.rule_340n_1_1_1_d.established) &&
    !(in_bus_negligent_conduct.rule_340n_1_1_2.established) &&
    !(in_bus_negligent_conduct.rule_340n_1_1_2_a.established) &&
    !(in_bus_negligent_conduct.rule_340n_1_1_2_b.established) &&
    !(in_bus_negligent_conduct.rule_340n_1_1_2_c.established) &&
    !(in_bus_negligent_conduct.rule_340n_1_1_2_d.established) &&
    !(in_bus_negligent_conduct.rule_340n_1_1_2_e.established) &&
    !(in_bus_negligent_conduct.rule_340n_1_1_2_f.established) &&
    !(in_bus_negligent_conduct.rule_340n_1_1_3.established) &&
    !(in_bus_negligent_conduct.rule_340n_1_1_4.established) &&
    !(in_bus_negligent_conduct.rule_340n_1_1_5.established) &&
    !(in_bus_negligent_conduct.rule_340n_1_1_6.established) &&
    !(in_bus_negligent_conduct.rule_340n_1_2.established) &&
    !(in_bus_negligent_conduct.rule_340n_1_3.established) &&
    !(in_bus_negligent_conduct.rule_340n_2_1.established) &&
    !(in_bus_negligent_conduct.rule_340n_2_1_1.established) &&
    !(in_bus_negligent_conduct.rule_340n_2_1_3.established) &&
    !(in_bus_negligent_conduct.rule_340n_2_2.established) &&
    !(in_bus_negligent_conduct.rule_340n_2_2_1.established) &&
    !(in_bus_negligent_conduct.rule_340n_2_2_2.established) &&
    !(in_bus_negligent_conduct.rule_340n_2a_1.established) &&
    !(in_bus_negligent_conduct.rule_340n_2a_1_1.established) &&
    !(in_bus_negligent_conduct.rule_340n_2a_1_1_a.established) &&
    !(in_bus_negligent_conduct.rule_340n_2a_1_1_b.established) &&
    !(in_bus_negligent_conduct.rule_340n_2a_1_1_c.established) &&
    !(in_bus_no_culpability.rule_340n_1_1.established) &&
    !(in_bus_no_culpability.rule_340n_2_1.established) &&
    !(in_bus_no_culpability.rule_340n_2a_1.established) &&
    in_bus_only_the_form_breach_is_established.rule_340n_1_1.established &&
    in_bus_only_the_form_breach_is_established.rule_340n_1_1_1.established &&
    in_bus_only_the_form_breach_is_established.rule_340n_1_1_1_a.established &&
    !(in_bus_only_the_form_breach_is_established.rule_340n_1_1_1_b.established) &&
    !(in_bus_only_the_form_breach_is_established.rule_340n_1_1_1_c.established) &&
    !(in_bus_only_the_form_breach_is_established.rule_340n_1_1_1_d.established) &&
    !(in_bus_only_the_form_breach_is_established.rule_340n_1_1_2.established) &&
    !(in_bus_only_the_form_breach_is_established.rule_340n_1_1_2_a.established) &&
    !(in_bus_only_the_form_breach_is_established.rule_340n_1_1_3.established) &&
    !(in_bus_only_the_form_breach_is_established.rule_340n_1_1_4.established) &&
    !(in_bus_only_the_form_breach_is_established.rule_340n_1_1_5.established) &&
    !(in_bus_only_the_form_breach_is_established.rule_340n_1_1_6.established) &&
    !(in_bus_regulation_without_reference.rule_340n_1_1_6.established) &&
    !(in_bus_determinations_not_omitted.rule_340n_1_2.established) &&
    !(in_bus_determinations_not_omitted.rule_340n_1_3.established) &&
    !(in_bus_no_breach_of_section_289f.rule_340n_1_2.established) &&
    !(in_bus_no_breach_of_section_289f.rule_340n_1_3.established) &&
    in_bus_auditor_not_excluded.rule_340n_2_1.established &&
    !(in_bus_auditor_not_excluded.rule_340n_2_1_1.established) &&
    !(in_bus_auditor_not_excluded.rule_340n_2_1_3.established) &&
    !(in_bus_certificate_not_issued.rule_340n_2_1.established) &&
    !(in_bus_certificate_not_issued.rule_340n_2_1_1.established) &&
    !(in_bus_certificate_not_issued.rule_340n_2_2.established) &&
    !(in_bus_accounts_not_statutorily_audited.rule_340n_2_1.established)) = true := by
  decide +kernel

theorem administrative_offences_need_intent_and_the_listed_violation_part_3 :
    (!(in_bus_accounts_not_statutorily_audited.rule_340n_2_1_1.established) &&
    !(in_bus_accounts_not_statutorily_audited.rule_340n_2_3.established) &&
    !(in_bus_other_kind_of_accounts.rule_340n_2_1.established) &&
    !(in_bus_other_kind_of_accounts.rule_340n_2_3.established) &&
    !(in_bus_another_undertaking_as_institution.rule_340n_2_1.established) &&
    !(in_bus_another_undertaking_as_institution.rule_340n_2_4.established) &&
    !(in_bus_another_undertaking_as_institution.rule_340n_2a_1.established) &&
    in_bus_group_accounts_certificate.rule_340n_2_1.established &&
    in_bus_group_accounts_certificate.rule_340n_2_3.established &&
    in_bus_public_interest_unknown.rule_340n_2_1_3.established &&
    !(in_bus_public_interest_unknown.rule_340n_2_1_1.established) &&
    !(in_bus_public_interest_unknown.rule_340n_2_1_2.established) &&
    !(in_bus_public_interest_unknown.rule_340n_2_2.established) &&
    in_bus_regulation_breach_only.rule_340n_2_2.established &&
    in_bus_regulation_breach_only.rule_340n_2_2_2.established &&
    !(in_bus_regulation_breach_only.rule_340n_2_2_1.established) &&
    in_bus_article_5_breach_only.rule_340n_2_2.established &&
    in_bus_article_5_breach_only.rule_340n_2_2_1.established &&
    !(in_bus_article_5_breach_only.rule_340n_2_2_2.established) &&
    !(in_bus_no_regulation_breach.rule_340n_2_2.established) &&
    !(in_bus_no_regulation_breach.rule_340n_2_2_1.established) &&
    !(in_bus_no_regulation_breach.rule_340n_2_2_2.established) &&
    in_bus_committee_member_only_defective_recommendation.rule_340n_2a_1.established &&
    in_bus_committee_member_only_defective_recommendation.rule_340n_2a_1_1.established &&
    in_bus_committee_member_only_defective_recommendation.rule_340n_2a_1_1_b.established &&
    !(in_bus_committee_member_only_defective_recommendation.rule_340n_2a_1_1_a.established) &&
    !(in_bus_committee_member_only_defective_recommendation.rule_340n_2a_1_1_c.established) &&
    in_bus_committee_member_only_defective_proposal.rule_340n_2a_1_1_c.established &&
    !(in_bus_committee_member_only_defective_proposal.rule_340n_2a_1_1_a.established) &&
    !(in_bus_committee_member_only_defective_proposal.rule_340n_2a_1_1_b.established) &&
    !(in_bus_committee_member_without_breach.rule_340n_2a_1.established) &&
    !(in_bus_committee_member_without_breach.rule_340n_2a_1_1.established) &&
    !(in_bus_committee_member_without_breach.rule_340n_2a_1_1_a.established) &&
    !(in_bus_committee_member_without_breach.rule_340n_2a_1_1_b.established) &&
    !(in_bus_committee_member_without_breach.rule_340n_2a_1_1_c.established) &&
    !(in_bus_committee_member_without_breach.rule_340n_2a_1_2.established) &&
    !(in_bus_savings_bank_committee_member_in_good_standing.rule_340n_2a_1.established) &&
    !(in_bus_savings_bank_committee_member_in_good_standing.rule_340n_2a_1_2.established) &&
    !(in_bus_not_a_committee_member.rule_340n_2a_1.established) &&
    !(in_bus_not_a_committee_member.rule_340n_2a_1_1.established) &&
    !(in_bus_not_a_committee_member.rule_340n_2a_1_1_a.established) &&
    !(in_bus_other_version.rule_340n_1_1.established) &&
    !(in_bus_other_version.rule_340n_2_1.established) &&
    !(in_bus_other_version.rule_340n_2a_1.established)) = true := by
  decide +kernel

theorem fine_ceilings_follow_the_offence_authority_and_turnover_basis :
    (in_geld_full.rule_340n_3_2_1.established &&
    in_geld_full.rule_340n_3_2_2.established &&
    in_geld_full.rule_340n_3_2.established &&
    in_geld_full.rule_340n_3b_1_1.established &&
    in_geld_full.rule_340n_4_1.established &&
    !(in_geld_full.rule_340n_3_1_a.established) &&
    !(in_geld_full.rule_340n_3_1_b.established) &&
    !(in_geld_full.rule_340n_3a_2.established) &&
    !(in_geld_full.rule_340n_4_2.established) &&
    !(in_geld_full.rule_340n_3a_1.established) &&
    !(in_geld_full.rule_340n_3a_1_1.established) &&
    !(in_geld_full.rule_340n_3a_1_2.established) &&
    !(in_geld_full.rule_340n_3a_1_3.established) &&
    !(in_geld_full.rule_340n_3b_1_2.established) &&
    !(in_geld_full.rule_340n_3b_2.established) &&
    !(in_geld_full.rule_340n_3b_3_1.established) &&
    !(in_geld_full.rule_340n_3b_3_2.established) &&
    !(in_geld_full.rule_340n_5_1.established) &&
    in_geld_ordinary_institution_50000.rule_340n_3_1_b.established &&
    !(in_geld_ordinary_institution_50000.rule_340n_3_2.established) &&
    !(in_geld_ordinary_institution_50000.rule_340n_3_2_1.established) &&
    !(in_geld_ordinary_institution_50000.rule_340n_3_2_2.established) &&
    !(in_geld_ordinary_institution_50001.rule_340n_3_1_b.established) &&
    in_geld_capital_market_institution_40000.rule_340n_3_2_1.established &&
    in_geld_capital_market_institution_40000.rule_340n_3_2.established &&
    !(in_geld_capital_market_institution_40000.rule_340n_3_1_b.established) &&
    in_geld_certificate_public_interest_500000.rule_340n_3_1_a.established &&
    in_geld_certificate_public_interest_500000.rule_340n_4_2.established &&
    !(in_geld_certificate_public_interest_500000.rule_340n_3_1_b.established) &&
    !(in_geld_certificate_public_interest_500000.rule_340n_4_1.established) &&
    !(in_geld_certificate_public_interest_500000.rule_340n_3_2.established) &&
    in_geld_certificate_public_interest_500001.rule_340n_4_2.established &&
    !(in_geld_certificate_public_interest_500001.rule_340n_3_1_a.established) &&
    in_geld_certificate_other_institution_50000.rule_340n_3_1_b.established &&
    in_geld_certificate_other_institution_50000.rule_340n_4_2.established &&
    !(in_geld_certificate_other_institution_50000.rule_340n_3_1_a.established) &&
    !(in_geld_certificate_other_institution_50001.rule_340n_3_1_b.established) &&
    in_geld_certificate_regulation_breach_500000.rule_340n_3_1_a.established &&
    in_geld_certificate_regulation_breach_500000.rule_340n_4_2.established &&
    in_geld_committee_member_500000.rule_340n_3_1_a.established &&
    in_geld_committee_member_500000.rule_340n_4_1.established &&
    in_geld_committee_member_500000.rule_340n_5_1.established &&
    !(in_geld_committee_member_500000.rule_340n_4_2.established) &&
    in_geld_committee_member_decision_not_forwarded.rule_340n_4_1.established &&
    !(in_geld_committee_member_decision_not_forwarded.rule_340n_5_1.established) &&
    !(in_geld_committee_member_wrong_authority.rule_340n_4_1.established) &&
    !(in_geld_committee_member_wrong_authority.rule_340n_4_2.established) &&
    !(in_geld_committee_member_wrong_authority.rule_340n_5_1.established) &&
    !(in_geld_forwarding_outside_paragraph_2a.rule_340n_5_1.established) &&
    in_geld_two_million_euro_without_advantage.rule_340n_3_2.established &&
    in_geld_two_million_euro_without_advantage.rule_340n_3_2_1.established &&
    !(in_geld_two_million_euro_without_advantage.rule_340n_3_2_2.established) &&
    !(in_geld_above_two_million_without_advantage.rule_340n_3_2.established) &&
    !(in_geld_above_two_million_without_advantage.rule_340n_3_2_1.established) &&
    !(in_geld_above_two_million_without_advantage.rule_340n_3_2_2.established) &&
    in_geld_above_two_million_with_advantage.rule_340n_3_2.established &&
    in_geld_above_two_million_with_advantage.rule_340n_3_2_2.established &&
    !(in_geld_above_two_million_with_advantage.rule_340n_3_2_1.established) &&
    !(in_geld_capital_market_unknown.rule_340n_3_2.established) &&
    !(in_geld_capital_market_unknown.rule_340n_3_2_1.established)) = true := by
  decide +kernel

theorem fine_ceilings_follow_the_offence_authority_and_turnover_basis_part_2 :
    (!(in_geld_capital_market_unknown.rule_340n_3_1_b.established) &&
    in_geld_association_fine_10_million.rule_340n_3a_1.established &&
    in_geld_association_fine_10_million.rule_340n_3a_1_1.established &&
    !(in_geld_association_fine_10_million.rule_340n_3a_1_2.established) &&
    !(in_geld_association_fine_10_million.rule_340n_3a_1_3.established) &&
    !(in_geld_association_fine_10_million.rule_340n_3_2.established) &&
    !(in_geld_association_fine_above_10_million.rule_340n_3a_1.established) &&
    !(in_geld_association_fine_above_10_million.rule_340n_3a_1_1.established) &&
    !(in_geld_association_fine_above_10_million.rule_340n_3a_1_2.established) &&
    !(in_geld_association_fine_above_10_million.rule_340n_3a_1_3.established) &&
    in_geld_association_fine_five_percent.rule_340n_3a_1.established &&
    in_geld_association_fine_five_percent.rule_340n_3a_1_2.established &&
    !(in_geld_association_fine_five_percent.rule_340n_3a_1_1.established) &&
    !(in_geld_association_fine_above_five_percent.rule_340n_3a_1.established) &&
    !(in_geld_association_fine_above_five_percent.rule_340n_3a_1_2.established) &&
    in_geld_association_fine_twice_the_advantage.rule_340n_3a_1.established &&
    in_geld_association_fine_twice_the_advantage.rule_340n_3a_1_3.established &&
    !(in_geld_association_fine_twice_the_advantage.rule_340n_3a_1_1.established) &&
    !(in_geld_association_fine_twice_the_advantage.rule_340n_3a_1_2.established) &&
    in_geld_association_fine_for_the_certificate.rule_340n_3a_2.established &&
    !(in_geld_association_fine_for_the_certificate.rule_340n_3a_1.established) &&
    !(in_geld_association_fine_for_the_certificate.rule_340n_3_1_a.established) &&
    !(in_geld_association_fine_without_section_30_3.rule_340n_3a_2.established) &&
    !(in_geld_association_fine_for_another_institution.rule_340n_3a_2.established) &&
    in_geld_turnover_of_an_eu_institution.rule_340n_3b_1_1.established &&
    !(in_geld_turnover_of_an_eu_institution.rule_340n_3b_1_2.established) &&
    !(in_geld_turnover_of_an_eu_institution.rule_340n_3b_2.established) &&
    in_geld_turnover_national_rules.rule_340n_3b_1_2.established &&
    !(in_geld_turnover_national_rules.rule_340n_3b_1_1.established) &&
    in_geld_turnover_of_the_group.rule_340n_3b_2.established &&
    !(in_geld_turnover_of_the_group.rule_340n_3b_1_1.established) &&
    !(in_geld_turnover_of_a_subsidiary_taken_alone.rule_340n_3b_2.established) &&
    !(in_geld_turnover_of_a_subsidiary_taken_alone.rule_340n_3b_1_1.established) &&
    in_geld_turnover_of_the_preceding_year.rule_340n_3b_3_1.established &&
    !(in_geld_turnover_of_the_preceding_year.rule_340n_3b_3_2.established) &&
    !(in_geld_current_year_used_although_unavailable.rule_340n_3b_3_1.established) &&
    in_geld_turnover_estimated.rule_340n_3b_3_2.established &&
    !(in_geld_turnover_estimated.rule_340n_3b_3_1.established) &&
    !(in_geld_estimated_although_prior_year_available.rule_340n_3b_3_2.established) &&
    !(in_geld_paragraph_1_wrong_authority.rule_340n_4_1.established) &&
    !(in_geld_paragraph_1_wrong_authority.rule_340n_4_2.established) &&
    !(in_geld_other_version.rule_340n_3_2.established) &&
    !(in_geld_other_version.rule_340n_3b_1_1.established) &&
    !(in_geld_other_version.rule_340n_4_1.established)) = true := by
  decide +kernel

theorem regulatory_fine_procedure_needs_the_person_and_the_turnover_basis :
    (in_ord_credit_institution_manager.rule_340o_1_1.established &&
    in_ord_credit_institution_manager.rule_340o_1_3.established &&
    in_ord_credit_institution_manager.rule_340o_2_1.established &&
    in_ord_credit_institution_manager.rule_340o_2_1_1.established &&
    !(in_ord_credit_institution_manager.rule_340o_1_2.established) &&
    !(in_ord_credit_institution_manager.rule_340o_2_1_2.established) &&
    in_ord_branch_manager.rule_340o_1_2.established &&
    in_ord_branch_manager.rule_340o_1_3.established &&
    !(in_ord_branch_manager.rule_340o_1_1.established) &&
    in_ord_securities_institution_manager.rule_340o_1_1.established &&
    in_ord_securities_institution_manager.rule_340o_1_3.established &&
    in_ord_payment_institution_manager.rule_340o_1_1.established &&
    in_ord_sole_trader_owner.rule_340o_1_1.established &&
    !(in_ord_owner_who_is_not_a_sole_trader.rule_340o_1_1.established) &&
    !(in_ord_owner_who_is_not_a_sole_trader.rule_340o_1_3.established) &&
    !(in_ord_manager_of_the_wrong_institution.rule_340o_1_1.established) &&
    !(in_ord_manager_of_the_wrong_institution.rule_340o_1_3.established) &&
    !(in_ord_another_person.rule_340o_1_1.established) &&
    !(in_ord_another_person.rule_340o_1_2.established) &&
    !(in_ord_another_person.rule_340o_1_3.established) &&
    !(in_ord_duty_followed.rule_340o_1_1.established) &&
    !(in_ord_duty_followed.rule_340o_1_2.established) &&
    !(in_ord_duty_followed.rule_340o_1_3.established) &&
    !(in_ord_duty_compliance_unknown.rule_340o_1_1.established) &&
    !(in_ord_duty_compliance_unknown.rule_340o_1_3.established) &&
    in_ord_another_authority.rule_340o_1_1.established &&
    !(in_ord_another_authority.rule_340o_1_3.established) &&
    in_ord_fine_not_yet_set.rule_340o_1_1.established &&
    !(in_ord_fine_not_yet_set.rule_340o_1_3.established) &&
    in_ord_turnover_from_the_revenue.rule_340o_2_1.established &&
    in_ord_turnover_from_the_revenue.rule_340o_2_1_2.established &&
    !(in_ord_turnover_from_the_revenue.rule_340o_2_1_1.established) &&
    !(in_ord_turnover_neither_items_nor_revenue.rule_340o_2_1.established) &&
    !(in_ord_turnover_neither_items_nor_revenue.rule_340o_2_1_1.established) &&
    !(in_ord_turnover_neither_items_nor_revenue.rule_340o_2_1_2.established) &&
    !(in_ord_turnover_from_the_items_differs_by_one_euro.rule_340o_2_1_1.established) &&
    !(in_ord_turnover_from_the_items_differs_by_one_euro.rule_340o_2_1.established) &&
    !(in_ord_directive_status_unknown.rule_340o_2_1_1.established) &&
    !(in_ord_directive_status_unknown.rule_340o_2_1_2.established) &&
    !(in_ord_directive_status_unknown.rule_340o_2_1.established) &&
    !(in_ord_sections_335_not_applied.rule_340o_2_1.established) &&
    !(in_ord_sections_335_not_applied.rule_340o_2_1_1.established) &&
    !(in_ord_sections_335_not_applied.rule_340o_2_1_2.established) &&
    !(in_ord_other_version.rule_340o_1_1.established) &&
    !(in_ord_other_version.rule_340o_2_1.established)) = true := by
  decide +kernel

end Examples

def package : Package :=
  ⟨"credit-institution-sanctions", "Prüfung, Offenlegung, Strafvorschriften, Bußgeldvorschriften und Ordnungsgeld der Kreditinstitute nach §§ 340k bis 340o HGB", Examples.cases⟩

end GermanLegalLean.HGB.CreditInstitutionSanctions
