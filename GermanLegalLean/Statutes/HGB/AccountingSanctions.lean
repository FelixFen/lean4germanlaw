import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.HGB.AccountingSanctions

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)

abbrev Day := BGB.Deadlines.Date

/-! ### Quellen -/

abbrev src_330_1_1 := "hgb.330.1.1.ministry-may-prescribe-forms-by-regulation"
abbrev src_330_1_2 := "hgb.330.1.2.requirements-are-to-be-equivalent-to-large-companies"
abbrev src_330_1_3 := "hgb.330.1.3.stricter-requirements-only-on-the-basis-of-eu-acts"
abbrev src_330_1_4 := "hgb.330.1.4.regulation-may-permit-deviations-from-the-account-form"
abbrev src_330_1_5 := "hgb.330.1.5.account-form-deviation-also-where-the-branch-needs-no-other-layout"
abbrev src_330_2_1_1 := "hgb.330.2.1.1.credit-institutions"
abbrev src_330_2_1_2 := "hgb.330.2.1.2.financial-services-institutions"
abbrev src_330_2_1_3 := "hgb.330.2.1.3.securities-institutions"
abbrev src_330_2_1_4 := "hgb.330.2.1.4.payment-institutions"
abbrev src_330_2_2 := "hgb.330.2.2.branches-of-third-country-companies"
abbrev src_330_2_3 := "hgb.330.2.3.institutions-regulation-needs-agreement-and-consultation"
abbrev src_330_3_1 := "hgb.330.3.1.insurance-undertakings"
abbrev src_330_3_3 := "hgb.330.3.3.insurers-regulation-needs-bundesrat-consent"
abbrev src_330_5_1 := "hgb.330.5.1.pension-funds"
abbrev src_331_1_1 := "hgb.331.1.1.punishment-up-to-three-years"
abbrev src_331_1_1_1 := "hgb.331.1.1.1.misstating-the-companys-position"
abbrev src_331_1_1_1a := "hgb.331.1.1.1a.disclosing-a-misstated-separate-account"
abbrev src_331_1_1_2 := "hgb.331.1.1.2.misstating-the-groups-position"
abbrev src_331_1_1_3 := "hgb.331.1.1.3.disclosing-misstated-group-accounts"
abbrev src_331_1_1_4 := "hgb.331.1.1.4.false-information-to-the-auditor"
abbrev src_331_2_1 := "hgb.331.2.1.reckless-disclosure-up-to-one-year"
abbrev src_331a_1_1 := "hgb.331a.1.1.false-affirmation-up-to-five-years"
abbrev src_331a_2_1 := "hgb.331a.2.1.reckless-false-affirmation-up-to-two-years"
abbrev src_332_1_1 := "hgb.332.1.1.incorrect-report-on-the-audit-result"
abbrev src_332_1_2 := "hgb.332.1.1.concealing-material-circumstances-in-the-audit-report"
abbrev src_332_1_3 := "hgb.332.1.1.issuing-a-materially-incorrect-certificate"
abbrev src_332_2_1 := "hgb.332.2.1.for-pay-or-with-intent-up-to-five-years"
abbrev src_332_2_2 := "hgb.332.2.2.certificate-for-a-public-interest-entity"
abbrev src_332_3_1 := "hgb.332.3.1.reckless-certificate-up-to-two-years"
abbrev src_333_1_1 := "hgb.333.1.1.disclosing-a-secret-up-to-one-year"
abbrev src_333_2_1 := "hgb.333.2.1.for-pay-or-with-intent-up-to-two-years"
abbrev src_333_2_2 := "hgb.333.2.2.exploiting-a-secret-up-to-two-years"
abbrev src_333_3_1 := "hgb.333.3.1.prosecuted-only-on-the-companys-complaint"
abbrev src_333a_1_1 := "hgb.333a.1.punishment-up-to-one-year"
abbrev src_333a_1_1_1 := "hgb.333a.1.1.act-for-an-advantage"
abbrev src_333a_1_1_2 := "hgb.333a.1.2.persistent-repetition"
abbrev src_334_1_1_1_a := "hgb.334.1.1.1.a.annual-accounts-form-or-content"
abbrev src_334_1_1_1_b := "hgb.334.1.1.1.b.annual-accounts-valuation"
abbrev src_334_1_1_1_c := "hgb.334.1.1.1.c.annual-accounts-classification"
abbrev src_334_1_1_1_d := "hgb.334.1.1.1.d.annual-accounts-disclosures"
abbrev src_334_1_1_2_a := "hgb.334.1.1.2.a.group-accounts-scope-of-consolidation"
abbrev src_334_1_1_2_b := "hgb.334.1.1.2.b.group-accounts-form-or-content"
abbrev src_334_1_1_2_c := "hgb.334.1.1.2.c.group-accounts-consolidation-principles"
abbrev src_334_1_1_2_d := "hgb.334.1.1.2.d.group-accounts-valuation"
abbrev src_334_1_1_2_e := "hgb.334.1.1.2.e.group-accounts-associated-undertakings"
abbrev src_334_1_1_2_f := "hgb.334.1.1.2.f.group-accounts-notes"
abbrev src_334_1_1_3 := "hgb.334.1.1.3.management-report-content"
abbrev src_334_1_1_3a := "hgb.334.1.1.3a.corporate-governance-statement-content"
abbrev src_334_1_1_4 := "hgb.334.1.1.4.group-management-report-content"
abbrev src_334_1_1_5 := "hgb.334.1.1.5.publication-form-format-or-content"
abbrev src_334_1_1_6 := "hgb.334.1.1.6.regulation-under-section-330-referring-to-this-provision"
abbrev src_334_1_2 := "hgb.334.1.2.missing-determinations-do-not-exclude-the-offence"
abbrev src_334_1_3 := "hgb.334.1.3.missing-determinations-do-not-exclude-the-group-offence"
abbrev src_334_2_1_1 := "hgb.334.2.1.1.certificate-for-a-public-interest-entity-despite-exclusion"
abbrev src_334_2_1_2 := "hgb.334.2.1.2.certificate-for-another-company-despite-exclusion"
abbrev src_334_2_2_1 := "hgb.334.2.2.1.certificate-despite-a-breach-of-the-eu-regulation"
abbrev src_334_2_2_2 := "hgb.334.2.2.2.certificate-despite-the-bar-under-article-17"
abbrev src_334_2_3 := "hgb.334.2.3.accounts-within-the-meaning-of-the-offence"
abbrev src_334_2a_1_1 := "hgb.334.2a.1.1.independence-not-monitored"
abbrev src_334_2a_1_2 := "hgb.334.2a.1.2.non-compliant-recommendation"
abbrev src_334_2a_1_3 := "hgb.334.2a.1.3.non-compliant-proposal"
abbrev src_334_5_1_1 := "hgb.334.5.1.1.exemption-for-credit-institutions"
abbrev src_334_5_1_2 := "hgb.334.5.1.2.exemption-for-financial-services-institutions"
abbrev src_334_5_1_3 := "hgb.334.5.1.3.exemption-for-securities-institutions"
abbrev src_334_5_1_4 := "hgb.334.5.1.4.exemption-for-payment-institutions"
abbrev src_334_5_1_5 := "hgb.334.5.1.5.exemption-for-insurance-undertakings"
abbrev src_334_5_1_6 := "hgb.334.5.1.6.exemption-for-pension-funds"
abbrev src_334_3_1_a := "hgb.334.3.1.up-to-500000-euro"
abbrev src_334_3_1_b := "hgb.334.3.1.up-to-50000-euro"
abbrev src_334_3_2_1 := "hgb.334.3.2.1.two-million-euro"
abbrev src_334_3_2_2 := "hgb.334.3.2.2.twice-the-economic-advantage"
abbrev src_334_3_2 := "hgb.334.3.2.capital-market-companies-the-higher-of-two-amounts"
abbrev src_334_3a_1_1 := "hgb.334.3a.1.1.ten-million-euro"
abbrev src_334_3a_1_2 := "hgb.334.3a.1.2.five-percent-of-annual-turnover"
abbrev src_334_3a_1_3 := "hgb.334.3a.1.3.twice-the-economic-advantage-of-the-association"
abbrev src_334_3a_1 := "hgb.334.3a.1.association-fine-the-highest-of-three-amounts"
abbrev src_334_3a_2 := "hgb.334.3a.2.section-30-owig-applies-in-the-certificate-cases"
abbrev src_334_3b_1_1 := "hgb.334.3b.1.1.turnover-of-eu-accounts"
abbrev src_334_3b_1_2 := "hgb.334.3b.1.2.turnover-under-national-accounting-rules"
abbrev src_334_3b_2 := "hgb.334.3b.2.group-turnover-of-the-largest-group"
abbrev src_334_3b_3_1 := "hgb.334.3b.3.preceding-year-where-the-current-accounts-are-unavailable"
abbrev src_334_3b_3_2 := "hgb.334.3b.3.estimate-where-no-accounts-are-available"
abbrev src_334_4_1 := "hgb.334.4.1.1.financial-supervisory-authority"
abbrev src_334_4_2_a := "hgb.334.4.1.2.a.federal-office-of-justice-for-other-cases-of-paragraph-1"
abbrev src_334_4_2_b := "hgb.334.4.1.2.b.federal-office-of-justice-for-committee-cases"
abbrev src_334_4_3 := "hgb.334.4.1.3.auditor-oversight-body"
abbrev src_335_1_1_1 := "hgb.335.1.1.1.proceeding-for-breach-of-the-disclosure-duty"
abbrev src_335_1_1_2 := "hgb.335.1.1.2.proceeding-for-breach-of-the-branch-disclosure-duty"
abbrev src_335_1_2 := "hgb.335.1.2.proceeding-may-also-run-against-the-company"
abbrev src_335_1_3 := "hgb.335.1.3.an-earlier-unfulfilled-duty-does-not-block-the-proceeding"
abbrev src_335_1_4 := "hgb.335.1.4.fine-between-2500-and-25000-euro"
abbrev src_335_1a_1_1 := "hgb.335.1a.1.1.ten-million-euro"
abbrev src_335_1a_1_2 := "hgb.335.1a.1.2.five-percent-of-annual-turnover"
abbrev src_335_1a_1_3 := "hgb.335.1a.1.3.twice-the-economic-advantage"
abbrev src_335_1a_1 := "hgb.335.1a.1.capital-market-companies-the-highest-of-three-amounts"
abbrev src_335_1a_2_1 := "hgb.335.1a.2.1.two-million-euro"
abbrev src_335_1a_2_2 := "hgb.335.1a.2.2.twice-the-advantage-for-a-member"
abbrev src_335_1a_2 := "hgb.335.1a.2.member-of-the-board-the-higher-of-two-amounts"
abbrev src_335_1c_1 := "hgb.335.1c.1.earlier-breaches-are-taken-into-account"
abbrev src_335_3_1 := "hgb.335.3.1.threat-of-a-fixed-amount-with-six-weeks"
abbrev src_335_3_2 := "hgb.335.3.2.costs-are-imposed-with-the-threat"
abbrev src_335_3_4 := "hgb.335.3.4.objection-has-no-suspensive-effect"
abbrev src_335_4_1 := "hgb.335.4.1.fine-is-fixed-after-six-weeks"
abbrev src_335_4_2_1 := "hgb.335.4.2.1.reduction-to-500-euro-for-micro-companies"
abbrev src_335_4_2_2 := "hgb.335.4.2.2.reduction-to-1000-euro-for-small-companies"
abbrev src_335_4_2_3 := "hgb.335.4.2.3.reduction-to-2500-euro-in-other-cases"
abbrev src_335_4_2_4 := "hgb.335.4.2.4.lower-amount-where-the-deadline-is-only-slightly-exceeded"
abbrev src_335_4_3 := "hgb.335.4.3.only-circumstances-before-the-decision-count"
abbrev src_335_5_1 := "hgb.335.5.1.restoration-on-application-where-without-fault"
abbrev src_335_5_4 := "hgb.335.5.4.application-within-two-weeks-in-writing"
abbrev src_335_5_6 := "hgb.335.5.6.omitted-act-within-six-weeks"
abbrev src_335_5_7 := "hgb.335.5.7.no-restoration-after-one-year"
abbrev src_335_6_1 := "hgb.335.6.1.indication-of-size-criteria-may-be-required"
abbrev src_335_6_2 := "hgb.335.6.2.omitted-indications-presume-no-relief"
abbrev src_335a_1_1 := "hgb.335a.1.1.complaint-lies-against-the-decision"
abbrev src_335a_1_2 := "hgb.335a.1.2.complaint-has-suspensive-effect"
abbrev src_335a_2_1_1 := "hgb.335a.2.1.complaint-within-two-weeks"
abbrev src_335a_2_1_2 := "hgb.335a.2.1.regional-court-at-the-seat-of-the-office"
abbrev src_335a_3_1 := "hgb.335a.3.1.appeal-on-a-point-of-law-only-if-admitted"
abbrev src_335a_3_5 := "hgb.335a.3.5.lawyer-required-before-the-higher-regional-court"
abbrev src_335b_1 := "hgb.335b.1.criminal-and-fine-provisions-apply-to-partnerships"
abbrev src_335b_2 := "hgb.335b.2.proceeding-against-the-personally-liable-partners"
abbrev src_335b_3 := "hgb.335b.3.proceeding-may-also-run-against-the-partnership"
abbrev src_335b_4 := "hgb.335b.4.section-335a-applies-accordingly"
abbrev src_335c_1_1 := "hgb.335c.1.1.federal-office-of-justice-transmits-fine-decisions"
abbrev src_335c_2_1 := "hgb.335c.2.1.prosecution-transmits-the-concluding-decision"
abbrev src_335c_2_2 := "hgb.335c.2.2.transmission-with-a-note-on-the-appeal"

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


/-! ### § 330: Verordnungsermächtigung für Formblätter und Gliederung -/

inductive Einrichtung where
  | kapitalgesellschaft | kreditinstitut | finanzdienstleistung | wertpapierinstitut | zahlungsinstitut
  | drittstaatZweigstelle | versicherung | pensionsfonds
  deriving BEq, DecidableEq

/-- Verordnungsermächtigung nach § 330. Wahlrechte (Kann) gelten als ausgeübt, wenn die Verordnung erlassen ist (byRegulation). -/
structure Ermaechtigung extends Ctx where
  entity : Einrichtung := .kapitalgesellschaft
  branchDeviates : Evidence := .unknown
  byRegulation : Bool := false
  agreementJustizFinanzWirtschaft : Bool := false
  equivalentToLarge : Bool := false
  exceedsLaw : Bool := false
  euBased : Bool := false
  permitsAccountForm : Bool := false
  kwgExempt : Evidence := .unknown
  branchTreatedAsInstitution : Evidence := .unknown
  agreementFinance : Bool := false
  consultsBundesbank : Bool := false
  bundesratConsent : Bool := false

def Ermaechtigung.rule_330_1_1 (a : Ermaechtigung) : Guard := .all [
  a.base src_330_1_1, .check "Es handelt sich um eine Kapitalgesellschaft" (a.entity == .kapitalgesellschaft), .fact "Der Geschäftszweig erfordert eine abweichende Gliederung oder abweichende Regelungen" a.branchDeviates, .check "Die Rechtsverordnung ergeht aufgrund der Ermächtigung" (a.byRegulation), .check "Die Verordnung ergeht im Einvernehmen mit den Bundesministerien der Finanzen und für Wirtschaft und Klimaschutz" (a.agreementJustizFinanzWirtschaft)]

def Ermaechtigung.rule_330_1_2 (a : Ermaechtigung) : Guard := .all [
  a.base src_330_1_2, .check "Es handelt sich um eine Kapitalgesellschaft" (a.entity == .kapitalgesellschaft), .check "Die Rechtsverordnung ergeht aufgrund der Ermächtigung" (a.byRegulation), .check "Die Anforderungen sind denen für große Kapitalgesellschaften gleichwertig" (a.equivalentToLarge)]

def Ermaechtigung.rule_330_1_3 (a : Ermaechtigung) : Guard := .all [
  a.base src_330_1_3, .check "Es handelt sich um eine Kapitalgesellschaft" (a.entity == .kapitalgesellschaft), .check "Die Rechtsverordnung ergeht aufgrund der Ermächtigung" (a.byRegulation), .check "Die Anforderungen gehen nicht über das geltende Recht hinaus oder beruhen auf Rechtsakten des Rates der Europäischen Union" (!a.exceedsLaw || a.euBased)]

def Ermaechtigung.rule_330_1_4 (a : Ermaechtigung) : Guard := .all [
  a.base src_330_1_4, .check "Es handelt sich um eine Kapitalgesellschaft" (a.entity == .kapitalgesellschaft), .fact "Der Geschäftszweig erfordert eine abweichende Gliederung oder abweichende Regelungen" a.branchDeviates, .check "Die Rechtsverordnung ergeht aufgrund der Ermächtigung" (a.byRegulation), .check "Die Verordnung gestattet die Abweichung von der Kontoform" (a.permitsAccountForm)]

def Ermaechtigung.rule_330_1_5 (a : Ermaechtigung) : Guard := .all [
  a.base src_330_1_5, .check "Es handelt sich um eine Kapitalgesellschaft" (a.entity == .kapitalgesellschaft), .neg (.fact "Der Geschäftszweig erfordert eine abweichende Gliederung oder abweichende Regelungen" a.branchDeviates), .check "Die Rechtsverordnung ergeht aufgrund der Ermächtigung" (a.byRegulation), .check "Die Verordnung gestattet die Abweichung von der Kontoform" (a.permitsAccountForm)]

def Ermaechtigung.rule_330_2_1_1 (a : Ermaechtigung) : Guard := .all [
  a.base src_330_2_1_1, .check "Die Einrichtung ist Kreditinstitute" (a.entity == .kreditinstitut), .neg (.fact "Das Institut ist nach dem Gesetz von der Anwendung ausgenommen" a.kwgExempt), .check "Die Rechtsverordnung ergeht aufgrund der Ermächtigung" (a.byRegulation)]

def Ermaechtigung.rule_330_2_1_2 (a : Ermaechtigung) : Guard := .all [
  a.base src_330_2_1_2, .check "Die Einrichtung ist Finanzdienstleistungsinstitute" (a.entity == .finanzdienstleistung), .neg (.fact "Das Institut ist nach dem Gesetz von der Anwendung ausgenommen" a.kwgExempt), .check "Die Rechtsverordnung ergeht aufgrund der Ermächtigung" (a.byRegulation)]

def Ermaechtigung.rule_330_2_1_3 (a : Ermaechtigung) : Guard := .all [
  a.base src_330_2_1_3, .check "Die Einrichtung ist Wertpapierinstitute" (a.entity == .wertpapierinstitut), .neg (.fact "Das Institut ist nach dem Gesetz von der Anwendung ausgenommen" a.kwgExempt), .check "Die Rechtsverordnung ergeht aufgrund der Ermächtigung" (a.byRegulation)]

def Ermaechtigung.rule_330_2_1_4 (a : Ermaechtigung) : Guard := .all [
  a.base src_330_2_1_4, .check "Die Einrichtung ist Zahlungsinstitute" (a.entity == .zahlungsinstitut), .check "Die Rechtsverordnung ergeht aufgrund der Ermächtigung" (a.byRegulation)]

def Ermaechtigung.rule_330_2_2 (a : Ermaechtigung) : Guard := .all [
  a.base src_330_2_2, .check "Die Einrichtung ist eine Zweigstelle eines Unternehmens aus einem Drittstaat" (a.entity == .drittstaatZweigstelle), .fact "Die Zweigstelle gilt nach § 53 Absatz 1 des Gesetzes über das Kreditwesen als Kreditinstitut oder Finanzinstitut" a.branchTreatedAsInstitution, .check "Die Rechtsverordnung ergeht aufgrund der Ermächtigung" (a.byRegulation)]

def Ermaechtigung.rule_330_2_3 (a : Ermaechtigung) : Guard := .all [
  a.base src_330_2_3, .check "Die Einrichtung ist ein Institut nach Absatz 2" (a.entity == .kreditinstitut || a.entity == .finanzdienstleistung || a.entity == .wertpapierinstitut || a.entity == .zahlungsinstitut || a.entity == .drittstaatZweigstelle), .check "Die Rechtsverordnung ergeht aufgrund der Ermächtigung" (a.byRegulation), .check "Einvernehmen mit dem Bundesministerium der Finanzen liegt vor" (a.agreementFinance), .check "Das Benehmen mit der Deutschen Bundesbank ist hergestellt" (a.consultsBundesbank)]

def Ermaechtigung.rule_330_3_1 (a : Ermaechtigung) : Guard := .all [
  a.base src_330_3_1, .check "Die Einrichtung ist ein Versicherungsunternehmen" (a.entity == .versicherung), .check "Die Rechtsverordnung ergeht aufgrund der Ermächtigung" (a.byRegulation)]

def Ermaechtigung.rule_330_3_3 (a : Ermaechtigung) : Guard := .all [
  a.base src_330_3_3, .check "Die Einrichtung ist ein Versicherungsunternehmen" (a.entity == .versicherung), .check "Die Rechtsverordnung ergeht aufgrund der Ermächtigung" (a.byRegulation), .check "Die Zustimmung des Bundesrates liegt vor" (a.bundesratConsent), .check "Einvernehmen mit dem Bundesministerium der Finanzen liegt vor" (a.agreementFinance)]

def Ermaechtigung.rule_330_5_1 (a : Ermaechtigung) : Guard := .all [
  a.base src_330_5_1, .check "Die Einrichtung ist ein Pensionsfonds" (a.entity == .pensionsfonds), .check "Die Rechtsverordnung ergeht aufgrund der Ermächtigung" (a.byRegulation)]

def Ermaechtigung.findings (a : Ermaechtigung) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "ministry-may-prescribe-forms-by-regulation" [src_330_1_1] "Das Bundesministerium der Justiz darf für Kapitalgesellschaften Formblätter oder andere Gliederungsvorschriften vorschreiben" a.rule_330_1_1,
   b "requirements-are-to-be-equivalent-to-large-companies" [src_330_1_2] "Die abweichenden Anforderungen sind denen für große Kapitalgesellschaften gleichwertig" a.rule_330_1_2,
   b "stricter-requirements-only-on-the-basis-of-eu-acts" [src_330_1_3] "Strengere Anforderungen beruhen auf Rechtsakten des Rates der Europäischen Union" a.rule_330_1_3,
   b "regulation-may-permit-deviations-from-the-account-form" [src_330_1_4] "Die Verordnung gestattet Abweichungen von der Kontoform" a.rule_330_1_4,
   b "account-form-deviation-also-where-the-branch-needs-no-other-layout" [src_330_1_5] "Die Abweichung von der Kontoform ist auch ohne abweichende Gliederung gestattet" a.rule_330_1_5,
   b "credit-institutions" [src_330_2_1_1] "Die Ermächtigung gilt für Kreditinstitute" a.rule_330_2_1_1,
   b "financial-services-institutions" [src_330_2_1_2] "Die Ermächtigung gilt für Finanzdienstleistungsinstitute" a.rule_330_2_1_2,
   b "securities-institutions" [src_330_2_1_3] "Die Ermächtigung gilt für Wertpapierinstitute" a.rule_330_2_1_3,
   b "payment-institutions" [src_330_2_1_4] "Die Ermächtigung gilt für Zahlungsinstitute" a.rule_330_2_1_4,
   b "branches-of-third-country-companies" [src_330_2_2] "Die Ermächtigung gilt für Zweigstellen von Unternehmen aus Drittstaaten, die als Kreditinstitut oder Finanzinstitut gelten" a.rule_330_2_2,
   b "institutions-regulation-needs-agreement-and-consultation" [src_330_2_3] "Die Verordnung für Institute ergeht im Einvernehmen mit dem Bundesministerium der Finanzen und im Benehmen mit der Deutschen Bundesbank" a.rule_330_2_3,
   b "insurance-undertakings" [src_330_3_1] "Die Ermächtigung gilt für Versicherungsunternehmen ungeachtet ihrer Rechtsform" a.rule_330_3_1,
   b "insurers-regulation-needs-bundesrat-consent" [src_330_3_3] "Die Verordnung für Versicherungsunternehmen bedarf der Zustimmung des Bundesrates und des Einvernehmens mit dem Bundesministerium der Finanzen" a.rule_330_3_3,
   b "pension-funds" [src_330_5_1] "Die Ermächtigung gilt entsprechend für Pensionsfonds" a.rule_330_5_1]


/-! ### §§ 331 und 331a: Unrichtige Darstellung und unrichtige Versicherung -/

inductive Schuld where
  | keine | vorsatz | leichtfertig
  deriving BEq, DecidableEq

inductive Versicherung where
  | s264 | s289 | s297 | s315 | sonstige
  deriving BEq, DecidableEq

/-- Straftaten der §§ 331 und 331a. Evidence beschreibt die Tatsachen; Schuldform und verhängte Freiheitsstrafe (in Monaten) sind Eingaben. -/
structure Darstellung extends Ctx where
  capCompany : Evidence := .unknown
  organMember : Evidence := .unknown
  supervisoryBoard : Evidence := .unknown
  subsidiaryRepresentative : Evidence := .unknown
  misstatesCompany : Evidence := .unknown
  disclosesMisstatedSeparate : Evidence := .unknown
  misstatesGroup : Evidence := .unknown
  disclosesMisstatedGroup : Evidence := .unknown
  falseInfoToAuditor : Evidence := .unknown
  mens : Schuld := .keine
  imposedMonths : Nat := 0
  falseAffirmation : Evidence := .unknown
  affirmationNorm : Versicherung := .sonstige

def Darstellung.nr1 (a : Darstellung) : Guard := .all [
  .fact "Es handelt sich um eine Kapitalgesellschaft" a.capCompany,
  .any [.fact "Der Täter ist Mitglied des vertretungsberechtigten Organs" a.organMember, .fact "Der Täter ist Mitglied des Aufsichtsrats" a.supervisoryBoard],
  .fact "Die Verhältnisse der Kapitalgesellschaft sind in den Abschlussunterlagen unrichtig wiedergegeben oder verschleiert" a.misstatesCompany]

def Darstellung.nr1a (a : Darstellung) : Guard := .all [
  .fact "Es handelt sich um eine Kapitalgesellschaft" a.capCompany,
  .fact "Der Täter ist Mitglied des vertretungsberechtigten Organs" a.organMember,
  .fact "Ein unrichtiger Einzelabschluss nach internationalen Standards ist zur Befreiung offengelegt" a.disclosesMisstatedSeparate]

def Darstellung.nr2 (a : Darstellung) : Guard := .all [
  .fact "Es handelt sich um eine Kapitalgesellschaft" a.capCompany,
  .any [.fact "Der Täter ist Mitglied des vertretungsberechtigten Organs" a.organMember, .fact "Der Täter ist Mitglied des Aufsichtsrats" a.supervisoryBoard],
  .fact "Die Verhältnisse des Konzerns sind in den Konzernunterlagen unrichtig wiedergegeben oder verschleiert" a.misstatesGroup]

def Darstellung.nr3 (a : Darstellung) : Guard := .all [
  .fact "Es handelt sich um eine Kapitalgesellschaft" a.capCompany,
  .fact "Der Täter ist Mitglied des vertretungsberechtigten Organs" a.organMember,
  .fact "Ein unrichtiger Konzernabschluss oder Konzernlagebericht ist zur Befreiung offengelegt" a.disclosesMisstatedGroup]

def Darstellung.nr4 (a : Darstellung) : Guard := .all [
  .fact "Es handelt sich um eine Kapitalgesellschaft" a.capCompany,
  .any [.fact "Der Täter ist Mitglied des vertretungsberechtigten Organs" a.organMember, .fact "Der Täter ist vertretungsberechtigter Vertreter eines Tochterunternehmens" a.subsidiaryRepresentative],
  .fact "Gegenüber dem Abschlussprüfer sind unrichtige Angaben gemacht oder Verhältnisse verschleiert" a.falseInfoToAuditor]

def Darstellung.rule_331_1_1 (a : Darstellung) : Guard := .all [
  a.base src_331_1_1, .any [a.nr1, a.nr1a, a.nr2, a.nr3, a.nr4], .check "Der Täter handelt vorsätzlich" (a.mens == .vorsatz), .check "Die verhängte Freiheitsstrafe beträgt höchstens 36 Monate" (a.imposedMonths ≤ 36)]

def Darstellung.rule_331_1_1_1 (a : Darstellung) : Guard := .all [
  a.base src_331_1_1_1, a.nr1, .check "Der Täter handelt vorsätzlich" (a.mens == .vorsatz)]

def Darstellung.rule_331_1_1_1a (a : Darstellung) : Guard := .all [
  a.base src_331_1_1_1a, a.nr1a, .check "Der Täter handelt vorsätzlich" (a.mens == .vorsatz)]

def Darstellung.rule_331_1_1_2 (a : Darstellung) : Guard := .all [
  a.base src_331_1_1_2, a.nr2, .check "Der Täter handelt vorsätzlich" (a.mens == .vorsatz)]

def Darstellung.rule_331_1_1_3 (a : Darstellung) : Guard := .all [
  a.base src_331_1_1_3, a.nr3, .check "Der Täter handelt vorsätzlich" (a.mens == .vorsatz)]

def Darstellung.rule_331_1_1_4 (a : Darstellung) : Guard := .all [
  a.base src_331_1_1_4, a.nr4, .check "Der Täter handelt vorsätzlich" (a.mens == .vorsatz)]

def Darstellung.rule_331_2_1 (a : Darstellung) : Guard := .all [
  a.base src_331_2_1, .any [a.nr1a, a.nr3], .check "Der Täter handelt leichtfertig" (a.mens == .leichtfertig), .check "Die verhängte Freiheitsstrafe beträgt höchstens 12 Monate" (a.imposedMonths ≤ 12)]

def Darstellung.rule_331a_1_1 (a : Darstellung) : Guard := .all [
  a.base src_331a_1_1, .fact "Eine unrichtige Versicherung ist abgegeben" a.falseAffirmation, .check "Die Versicherung wurde entgegen § 264, § 289, § 297 oder § 315 abgegeben" (a.affirmationNorm != .sonstige), .check "Der Täter handelt vorsätzlich" (a.mens == .vorsatz), .check "Die verhängte Freiheitsstrafe beträgt höchstens 60 Monate" (a.imposedMonths ≤ 60)]

def Darstellung.rule_331a_2_1 (a : Darstellung) : Guard := .all [
  a.base src_331a_2_1, .fact "Eine unrichtige Versicherung ist abgegeben" a.falseAffirmation, .check "Die Versicherung wurde entgegen § 264, § 289, § 297 oder § 315 abgegeben" (a.affirmationNorm != .sonstige), .check "Der Täter handelt leichtfertig" (a.mens == .leichtfertig), .check "Die verhängte Freiheitsstrafe beträgt höchstens 24 Monate" (a.imposedMonths ≤ 24)]

def Darstellung.findings (a : Darstellung) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "punishment-up-to-three-years" [src_331_1_1] "Die Tat ist mit Freiheitsstrafe bis zu drei Jahren oder Geldstrafe bedroht" a.rule_331_1_1,
   b "misstating-the-companys-position" [src_331_1_1_1] "Die Verhältnisse der Kapitalgesellschaft sind unrichtig wiedergegeben oder verschleiert" a.rule_331_1_1_1,
   b "disclosing-a-misstated-separate-account" [src_331_1_1_1a] "Ein unrichtiger Einzelabschluss ist zur Befreiung offengelegt" a.rule_331_1_1_1a,
   b "misstating-the-groups-position" [src_331_1_1_2] "Die Verhältnisse des Konzerns sind unrichtig wiedergegeben oder verschleiert" a.rule_331_1_1_2,
   b "disclosing-misstated-group-accounts" [src_331_1_1_3] "Unrichtige Konzernunterlagen sind zur Befreiung offengelegt" a.rule_331_1_1_3,
   b "false-information-to-the-auditor" [src_331_1_1_4] "Dem Abschlussprüfer sind unrichtige Angaben gemacht" a.rule_331_1_1_4,
   b "reckless-disclosure-up-to-one-year" [src_331_2_1] "Leichtfertige Offenlegung unrichtiger Unterlagen ist mit Freiheitsstrafe bis zu einem Jahr oder Geldstrafe bedroht" a.rule_331_2_1,
   b "false-affirmation-up-to-five-years" [src_331a_1_1] "Die unrichtige Versicherung ist mit Freiheitsstrafe bis zu fünf Jahren oder Geldstrafe bedroht" a.rule_331a_1_1,
   b "reckless-false-affirmation-up-to-two-years" [src_331a_2_1] "Die leichtfertig unrichtige Versicherung ist mit Freiheitsstrafe bis zu zwei Jahren oder Geldstrafe bedroht" a.rule_331a_2_1]


/-! ### § 332: Verletzung der Berichtspflicht -/

inductive Rolle where
  | pruefer | gehilfe | sonstige
  deriving BEq, DecidableEq

/-- Verletzung der Berichtspflicht durch Abschlussprüfer oder Gehilfen (§ 332). -/
structure Bericht extends Ctx where
  role : Rolle := .sonstige
  auditedCapCompany : Evidence := .unknown
  misreported : Evidence := .unknown
  concealed : Evidence := .unknown
  wrongCertificate : Evidence := .unknown
  pie : Evidence := .unknown
  mens : Schuld := .keine
  imposedMonths : Nat := 0
  forPay : Bool := false
  enrichOrHarm : Bool := false

def Bericht.core (a : Bericht) : Guard := .all [
  .check "Der Täter ist Abschlussprüfer oder Gehilfe eines Abschlussprüfers" (a.role != .sonstige),
  .fact "Geprüft wird der Abschluss einer Kapitalgesellschaft" a.auditedCapCompany]

def Bericht.rule_332_1_1 (a : Bericht) : Guard := .all [
  a.base src_332_1_1, a.core, .fact "Über das Ergebnis der Prüfung ist unrichtig berichtet" a.misreported, .check "Der Täter handelt vorsätzlich" (a.mens == .vorsatz), .check "Die verhängte Freiheitsstrafe beträgt höchstens 36 Monate" (a.imposedMonths ≤ 36)]

def Bericht.rule_332_1_2 (a : Bericht) : Guard := .all [
  a.base src_332_1_2, a.core, .fact "Im Prüfungsbericht sind erhebliche Umstände verschwiegen" a.concealed, .check "Der Täter handelt vorsätzlich" (a.mens == .vorsatz), .check "Die verhängte Freiheitsstrafe beträgt höchstens 36 Monate" (a.imposedMonths ≤ 36)]

def Bericht.rule_332_1_3 (a : Bericht) : Guard := .all [
  a.base src_332_1_3, a.core, .fact "Ein inhaltlich unrichtiger Bestätigungsvermerk ist erteilt" a.wrongCertificate, .check "Der Täter handelt vorsätzlich" (a.mens == .vorsatz), .check "Die verhängte Freiheitsstrafe beträgt höchstens 36 Monate" (a.imposedMonths ≤ 36)]

def Bericht.rule_332_2_1 (a : Bericht) : Guard := .all [
  a.base src_332_2_1, a.core, .any [.fact "Über das Ergebnis der Prüfung ist unrichtig berichtet" a.misreported, .fact "Im Prüfungsbericht sind erhebliche Umstände verschwiegen" a.concealed, .fact "Ein inhaltlich unrichtiger Bestätigungsvermerk ist erteilt" a.wrongCertificate], .check "Der Täter handelt gegen Entgelt oder in der Absicht zu bereichern oder zu schädigen" (a.forPay || a.enrichOrHarm), .check "Der Täter handelt vorsätzlich" (a.mens == .vorsatz), .check "Die verhängte Freiheitsstrafe beträgt höchstens 60 Monate" (a.imposedMonths ≤ 60)]

def Bericht.rule_332_2_2 (a : Bericht) : Guard := .all [
  a.base src_332_2_2, .fact "Ein inhaltlich unrichtiger Bestätigungsvermerk ist erteilt" a.wrongCertificate, .fact "Es handelt sich um ein Unternehmen von öffentlichem Interesse nach § 316a Satz 2" a.pie, .check "Der Täter handelt vorsätzlich" (a.mens == .vorsatz), .check "Die verhängte Freiheitsstrafe beträgt höchstens 60 Monate" (a.imposedMonths ≤ 60)]

def Bericht.rule_332_3_1 (a : Bericht) : Guard := .all [
  a.base src_332_3_1, .fact "Ein inhaltlich unrichtiger Bestätigungsvermerk ist erteilt" a.wrongCertificate, .fact "Es handelt sich um ein Unternehmen von öffentlichem Interesse nach § 316a Satz 2" a.pie, .check "Der Täter handelt leichtfertig" (a.mens == .leichtfertig), .check "Die verhängte Freiheitsstrafe beträgt höchstens 24 Monate" (a.imposedMonths ≤ 24)]

def Bericht.findings (a : Bericht) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "incorrect-report-on-the-audit-result" [src_332_1_1] "Über das Ergebnis der Prüfung ist unrichtig berichtet; Freiheitsstrafe bis zu drei Jahren oder Geldstrafe" a.rule_332_1_1,
   b "concealing-material-circumstances-in-the-audit-report" [src_332_1_2] "Im Prüfungsbericht sind erhebliche Umstände verschwiegen; Freiheitsstrafe bis zu drei Jahren oder Geldstrafe" a.rule_332_1_2,
   b "issuing-a-materially-incorrect-certificate" [src_332_1_3] "Ein inhaltlich unrichtiger Bestätigungsvermerk ist erteilt; Freiheitsstrafe bis zu drei Jahren oder Geldstrafe" a.rule_332_1_3,
   b "for-pay-or-with-intent-up-to-five-years" [src_332_2_1] "Gegen Entgelt oder in Bereicherungs- oder Schädigungsabsicht ist die Tat mit Freiheitsstrafe bis zu fünf Jahren oder Geldstrafe bedroht" a.rule_332_2_1,
   b "certificate-for-a-public-interest-entity" [src_332_2_2] "Der unrichtige Bestätigungsvermerk bei einem Unternehmen von öffentlichem Interesse ist mit Freiheitsstrafe bis zu fünf Jahren oder Geldstrafe bedroht" a.rule_332_2_2,
   b "reckless-certificate-up-to-two-years" [src_332_3_1] "Der leichtfertig unrichtige Bestätigungsvermerk bei einem Unternehmen von öffentlichem Interesse ist mit Freiheitsstrafe bis zu zwei Jahren oder Geldstrafe bedroht" a.rule_332_3_1]


/-! ### § 333: Verletzung der Geheimhaltungspflicht -/

/-- Verletzung der Geheimhaltungspflicht des Abschlussprüfers (§ 333). -/
structure Geheimnis extends Ctx where
  knownAsAuditor : Evidence := .unknown
  secret : Evidence := .unknown
  disclosed : Evidence := .unknown
  exploited : Evidence := .unknown
  unauthorised : Evidence := .unknown
  forPay : Bool := false
  enrichOrHarm : Bool := false
  mens : Schuld := .keine
  imposedMonths : Nat := 0
  complaint : Bool := false

def Geheimnis.core (a : Geheimnis) : Guard := .all [
  .fact "Das Geheimnis ist dem Täter als Abschlussprüfer oder Gehilfe bei der Prüfung bekannt geworden" a.knownAsAuditor,
  .fact "Es handelt sich um ein Geheimnis der Kapitalgesellschaft oder eines verbundenen Unternehmens" a.secret,
  .fact "Der Täter handelt unbefugt" a.unauthorised,
  .check "Der Täter handelt vorsätzlich" (a.mens == .vorsatz)]

def Geheimnis.rule_333_1_1 (a : Geheimnis) : Guard := .all [
  a.base src_333_1_1, a.core, .fact "Das Geheimnis ist offenbart" a.disclosed, .check "Die verhängte Freiheitsstrafe beträgt höchstens 12 Monate" (a.imposedMonths ≤ 12)]

def Geheimnis.rule_333_2_1 (a : Geheimnis) : Guard := .all [
  a.base src_333_2_1, a.core, .fact "Das Geheimnis ist offenbart" a.disclosed, .check "Der Täter handelt gegen Entgelt oder in der Absicht zu bereichern oder zu schädigen" (a.forPay || a.enrichOrHarm), .check "Die verhängte Freiheitsstrafe beträgt höchstens 24 Monate" (a.imposedMonths ≤ 24)]

def Geheimnis.rule_333_2_2 (a : Geheimnis) : Guard := .all [
  a.base src_333_2_2, a.core, .fact "Das Geheimnis ist verwertet" a.exploited, .check "Die verhängte Freiheitsstrafe beträgt höchstens 24 Monate" (a.imposedMonths ≤ 24)]

def Geheimnis.rule_333_3_1 (a : Geheimnis) : Guard := .all [
  a.base src_333_3_1, a.core, .any [.fact "Das Geheimnis ist offenbart" a.disclosed, .fact "Das Geheimnis ist verwertet" a.exploited], .check "Die Kapitalgesellschaft hat Strafantrag gestellt" (a.complaint)]

def Geheimnis.findings (a : Geheimnis) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "disclosing-a-secret-up-to-one-year" [src_333_1_1] "Das unbefugte Offenbaren eines Geheimnisses ist mit Freiheitsstrafe bis zu einem Jahr oder Geldstrafe bedroht" a.rule_333_1_1,
   b "for-pay-or-with-intent-up-to-two-years" [src_333_2_1] "Gegen Entgelt oder in Bereicherungs- oder Schädigungsabsicht ist das Offenbaren mit Freiheitsstrafe bis zu zwei Jahren oder Geldstrafe bedroht" a.rule_333_2_1,
   b "exploiting-a-secret-up-to-two-years" [src_333_2_2] "Das unbefugte Verwerten eines Geheimnisses ist mit Freiheitsstrafe bis zu zwei Jahren oder Geldstrafe bedroht" a.rule_333_2_2,
   b "prosecuted-only-on-the-companys-complaint" [src_333_3_1] "Die Tat ist verfolgbar, weil die Kapitalgesellschaft den Strafantrag gestellt hat" a.rule_333_3_1]


/-! ### § 333a: Verletzung der Pflichten bei Abschlussprüfungen -/

/-- Pflichtverletzung eines Mitglieds des Prüfungsausschusses (§ 333a). -/
structure Ausschuss extends Ctx where
  member : Evidence := .unknown
  act2a : Evidence := .unknown
  advantage : Bool := false
  repeated : Bool := false
  mens : Schuld := .keine
  imposedMonths : Nat := 0

def Ausschuss.core (a : Ausschuss) : Guard := .all [
  .fact "Der Täter ist Mitglied eines nach § 324 Absatz 1 Satz 1 eingerichteten Prüfungsausschusses" a.member,
  .fact "Der Täter begeht eine in § 334 Absatz 2a bezeichnete Handlung" a.act2a,
  .check "Der Täter handelt vorsätzlich" (a.mens == .vorsatz)]

def Ausschuss.rule_333a_1_1 (a : Ausschuss) : Guard := .all [
  a.base src_333a_1_1, a.core, .check "Der Täter erhält einen Vermögensvorteil oder wiederholt die Handlung beharrlich" (a.advantage || a.repeated), .check "Die verhängte Freiheitsstrafe beträgt höchstens 12 Monate" (a.imposedMonths ≤ 12)]

def Ausschuss.rule_333a_1_1_1 (a : Ausschuss) : Guard := .all [
  a.base src_333a_1_1_1, a.core, .check "Der Täter erhält einen Vermögensvorteil oder lässt ihn sich versprechen" (a.advantage)]

def Ausschuss.rule_333a_1_1_2 (a : Ausschuss) : Guard := .all [
  a.base src_333a_1_1_2, a.core, .check "Der Täter wiederholt die Handlung beharrlich" (a.repeated)]

def Ausschuss.findings (a : Ausschuss) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "punishment-up-to-one-year" [src_333a_1_1] "Die Tat ist mit Freiheitsstrafe bis zu einem Jahr oder Geldstrafe bedroht" a.rule_333a_1_1,
   b "act-for-an-advantage" [src_333a_1_1_1] "Die Handlung ist gegen einen erhaltenen oder versprochenen Vermögensvorteil begangen" a.rule_333a_1_1_1,
   b "persistent-repetition" [src_333a_1_1_2] "Die Handlung ist beharrlich wiederholt" a.rule_333a_1_1_2]


/-! ### § 334 Absätze 1 bis 2a und 5: Ordnungswidrigkeiten -/

inductive Institut where
  | sonstige | kreditinstitut340 | finanzdienstleistung340 | wertpapier340 | zahlung | versicherung341 | pensionsfonds341
  deriving BEq, DecidableEq

/-- Ordnungswidrigkeiten nach § 334 Absätze 1 bis 2a und Ausnahme nach Absatz 5. Ahndbar ist nach § 10 OWiG nur vorsätzliches Handeln. -/
structure Bussgeld extends Ctx where
  entity : Institut := .sonstige
  capCompany : Evidence := .unknown
  organMember : Evidence := .unknown
  registeredPerson : Evidence := .unknown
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
  v3a : Evidence := .unknown
  v4 : Evidence := .unknown
  v5 : Evidence := .unknown
  v6 : Evidence := .unknown
  v6Refers : Evidence := .unknown
  v289f : Evidence := .unknown
  v315d : Evidence := .unknown
  determinationsOmitted : Bool := false
  confirmation : Evidence := .unknown
  accountsAudited : Evidence := .unknown
  pieNr1 : Evidence := .unknown
  excluded : Evidence := .unknown
  euRegViolation : Evidence := .unknown
  art17 : Evidence := .unknown
  committeeMember : Evidence := .unknown
  unmonitored : Evidence := .unknown
  badRecommendation : Evidence := .unknown
  badProposal : Evidence := .unknown

/-- Gemeinsame Voraussetzungen der Absätze 1 bis 4: kein Institut nach Absatz 5, Vorsatz. -/
def Bussgeld.live (a : Bussgeld) (src : String) : Guard := .all [
  a.base src,
  .check "Die Kapitalgesellschaft ist kein Institut und kein Versicherungsunternehmen nach Absatz 5" (a.entity == .sonstige),
  .check "Der Täter handelt vorsätzlich" (a.mens == .vorsatz)]

def Bussgeld.rule_334_1_1_1_a (a : Bussgeld) : Guard := .all [
  a.live src_334_1_1_1_a, .fact "Der Täter ist Mitglied des vertretungsberechtigten Organs oder des Aufsichtsrats einer Kapitalgesellschaft" a.organMember, .fact "Eine Vorschrift über Form oder Inhalt des Jahresabschlusses ist verletzt" a.v1a]

def Bussgeld.rule_334_1_1_1_b (a : Bussgeld) : Guard := .all [
  a.live src_334_1_1_1_b, .fact "Der Täter ist Mitglied des vertretungsberechtigten Organs oder des Aufsichtsrats einer Kapitalgesellschaft" a.organMember, .fact "Eine Vorschrift über die Bewertung im Jahresabschluss ist verletzt" a.v1b]

def Bussgeld.rule_334_1_1_1_c (a : Bussgeld) : Guard := .all [
  a.live src_334_1_1_1_c, .fact "Der Täter ist Mitglied des vertretungsberechtigten Organs oder des Aufsichtsrats einer Kapitalgesellschaft" a.organMember, .fact "Eine Vorschrift über die Gliederung des Jahresabschlusses ist verletzt" a.v1c]

def Bussgeld.rule_334_1_1_1_d (a : Bussgeld) : Guard := .all [
  a.live src_334_1_1_1_d, .fact "Der Täter ist Mitglied des vertretungsberechtigten Organs oder des Aufsichtsrats einer Kapitalgesellschaft" a.organMember, .fact "Eine Vorschrift über die Angaben in Bilanz oder Anhang ist verletzt" a.v1d]

def Bussgeld.rule_334_1_1_2_a (a : Bussgeld) : Guard := .all [
  a.live src_334_1_1_2_a, .fact "Der Täter ist Mitglied des vertretungsberechtigten Organs oder des Aufsichtsrats einer Kapitalgesellschaft" a.organMember, .fact "Eine Vorschrift über den Konsolidierungskreis ist verletzt" a.v2a]

def Bussgeld.rule_334_1_1_2_b (a : Bussgeld) : Guard := .all [
  a.live src_334_1_1_2_b, .fact "Der Täter ist Mitglied des vertretungsberechtigten Organs oder des Aufsichtsrats einer Kapitalgesellschaft" a.organMember, .fact "Eine Vorschrift über Inhalt oder Form des Konzernabschlusses ist verletzt" a.v2b]

def Bussgeld.rule_334_1_1_2_c (a : Bussgeld) : Guard := .all [
  a.live src_334_1_1_2_c, .fact "Der Täter ist Mitglied des vertretungsberechtigten Organs oder des Aufsichtsrats einer Kapitalgesellschaft" a.organMember, .fact "Eine Vorschrift über die Konsolidierungsgrundsätze oder das Vollständigkeitsgebot ist verletzt" a.v2c]

def Bussgeld.rule_334_1_1_2_d (a : Bussgeld) : Guard := .all [
  a.live src_334_1_1_2_d, .fact "Der Täter ist Mitglied des vertretungsberechtigten Organs oder des Aufsichtsrats einer Kapitalgesellschaft" a.organMember, .fact "Eine Vorschrift über die Bewertung im Konzernabschluss ist verletzt" a.v2d]

def Bussgeld.rule_334_1_1_2_e (a : Bussgeld) : Guard := .all [
  a.live src_334_1_1_2_e, .fact "Der Täter ist Mitglied des vertretungsberechtigten Organs oder des Aufsichtsrats einer Kapitalgesellschaft" a.organMember, .fact "Eine Vorschrift über die Behandlung assoziierter Unternehmen ist verletzt" a.v2e]

def Bussgeld.rule_334_1_1_2_f (a : Bussgeld) : Guard := .all [
  a.live src_334_1_1_2_f, .fact "Der Täter ist Mitglied des vertretungsberechtigten Organs oder des Aufsichtsrats einer Kapitalgesellschaft" a.organMember, .fact "Eine Vorschrift über die Angaben im Konzernanhang ist verletzt" a.v2f]

def Bussgeld.rule_334_1_1_3 (a : Bussgeld) : Guard := .all [
  a.live src_334_1_1_3, .fact "Der Täter ist Mitglied des vertretungsberechtigten Organs oder des Aufsichtsrats einer Kapitalgesellschaft" a.organMember, .fact "Eine Vorschrift über den Inhalt des Lageberichts oder des nichtfinanziellen Berichts ist verletzt" a.v3]

def Bussgeld.rule_334_1_1_3a (a : Bussgeld) : Guard := .all [
  a.live src_334_1_1_3a, .fact "Der Täter ist Mitglied des vertretungsberechtigten Organs oder des Aufsichtsrats einer Kapitalgesellschaft" a.organMember, .fact "Eine Vorschrift über den Inhalt der Erklärung zur Unternehmensführung ist verletzt" a.v3a]

def Bussgeld.rule_334_1_1_4 (a : Bussgeld) : Guard := .all [
  a.live src_334_1_1_4, .fact "Der Täter ist Mitglied des vertretungsberechtigten Organs oder des Aufsichtsrats einer Kapitalgesellschaft" a.organMember, .fact "Eine Vorschrift über den Inhalt des Konzernlageberichts oder des nichtfinanziellen Konzernberichts ist verletzt" a.v4]

def Bussgeld.rule_334_1_1_5 (a : Bussgeld) : Guard := .all [
  a.live src_334_1_1_5, .fact "Der Täter ist die angemeldete Person einer Kapitalgesellschaft" a.registeredPerson, .fact "Eine Vorschrift über Form, Format oder Inhalt der Offenlegung ist verletzt" a.v5]

def Bussgeld.rule_334_1_1_6 (a : Bussgeld) : Guard := .all [
  a.live src_334_1_1_6, .fact "Der Täter ist Mitglied des vertretungsberechtigten Organs oder des Aufsichtsrats einer Kapitalgesellschaft" a.organMember, .fact "Eine Verordnung nach § 330 Absatz 1 Satz 1 ist verletzt" a.v6, .fact "Die Verordnung verweist für den Tatbestand auf die Bußgeldvorschrift" a.v6Refers]

def Bussgeld.rule_334_1_2 (a : Bussgeld) : Guard := .all [
  a.live src_334_1_2, .fact "Der Täter ist Mitglied des vertretungsberechtigten Organs oder des Aufsichtsrats einer Kapitalgesellschaft" a.organMember, .any [.fact "Eine Vorschrift über den Inhalt des Lageberichts ist verletzt" a.v3, .fact "Eine Vorschrift über den Inhalt der Erklärung zur Unternehmensführung ist verletzt" a.v3a], .fact "Eine Vorschrift des § 289f Absatz 2 Nummer 4 ist verletzt" a.v289f, .check "Die Festlegungen oder Begründungen sind ganz oder zum Teil unterblieben" (a.determinationsOmitted)]

def Bussgeld.rule_334_1_3 (a : Bussgeld) : Guard := .all [
  a.live src_334_1_3, .fact "Der Täter ist Mitglied des vertretungsberechtigten Organs oder des Aufsichtsrats einer Kapitalgesellschaft" a.organMember, .fact "Eine Vorschrift über den Inhalt des Konzernlageberichts ist verletzt" a.v4, .fact "Eine Vorschrift des § 315d in Verbindung mit § 289f Absatz 2 Nummer 4 ist verletzt" a.v315d, .check "Die Festlegungen oder Begründungen sind ganz oder zum Teil unterblieben" (a.determinationsOmitted)]

def Bussgeld.rule_334_2_1_1 (a : Bussgeld) : Guard := .all [
  a.live src_334_2_1_1, .fact "Ein Bestätigungsvermerk nach § 322 Absatz 1 ist erteilt" a.confirmation, .fact "Der Abschluss ist aufgrund gesetzlicher Vorschriften zu prüfen" a.accountsAudited, .fact "Es handelt sich um ein Unternehmen von öffentlichem Interesse nach § 316a Satz 2 Nummer 1" a.pieNr1, .fact "Der Prüfer darf nach § 319 oder § 319b nicht Abschlussprüfer sein" a.excluded]

def Bussgeld.rule_334_2_1_2 (a : Bussgeld) : Guard := .all [
  a.live src_334_2_1_2, .fact "Ein Bestätigungsvermerk nach § 322 Absatz 1 ist erteilt" a.confirmation, .fact "Der Abschluss ist aufgrund gesetzlicher Vorschriften zu prüfen" a.accountsAudited, .fact "Es handelt sich um eine Kapitalgesellschaft" a.capCompany, .neg (.fact "Es handelt sich um ein Unternehmen von öffentlichem Interesse nach § 316a Satz 2 Nummer 1" a.pieNr1), .fact "Der Prüfer darf nach § 319 oder § 319b nicht Abschlussprüfer sein" a.excluded]

def Bussgeld.rule_334_2_2_1 (a : Bussgeld) : Guard := .all [
  a.live src_334_2_2_1, .fact "Ein Bestätigungsvermerk nach § 322 Absatz 1 ist erteilt" a.confirmation, .fact "Der Abschluss ist aufgrund gesetzlicher Vorschriften zu prüfen" a.accountsAudited, .fact "Es handelt sich um ein Unternehmen von öffentlichem Interesse nach § 316a Satz 2 Nummer 1" a.pieNr1, .fact "Der Prüfer, die Prüfungsgesellschaft oder ein Netzwerkmitglied verstößt gegen Artikel 5 der Verordnung (EU) Nr. 537/2014" a.euRegViolation]

def Bussgeld.rule_334_2_2_2 (a : Bussgeld) : Guard := .all [
  a.live src_334_2_2_2, .fact "Ein Bestätigungsvermerk nach § 322 Absatz 1 ist erteilt" a.confirmation, .fact "Der Abschluss ist aufgrund gesetzlicher Vorschriften zu prüfen" a.accountsAudited, .fact "Es handelt sich um ein Unternehmen von öffentlichem Interesse nach § 316a Satz 2 Nummer 1" a.pieNr1, .fact "Der Prüfer darf nach Artikel 17 Absatz 3 der Verordnung (EU) Nr. 537/2014 die Prüfung nicht durchführen" a.art17]

def Bussgeld.rule_334_2_3 (a : Bussgeld) : Guard := .all [
  a.base src_334_2_3, .fact "Der Abschluss ist ein aufgrund gesetzlicher Vorschriften zu prüfender Jahres-, Einzel- oder Konzernabschluss" a.accountsAudited]

def Bussgeld.rule_334_2a_1_1 (a : Bussgeld) : Guard := .all [
  a.live src_334_2a_1_1, .fact "Der Täter ist Mitglied eines nach § 324 Absatz 1 Satz 1 eingerichteten Prüfungsausschusses" a.committeeMember, .fact "Die Unabhängigkeit des Abschlussprüfers ist nicht vorschriftsgemäß überwacht" a.unmonitored]

def Bussgeld.rule_334_2a_1_2 (a : Bussgeld) : Guard := .all [
  a.live src_334_2a_1_2, .fact "Der Täter ist Mitglied eines nach § 324 Absatz 1 Satz 1 eingerichteten Prüfungsausschusses" a.committeeMember, .fact "Eine nicht anforderungsgerechte Empfehlung für die Bestellung ist vorgelegt" a.badRecommendation]

def Bussgeld.rule_334_2a_1_3 (a : Bussgeld) : Guard := .all [
  a.live src_334_2a_1_3, .fact "Der Täter ist Mitglied eines nach § 324 Absatz 1 Satz 1 eingerichteten Prüfungsausschusses" a.committeeMember, .fact "Ein nicht anforderungsgerechter Vorschlag für die Bestellung ist vorgelegt" a.badProposal]

def Bussgeld.rule_334_5_1_1 (a : Bussgeld) : Guard := .all [
  a.base src_334_5_1_1, .check "Die Einrichtung ist ein Kreditinstitut" (a.entity == .kreditinstitut340)]

def Bussgeld.rule_334_5_1_2 (a : Bussgeld) : Guard := .all [
  a.base src_334_5_1_2, .check "Die Einrichtung ist ein Finanzdienstleistungsinstitut" (a.entity == .finanzdienstleistung340)]

def Bussgeld.rule_334_5_1_3 (a : Bussgeld) : Guard := .all [
  a.base src_334_5_1_3, .check "Die Einrichtung ist ein Wertpapierinstitut" (a.entity == .wertpapier340)]

def Bussgeld.rule_334_5_1_4 (a : Bussgeld) : Guard := .all [
  a.base src_334_5_1_4, .check "Die Einrichtung ist ein Zahlungsinstitut" (a.entity == .zahlung)]

def Bussgeld.rule_334_5_1_5 (a : Bussgeld) : Guard := .all [
  a.base src_334_5_1_5, .check "Die Einrichtung ist ein Versicherungsunternehmen" (a.entity == .versicherung341)]

def Bussgeld.rule_334_5_1_6 (a : Bussgeld) : Guard := .all [
  a.base src_334_5_1_6, .check "Die Einrichtung ist ein Pensionsfonds" (a.entity == .pensionsfonds341)]

def Bussgeld.findings (a : Bussgeld) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "annual-accounts-form-or-content" [src_334_1_1_1_a] "Eine Vorschrift über Form oder Inhalt des Jahresabschlusses ist verletzt" a.rule_334_1_1_1_a,
   b "annual-accounts-valuation" [src_334_1_1_1_b] "Eine Vorschrift über die Bewertung im Jahresabschluss ist verletzt" a.rule_334_1_1_1_b,
   b "annual-accounts-classification" [src_334_1_1_1_c] "Eine Vorschrift über die Gliederung des Jahresabschlusses ist verletzt" a.rule_334_1_1_1_c,
   b "annual-accounts-disclosures" [src_334_1_1_1_d] "Eine Vorschrift über die Angaben in Bilanz oder Anhang ist verletzt" a.rule_334_1_1_1_d,
   b "group-accounts-scope-of-consolidation" [src_334_1_1_2_a] "Eine Vorschrift über den Konsolidierungskreis ist verletzt" a.rule_334_1_1_2_a,
   b "group-accounts-form-or-content" [src_334_1_1_2_b] "Eine Vorschrift über Inhalt oder Form des Konzernabschlusses ist verletzt" a.rule_334_1_1_2_b,
   b "group-accounts-consolidation-principles" [src_334_1_1_2_c] "Eine Vorschrift über die Konsolidierungsgrundsätze ist verletzt" a.rule_334_1_1_2_c,
   b "group-accounts-valuation" [src_334_1_1_2_d] "Eine Vorschrift über die Bewertung im Konzernabschluss ist verletzt" a.rule_334_1_1_2_d,
   b "group-accounts-associated-undertakings" [src_334_1_1_2_e] "Eine Vorschrift über assoziierte Unternehmen ist verletzt" a.rule_334_1_1_2_e,
   b "group-accounts-notes" [src_334_1_1_2_f] "Eine Vorschrift über die Angaben im Konzernanhang ist verletzt" a.rule_334_1_1_2_f,
   b "management-report-content" [src_334_1_1_3] "Eine Vorschrift über den Inhalt des Lageberichts ist verletzt" a.rule_334_1_1_3,
   b "corporate-governance-statement-content" [src_334_1_1_3a] "Eine Vorschrift über den Inhalt der Erklärung zur Unternehmensführung ist verletzt" a.rule_334_1_1_3a,
   b "group-management-report-content" [src_334_1_1_4] "Eine Vorschrift über den Inhalt des Konzernlageberichts ist verletzt" a.rule_334_1_1_4,
   b "publication-form-format-or-content" [src_334_1_1_5] "Eine Vorschrift über Form, Format oder Inhalt der Offenlegung ist verletzt" a.rule_334_1_1_5,
   b "regulation-under-section-330-referring-to-this-provision" [src_334_1_1_6] "Eine Verordnung nach § 330, die auf die Bußgeldvorschrift verweist, ist verletzt" a.rule_334_1_1_6,
   b "missing-determinations-do-not-exclude-the-offence" [src_334_1_2] "Die Zuwiderhandlung gegen § 289f Absatz 2 Nummer 4 bleibt trotz unterbliebener Festlegungen ordnungswidrig" a.rule_334_1_2,
   b "missing-determinations-do-not-exclude-the-group-offence" [src_334_1_3] "Die Zuwiderhandlung gegen § 315d bleibt trotz unterbliebener Festlegungen ordnungswidrig" a.rule_334_1_3,
   b "certificate-for-a-public-interest-entity-despite-exclusion" [src_334_2_1_1] "Der Bestätigungsvermerk bei einem Unternehmen von öffentlichem Interesse ist trotz Ausschlusses erteilt" a.rule_334_2_1_1,
   b "certificate-for-another-company-despite-exclusion" [src_334_2_1_2] "Der Bestätigungsvermerk bei einer anderen Kapitalgesellschaft ist trotz Ausschlusses erteilt" a.rule_334_2_1_2,
   b "certificate-despite-a-breach-of-the-eu-regulation" [src_334_2_2_1] "Der Bestätigungsvermerk ist trotz eines Verstoßes gegen Artikel 5 der Verordnung (EU) Nr. 537/2014 erteilt" a.rule_334_2_2_1,
   b "certificate-despite-the-bar-under-article-17" [src_334_2_2_2] "Der Bestätigungsvermerk ist trotz des Verbots nach Artikel 17 Absatz 3 der Verordnung (EU) Nr. 537/2014 erteilt" a.rule_334_2_2_2,
   b "accounts-within-the-meaning-of-the-offence" [src_334_2_3] "Der Abschluss ist ein gesetzlich zu prüfender Jahres-, Einzel- oder Konzernabschluss" a.rule_334_2_3,
   b "independence-not-monitored" [src_334_2a_1_1] "Die Unabhängigkeit des Abschlussprüfers ist nicht überwacht" a.rule_334_2a_1_1,
   b "non-compliant-recommendation" [src_334_2a_1_2] "Die Empfehlung für die Bestellung entspricht nicht den Anforderungen" a.rule_334_2a_1_2,
   b "non-compliant-proposal" [src_334_2a_1_3] "Der Vorschlag für die Bestellung entspricht nicht den Anforderungen" a.rule_334_2a_1_3,
   b "exemption-for-credit-institutions" [src_334_5_1_1] "Die Absätze 1 bis 4 gelten nicht für das Kreditinstitut" a.rule_334_5_1_1,
   b "exemption-for-financial-services-institutions" [src_334_5_1_2] "Die Absätze 1 bis 4 gelten nicht für das Finanzdienstleistungsinstitut" a.rule_334_5_1_2,
   b "exemption-for-securities-institutions" [src_334_5_1_3] "Die Absätze 1 bis 4 gelten nicht für das Wertpapierinstitut" a.rule_334_5_1_3,
   b "exemption-for-payment-institutions" [src_334_5_1_4] "Die Absätze 1 bis 4 gelten nicht für das Zahlungsinstitut" a.rule_334_5_1_4,
   b "exemption-for-insurance-undertakings" [src_334_5_1_5] "Die Absätze 1 bis 4 gelten nicht für das Versicherungsunternehmen" a.rule_334_5_1_5,
   b "exemption-for-pension-funds" [src_334_5_1_6] "Die Absätze 1 bis 4 gelten nicht für das Pensionsfonds" a.rule_334_5_1_6]


/-! ### § 334 Absätze 3 bis 4: Höhe der Geldbuße, Gesamtumsatz und Verwaltungsbehörde -/

inductive Tat where
  | abs1 | abs2n1 | abs2n2 | abs2s2 | abs2a
  deriving BEq, DecidableEq

inductive Umsatzbasis where
  | umsatzerloese277 | nettoUmsatzNational | nationaleGrundsaetze | konzernGroessterKreis | vorjahr | geschaetzt
  deriving BEq, DecidableEq

inductive Behoerde where
  | bafin | bfj | apas | sonstige
  deriving BEq, DecidableEq

/-- Höhe der Geldbuße (§ 334 Absätze 3, 3a, 3b) und zuständige Verwaltungsbehörde (Absatz 4); Beträge in Euro. -/
structure Geldbusse extends Ctx where
  tat : Tat := .abs1
  capMarket : Evidence := .unknown
  kmaInstitute : Evidence := .unknown
  fineEuro : Nat := 0
  advantageEuro : Nat := 0
  turnoverEuro : Nat := 0
  verbandsgeldbusse : Bool := false
  owig30Applied : Bool := false
  euAccounts : Bool := false
  groupRelation : Bool := false
  currentAvailable : Bool := true
  priorAvailable : Bool := true
  basis : Umsatzbasis := .umsatzerloese277
  authority : Behoerde := .sonstige

def Geldbusse.natural (a : Geldbusse) (src : String) : Guard := .all [
  a.base src, .check "Die Geldbuße trifft den Täter, nicht den Verband nach § 30 des Gesetzes über Ordnungswidrigkeiten" (!a.verbandsgeldbusse)]

def Geldbusse.association (a : Geldbusse) (src : String) : Guard := .all [
  a.base src,
  .check "Die Geldbuße wird nach § 30 des Gesetzes über Ordnungswidrigkeiten gegen die Kapitalgesellschaft verhängt" a.verbandsgeldbusse,
  .fact "Die Kapitalgesellschaft ist kapitalmarktorientiert im Sinne des § 264d" a.capMarket,
  .check "Es handelt sich um einen Fall des Absatzes 1" (a.tat == .abs1)]

def Geldbusse.rule_334_3_1_a (a : Geldbusse) : Guard := .all [
  a.natural src_334_3_1_a, .check "Es handelt sich um einen Fall des Absatzes 2 Satz 1 Nummer 1, Absatz 2 Satz 2 oder Absatz 2a" (a.tat == .abs2n1 || a.tat == .abs2s2 || a.tat == .abs2a), .check "Die Geldbuße beträgt höchstens 500 000 Euro" (a.fineEuro ≤ 500000)]

def Geldbusse.rule_334_3_1_b (a : Geldbusse) : Guard := .all [
  a.natural src_334_3_1_b, .any [.check "Es handelt sich um einen Fall des Absatzes 2 Satz 1 Nummer 2" (a.tat == .abs2n2), .all [.check "Es handelt sich um einen Fall des Absatzes 1" (a.tat == .abs1), .neg (.fact "Die Kapitalgesellschaft ist kapitalmarktorientiert im Sinne des § 264d" a.capMarket)]], .check "Die Geldbuße beträgt höchstens 50 000 Euro" (a.fineEuro ≤ 50000)]

def Geldbusse.rule_334_3_2_1 (a : Geldbusse) : Guard := .all [
  a.natural src_334_3_2_1, .check "Es handelt sich um einen Fall des Absatzes 1" (a.tat == .abs1), .fact "Die Kapitalgesellschaft ist kapitalmarktorientiert im Sinne des § 264d" a.capMarket, .check "Die Geldbuße beträgt höchstens 2 000 000 Euro" (a.fineEuro ≤ 2000000)]

def Geldbusse.rule_334_3_2_2 (a : Geldbusse) : Guard := .all [
  a.natural src_334_3_2_2, .check "Es handelt sich um einen Fall des Absatzes 1" (a.tat == .abs1), .fact "Die Kapitalgesellschaft ist kapitalmarktorientiert im Sinne des § 264d" a.capMarket, .check "Die Geldbuße beträgt höchstens das Zweifache des wirtschaftlichen Vorteils" (a.fineEuro ≤ 2 * a.advantageEuro)]

def Geldbusse.rule_334_3_2 (a : Geldbusse) : Guard := .all [
  a.natural src_334_3_2, .check "Es handelt sich um einen Fall des Absatzes 1" (a.tat == .abs1), .fact "Die Kapitalgesellschaft ist kapitalmarktorientiert im Sinne des § 264d" a.capMarket, .any [a.rule_334_3_2_1, a.rule_334_3_2_2]]

def Geldbusse.rule_334_3a_1_1 (a : Geldbusse) : Guard := .all [
  a.association src_334_3a_1_1, .check "Die Geldbuße beträgt höchstens 10 000 000 Euro" (a.fineEuro ≤ 10000000)]

def Geldbusse.rule_334_3a_1_2 (a : Geldbusse) : Guard := .all [
  a.association src_334_3a_1_2, .check "Die Geldbuße beträgt höchstens 5 vom Hundert des Gesamtumsatzes" (a.fineEuro * 100 ≤ 5 * a.turnoverEuro)]

def Geldbusse.rule_334_3a_1_3 (a : Geldbusse) : Guard := .all [
  a.association src_334_3a_1_3, .check "Die Geldbuße beträgt höchstens das Zweifache des wirtschaftlichen Vorteils" (a.fineEuro ≤ 2 * a.advantageEuro)]

def Geldbusse.rule_334_3a_1 (a : Geldbusse) : Guard := .all [
  a.association src_334_3a_1, .any [a.rule_334_3a_1_1, a.rule_334_3a_1_2, a.rule_334_3a_1_3]]

def Geldbusse.rule_334_3a_2 (a : Geldbusse) : Guard := .all [
  a.base src_334_3a_2, .check "Es handelt sich um einen Fall des Absatzes 2 Satz 1 Nummer 1 oder Satz 2" (a.tat == .abs2n1 || a.tat == .abs2s2), .check "Die Geldbuße wird nach § 30 des Gesetzes über Ordnungswidrigkeiten gegen die Kapitalgesellschaft verhängt" (a.verbandsgeldbusse), .check "§ 30 Absatz 2 Satz 3 des Gesetzes über Ordnungswidrigkeiten ist angewandt" (a.owig30Applied)]

def Geldbusse.rule_334_3b_1_1 (a : Geldbusse) : Guard := .all [
  a.base src_334_3b_1_1, .check "Der Jahresabschluss ist nach der Richtlinie 2013/34/EU aufgestellt" (a.euAccounts), .check "Die Gesellschaft ist weder Mutter- noch Tochterunternehmen" (!a.groupRelation), .check "Maßgeblich sind die Umsatzerlöse oder Nettoumsatzerlöse" (a.basis == .umsatzerloese277 || a.basis == .nettoUmsatzNational)]

def Geldbusse.rule_334_3b_1_2 (a : Geldbusse) : Guard := .all [
  a.base src_334_3b_1_2, .check "Der Jahresabschluss ist nicht nach der Richtlinie 2013/34/EU aufgestellt" (!a.euAccounts), .check "Die Gesellschaft ist weder Mutter- noch Tochterunternehmen" (!a.groupRelation), .check "Maßgeblich ist der Umsatz nach nationalen Rechnungslegungsgrundsätzen" (a.basis == .nationaleGrundsaetze)]

def Geldbusse.rule_334_3b_2 (a : Geldbusse) : Guard := .all [
  a.base src_334_3b_2, .check "Die Gesellschaft ist Mutter- oder Tochterunternehmen" (a.groupRelation), .check "Maßgeblich ist der Gesamtumsatz des größten Konzernkreises" (a.basis == .konzernGroessterKreis)]

def Geldbusse.rule_334_3b_3_1 (a : Geldbusse) : Guard := .all [
  a.base src_334_3b_3_1, .check "Der Abschluss des maßgeblichen Geschäftsjahrs ist nicht verfügbar" (!a.currentAvailable), .check "Der Abschluss des Vorjahrs ist verfügbar" (a.priorAvailable), .check "Maßgeblich ist der Abschluss des Vorjahrs" (a.basis == .vorjahr)]

def Geldbusse.rule_334_3b_3_2 (a : Geldbusse) : Guard := .all [
  a.base src_334_3b_3_2, .check "Der Abschluss des maßgeblichen Geschäftsjahrs ist nicht verfügbar" (!a.currentAvailable), .check "Der Abschluss des Vorjahrs ist nicht verfügbar" (!a.priorAvailable), .check "Der Gesamtumsatz ist geschätzt" (a.basis == .geschaetzt)]

def Geldbusse.rule_334_4_1 (a : Geldbusse) : Guard := .all [
  a.base src_334_4_1, .check "Es handelt sich um einen Fall des Absatzes 1" (a.tat == .abs1), .any [.fact "Die Kapitalgesellschaft ist kapitalmarktorientiert im Sinne des § 264d" a.capMarket, .fact "Die Gesellschaft ist ein Institut nach § 37 Absatz 1 Satz 1 des Kryptomärkteaufsichtsgesetzes" a.kmaInstitute], .check "Die Bundesanstalt für Finanzdienstleistungsaufsicht führt das Verfahren" (a.authority == .bafin)]

def Geldbusse.rule_334_4_2_a (a : Geldbusse) : Guard := .all [
  a.base src_334_4_2_a, .check "Es handelt sich um einen Fall des Absatzes 1" (a.tat == .abs1), .neg (.fact "Die Kapitalgesellschaft ist kapitalmarktorientiert im Sinne des § 264d" a.capMarket), .neg (.fact "Die Gesellschaft ist ein Institut nach § 37 Absatz 1 Satz 1 des Kryptomärkteaufsichtsgesetzes" a.kmaInstitute), .check "Das Bundesamt für Justiz führt das Verfahren" (a.authority == .bfj)]

def Geldbusse.rule_334_4_2_b (a : Geldbusse) : Guard := .all [
  a.base src_334_4_2_b, .check "Es handelt sich um einen Fall des Absatzes 2a" (a.tat == .abs2a), .check "Das Bundesamt für Justiz führt das Verfahren" (a.authority == .bfj)]

def Geldbusse.rule_334_4_3 (a : Geldbusse) : Guard := .all [
  a.base src_334_4_3, .check "Es handelt sich um einen Fall des Absatzes 2" (a.tat == .abs2n1 || a.tat == .abs2n2 || a.tat == .abs2s2), .check "Die Abschlussprüferaufsichtsstelle führt das Verfahren" (a.authority == .apas)]

def Geldbusse.findings (a : Geldbusse) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "up-to-500000-euro" [src_334_3_1_a] "Die Geldbuße beträgt höchstens 500 000 Euro" a.rule_334_3_1_a,
   b "up-to-50000-euro" [src_334_3_1_b] "Die Geldbuße beträgt höchstens 50 000 Euro" a.rule_334_3_1_b,
   b "two-million-euro" [src_334_3_2_1] "Die Geldbuße beträgt höchstens 2 Millionen Euro" a.rule_334_3_2_1,
   b "twice-the-economic-advantage" [src_334_3_2_2] "Die Geldbuße beträgt höchstens das Zweifache des wirtschaftlichen Vorteils" a.rule_334_3_2_2,
   b "capital-market-companies-the-higher-of-two-amounts" [src_334_3_2] "Bei kapitalmarktorientierten Gesellschaften beträgt die Geldbuße höchstens den höheren von zwei Millionen Euro und dem Zweifachen des Vorteils" a.rule_334_3_2,
   b "ten-million-euro" [src_334_3a_1_1] "Die Verbandsgeldbuße beträgt höchstens 10 Millionen Euro" a.rule_334_3a_1_1,
   b "five-percent-of-annual-turnover" [src_334_3a_1_2] "Die Verbandsgeldbuße beträgt höchstens 5 Prozent des Gesamtumsatzes" a.rule_334_3a_1_2,
   b "twice-the-economic-advantage-of-the-association" [src_334_3a_1_3] "Die Verbandsgeldbuße beträgt höchstens das Zweifache des wirtschaftlichen Vorteils" a.rule_334_3a_1_3,
   b "association-fine-the-highest-of-three-amounts" [src_334_3a_1] "Die Verbandsgeldbuße beträgt höchstens den höchsten von drei Beträgen" a.rule_334_3a_1,
   b "section-30-owig-applies-in-the-certificate-cases" [src_334_3a_2] "In den Fällen des Bestätigungsvermerks ist § 30 Absatz 2 Satz 3 des Gesetzes über Ordnungswidrigkeiten angewandt" a.rule_334_3a_2,
   b "turnover-of-eu-accounts" [src_334_3b_1_1] "Maßgeblich ist der Betrag der Umsatzerlöse nach § 277 Absatz 1 oder der Nettoumsatzerlöse" a.rule_334_3b_1_1,
   b "turnover-under-national-accounting-rules" [src_334_3b_1_2] "Maßgeblich ist der Umsatz nach den nationalen Rechnungslegungsgrundsätzen" a.rule_334_3b_1_2,
   b "group-turnover-of-the-largest-group" [src_334_3b_2] "Maßgeblich ist der Gesamtumsatz im Konzernabschluss des größten Kreises" a.rule_334_3b_2,
   b "preceding-year-where-the-current-accounts-are-unavailable" [src_334_3b_3_1] "Fehlt der Abschluss des Geschäftsjahrs, ist der des Vorjahrs maßgeblich" a.rule_334_3b_3_1,
   b "estimate-where-no-accounts-are-available" [src_334_3b_3_2] "Fehlt auch der Abschluss des Vorjahrs, kann der Gesamtumsatz geschätzt werden" a.rule_334_3b_3_2,
   b "financial-supervisory-authority" [src_334_4_1] "Verwaltungsbehörde ist die Bundesanstalt für Finanzdienstleistungsaufsicht" a.rule_334_4_1,
   b "federal-office-of-justice-for-other-cases-of-paragraph-1" [src_334_4_2_a] "Verwaltungsbehörde ist das Bundesamt für Justiz in den übrigen Fällen des Absatzes 1" a.rule_334_4_2_a,
   b "federal-office-of-justice-for-committee-cases" [src_334_4_2_b] "Verwaltungsbehörde ist das Bundesamt für Justiz in den Fällen des Absatzes 2a" a.rule_334_4_2_b,
   b "auditor-oversight-body" [src_334_4_3] "Verwaltungsbehörde ist die Abschlussprüferaufsichtsstelle in den Fällen des Absatzes 2" a.rule_334_4_3]


/-! ### § 335: Festsetzung von Ordnungsgeld -/

inductive Pflichtart where
  | offenlegung325 | hauptniederlassung325a | sonstige
  deriving BEq, DecidableEq

inductive Adressat where
  | gesellschaft | mitglied
  deriving BEq, DecidableEq

/-- Ordnungsgeldverfahren nach § 335. Beträge in Euro, Fristen in Tagen, Zeiträume in Monaten. -/
structure Ordnungsgeld extends Ctx where
  duty : Pflichtart := .sonstige
  capCompany : Evidence := .unknown
  organMember : Evidence := .unknown
  notFollowed : Evidence := .unknown
  bfj : Bool := false
  againstCompany : Bool := false
  precedingDutyOpen : Bool := false
  capMarket : Evidence := .unknown
  addressee : Adressat := .gesellschaft
  fineEuro : Nat := 0
  advantageEuro : Nat := 0
  turnoverEuro : Nat := 0
  reduced : Bool := false
  discretion : Bool := false
  priorConsidered : Bool := false
  threatFixedAmount : Bool := false
  deadlineDays : Nat := 0
  costsImposed : Bool := false
  objectionFiled : Bool := false
  objectionSuspends : Bool := false
  daysSinceThreat : Nat := 0
  complied : Bool := false
  fixedAndRepeated : Bool := false
  lateFulfilment : Bool := false
  microUse : Evidence := .unknown
  small : Evidence := .unknown
  threatenedEuro : Nat := 0
  ceilingEuro : Nat := 0
  slightExceed : Bool := false
  earlierOnly : Bool := false
  applied : Bool := false
  faultless : Evidence := .unknown
  applicationDays : Nat := 0
  applicationWritten : Bool := false
  catchUpDays : Nat := 0
  monthsSinceExpiry : Nat := 0
  caughtUp : Bool := false
  classificationUnknown : Evidence := .unknown
  indicationRequested : Bool := false
  indicationOmitted : Bool := false
  reliefsPresumedUnavailable : Bool := false

def Ordnungsgeld.proceeding (a : Ordnungsgeld) (src : String) : Guard := .all [
  a.base src,
  .fact "Es handelt sich um eine Kapitalgesellschaft" a.capCompany,
  .fact "Die Offenlegungspflicht ist nicht befolgt" a.notFollowed,
  .check "Das Bundesamt für Justiz führt das Verfahren" a.bfj]

def Ordnungsgeld.rule_335_1_1_1 (a : Ordnungsgeld) : Guard := .all [
  a.proceeding src_335_1_1_1, .fact "Der Adressat ist Mitglied des vertretungsberechtigten Organs oder die angemeldete Person" a.organMember, .check "Die Pflicht nach § 325 ist nicht befolgt" (a.duty == .offenlegung325)]

def Ordnungsgeld.rule_335_1_1_2 (a : Ordnungsgeld) : Guard := .all [
  a.proceeding src_335_1_1_2, .fact "Der Adressat ist Mitglied des vertretungsberechtigten Organs oder die angemeldete Person" a.organMember, .check "Die Pflicht nach § 325a ist nicht befolgt" (a.duty == .hauptniederlassung325a)]

def Ordnungsgeld.rule_335_1_2 (a : Ordnungsgeld) : Guard := .all [
  a.proceeding src_335_1_2, .check "Das Verfahren richtet sich gegen die Kapitalgesellschaft" (a.againstCompany), .check "Die Pflicht nach § 325 oder § 325a ist nicht befolgt" (a.duty != .sonstige)]

def Ordnungsgeld.rule_335_1_3 (a : Ordnungsgeld) : Guard := .all [
  a.proceeding src_335_1_3, .check "Die Pflicht nach § 325 oder § 325a ist nicht befolgt" (a.duty != .sonstige), .check "Eine vorausgehende Pflicht ist noch nicht erfüllt" (a.precedingDutyOpen)]

def Ordnungsgeld.rule_335_1_4 (a : Ordnungsgeld) : Guard := .all [
  a.proceeding src_335_1_4, .neg (.fact "Die Kapitalgesellschaft ist kapitalmarktorientiert im Sinne des § 264d" a.capMarket), .any [.check "Das Ordnungsgeld ist nach Absatz 4 herabgesetzt" (a.reduced), .check "Das Ordnungsgeld liegt zwischen 2 500 und 25 000 Euro" (2500 ≤ a.fineEuro && a.fineEuro ≤ 25000)]]

def Ordnungsgeld.rule_335_1a_1_1 (a : Ordnungsgeld) : Guard := .all [
  a.base src_335_1a_1_1, .fact "Es handelt sich um eine Kapitalgesellschaft" a.capCompany, .fact "Die Kapitalgesellschaft ist kapitalmarktorientiert im Sinne des § 264d" a.capMarket, .fact "Die Offenlegungspflicht ist nicht befolgt" a.notFollowed, .check "Das Ordnungsgeld wird nicht einem Mitglied des Vertretungsorgans angedroht" (a.addressee == .gesellschaft), .check "Das Ordnungsgeld beträgt höchstens 10 000 000 Euro" (a.fineEuro ≤ 10000000)]

def Ordnungsgeld.rule_335_1a_1_2 (a : Ordnungsgeld) : Guard := .all [
  a.base src_335_1a_1_2, .fact "Es handelt sich um eine Kapitalgesellschaft" a.capCompany, .fact "Die Kapitalgesellschaft ist kapitalmarktorientiert im Sinne des § 264d" a.capMarket, .fact "Die Offenlegungspflicht ist nicht befolgt" a.notFollowed, .check "Das Ordnungsgeld wird nicht einem Mitglied des Vertretungsorgans angedroht" (a.addressee == .gesellschaft), .check "Das Ordnungsgeld beträgt höchstens 5 vom Hundert des Gesamtumsatzes" (a.fineEuro * 100 ≤ 5 * a.turnoverEuro)]

def Ordnungsgeld.rule_335_1a_1_3 (a : Ordnungsgeld) : Guard := .all [
  a.base src_335_1a_1_3, .fact "Es handelt sich um eine Kapitalgesellschaft" a.capCompany, .fact "Die Kapitalgesellschaft ist kapitalmarktorientiert im Sinne des § 264d" a.capMarket, .fact "Die Offenlegungspflicht ist nicht befolgt" a.notFollowed, .check "Das Ordnungsgeld wird nicht einem Mitglied des Vertretungsorgans angedroht" (a.addressee == .gesellschaft), .check "Das Ordnungsgeld beträgt höchstens das Zweifache des Vorteils" (a.fineEuro ≤ 2 * a.advantageEuro)]

def Ordnungsgeld.rule_335_1a_1 (a : Ordnungsgeld) : Guard := .all [
  a.base src_335_1a_1, .fact "Es handelt sich um eine Kapitalgesellschaft" a.capCompany, .fact "Die Kapitalgesellschaft ist kapitalmarktorientiert im Sinne des § 264d" a.capMarket, .fact "Die Offenlegungspflicht ist nicht befolgt" a.notFollowed, .any [a.rule_335_1a_1_1, a.rule_335_1a_1_2, a.rule_335_1a_1_3]]

def Ordnungsgeld.rule_335_1a_2_1 (a : Ordnungsgeld) : Guard := .all [
  a.base src_335_1a_2_1, .fact "Es handelt sich um eine Kapitalgesellschaft" a.capCompany, .fact "Die Kapitalgesellschaft ist kapitalmarktorientiert im Sinne des § 264d" a.capMarket, .fact "Die Offenlegungspflicht ist nicht befolgt" a.notFollowed, .check "Das Ordnungsgeld wird einem Mitglied des Vertretungsorgans angedroht" (a.addressee == .mitglied), .check "Das Ordnungsgeld beträgt höchstens 2 000 000 Euro" (a.fineEuro ≤ 2000000)]

def Ordnungsgeld.rule_335_1a_2_2 (a : Ordnungsgeld) : Guard := .all [
  a.base src_335_1a_2_2, .fact "Es handelt sich um eine Kapitalgesellschaft" a.capCompany, .fact "Die Kapitalgesellschaft ist kapitalmarktorientiert im Sinne des § 264d" a.capMarket, .fact "Die Offenlegungspflicht ist nicht befolgt" a.notFollowed, .check "Das Ordnungsgeld wird einem Mitglied des Vertretungsorgans angedroht" (a.addressee == .mitglied), .check "Das Ordnungsgeld beträgt höchstens das Zweifache des Vorteils" (a.fineEuro ≤ 2 * a.advantageEuro)]

def Ordnungsgeld.rule_335_1a_2 (a : Ordnungsgeld) : Guard := .all [
  a.base src_335_1a_2, .fact "Es handelt sich um eine Kapitalgesellschaft" a.capCompany, .fact "Die Kapitalgesellschaft ist kapitalmarktorientiert im Sinne des § 264d" a.capMarket, .fact "Die Offenlegungspflicht ist nicht befolgt" a.notFollowed, .check "Das Ordnungsgeld wird einem Mitglied des Vertretungsorgans angedroht" (a.addressee == .mitglied), .any [a.rule_335_1a_2_1, a.rule_335_1a_2_2]]

def Ordnungsgeld.rule_335_1c_1 (a : Ordnungsgeld) : Guard := .all [
  a.base src_335_1c_1, .check "Dem Bundesamt steht Ermessen bei der Höhe zu" (a.discretion), .check "Frühere Verstöße sind berücksichtigt" (a.priorConsidered)]

def Ordnungsgeld.rule_335_3_1 (a : Ordnungsgeld) : Guard := .all [
  a.proceeding src_335_3_1, .check "Das Ordnungsgeld ist in bestimmter Höhe angedroht" (a.threatFixedAmount), .check "Die Frist beträgt sechs Wochen (42 Tage)" (a.deadlineDays == 42)]

def Ordnungsgeld.rule_335_3_2 (a : Ordnungsgeld) : Guard := .all [
  a.proceeding src_335_3_2, .check "Das Ordnungsgeld ist in bestimmter Höhe angedroht" (a.threatFixedAmount), .check "Die Kosten des Verfahrens sind zugleich auferlegt" (a.costsImposed)]

def Ordnungsgeld.rule_335_3_4 (a : Ordnungsgeld) : Guard := .all [
  a.proceeding src_335_3_4, .check "Gegen die Androhung ist Einspruch eingelegt" (a.objectionFiled), .check "Der Einspruch hat keine aufschiebende Wirkung" (!a.objectionSuspends)]

def Ordnungsgeld.rule_335_4_1 (a : Ordnungsgeld) : Guard := .all [
  a.proceeding src_335_4_1, .check "Die Pflicht ist nicht erfüllt und die Unterlassung nicht durch Einspruch gerechtfertigt" (!a.complied), .check "Seit Zugang der Androhung sind mehr als 42 Tage vergangen" (42 < a.daysSinceThreat), .check "Das Ordnungsgeld ist festgesetzt und die Verfügung wiederholt" (a.fixedAndRepeated)]

def Ordnungsgeld.rule_335_4_2_1 (a : Ordnungsgeld) : Guard := .all [
  a.base src_335_4_2_1, .fact "Es handelt sich um eine Kapitalgesellschaft" a.capCompany, .check "Die Pflicht ist erst nach Ablauf der Sechswochenfrist erfüllt" (a.lateFulfilment), .fact "Es ist vom Recht der Kleinstkapitalgesellschaft nach § 326 Absatz 2 Gebrauch gemacht" a.microUse, .check "Das Ordnungsgeld beträgt 500 Euro" (a.fineEuro == 500)]

def Ordnungsgeld.rule_335_4_2_2 (a : Ordnungsgeld) : Guard := .all [
  a.base src_335_4_2_2, .fact "Es handelt sich um eine Kapitalgesellschaft" a.capCompany, .check "Die Pflicht ist erst nach Ablauf der Sechswochenfrist erfüllt" (a.lateFulfilment), .fact "Es handelt sich um eine kleine Kapitalgesellschaft im Sinne des § 267 Absatz 1" a.small, .neg (.fact "Es ist vom Recht der Kleinstkapitalgesellschaft nach § 326 Absatz 2 Gebrauch gemacht" a.microUse), .check "Das Ordnungsgeld beträgt 1 000 Euro" (a.fineEuro == 1000)]

def Ordnungsgeld.rule_335_4_2_3 (a : Ordnungsgeld) : Guard := .all [
  a.base src_335_4_2_3, .fact "Es handelt sich um eine Kapitalgesellschaft" a.capCompany, .check "Die Pflicht ist erst nach Ablauf der Sechswochenfrist erfüllt" (a.lateFulfilment), .check "Ein höheres Ordnungsgeld als 2 500 Euro ist angedroht" (2500 < a.threatenedEuro), .neg (.fact "Es ist vom Recht der Kleinstkapitalgesellschaft nach § 326 Absatz 2 Gebrauch gemacht" a.microUse), .neg (.fact "Es handelt sich um eine kleine Kapitalgesellschaft im Sinne des § 267 Absatz 1" a.small), .check "Das Ordnungsgeld beträgt 2 500 Euro" (a.fineEuro == 2500)]

def Ordnungsgeld.rule_335_4_2_4 (a : Ordnungsgeld) : Guard := .all [
  a.base src_335_4_2_4, .fact "Es handelt sich um eine Kapitalgesellschaft" a.capCompany, .check "Die Pflicht ist erst nach Ablauf der Sechswochenfrist erfüllt" (a.lateFulfilment), .check "Die Sechswochenfrist ist nur geringfügig überschritten" (a.slightExceed), .check "Das Ordnungsgeld liegt unter dem sonst maßgeblichen Betrag" (a.fineEuro < a.ceilingEuro)]

def Ordnungsgeld.rule_335_4_3 (a : Ordnungsgeld) : Guard := .all [
  a.base src_335_4_3, .check "Das Ordnungsgeld ist herabgesetzt" (a.reduced), .check "Berücksichtigt sind nur Umstände vor der Entscheidung" (a.earlierOnly)]

def Ordnungsgeld.rule_335_5_1 (a : Ordnungsgeld) : Guard := .all [
  a.base src_335_5_1, .fact "Die Beteiligten waren unverschuldet an der Einhaltung der Sechswochenfrist gehindert" a.faultless, .check "Wiedereinsetzung ist beantragt" (a.applied)]

def Ordnungsgeld.rule_335_5_4 (a : Ordnungsgeld) : Guard := .all [
  a.base src_335_5_4, .check "Wiedereinsetzung ist beantragt" (a.applied), .check "Der Antrag ist binnen 14 Tagen nach Wegfall des Hindernisses gestellt" (a.applicationDays ≤ 14), .check "Der Antrag ist schriftlich gestellt" (a.applicationWritten)]

def Ordnungsgeld.rule_335_5_6 (a : Ordnungsgeld) : Guard := .all [
  a.base src_335_5_6, .check "Wiedereinsetzung ist beantragt" (a.applied), .check "Die Handlung ist binnen 42 Tagen nach Wegfall des Hindernisses nachgeholt" (a.catchUpDays ≤ 42)]

def Ordnungsgeld.rule_335_5_7 (a : Ordnungsgeld) : Guard := .all [
  a.base src_335_5_7, .check "Seit Ablauf der Sechswochenfrist sind mehr als 12 Monate vergangen" (12 < a.monthsSinceExpiry), .check "Wiedereinsetzung ist nicht beantragt" (!a.applied), .check "Die Handlung ist nicht nachgeholt" (!a.caughtUp)]

def Ordnungsgeld.rule_335_6_1 (a : Ordnungsgeld) : Guard := .all [
  a.base src_335_6_1, .fact "Dem Bundesamt liegen keine Anhaltspunkte über die Einstufung vor" a.classificationUnknown, .check "Die Angabe der Größenmerkmale ist aufgegeben" (a.indicationRequested)]

def Ordnungsgeld.rule_335_6_2 (a : Ordnungsgeld) : Guard := .all [
  a.base src_335_6_2, .check "Die Angabe der Größenmerkmale ist aufgegeben" (a.indicationRequested), .check "Die Angaben sind unterblieben" (a.indicationOmitted), .check "Es wird vermutet, dass Erleichterungen nicht in Anspruch genommen werden können" (a.reliefsPresumedUnavailable)]

def Ordnungsgeld.findings (a : Ordnungsgeld) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "proceeding-for-breach-of-the-disclosure-duty" [src_335_1_1_1] "Das Bundesamt führt ein Ordnungsgeldverfahren wegen unterlassener Offenlegung nach § 325 durch" a.rule_335_1_1_1,
   b "proceeding-for-breach-of-the-branch-disclosure-duty" [src_335_1_1_2] "Das Bundesamt führt ein Ordnungsgeldverfahren wegen unterlassener Offenlegung nach § 325a durch" a.rule_335_1_1_2,
   b "proceeding-may-also-run-against-the-company" [src_335_1_2] "Das Verfahren wird auch gegen die Kapitalgesellschaft durchgeführt" a.rule_335_1_2,
   b "an-earlier-unfulfilled-duty-does-not-block-the-proceeding" [src_335_1_3] "Eine nicht erfüllte vorausgehende Pflicht steht dem Verfahren nicht entgegen" a.rule_335_1_3,
   b "fine-between-2500-and-25000-euro" [src_335_1_4] "Das Ordnungsgeld beträgt mindestens 2 500 und höchstens 25 000 Euro" a.rule_335_1_4,
   b "ten-million-euro" [src_335_1a_1_1] "Das Ordnungsgeld beträgt höchstens 10 Millionen Euro" a.rule_335_1a_1_1,
   b "five-percent-of-annual-turnover" [src_335_1a_1_2] "Das Ordnungsgeld beträgt höchstens 5 Prozent des Gesamtumsatzes" a.rule_335_1a_1_2,
   b "twice-the-economic-advantage" [src_335_1a_1_3] "Das Ordnungsgeld beträgt höchstens das Zweifache des wirtschaftlichen Vorteils" a.rule_335_1a_1_3,
   b "capital-market-companies-the-highest-of-three-amounts" [src_335_1a_1] "Bei kapitalmarktorientierten Gesellschaften beträgt das Ordnungsgeld höchstens den höchsten von drei Beträgen" a.rule_335_1a_1,
   b "two-million-euro" [src_335_1a_2_1] "Das gegen ein Mitglied angedrohte Ordnungsgeld beträgt höchstens 2 Millionen Euro" a.rule_335_1a_2_1,
   b "twice-the-advantage-for-a-member" [src_335_1a_2_2] "Das gegen ein Mitglied angedrohte Ordnungsgeld beträgt höchstens das Zweifache des Vorteils" a.rule_335_1a_2_2,
   b "member-of-the-board-the-higher-of-two-amounts" [src_335_1a_2] "Gegen ein Mitglied des Vertretungsorgans beträgt das Ordnungsgeld höchstens den höheren von zwei Beträgen" a.rule_335_1a_2,
   b "earlier-breaches-are-taken-into-account" [src_335_1c_1] "Frühere Verstöße sind bei der Bemessung berücksichtigt" a.rule_335_1c_1,
   b "threat-of-a-fixed-amount-with-six-weeks" [src_335_3_1] "Dem Beteiligten ist ein Ordnungsgeld in bestimmter Höhe mit einer Frist von sechs Wochen angedroht" a.rule_335_3_1,
   b "costs-are-imposed-with-the-threat" [src_335_3_2] "Mit der Androhung sind die Verfahrenskosten auferlegt" a.rule_335_3_2,
   b "objection-has-no-suspensive-effect" [src_335_3_4] "Der Einspruch gegen die Androhung hat keine aufschiebende Wirkung" a.rule_335_3_4,
   b "fine-is-fixed-after-six-weeks" [src_335_4_1] "Nach Ablauf von sechs Wochen ist das Ordnungsgeld festgesetzt und die Verfügung wiederholt" a.rule_335_4_1,
   b "reduction-to-500-euro-for-micro-companies" [src_335_4_2_1] "Bei Kleinstkapitalgesellschaften ist das Ordnungsgeld auf 500 Euro herabgesetzt" a.rule_335_4_2_1,
   b "reduction-to-1000-euro-for-small-companies" [src_335_4_2_2] "Bei kleinen Kapitalgesellschaften ist das Ordnungsgeld auf 1 000 Euro herabgesetzt" a.rule_335_4_2_2,
   b "reduction-to-2500-euro-in-other-cases" [src_335_4_2_3] "In den übrigen Fällen ist das höhere angedrohte Ordnungsgeld auf 2 500 Euro herabgesetzt" a.rule_335_4_2_3,
   b "lower-amount-where-the-deadline-is-only-slightly-exceeded" [src_335_4_2_4] "Bei geringfügiger Fristüberschreitung ist ein geringerer Betrag festgesetzt" a.rule_335_4_2_4,
   b "only-circumstances-before-the-decision-count" [src_335_4_3] "Bei der Herabsetzung zählen nur Umstände vor der Entscheidung des Bundesamtes" a.rule_335_4_3,
   b "restoration-on-application-where-without-fault" [src_335_5_1] "Bei fehlendem Verschulden ist auf Antrag Wiedereinsetzung zu gewähren" a.rule_335_5_1,
   b "application-within-two-weeks-in-writing" [src_335_5_4] "Der Antrag auf Wiedereinsetzung ist binnen zwei Wochen schriftlich gestellt" a.rule_335_5_4,
   b "omitted-act-within-six-weeks" [src_335_5_6] "Die versäumte Handlung ist binnen sechs Wochen nachgeholt" a.rule_335_5_6,
   b "no-restoration-after-one-year" [src_335_5_7] "Nach einem Jahr kann Wiedereinsetzung nicht mehr gewährt werden" a.rule_335_5_7,
   b "indication-of-size-criteria-may-be-required" [src_335_6_1] "Die Beteiligten sind zur Angabe der Größenmerkmale aufgefordert" a.rule_335_6_1,
   b "omitted-indications-presume-no-relief" [src_335_6_2] "Bei unterbliebenen Angaben wird vermutet, dass keine Erleichterungen in Anspruch genommen werden können" a.rule_335_6_2]


/-! ### § 335a: Beschwerde gegen die Festsetzung von Ordnungsgeld -/

inductive Entscheidung where
  | festsetzung | einspruchVerworfen | wiedereinsetzungVerworfen | androhung | sonstige
  deriving BEq, DecidableEq

inductive Gericht where
  | landgerichtSitzBundesamt | sonstige
  deriving BEq, DecidableEq

/-- Beschwerde und Rechtsbeschwerde nach § 335a. Fristen in Tagen. -/
structure Beschwerde extends Ctx where
  decision : Entscheidung := .sonstige
  suspensive : Bool := false
  complaintDays : Nat := 0
  court : Gericht := .sonstige
  admitted : Bool := false
  lawyerBeforeHigherCourt : Bool := false
  partyIsBundesamt : Bool := false

def Beschwerde.rule_335a_1_1 (a : Beschwerde) : Guard := .all [
  a.base src_335a_1_1, .check "Die Entscheidung setzt Ordnungsgeld fest oder verwirft Einspruch oder Wiedereinsetzungsantrag" (a.decision == .festsetzung || a.decision == .einspruchVerworfen || a.decision == .wiedereinsetzungVerworfen)]

def Beschwerde.rule_335a_1_2 (a : Beschwerde) : Guard := .all [
  a.base src_335a_1_2, .check "Die Beschwerde richtet sich gegen die Festsetzung eines Ordnungsgeldes" (a.decision == .festsetzung), .check "Die Beschwerde hat aufschiebende Wirkung" (a.suspensive)]

def Beschwerde.rule_335a_2_1_1 (a : Beschwerde) : Guard := .all [
  a.base src_335a_2_1_1, .check "Die Beschwerde ist binnen 14 Tagen eingelegt" (a.complaintDays ≤ 14)]

def Beschwerde.rule_335a_2_1_2 (a : Beschwerde) : Guard := .all [
  a.base src_335a_2_1_2, .check "Das Landgericht am Sitz des Bundesamtes entscheidet" (a.court == .landgerichtSitzBundesamt)]

def Beschwerde.rule_335a_3_1 (a : Beschwerde) : Guard := .all [
  a.base src_335a_3_1, .check "Das Landgericht hat die Rechtsbeschwerde zugelassen" (a.admitted)]

def Beschwerde.rule_335a_3_5 (a : Beschwerde) : Guard := .all [
  a.base src_335a_3_5, .check "Der Beteiligte ist durch einen Rechtsanwalt vertreten oder ist das Bundesamt" (a.lawyerBeforeHigherCourt || a.partyIsBundesamt)]

def Beschwerde.findings (a : Beschwerde) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "complaint-lies-against-the-decision" [src_335a_1_1] "Gegen die Festsetzung oder die Verwerfung von Einspruch oder Wiedereinsetzungsantrag findet die Beschwerde statt" a.rule_335a_1_1,
   b "complaint-has-suspensive-effect" [src_335a_1_2] "Die Beschwerde gegen die Festsetzung hat aufschiebende Wirkung" a.rule_335a_1_2,
   b "complaint-within-two-weeks" [src_335a_2_1_1] "Die Beschwerde ist binnen zwei Wochen eingelegt" a.rule_335a_2_1_1,
   b "regional-court-at-the-seat-of-the-office" [src_335a_2_1_2] "Über die Beschwerde entscheidet das Landgericht am Sitz des Bundesamtes" a.rule_335a_2_1_2,
   b "appeal-on-a-point-of-law-only-if-admitted" [src_335a_3_1] "Die Rechtsbeschwerde ist statthaft, weil das Landgericht sie zugelassen hat" a.rule_335a_3_1,
   b "lawyer-required-before-the-higher-regional-court" [src_335a_3_5] "Vor dem Oberlandesgericht ist ein Rechtsanwalt bestellt, außer für das Bundesamt" a.rule_335a_3_5]


/-! ### § 335b: Anwendung auf bestimmte offene Handelsgesellschaften und Kommanditgesellschaften -/

inductive Gegner where
  | gesellschafter | organPhg | gesellschaft | sonstige
  deriving BEq, DecidableEq

/-- Erstreckung der Straf-, Bußgeld- und Ordnungsgeldvorschriften auf Gesellschaften nach § 264a Absatz 1 (§ 335b). -/
structure Erstreckung extends Ctx where
  ohgKg : Evidence := .unknown
  provision : Nat := 0
  proceedingAgainst : Gegner := .sonstige
  s335aApplied : Bool := false

def Erstreckung.rule_335b_1 (a : Erstreckung) : Guard := .all [
  a.base src_335b_1, .fact "Es handelt sich um eine offene Handelsgesellschaft oder Kommanditgesellschaft im Sinn des § 264a Absatz 1" a.ohgKg, .check "Angewandt ist eine der Vorschriften der §§ 331 bis 335" (331 ≤ a.provision && a.provision ≤ 335)]

def Erstreckung.rule_335b_2 (a : Erstreckung) : Guard := .all [
  a.base src_335b_2, .fact "Es handelt sich um eine offene Handelsgesellschaft oder Kommanditgesellschaft im Sinn des § 264a Absatz 1" a.ohgKg, .check "Das Verfahren richtet sich gegen die persönlich haftenden Gesellschafter oder die Mitglieder ihrer Organe" (a.proceedingAgainst == .gesellschafter || a.proceedingAgainst == .organPhg)]

def Erstreckung.rule_335b_3 (a : Erstreckung) : Guard := .all [
  a.base src_335b_3, .fact "Es handelt sich um eine offene Handelsgesellschaft oder Kommanditgesellschaft im Sinn des § 264a Absatz 1" a.ohgKg, .check "Das Verfahren richtet sich gegen die offene Handelsgesellschaft oder Kommanditgesellschaft" (a.proceedingAgainst == .gesellschaft)]

def Erstreckung.rule_335b_4 (a : Erstreckung) : Guard := .all [
  a.base src_335b_4, .fact "Es handelt sich um eine offene Handelsgesellschaft oder Kommanditgesellschaft im Sinn des § 264a Absatz 1" a.ohgKg, .check "§ 335a ist entsprechend angewandt" (a.s335aApplied)]

def Erstreckung.findings (a : Erstreckung) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "criminal-and-fine-provisions-apply-to-partnerships" [src_335b_1] "Die Straf-, Bußgeld- und Ordnungsgeldvorschriften gelten auch für Gesellschaften nach § 264a Absatz 1" a.rule_335b_1,
   b "proceeding-against-the-personally-liable-partners" [src_335b_2] "Das Ordnungsgeldverfahren richtet sich gegen die persönlich haftenden Gesellschafter oder deren Organmitglieder" a.rule_335b_2,
   b "proceeding-may-also-run-against-the-partnership" [src_335b_3] "Das Verfahren richtet sich auch gegen die Gesellschaft" a.rule_335b_3,
   b "section-335a-applies-accordingly" [src_335b_4] "§ 335a ist entsprechend angewandt" a.rule_335b_4]


/-! ### § 335c: Mitteilungen an die Abschlussprüferaufsichtsstelle -/

inductive Straftat where
  | s332 | s333 | s333a | sonstige
  deriving BEq, DecidableEq

/-- Mitteilungspflichten nach § 335c. -/
structure Mitteilung extends Ctx where
  fineUnder2a : Evidence := .unknown
  transmittedFines : Bool := false
  offence : Straftat := .sonstige
  publicProsecution : Bool := false
  decisionTransmitted : Bool := false
  appealFiled : Bool := false
  appealNoted : Bool := false

def Mitteilung.rule_335c_1_1 (a : Mitteilung) : Guard := .all [
  a.base src_335c_1_1, .fact "Es besteht eine Bußgeldentscheidung nach § 334 Absatz 2a" a.fineUnder2a, .check "Die Entscheidungen sind der Abschlussprüferaufsichtsstelle übermittelt" (a.transmittedFines)]

def Mitteilung.rule_335c_2_1 (a : Mitteilung) : Guard := .all [
  a.base src_335c_2_1, .check "Gegenstand ist eine Straftat nach § 332, § 333 oder § 333a" (a.offence != .sonstige), .check "Die öffentliche Klage ist erhoben" (a.publicProsecution), .check "Die abschließende Entscheidung ist übermittelt" (a.decisionTransmitted)]

def Mitteilung.rule_335c_2_2 (a : Mitteilung) : Guard := .all [
  a.base src_335c_2_2, .check "Gegenstand ist eine Straftat nach § 332, § 333 oder § 333a" (a.offence != .sonstige), .check "Die öffentliche Klage ist erhoben" (a.publicProsecution), .check "Gegen die Entscheidung ist ein Rechtsmittel eingelegt" (a.appealFiled), .check "Die Entscheidung ist unter Hinweis auf das Rechtsmittel übermittelt" (a.decisionTransmitted && a.appealNoted)]

def Mitteilung.findings (a : Mitteilung) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "federal-office-of-justice-transmits-fine-decisions" [src_335c_1_1] "Alle Bußgeldentscheidungen nach § 334 Absatz 2a sind der Abschlussprüferaufsichtsstelle übermittelt" a.rule_335c_1_1,
   b "prosecution-transmits-the-concluding-decision" [src_335c_2_1] "Die abschließende Entscheidung ist der Abschlussprüferaufsichtsstelle übermittelt" a.rule_335c_2_1,
   b "transmission-with-a-note-on-the-appeal" [src_335c_2_2] "Die Entscheidung ist mit Hinweis auf das Rechtsmittel übermittelt" a.rule_335c_2_2]


namespace Examples

def evaluation : Moment := ⟨date("2026-12-15"), 0⟩

def ctx : Ctx :=
  { name := "Jahresabschluss 2025", atTime := evaluation, pinnedVersionApplies := .yes }

def b_erm : Ermaechtigung :=
  { ctx with
    entity := .kapitalgesellschaft, branchDeviates := .yes, byRegulation := true, agreementJustizFinanzWirtschaft := true, equivalentToLarge := true,
    exceedsLaw := false, euBased := false, permitsAccountForm := true, kwgExempt := .no, branchTreatedAsInstitution := .yes, agreementFinance := true,
    consultsBundesbank := true, bundesratConsent := true }

def b_dar : Darstellung :=
  { ctx with
    capCompany := .yes, organMember := .yes, supervisoryBoard := .yes, subsidiaryRepresentative := .yes, misstatesCompany := .yes,
    disclosesMisstatedSeparate := .yes, misstatesGroup := .yes, disclosesMisstatedGroup := .yes, falseInfoToAuditor := .yes, mens := .vorsatz,
    imposedMonths := 36, falseAffirmation := .yes, affirmationNorm := .s264 }

def b_ber : Bericht :=
  { ctx with
    role := .pruefer, auditedCapCompany := .yes, misreported := .yes, concealed := .yes, wrongCertificate := .yes, pie := .yes, mens := .vorsatz,
    imposedMonths := 36, forPay := true, enrichOrHarm := true }

def b_geh : Geheimnis :=
  { ctx with
    knownAsAuditor := .yes, secret := .yes, disclosed := .yes, exploited := .yes, unauthorised := .yes, forPay := true, enrichOrHarm := false,
    mens := .vorsatz, imposedMonths := 12, complaint := true }

def b_aus : Ausschuss :=
  { ctx with
    member := .yes, act2a := .yes, advantage := true, repeated := true, mens := .vorsatz, imposedMonths := 12 }

def b_bus : Bussgeld :=
  { ctx with
    entity := .sonstige, capCompany := .yes, organMember := .yes, registeredPerson := .yes, mens := .vorsatz, v1a := .yes, v1b := .yes, v1c := .yes, v1d := .yes,
    v2a := .yes, v2b := .yes, v2c := .yes, v2d := .yes, v2e := .yes, v2f := .yes, v3 := .yes, v3a := .yes, v4 := .yes, v5 := .yes, v6 := .yes, v6Refers := .yes,
    v289f := .yes, v315d := .yes, determinationsOmitted := true, confirmation := .yes, accountsAudited := .yes, pieNr1 := .yes, excluded := .yes,
    euRegViolation := .yes, art17 := .yes, committeeMember := .yes, unmonitored := .yes, badRecommendation := .yes, badProposal := .yes }

def b_geld : Geldbusse :=
  { ctx with
    tat := .abs1, capMarket := .yes, kmaInstitute := .no, fineEuro := 1500000, advantageEuro := 1000000, turnoverEuro := 100000000, verbandsgeldbusse := false,
    owig30Applied := false, euAccounts := true, groupRelation := false, currentAvailable := true, priorAvailable := true, basis := .umsatzerloese277, authority := .bafin }

def b_ord : Ordnungsgeld :=
  { ctx with
    duty := .offenlegung325, capCompany := .yes, organMember := .yes, notFollowed := .yes, bfj := true, againstCompany := true, precedingDutyOpen := true,
    capMarket := .no, addressee := .gesellschaft, fineEuro := 5000, advantageEuro := 0, turnoverEuro := 0, reduced := false, discretion := true, priorConsidered := true,
    threatFixedAmount := true, deadlineDays := 42, costsImposed := true, objectionFiled := true, objectionSuspends := false, daysSinceThreat := 50, complied := false,
    fixedAndRepeated := true, lateFulfilment := true, microUse := .no, small := .no, threatenedEuro := 5000, ceilingEuro := 0, slightExceed := false, earlierOnly := true,
    applied := true, faultless := .yes, applicationDays := 10, applicationWritten := true, catchUpDays := 30, monthsSinceExpiry := 0, caughtUp := false,
    classificationUnknown := .yes, indicationRequested := true, indicationOmitted := false, reliefsPresumedUnavailable := false }

def b_besch : Beschwerde :=
  { ctx with
    decision := .festsetzung, suspensive := true, complaintDays := 14, court := .landgerichtSitzBundesamt, admitted := true, lawyerBeforeHigherCourt := true, partyIsBundesamt := false }

def b_erstr : Erstreckung :=
  { ctx with
    ohgKg := .yes, provision := 331, proceedingAgainst := .gesellschafter, s335aApplied := true }

def b_mitt : Mitteilung :=
  { ctx with
    fineUnder2a := .yes, transmittedFines := true, offence := .s332, publicProsecution := true, decisionTransmitted := true, appealFiled := true, appealNoted := true }


private def mkCase (note id description : String) (findings : List (Branch String)) (t : Option Tick) : PackageCase :=
  ⟨"hgb-accounting-sanctions-" ++ id, description, findings, t, [], [note]⟩

def in_erm_full : Ermaechtigung := b_erm
def case_erm_full : PackageCase := mkCase "Geprüft ist die Verordnungsermächtigung nach § 330; Erlass durch Rechtsverordnung und Einvernehmen sind Eingaben, der Geschäftszweig ist Beleg." "erm-full" "Eine Verordnung für eine Kapitalgesellschaft mit abweichendem Geschäftszweig ist im Einvernehmen erlassen." (in_erm_full.findings) in_erm_full.atTime.tick?
def in_erm_no_deviation_needed : Ermaechtigung := ({ b_erm with branchDeviates := .no } : Ermaechtigung)
def case_erm_no_deviation_needed : PackageCase := mkCase "Geprüft ist die Verordnungsermächtigung nach § 330; Erlass durch Rechtsverordnung und Einvernehmen sind Eingaben, der Geschäftszweig ist Beleg." "erm-no-deviation-needed" "Der Geschäftszweig erfordert keine abweichende Gliederung; die Kontoform ist dennoch gestattet." (in_erm_no_deviation_needed.findings) in_erm_no_deviation_needed.atTime.tick?
def in_erm_deviation_unknown : Ermaechtigung := ({ b_erm with branchDeviates := .unknown } : Ermaechtigung)
def case_erm_deviation_unknown : PackageCase := mkCase "Geprüft ist die Verordnungsermächtigung nach § 330; Erlass durch Rechtsverordnung und Einvernehmen sind Eingaben, der Geschäftszweig ist Beleg." "erm-deviation-unknown" "Ob der Geschäftszweig abweicht, ist nicht festgestellt." (in_erm_deviation_unknown.findings) in_erm_deviation_unknown.atTime.tick?
def in_erm_not_equivalent : Ermaechtigung := ({ b_erm with equivalentToLarge := false } : Ermaechtigung)
def case_erm_not_equivalent : PackageCase := mkCase "Geprüft ist die Verordnungsermächtigung nach § 330; Erlass durch Rechtsverordnung und Einvernehmen sind Eingaben, der Geschäftszweig ist Beleg." "erm-not-equivalent" "Die Anforderungen sind den großen Kapitalgesellschaften nicht gleichwertig." (in_erm_not_equivalent.findings) in_erm_not_equivalent.atTime.tick?
def in_erm_stricter_without_eu_act : Ermaechtigung := ({ b_erm with exceedsLaw := true, euBased := false } : Ermaechtigung)
def case_erm_stricter_without_eu_act : PackageCase := mkCase "Geprüft ist die Verordnungsermächtigung nach § 330; Erlass durch Rechtsverordnung und Einvernehmen sind Eingaben, der Geschäftszweig ist Beleg." "erm-stricter-without-eu-act" "Die Anforderungen gehen über das geltende Recht hinaus, ohne auf Rechtsakten des Rates zu beruhen." (in_erm_stricter_without_eu_act.findings) in_erm_stricter_without_eu_act.atTime.tick?
def in_erm_stricter_with_eu_act : Ermaechtigung := ({ b_erm with exceedsLaw := true, euBased := true } : Ermaechtigung)
def case_erm_stricter_with_eu_act : PackageCase := mkCase "Geprüft ist die Verordnungsermächtigung nach § 330; Erlass durch Rechtsverordnung und Einvernehmen sind Eingaben, der Geschäftszweig ist Beleg." "erm-stricter-with-eu-act" "Die strengeren Anforderungen beruhen auf Rechtsakten des Rates." (in_erm_stricter_with_eu_act.findings) in_erm_stricter_with_eu_act.atTime.tick?
def in_erm_no_agreement : Ermaechtigung := ({ b_erm with agreementJustizFinanzWirtschaft := false } : Ermaechtigung)
def case_erm_no_agreement : PackageCase := mkCase "Geprüft ist die Verordnungsermächtigung nach § 330; Erlass durch Rechtsverordnung und Einvernehmen sind Eingaben, der Geschäftszweig ist Beleg." "erm-no-agreement" "Das Einvernehmen mit den Bundesministerien fehlt." (in_erm_no_agreement.findings) in_erm_no_agreement.atTime.tick?
def in_erm_no_regulation : Ermaechtigung := ({ b_erm with byRegulation := false } : Ermaechtigung)
def case_erm_no_regulation : PackageCase := mkCase "Geprüft ist die Verordnungsermächtigung nach § 330; Erlass durch Rechtsverordnung und Einvernehmen sind Eingaben, der Geschäftszweig ist Beleg." "erm-no-regulation" "Es ist keine Rechtsverordnung erlassen." (in_erm_no_regulation.findings) in_erm_no_regulation.atTime.tick?
def in_erm_account_form_not_permitted : Ermaechtigung := ({ b_erm with permitsAccountForm := false } : Ermaechtigung)
def case_erm_account_form_not_permitted : PackageCase := mkCase "Geprüft ist die Verordnungsermächtigung nach § 330; Erlass durch Rechtsverordnung und Einvernehmen sind Eingaben, der Geschäftszweig ist Beleg." "erm-account-form-not-permitted" "Die Verordnung gestattet keine Abweichung von der Kontoform." (in_erm_account_form_not_permitted.findings) in_erm_account_form_not_permitted.atTime.tick?
def in_erm_credit_institution : Ermaechtigung := ({ b_erm with entity := .kreditinstitut } : Ermaechtigung)
def case_erm_credit_institution : PackageCase := mkCase "Geprüft ist die Verordnungsermächtigung nach § 330; Erlass durch Rechtsverordnung und Einvernehmen sind Eingaben, der Geschäftszweig ist Beleg." "erm-credit-institution" "Die Verordnung betrifft ein Kreditinstitut." (in_erm_credit_institution.findings) in_erm_credit_institution.atTime.tick?
def in_erm_credit_institution_exempt : Ermaechtigung := ({ b_erm with entity := .kreditinstitut, kwgExempt := .yes } : Ermaechtigung)
def case_erm_credit_institution_exempt : PackageCase := mkCase "Geprüft ist die Verordnungsermächtigung nach § 330; Erlass durch Rechtsverordnung und Einvernehmen sind Eingaben, der Geschäftszweig ist Beleg." "erm-credit-institution-exempt" "Das Kreditinstitut ist nach dem Kreditwesengesetz von der Anwendung ausgenommen." (in_erm_credit_institution_exempt.findings) in_erm_credit_institution_exempt.atTime.tick?
def in_erm_credit_institution_exemption_unknown : Ermaechtigung := ({ b_erm with entity := .kreditinstitut, kwgExempt := .unknown } : Ermaechtigung)
def case_erm_credit_institution_exemption_unknown : PackageCase := mkCase "Geprüft ist die Verordnungsermächtigung nach § 330; Erlass durch Rechtsverordnung und Einvernehmen sind Eingaben, der Geschäftszweig ist Beleg." "erm-credit-institution-exemption-unknown" "Ob die Ausnahme greift, ist nicht festgestellt." (in_erm_credit_institution_exemption_unknown.findings) in_erm_credit_institution_exemption_unknown.atTime.tick?
def in_erm_financial_services_institution : Ermaechtigung := ({ b_erm with entity := .finanzdienstleistung } : Ermaechtigung)
def case_erm_financial_services_institution : PackageCase := mkCase "Geprüft ist die Verordnungsermächtigung nach § 330; Erlass durch Rechtsverordnung und Einvernehmen sind Eingaben, der Geschäftszweig ist Beleg." "erm-financial-services-institution" "Die Verordnung betrifft ein Finanzdienstleistungsinstitut." (in_erm_financial_services_institution.findings) in_erm_financial_services_institution.atTime.tick?
def in_erm_securities_institution : Ermaechtigung := ({ b_erm with entity := .wertpapierinstitut } : Ermaechtigung)
def case_erm_securities_institution : PackageCase := mkCase "Geprüft ist die Verordnungsermächtigung nach § 330; Erlass durch Rechtsverordnung und Einvernehmen sind Eingaben, der Geschäftszweig ist Beleg." "erm-securities-institution" "Die Verordnung betrifft ein Wertpapierinstitut." (in_erm_securities_institution.findings) in_erm_securities_institution.atTime.tick?
def in_erm_payment_institution : Ermaechtigung := ({ b_erm with entity := .zahlungsinstitut, kwgExempt := .yes } : Ermaechtigung)
def case_erm_payment_institution : PackageCase := mkCase "Geprüft ist die Verordnungsermächtigung nach § 330; Erlass durch Rechtsverordnung und Einvernehmen sind Eingaben, der Geschäftszweig ist Beleg." "erm-payment-institution" "Die Verordnung betrifft ein Zahlungsinstitut; eine Ausnahme nach dem Kreditwesengesetz gibt es für diese Gruppe nicht." (in_erm_payment_institution.findings) in_erm_payment_institution.atTime.tick?
def in_erm_third_country_branch : Ermaechtigung := ({ b_erm with entity := .drittstaatZweigstelle } : Ermaechtigung)
def case_erm_third_country_branch : PackageCase := mkCase "Geprüft ist die Verordnungsermächtigung nach § 330; Erlass durch Rechtsverordnung und Einvernehmen sind Eingaben, der Geschäftszweig ist Beleg." "erm-third-country-branch" "Die Verordnung betrifft die Zweigstelle eines Drittstaatenunternehmens, die als Kreditinstitut gilt." (in_erm_third_country_branch.findings) in_erm_third_country_branch.atTime.tick?
def in_erm_third_country_branch_not_an_institution : Ermaechtigung := ({ b_erm with entity := .drittstaatZweigstelle, branchTreatedAsInstitution := .no } : Ermaechtigung)
def case_erm_third_country_branch_not_an_institution : PackageCase := mkCase "Geprüft ist die Verordnungsermächtigung nach § 330; Erlass durch Rechtsverordnung und Einvernehmen sind Eingaben, der Geschäftszweig ist Beleg." "erm-third-country-branch-not-an-institution" "Die Zweigstelle gilt nicht als Kreditinstitut." (in_erm_third_country_branch_not_an_institution.findings) in_erm_third_country_branch_not_an_institution.atTime.tick?
def in_erm_no_consultation_with_the_bundesbank : Ermaechtigung := ({ b_erm with entity := .kreditinstitut, consultsBundesbank := false } : Ermaechtigung)
def case_erm_no_consultation_with_the_bundesbank : PackageCase := mkCase "Geprüft ist die Verordnungsermächtigung nach § 330; Erlass durch Rechtsverordnung und Einvernehmen sind Eingaben, der Geschäftszweig ist Beleg." "erm-no-consultation-with-the-bundesbank" "Das Benehmen mit der Bundesbank fehlt." (in_erm_no_consultation_with_the_bundesbank.findings) in_erm_no_consultation_with_the_bundesbank.atTime.tick?
def in_erm_insurer : Ermaechtigung := ({ b_erm with entity := .versicherung } : Ermaechtigung)
def case_erm_insurer : PackageCase := mkCase "Geprüft ist die Verordnungsermächtigung nach § 330; Erlass durch Rechtsverordnung und Einvernehmen sind Eingaben, der Geschäftszweig ist Beleg." "erm-insurer" "Die Verordnung betrifft ein Versicherungsunternehmen mit Zustimmung des Bundesrates." (in_erm_insurer.findings) in_erm_insurer.atTime.tick?
def in_erm_insurer_without_bundesrat : Ermaechtigung := ({ b_erm with entity := .versicherung, bundesratConsent := false } : Ermaechtigung)
def case_erm_insurer_without_bundesrat : PackageCase := mkCase "Geprüft ist die Verordnungsermächtigung nach § 330; Erlass durch Rechtsverordnung und Einvernehmen sind Eingaben, der Geschäftszweig ist Beleg." "erm-insurer-without-bundesrat" "Der Bundesrat hat nicht zugestimmt." (in_erm_insurer_without_bundesrat.findings) in_erm_insurer_without_bundesrat.atTime.tick?
def in_erm_pension_fund : Ermaechtigung := ({ b_erm with entity := .pensionsfonds } : Ermaechtigung)
def case_erm_pension_fund : PackageCase := mkCase "Geprüft ist die Verordnungsermächtigung nach § 330; Erlass durch Rechtsverordnung und Einvernehmen sind Eingaben, der Geschäftszweig ist Beleg." "erm-pension-fund" "Die Verordnung betrifft einen Pensionsfonds." (in_erm_pension_fund.findings) in_erm_pension_fund.atTime.tick?
def in_erm_other_version : Ermaechtigung := ({ b_erm with pinnedVersionApplies := .no } : Ermaechtigung)
def case_erm_other_version : PackageCase := mkCase "Geprüft ist die Verordnungsermächtigung nach § 330; Erlass durch Rechtsverordnung und Einvernehmen sind Eingaben, der Geschäftszweig ist Beleg." "erm-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_erm_other_version.findings) in_erm_other_version.atTime.tick?

def in_dar_full : Darstellung := b_dar
def case_dar_full : PackageCase := mkCase "Geprüft sind die Straftatbestände der §§ 331 und 331a; die Täterstellung und die Handlung sind Belege, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "dar-full" "Ein Organmitglied handelt vorsätzlich in allen Alternativen; die Freiheitsstrafe beträgt 36 Monate." (in_dar_full.findings) in_dar_full.atTime.tick?
def in_dar_sentence_of_37_months : Darstellung := ({ b_dar with imposedMonths := 37 } : Darstellung)
def case_dar_sentence_of_37_months : PackageCase := mkCase "Geprüft sind die Straftatbestände der §§ 331 und 331a; die Täterstellung und die Handlung sind Belege, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "dar-sentence-of-37-months" "Verhängt sind 37 Monate Freiheitsstrafe." (in_dar_sentence_of_37_months.findings) in_dar_sentence_of_37_months.atTime.tick?
def in_dar_sentence_of_61_months : Darstellung := ({ b_dar with imposedMonths := 61 } : Darstellung)
def case_dar_sentence_of_61_months : PackageCase := mkCase "Geprüft sind die Straftatbestände der §§ 331 und 331a; die Täterstellung und die Handlung sind Belege, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "dar-sentence-of-61-months" "Verhängt sind 61 Monate Freiheitsstrafe." (in_dar_sentence_of_61_months.findings) in_dar_sentence_of_61_months.atTime.tick?
def in_dar_supervisory_board_member : Darstellung := ({ b_dar with organMember := .no, subsidiaryRepresentative := .no } : Darstellung)
def case_dar_supervisory_board_member : PackageCase := mkCase "Geprüft sind die Straftatbestände der §§ 331 und 331a; die Täterstellung und die Handlung sind Belege, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "dar-supervisory-board-member" "Der Täter ist Mitglied des Aufsichtsrats, nicht des Vorstands." (in_dar_supervisory_board_member.findings) in_dar_supervisory_board_member.atTime.tick?
def in_dar_subsidiary_representative : Darstellung := ({ b_dar with organMember := .no, supervisoryBoard := .no } : Darstellung)
def case_dar_subsidiary_representative : PackageCase := mkCase "Geprüft sind die Straftatbestände der §§ 331 und 331a; die Täterstellung und die Handlung sind Belege, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "dar-subsidiary-representative" "Der Täter vertritt ein Tochterunternehmen und macht dem Abschlussprüfer falsche Angaben." (in_dar_subsidiary_representative.findings) in_dar_subsidiary_representative.atTime.tick?
def in_dar_not_a_capital_company : Darstellung := ({ b_dar with capCompany := .no } : Darstellung)
def case_dar_not_a_capital_company : PackageCase := mkCase "Geprüft sind die Straftatbestände der §§ 331 und 331a; die Täterstellung und die Handlung sind Belege, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "dar-not-a-capital-company" "Es handelt sich nicht um eine Kapitalgesellschaft." (in_dar_not_a_capital_company.findings) in_dar_not_a_capital_company.atTime.tick?
def in_dar_unknown_misstatement : Darstellung := ({ b_dar with misstatesCompany := .unknown } : Darstellung)
def case_dar_unknown_misstatement : PackageCase := mkCase "Geprüft sind die Straftatbestände der §§ 331 und 331a; die Täterstellung und die Handlung sind Belege, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "dar-unknown-misstatement" "Ob die Verhältnisse der Kapitalgesellschaft unrichtig dargestellt sind, ist nicht festgestellt." (in_dar_unknown_misstatement.findings) in_dar_unknown_misstatement.atTime.tick?
def in_dar_reckless_disclosure : Darstellung := ({ b_dar with mens := .leichtfertig, imposedMonths := 12 } : Darstellung)
def case_dar_reckless_disclosure : PackageCase := mkCase "Geprüft sind die Straftatbestände der §§ 331 und 331a; die Täterstellung und die Handlung sind Belege, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "dar-reckless-disclosure" "Der Täter legt leichtfertig unrichtige Konzernunterlagen offen; verhängt sind 12 Monate." (in_dar_reckless_disclosure.findings) in_dar_reckless_disclosure.atTime.tick?
def in_dar_reckless_for_13_months : Darstellung := ({ b_dar with mens := .leichtfertig, imposedMonths := 13 } : Darstellung)
def case_dar_reckless_for_13_months : PackageCase := mkCase "Geprüft sind die Straftatbestände der §§ 331 und 331a; die Täterstellung und die Handlung sind Belege, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "dar-reckless-for-13-months" "Verhängt sind 13 Monate bei Leichtfertigkeit." (in_dar_reckless_for_13_months.findings) in_dar_reckless_for_13_months.atTime.tick?
def in_dar_reckless_for_25_months : Darstellung := ({ b_dar with mens := .leichtfertig, imposedMonths := 25 } : Darstellung)
def case_dar_reckless_for_25_months : PackageCase := mkCase "Geprüft sind die Straftatbestände der §§ 331 und 331a; die Täterstellung und die Handlung sind Belege, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "dar-reckless-for-25-months" "Verhängt sind 25 Monate bei Leichtfertigkeit." (in_dar_reckless_for_25_months.findings) in_dar_reckless_for_25_months.atTime.tick?
def in_dar_reckless_misstatement_in_the_accounts : Darstellung := ({ b_dar with mens := .leichtfertig, imposedMonths := 12, disclosesMisstatedSeparate := .no, disclosesMisstatedGroup := .no } : Darstellung)
def case_dar_reckless_misstatement_in_the_accounts : PackageCase := mkCase "Geprüft sind die Straftatbestände der §§ 331 und 331a; die Täterstellung und die Handlung sind Belege, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "dar-reckless-misstatement-in-the-accounts" "Der Täter stellt leichtfertig den Jahresabschluss falsch dar; keine Offenlegung zur Befreiung." (in_dar_reckless_misstatement_in_the_accounts.findings) in_dar_reckless_misstatement_in_the_accounts.atTime.tick?
def in_dar_no_fault : Darstellung := ({ b_dar with mens := .keine } : Darstellung)
def case_dar_no_fault : PackageCase := mkCase "Geprüft sind die Straftatbestände der §§ 331 und 331a; die Täterstellung und die Handlung sind Belege, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "dar-no-fault" "Der Täter handelt weder vorsätzlich noch leichtfertig." (in_dar_no_fault.findings) in_dar_no_fault.atTime.tick?
def in_dar_affirmation_under_another_provision : Darstellung := ({ b_dar with affirmationNorm := .sonstige } : Darstellung)
def case_dar_affirmation_under_another_provision : PackageCase := mkCase "Geprüft sind die Straftatbestände der §§ 331 und 331a; die Täterstellung und die Handlung sind Belege, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "dar-affirmation-under-another-provision" "Die Versicherung wurde nicht nach den genannten Vorschriften verlangt." (in_dar_affirmation_under_another_provision.findings) in_dar_affirmation_under_another_provision.atTime.tick?
def in_dar_affirmation_unknown : Darstellung := ({ b_dar with falseAffirmation := .unknown } : Darstellung)
def case_dar_affirmation_unknown : PackageCase := mkCase "Geprüft sind die Straftatbestände der §§ 331 und 331a; die Täterstellung und die Handlung sind Belege, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "dar-affirmation-unknown" "Ob die Versicherung unrichtig ist, ist nicht festgestellt." (in_dar_affirmation_unknown.findings) in_dar_affirmation_unknown.atTime.tick?
def in_dar_affirmation_under_section_315 : Darstellung := ({ b_dar with affirmationNorm := .s315 } : Darstellung)
def case_dar_affirmation_under_section_315 : PackageCase := mkCase "Geprüft sind die Straftatbestände der §§ 331 und 331a; die Täterstellung und die Handlung sind Belege, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "dar-affirmation-under-section-315" "Die Versicherung zum Konzernlagebericht ist unrichtig." (in_dar_affirmation_under_section_315.findings) in_dar_affirmation_under_section_315.atTime.tick?
def in_dar_other_version : Darstellung := ({ b_dar with pinnedVersionApplies := .no } : Darstellung)
def case_dar_other_version : PackageCase := mkCase "Geprüft sind die Straftatbestände der §§ 331 und 331a; die Täterstellung und die Handlung sind Belege, Schuldform und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "dar-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_dar_other_version.findings) in_dar_other_version.atTime.tick?

def in_ber_full : Bericht := b_ber
def case_ber_full : PackageCase := mkCase "Geprüft ist die Verletzung der Berichtspflicht nach § 332; Täterstellung und Handlung sind Belege, Vorsatz, Leichtfertigkeit und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "ber-full" "Ein Abschlussprüfer berichtet vorsätzlich unrichtig, verschweigt Umstände und erteilt einen unrichtigen Vermerk gegen Entgelt." (in_ber_full.findings) in_ber_full.atTime.tick?
def in_ber_assistant : Bericht := ({ b_ber with role := .gehilfe } : Bericht)
def case_ber_assistant : PackageCase := mkCase "Geprüft ist die Verletzung der Berichtspflicht nach § 332; Täterstellung und Handlung sind Belege, Vorsatz, Leichtfertigkeit und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "ber-assistant" "Ein Gehilfe des Abschlussprüfers handelt." (in_ber_assistant.findings) in_ber_assistant.atTime.tick?
def in_ber_another_person : Bericht := ({ b_ber with role := .sonstige } : Bericht)
def case_ber_another_person : PackageCase := mkCase "Geprüft ist die Verletzung der Berichtspflicht nach § 332; Täterstellung und Handlung sind Belege, Vorsatz, Leichtfertigkeit und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "ber-another-person" "Ein Dritter erteilt den unrichtigen Vermerk für ein Unternehmen von öffentlichem Interesse." (in_ber_another_person.findings) in_ber_another_person.atTime.tick?
def in_ber_sentence_of_37_months : Bericht := ({ b_ber with imposedMonths := 37 } : Bericht)
def case_ber_sentence_of_37_months : PackageCase := mkCase "Geprüft ist die Verletzung der Berichtspflicht nach § 332; Täterstellung und Handlung sind Belege, Vorsatz, Leichtfertigkeit und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "ber-sentence-of-37-months" "Verhängt sind 37 Monate Freiheitsstrafe." (in_ber_sentence_of_37_months.findings) in_ber_sentence_of_37_months.atTime.tick?
def in_ber_sentence_of_61_months : Bericht := ({ b_ber with imposedMonths := 61 } : Bericht)
def case_ber_sentence_of_61_months : PackageCase := mkCase "Geprüft ist die Verletzung der Berichtspflicht nach § 332; Täterstellung und Handlung sind Belege, Vorsatz, Leichtfertigkeit und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "ber-sentence-of-61-months" "Verhängt sind 61 Monate Freiheitsstrafe." (in_ber_sentence_of_61_months.findings) in_ber_sentence_of_61_months.atTime.tick?
def in_ber_no_pay_and_no_intent : Bericht := ({ b_ber with forPay := false, enrichOrHarm := false } : Bericht)
def case_ber_no_pay_and_no_intent : PackageCase := mkCase "Geprüft ist die Verletzung der Berichtspflicht nach § 332; Täterstellung und Handlung sind Belege, Vorsatz, Leichtfertigkeit und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "ber-no-pay-and-no-intent" "Der Täter handelt weder gegen Entgelt noch in Bereicherungs- oder Schädigungsabsicht." (in_ber_no_pay_and_no_intent.findings) in_ber_no_pay_and_no_intent.atTime.tick?
def in_ber_intent_to_harm_only : Bericht := ({ b_ber with forPay := false, enrichOrHarm := true } : Bericht)
def case_ber_intent_to_harm_only : PackageCase := mkCase "Geprüft ist die Verletzung der Berichtspflicht nach § 332; Täterstellung und Handlung sind Belege, Vorsatz, Leichtfertigkeit und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "ber-intent-to-harm-only" "Der Täter will einen anderen schädigen, handelt aber nicht gegen Entgelt." (in_ber_intent_to_harm_only.findings) in_ber_intent_to_harm_only.atTime.tick?
def in_ber_not_a_public_interest_entity : Bericht := ({ b_ber with pie := .no } : Bericht)
def case_ber_not_a_public_interest_entity : PackageCase := mkCase "Geprüft ist die Verletzung der Berichtspflicht nach § 332; Täterstellung und Handlung sind Belege, Vorsatz, Leichtfertigkeit und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "ber-not-a-public-interest-entity" "Es handelt sich nicht um ein Unternehmen von öffentlichem Interesse." (in_ber_not_a_public_interest_entity.findings) in_ber_not_a_public_interest_entity.atTime.tick?
def in_ber_reckless_certificate : Bericht := ({ b_ber with mens := .leichtfertig, imposedMonths := 24 } : Bericht)
def case_ber_reckless_certificate : PackageCase := mkCase "Geprüft ist die Verletzung der Berichtspflicht nach § 332; Täterstellung und Handlung sind Belege, Vorsatz, Leichtfertigkeit und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "ber-reckless-certificate" "Der Täter handelt leichtfertig; verhängt sind 24 Monate." (in_ber_reckless_certificate.findings) in_ber_reckless_certificate.atTime.tick?
def in_ber_reckless_for_25_months : Bericht := ({ b_ber with mens := .leichtfertig, imposedMonths := 25 } : Bericht)
def case_ber_reckless_for_25_months : PackageCase := mkCase "Geprüft ist die Verletzung der Berichtspflicht nach § 332; Täterstellung und Handlung sind Belege, Vorsatz, Leichtfertigkeit und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "ber-reckless-for-25-months" "Verhängt sind 25 Monate bei Leichtfertigkeit." (in_ber_reckless_for_25_months.findings) in_ber_reckless_for_25_months.atTime.tick?
def in_ber_reckless_for_an_ordinary_company : Bericht := ({ b_ber with mens := .leichtfertig, imposedMonths := 12, pie := .no } : Bericht)
def case_ber_reckless_for_an_ordinary_company : PackageCase := mkCase "Geprüft ist die Verletzung der Berichtspflicht nach § 332; Täterstellung und Handlung sind Belege, Vorsatz, Leichtfertigkeit und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "ber-reckless-for-an-ordinary-company" "Leichtfertig erteilter Vermerk bei einer Gesellschaft ohne öffentliches Interesse." (in_ber_reckless_for_an_ordinary_company.findings) in_ber_reckless_for_an_ordinary_company.atTime.tick?
def in_ber_concealment_only : Bericht := ({ b_ber with misreported := .no, wrongCertificate := .no } : Bericht)
def case_ber_concealment_only : PackageCase := mkCase "Geprüft ist die Verletzung der Berichtspflicht nach § 332; Täterstellung und Handlung sind Belege, Vorsatz, Leichtfertigkeit und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "ber-concealment-only" "Nur erhebliche Umstände sind verschwiegen." (in_ber_concealment_only.findings) in_ber_concealment_only.atTime.tick?
def in_ber_audit_of_another_company : Bericht := ({ b_ber with auditedCapCompany := .no } : Bericht)
def case_ber_audit_of_another_company : PackageCase := mkCase "Geprüft ist die Verletzung der Berichtspflicht nach § 332; Täterstellung und Handlung sind Belege, Vorsatz, Leichtfertigkeit und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "ber-audit-of-another-company" "Geprüft wird nicht der Abschluss einer Kapitalgesellschaft." (in_ber_audit_of_another_company.findings) in_ber_audit_of_another_company.atTime.tick?
def in_ber_certificate_unknown : Bericht := ({ b_ber with wrongCertificate := .unknown } : Bericht)
def case_ber_certificate_unknown : PackageCase := mkCase "Geprüft ist die Verletzung der Berichtspflicht nach § 332; Täterstellung und Handlung sind Belege, Vorsatz, Leichtfertigkeit und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "ber-certificate-unknown" "Ob der Vermerk unrichtig ist, ist nicht festgestellt." (in_ber_certificate_unknown.findings) in_ber_certificate_unknown.atTime.tick?
def in_ber_no_fault : Bericht := ({ b_ber with mens := .keine } : Bericht)
def case_ber_no_fault : PackageCase := mkCase "Geprüft ist die Verletzung der Berichtspflicht nach § 332; Täterstellung und Handlung sind Belege, Vorsatz, Leichtfertigkeit und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "ber-no-fault" "Weder Vorsatz noch Leichtfertigkeit." (in_ber_no_fault.findings) in_ber_no_fault.atTime.tick?
def in_ber_other_version : Bericht := ({ b_ber with pinnedVersionApplies := .no } : Bericht)
def case_ber_other_version : PackageCase := mkCase "Geprüft ist die Verletzung der Berichtspflicht nach § 332; Täterstellung und Handlung sind Belege, Vorsatz, Leichtfertigkeit und das Höchstmaß der Freiheitsstrafe in Monaten werden gerechnet." "ber-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_ber_other_version.findings) in_ber_other_version.atTime.tick?

def in_geh_full : Geheimnis := b_geh
def case_geh_full : PackageCase := mkCase "Geprüft ist die Verletzung der Geheimhaltungspflicht nach § 333; Geheimnis, Offenbaren und Verwerten sind Belege, Vorsatz, Entgelt, Strafantrag und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben." "geh-full" "Der Prüfer offenbart und verwertet unbefugt ein Geheimnis gegen Entgelt; die Gesellschaft hat Strafantrag gestellt." (in_geh_full.findings) in_geh_full.atTime.tick?
def in_geh_sentence_of_13_months : Geheimnis := ({ b_geh with imposedMonths := 13 } : Geheimnis)
def case_geh_sentence_of_13_months : PackageCase := mkCase "Geprüft ist die Verletzung der Geheimhaltungspflicht nach § 333; Geheimnis, Offenbaren und Verwerten sind Belege, Vorsatz, Entgelt, Strafantrag und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben." "geh-sentence-of-13-months" "Verhängt sind 13 Monate Freiheitsstrafe." (in_geh_sentence_of_13_months.findings) in_geh_sentence_of_13_months.atTime.tick?
def in_geh_sentence_of_25_months : Geheimnis := ({ b_geh with imposedMonths := 25 } : Geheimnis)
def case_geh_sentence_of_25_months : PackageCase := mkCase "Geprüft ist die Verletzung der Geheimhaltungspflicht nach § 333; Geheimnis, Offenbaren und Verwerten sind Belege, Vorsatz, Entgelt, Strafantrag und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben." "geh-sentence-of-25-months" "Verhängt sind 25 Monate Freiheitsstrafe." (in_geh_sentence_of_25_months.findings) in_geh_sentence_of_25_months.atTime.tick?
def in_geh_authorised_disclosure : Geheimnis := ({ b_geh with unauthorised := .no } : Geheimnis)
def case_geh_authorised_disclosure : PackageCase := mkCase "Geprüft ist die Verletzung der Geheimhaltungspflicht nach § 333; Geheimnis, Offenbaren und Verwerten sind Belege, Vorsatz, Entgelt, Strafantrag und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben." "geh-authorised-disclosure" "Die Offenbarung ist befugt." (in_geh_authorised_disclosure.findings) in_geh_authorised_disclosure.atTime.tick?
def in_geh_no_complaint : Geheimnis := ({ b_geh with complaint := false } : Geheimnis)
def case_geh_no_complaint : PackageCase := mkCase "Geprüft ist die Verletzung der Geheimhaltungspflicht nach § 333; Geheimnis, Offenbaren und Verwerten sind Belege, Vorsatz, Entgelt, Strafantrag und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben." "geh-no-complaint" "Die Kapitalgesellschaft hat keinen Strafantrag gestellt." (in_geh_no_complaint.findings) in_geh_no_complaint.atTime.tick?
def in_geh_disclosure_without_pay : Geheimnis := ({ b_geh with forPay := false } : Geheimnis)
def case_geh_disclosure_without_pay : PackageCase := mkCase "Geprüft ist die Verletzung der Geheimhaltungspflicht nach § 333; Geheimnis, Offenbaren und Verwerten sind Belege, Vorsatz, Entgelt, Strafantrag und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben." "geh-disclosure-without-pay" "Offenbarung ohne Entgelt und ohne Absicht." (in_geh_disclosure_without_pay.findings) in_geh_disclosure_without_pay.atTime.tick?
def in_geh_exploitation_only : Geheimnis := ({ b_geh with disclosed := .no, forPay := false } : Geheimnis)
def case_geh_exploitation_only : PackageCase := mkCase "Geprüft ist die Verletzung der Geheimhaltungspflicht nach § 333; Geheimnis, Offenbaren und Verwerten sind Belege, Vorsatz, Entgelt, Strafantrag und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben." "geh-exploitation-only" "Das Geheimnis ist nur verwertet, nicht offenbart." (in_geh_exploitation_only.findings) in_geh_exploitation_only.atTime.tick?
def in_geh_learned_outside_the_audit : Geheimnis := ({ b_geh with knownAsAuditor := .no } : Geheimnis)
def case_geh_learned_outside_the_audit : PackageCase := mkCase "Geprüft ist die Verletzung der Geheimhaltungspflicht nach § 333; Geheimnis, Offenbaren und Verwerten sind Belege, Vorsatz, Entgelt, Strafantrag und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben." "geh-learned-outside-the-audit" "Das Geheimnis ist dem Täter nicht bei der Prüfung bekannt geworden." (in_geh_learned_outside_the_audit.findings) in_geh_learned_outside_the_audit.atTime.tick?
def in_geh_not_a_secret : Geheimnis := ({ b_geh with secret := .no } : Geheimnis)
def case_geh_not_a_secret : PackageCase := mkCase "Geprüft ist die Verletzung der Geheimhaltungspflicht nach § 333; Geheimnis, Offenbaren und Verwerten sind Belege, Vorsatz, Entgelt, Strafantrag und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben." "geh-not-a-secret" "Es handelt sich um kein Geheimnis." (in_geh_not_a_secret.findings) in_geh_not_a_secret.atTime.tick?
def in_geh_unauthorised_unknown : Geheimnis := ({ b_geh with unauthorised := .unknown } : Geheimnis)
def case_geh_unauthorised_unknown : PackageCase := mkCase "Geprüft ist die Verletzung der Geheimhaltungspflicht nach § 333; Geheimnis, Offenbaren und Verwerten sind Belege, Vorsatz, Entgelt, Strafantrag und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben." "geh-unauthorised-unknown" "Ob der Täter unbefugt handelt, ist nicht festgestellt." (in_geh_unauthorised_unknown.findings) in_geh_unauthorised_unknown.atTime.tick?
def in_geh_no_intent : Geheimnis := ({ b_geh with mens := .leichtfertig } : Geheimnis)
def case_geh_no_intent : PackageCase := mkCase "Geprüft ist die Verletzung der Geheimhaltungspflicht nach § 333; Geheimnis, Offenbaren und Verwerten sind Belege, Vorsatz, Entgelt, Strafantrag und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben." "geh-no-intent" "Der Täter handelt nicht vorsätzlich." (in_geh_no_intent.findings) in_geh_no_intent.atTime.tick?
def in_geh_other_version : Geheimnis := ({ b_geh with pinnedVersionApplies := .no } : Geheimnis)
def case_geh_other_version : PackageCase := mkCase "Geprüft ist die Verletzung der Geheimhaltungspflicht nach § 333; Geheimnis, Offenbaren und Verwerten sind Belege, Vorsatz, Entgelt, Strafantrag und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben." "geh-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_geh_other_version.findings) in_geh_other_version.atTime.tick?

def in_aus_full : Ausschuss := b_aus
def case_aus_full : PackageCase := mkCase "Geprüft ist § 333a; die Mitgliedschaft im Prüfungsausschuss und die Handlung sind Belege, Vorteil, Wiederholung, Vorsatz und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben." "aus-full" "Ein Ausschussmitglied handelt gegen Vorteil und wiederholt beharrlich." (in_aus_full.findings) in_aus_full.atTime.tick?
def in_aus_advantage_only : Ausschuss := ({ b_aus with repeated := false } : Ausschuss)
def case_aus_advantage_only : PackageCase := mkCase "Geprüft ist § 333a; die Mitgliedschaft im Prüfungsausschuss und die Handlung sind Belege, Vorteil, Wiederholung, Vorsatz und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben." "aus-advantage-only" "Das Mitglied erhält einen Vorteil, wiederholt aber nicht." (in_aus_advantage_only.findings) in_aus_advantage_only.atTime.tick?
def in_aus_repetition_only : Ausschuss := ({ b_aus with advantage := false } : Ausschuss)
def case_aus_repetition_only : PackageCase := mkCase "Geprüft ist § 333a; die Mitgliedschaft im Prüfungsausschuss und die Handlung sind Belege, Vorteil, Wiederholung, Vorsatz und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben." "aus-repetition-only" "Das Mitglied wiederholt beharrlich, erhält aber keinen Vorteil." (in_aus_repetition_only.findings) in_aus_repetition_only.atTime.tick?
def in_aus_neither_advantage_nor_repetition : Ausschuss := ({ b_aus with advantage := false, repeated := false } : Ausschuss)
def case_aus_neither_advantage_nor_repetition : PackageCase := mkCase "Geprüft ist § 333a; die Mitgliedschaft im Prüfungsausschuss und die Handlung sind Belege, Vorteil, Wiederholung, Vorsatz und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben." "aus-neither-advantage-nor-repetition" "Weder Vorteil noch Wiederholung: nur Ordnungswidrigkeit." (in_aus_neither_advantage_nor_repetition.findings) in_aus_neither_advantage_nor_repetition.atTime.tick?
def in_aus_sentence_of_13_months : Ausschuss := ({ b_aus with imposedMonths := 13 } : Ausschuss)
def case_aus_sentence_of_13_months : PackageCase := mkCase "Geprüft ist § 333a; die Mitgliedschaft im Prüfungsausschuss und die Handlung sind Belege, Vorteil, Wiederholung, Vorsatz und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben." "aus-sentence-of-13-months" "Verhängt sind 13 Monate Freiheitsstrafe." (in_aus_sentence_of_13_months.findings) in_aus_sentence_of_13_months.atTime.tick?
def in_aus_not_a_committee_member : Ausschuss := ({ b_aus with member := .no } : Ausschuss)
def case_aus_not_a_committee_member : PackageCase := mkCase "Geprüft ist § 333a; die Mitgliedschaft im Prüfungsausschuss und die Handlung sind Belege, Vorteil, Wiederholung, Vorsatz und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben." "aus-not-a-committee-member" "Der Täter gehört dem Prüfungsausschuss nicht an." (in_aus_not_a_committee_member.findings) in_aus_not_a_committee_member.atTime.tick?
def in_aus_act_unknown : Ausschuss := ({ b_aus with act2a := .unknown } : Ausschuss)
def case_aus_act_unknown : PackageCase := mkCase "Geprüft ist § 333a; die Mitgliedschaft im Prüfungsausschuss und die Handlung sind Belege, Vorteil, Wiederholung, Vorsatz und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben." "aus-act-unknown" "Ob eine Handlung nach § 334 Absatz 2a vorliegt, ist nicht festgestellt." (in_aus_act_unknown.findings) in_aus_act_unknown.atTime.tick?
def in_aus_no_intent : Ausschuss := ({ b_aus with mens := .leichtfertig } : Ausschuss)
def case_aus_no_intent : PackageCase := mkCase "Geprüft ist § 333a; die Mitgliedschaft im Prüfungsausschuss und die Handlung sind Belege, Vorteil, Wiederholung, Vorsatz und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben." "aus-no-intent" "Der Täter handelt nicht vorsätzlich." (in_aus_no_intent.findings) in_aus_no_intent.atTime.tick?
def in_aus_other_version : Ausschuss := ({ b_aus with pinnedVersionApplies := .no } : Ausschuss)
def case_aus_other_version : PackageCase := mkCase "Geprüft ist § 333a; die Mitgliedschaft im Prüfungsausschuss und die Handlung sind Belege, Vorteil, Wiederholung, Vorsatz und das Höchstmaß der Freiheitsstrafe in Monaten sind Eingaben." "aus-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_aus_other_version.findings) in_aus_other_version.atTime.tick?

def in_bus_full : Bussgeld := b_bus
def case_bus_full : PackageCase := mkCase "Geprüft sind die Bußgeldtatbestände des § 334 Absätze 1 bis 2a und die Ausnahme nach Absatz 5; Verstöße sind Belege, Vorsatz und Institutsart sind Eingaben." "bus-full" "Ein Organmitglied verletzt vorsätzlich alle genannten Vorschriften." (in_bus_full.findings) in_bus_full.atTime.tick?
def in_bus_ordinary_company_certificate : Bussgeld := ({ b_bus with pieNr1 := .no } : Bussgeld)
def case_bus_ordinary_company_certificate : PackageCase := mkCase "Geprüft sind die Bußgeldtatbestände des § 334 Absätze 1 bis 2a und die Ausnahme nach Absatz 5; Verstöße sind Belege, Vorsatz und Institutsart sind Eingaben." "bus-ordinary-company-certificate" "Der Vermerk betrifft eine Kapitalgesellschaft ohne öffentliches Interesse." (in_bus_ordinary_company_certificate.findings) in_bus_ordinary_company_certificate.atTime.tick?
def in_bus_exempt_credit_institution : Bussgeld := ({ b_bus with entity := .kreditinstitut340 } : Bussgeld)
def case_bus_exempt_credit_institution : PackageCase := mkCase "Geprüft sind die Bußgeldtatbestände des § 334 Absätze 1 bis 2a und die Ausnahme nach Absatz 5; Verstöße sind Belege, Vorsatz und Institutsart sind Eingaben." "bus-exempt-credit-institution" "Die Kapitalgesellschaft ist ein von Absatz 5 erfasstes Institut." (in_bus_exempt_credit_institution.findings) in_bus_exempt_credit_institution.atTime.tick?
def in_bus_exempt_financial_services_institution : Bussgeld := ({ b_bus with entity := .finanzdienstleistung340 } : Bussgeld)
def case_bus_exempt_financial_services_institution : PackageCase := mkCase "Geprüft sind die Bußgeldtatbestände des § 334 Absätze 1 bis 2a und die Ausnahme nach Absatz 5; Verstöße sind Belege, Vorsatz und Institutsart sind Eingaben." "bus-exempt-financial-services-institution" "Die Kapitalgesellschaft ist ein von Absatz 5 erfasstes Institut." (in_bus_exempt_financial_services_institution.findings) in_bus_exempt_financial_services_institution.atTime.tick?
def in_bus_exempt_securities_institution : Bussgeld := ({ b_bus with entity := .wertpapier340 } : Bussgeld)
def case_bus_exempt_securities_institution : PackageCase := mkCase "Geprüft sind die Bußgeldtatbestände des § 334 Absätze 1 bis 2a und die Ausnahme nach Absatz 5; Verstöße sind Belege, Vorsatz und Institutsart sind Eingaben." "bus-exempt-securities-institution" "Die Kapitalgesellschaft ist ein von Absatz 5 erfasstes Institut." (in_bus_exempt_securities_institution.findings) in_bus_exempt_securities_institution.atTime.tick?
def in_bus_exempt_payment_institution : Bussgeld := ({ b_bus with entity := .zahlung } : Bussgeld)
def case_bus_exempt_payment_institution : PackageCase := mkCase "Geprüft sind die Bußgeldtatbestände des § 334 Absätze 1 bis 2a und die Ausnahme nach Absatz 5; Verstöße sind Belege, Vorsatz und Institutsart sind Eingaben." "bus-exempt-payment-institution" "Die Kapitalgesellschaft ist ein von Absatz 5 erfasstes Institut." (in_bus_exempt_payment_institution.findings) in_bus_exempt_payment_institution.atTime.tick?
def in_bus_exempt_insurer : Bussgeld := ({ b_bus with entity := .versicherung341 } : Bussgeld)
def case_bus_exempt_insurer : PackageCase := mkCase "Geprüft sind die Bußgeldtatbestände des § 334 Absätze 1 bis 2a und die Ausnahme nach Absatz 5; Verstöße sind Belege, Vorsatz und Institutsart sind Eingaben." "bus-exempt-insurer" "Die Kapitalgesellschaft ist ein von Absatz 5 erfasstes Institut." (in_bus_exempt_insurer.findings) in_bus_exempt_insurer.atTime.tick?
def in_bus_exempt_pension_fund : Bussgeld := ({ b_bus with entity := .pensionsfonds341 } : Bussgeld)
def case_bus_exempt_pension_fund : PackageCase := mkCase "Geprüft sind die Bußgeldtatbestände des § 334 Absätze 1 bis 2a und die Ausnahme nach Absatz 5; Verstöße sind Belege, Vorsatz und Institutsart sind Eingaben." "bus-exempt-pension-fund" "Die Kapitalgesellschaft ist ein von Absatz 5 erfasstes Institut." (in_bus_exempt_pension_fund.findings) in_bus_exempt_pension_fund.atTime.tick?
def in_bus_no_intent : Bussgeld := ({ b_bus with mens := .keine } : Bussgeld)
def case_bus_no_intent : PackageCase := mkCase "Geprüft sind die Bußgeldtatbestände des § 334 Absätze 1 bis 2a und die Ausnahme nach Absatz 5; Verstöße sind Belege, Vorsatz und Institutsart sind Eingaben." "bus-no-intent" "Der Täter handelt nicht vorsätzlich." (in_bus_no_intent.findings) in_bus_no_intent.atTime.tick?
def in_bus_reckless : Bussgeld := ({ b_bus with mens := .leichtfertig } : Bussgeld)
def case_bus_reckless : PackageCase := mkCase "Geprüft sind die Bußgeldtatbestände des § 334 Absätze 1 bis 2a und die Ausnahme nach Absatz 5; Verstöße sind Belege, Vorsatz und Institutsart sind Eingaben." "bus-reckless" "Leichtfertigkeit genügt für die Ordnungswidrigkeit nicht." (in_bus_reckless.findings) in_bus_reckless.atTime.tick?
def in_bus_not_an_organ_member : Bussgeld := ({ b_bus with organMember := .no } : Bussgeld)
def case_bus_not_an_organ_member : PackageCase := mkCase "Geprüft sind die Bußgeldtatbestände des § 334 Absätze 1 bis 2a und die Ausnahme nach Absatz 5; Verstöße sind Belege, Vorsatz und Institutsart sind Eingaben." "bus-not-an-organ-member" "Der Täter gehört weder dem Organ noch dem Aufsichtsrat an, ist aber angemeldete Person." (in_bus_not_an_organ_member.findings) in_bus_not_an_organ_member.atTime.tick?
def in_bus_not_a_registered_person : Bussgeld := ({ b_bus with registeredPerson := .no } : Bussgeld)
def case_bus_not_a_registered_person : PackageCase := mkCase "Geprüft sind die Bußgeldtatbestände des § 334 Absätze 1 bis 2a und die Ausnahme nach Absatz 5; Verstöße sind Belege, Vorsatz und Institutsart sind Eingaben." "bus-not-a-registered-person" "Der Täter ist nicht die angemeldete Person." (in_bus_not_a_registered_person.findings) in_bus_not_a_registered_person.atTime.tick?
def in_bus_valuation_breach_unknown : Bussgeld := ({ b_bus with v1b := .unknown } : Bussgeld)
def case_bus_valuation_breach_unknown : PackageCase := mkCase "Geprüft sind die Bußgeldtatbestände des § 334 Absätze 1 bis 2a und die Ausnahme nach Absatz 5; Verstöße sind Belege, Vorsatz und Institutsart sind Eingaben." "bus-valuation-breach-unknown" "Ob eine Bewertungsvorschrift verletzt ist, ist nicht festgestellt." (in_bus_valuation_breach_unknown.findings) in_bus_valuation_breach_unknown.atTime.tick?
def in_bus_classification_complied_with : Bussgeld := ({ b_bus with v1c := .no } : Bussgeld)
def case_bus_classification_complied_with : PackageCase := mkCase "Geprüft sind die Bußgeldtatbestände des § 334 Absätze 1 bis 2a und die Ausnahme nach Absatz 5; Verstöße sind Belege, Vorsatz und Institutsart sind Eingaben." "bus-classification-complied-with" "Die Gliederungsvorschriften sind eingehalten." (in_bus_classification_complied_with.findings) in_bus_classification_complied_with.atTime.tick?
def in_bus_group_valuation_complied_with : Bussgeld := ({ b_bus with v2d := .no } : Bussgeld)
def case_bus_group_valuation_complied_with : PackageCase := mkCase "Geprüft sind die Bußgeldtatbestände des § 334 Absätze 1 bis 2a und die Ausnahme nach Absatz 5; Verstöße sind Belege, Vorsatz und Institutsart sind Eingaben." "bus-group-valuation-complied-with" "Die Bewertungsvorschriften im Konzernabschluss sind eingehalten." (in_bus_group_valuation_complied_with.findings) in_bus_group_valuation_complied_with.atTime.tick?
def in_bus_regulation_without_reference : Bussgeld := ({ b_bus with v6Refers := .no } : Bussgeld)
def case_bus_regulation_without_reference : PackageCase := mkCase "Geprüft sind die Bußgeldtatbestände des § 334 Absätze 1 bis 2a und die Ausnahme nach Absatz 5; Verstöße sind Belege, Vorsatz und Institutsart sind Eingaben." "bus-regulation-without-reference" "Die Verordnung nach § 330 verweist nicht auf die Bußgeldvorschrift." (in_bus_regulation_without_reference.findings) in_bus_regulation_without_reference.atTime.tick?
def in_bus_determinations_made : Bussgeld := ({ b_bus with determinationsOmitted := false } : Bussgeld)
def case_bus_determinations_made : PackageCase := mkCase "Geprüft sind die Bußgeldtatbestände des § 334 Absätze 1 bis 2a und die Ausnahme nach Absatz 5; Verstöße sind Belege, Vorsatz und Institutsart sind Eingaben." "bus-determinations-made" "Die Festlegungen nach dem Aktiengesetz sind getroffen." (in_bus_determinations_made.findings) in_bus_determinations_made.atTime.tick?
def in_bus_governance_breach_unknown : Bussgeld := ({ b_bus with v289f := .unknown, v315d := .unknown } : Bussgeld)
def case_bus_governance_breach_unknown : PackageCase := mkCase "Geprüft sind die Bußgeldtatbestände des § 334 Absätze 1 bis 2a und die Ausnahme nach Absatz 5; Verstöße sind Belege, Vorsatz und Institutsart sind Eingaben." "bus-governance-breach-unknown" "Ob § 289f Absatz 2 Nummer 4 verletzt ist, ist nicht festgestellt." (in_bus_governance_breach_unknown.findings) in_bus_governance_breach_unknown.atTime.tick?
def in_bus_excluded_auditor_unknown : Bussgeld := ({ b_bus with excluded := .unknown } : Bussgeld)
def case_bus_excluded_auditor_unknown : PackageCase := mkCase "Geprüft sind die Bußgeldtatbestände des § 334 Absätze 1 bis 2a und die Ausnahme nach Absatz 5; Verstöße sind Belege, Vorsatz und Institutsart sind Eingaben." "bus-excluded-auditor-unknown" "Ob der Prüfer ausgeschlossen ist, ist nicht festgestellt." (in_bus_excluded_auditor_unknown.findings) in_bus_excluded_auditor_unknown.atTime.tick?
def in_bus_no_certificate : Bussgeld := ({ b_bus with confirmation := .no } : Bussgeld)
def case_bus_no_certificate : PackageCase := mkCase "Geprüft sind die Bußgeldtatbestände des § 334 Absätze 1 bis 2a und die Ausnahme nach Absatz 5; Verstöße sind Belege, Vorsatz und Institutsart sind Eingaben." "bus-no-certificate" "Es ist kein Bestätigungsvermerk erteilt." (in_bus_no_certificate.findings) in_bus_no_certificate.atTime.tick?
def in_bus_accounts_not_audited_by_law : Bussgeld := ({ b_bus with accountsAudited := .no } : Bussgeld)
def case_bus_accounts_not_audited_by_law : PackageCase := mkCase "Geprüft sind die Bußgeldtatbestände des § 334 Absätze 1 bis 2a und die Ausnahme nach Absatz 5; Verstöße sind Belege, Vorsatz und Institutsart sind Eingaben." "bus-accounts-not-audited-by-law" "Der Abschluss ist nicht gesetzlich zu prüfen." (in_bus_accounts_not_audited_by_law.findings) in_bus_accounts_not_audited_by_law.atTime.tick?
def in_bus_no_breach_of_the_eu_regulation : Bussgeld := ({ b_bus with euRegViolation := .no, art17 := .no } : Bussgeld)
def case_bus_no_breach_of_the_eu_regulation : PackageCase := mkCase "Geprüft sind die Bußgeldtatbestände des § 334 Absätze 1 bis 2a und die Ausnahme nach Absatz 5; Verstöße sind Belege, Vorsatz und Institutsart sind Eingaben." "bus-no-breach-of-the-eu-regulation" "Weder ein Verstoß gegen Artikel 5 noch ein Verbot nach Artikel 17." (in_bus_no_breach_of_the_eu_regulation.findings) in_bus_no_breach_of_the_eu_regulation.atTime.tick?
def in_bus_not_a_committee_member : Bussgeld := ({ b_bus with committeeMember := .no } : Bussgeld)
def case_bus_not_a_committee_member : PackageCase := mkCase "Geprüft sind die Bußgeldtatbestände des § 334 Absätze 1 bis 2a und die Ausnahme nach Absatz 5; Verstöße sind Belege, Vorsatz und Institutsart sind Eingaben." "bus-not-a-committee-member" "Der Täter gehört dem Prüfungsausschuss nicht an." (in_bus_not_a_committee_member.findings) in_bus_not_a_committee_member.atTime.tick?
def in_bus_independence_monitored : Bussgeld := ({ b_bus with unmonitored := .no, badProposal := .no } : Bussgeld)
def case_bus_independence_monitored : PackageCase := mkCase "Geprüft sind die Bußgeldtatbestände des § 334 Absätze 1 bis 2a und die Ausnahme nach Absatz 5; Verstöße sind Belege, Vorsatz und Institutsart sind Eingaben." "bus-independence-monitored" "Die Unabhängigkeit ist überwacht, die Empfehlung fehlerhaft." (in_bus_independence_monitored.findings) in_bus_independence_monitored.atTime.tick?
def in_bus_other_version : Bussgeld := ({ b_bus with pinnedVersionApplies := .no } : Bussgeld)
def case_bus_other_version : PackageCase := mkCase "Geprüft sind die Bußgeldtatbestände des § 334 Absätze 1 bis 2a und die Ausnahme nach Absatz 5; Verstöße sind Belege, Vorsatz und Institutsart sind Eingaben." "bus-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_bus_other_version.findings) in_bus_other_version.atTime.tick?

def in_geld_full : Geldbusse := b_geld
def case_geld_full : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-full" "Eine kapitalmarktorientierte Gesellschaft; Geldbuße 1,5 Millionen Euro bei Vorteil von 1 Million Euro; Bundesanstalt zuständig." (in_geld_full.findings) in_geld_full.atTime.tick?
def in_geld_ordinary_company_50000 : Geldbusse := ({ b_geld with capMarket := .no, fineEuro := 50000, authority := .bfj } : Geldbusse)
def case_geld_ordinary_company_50000 : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-ordinary-company-50000" "Eine nicht kapitalmarktorientierte Gesellschaft; Geldbuße genau 50 000 Euro; Bundesamt zuständig." (in_geld_ordinary_company_50000.findings) in_geld_ordinary_company_50000.atTime.tick?
def in_geld_ordinary_company_50001 : Geldbusse := ({ b_geld with capMarket := .no, fineEuro := 50001 } : Geldbusse)
def case_geld_ordinary_company_50001 : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-ordinary-company-50001" "Geldbuße 50 001 Euro bei einer nicht kapitalmarktorientierten Gesellschaft." (in_geld_ordinary_company_50001.findings) in_geld_ordinary_company_50001.atTime.tick?
def in_geld_capital_market_company_capped_at_50000 : Geldbusse := ({ b_geld with fineEuro := 40000 } : Geldbusse)
def case_geld_capital_market_company_capped_at_50000 : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-capital-market-company-capped-at-50000" "Die kapitalmarktorientierte Gesellschaft kann nicht nach Satz 1 begrenzt werden." (in_geld_capital_market_company_capped_at_50000.findings) in_geld_capital_market_company_capped_at_50000.atTime.tick?
def in_geld_certificate_public_interest_500000 : Geldbusse := ({ b_geld with tat := .abs2n1, fineEuro := 500000, authority := .apas } : Geldbusse)
def case_geld_certificate_public_interest_500000 : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-certificate-public-interest-500000" "Bestätigungsvermerk bei Unternehmen von öffentlichem Interesse; Geldbuße 500 000 Euro; Aufsichtsstelle zuständig." (in_geld_certificate_public_interest_500000.findings) in_geld_certificate_public_interest_500000.atTime.tick?
def in_geld_certificate_public_interest_500001 : Geldbusse := ({ b_geld with tat := .abs2n1, fineEuro := 500001, authority := .apas } : Geldbusse)
def case_geld_certificate_public_interest_500001 : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-certificate-public-interest-500001" "Geldbuße 500 001 Euro bei Absatz 2 Satz 1 Nummer 1." (in_geld_certificate_public_interest_500001.findings) in_geld_certificate_public_interest_500001.atTime.tick?
def in_geld_certificate_other_company_50000 : Geldbusse := ({ b_geld with tat := .abs2n2, fineEuro := 50000, authority := .apas } : Geldbusse)
def case_geld_certificate_other_company_50000 : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-certificate-other-company-50000" "Bestätigungsvermerk bei anderer Gesellschaft; Geldbuße 50 000 Euro." (in_geld_certificate_other_company_50000.findings) in_geld_certificate_other_company_50000.atTime.tick?
def in_geld_certificate_other_company_50001 : Geldbusse := ({ b_geld with tat := .abs2n2, fineEuro := 50001 } : Geldbusse)
def case_geld_certificate_other_company_50001 : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-certificate-other-company-50001" "Geldbuße 50 001 Euro bei Absatz 2 Satz 1 Nummer 2." (in_geld_certificate_other_company_50001.findings) in_geld_certificate_other_company_50001.atTime.tick?
def in_geld_certificate_regulation_breach_500000 : Geldbusse := ({ b_geld with tat := .abs2s2, fineEuro := 500000, authority := .apas } : Geldbusse)
def case_geld_certificate_regulation_breach_500000 : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-certificate-regulation-breach-500000" "Verstoß gegen die Verordnung (EU) Nr. 537/2014; Geldbuße 500 000 Euro." (in_geld_certificate_regulation_breach_500000.findings) in_geld_certificate_regulation_breach_500000.atTime.tick?
def in_geld_committee_member_500000 : Geldbusse := ({ b_geld with tat := .abs2a, fineEuro := 500000, authority := .bfj } : Geldbusse)
def case_geld_committee_member_500000 : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-committee-member-500000" "Mitglied des Prüfungsausschusses; Geldbuße 500 000 Euro; Bundesamt zuständig." (in_geld_committee_member_500000.findings) in_geld_committee_member_500000.atTime.tick?
def in_geld_committee_member_wrong_authority : Geldbusse := ({ b_geld with tat := .abs2a, authority := .apas } : Geldbusse)
def case_geld_committee_member_wrong_authority : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-committee-member-wrong-authority" "Mitglied des Prüfungsausschusses; die Aufsichtsstelle führt das Verfahren." (in_geld_committee_member_wrong_authority.findings) in_geld_committee_member_wrong_authority.atTime.tick?
def in_geld_two_million_euro_without_advantage : Geldbusse := ({ b_geld with fineEuro := 2000000, advantageEuro := 0 } : Geldbusse)
def case_geld_two_million_euro_without_advantage : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-two-million-euro-without-advantage" "Geldbuße genau 2 Millionen Euro, kein Vorteil." (in_geld_two_million_euro_without_advantage.findings) in_geld_two_million_euro_without_advantage.atTime.tick?
def in_geld_above_two_million_without_advantage : Geldbusse := ({ b_geld with fineEuro := 2000001, advantageEuro := 0 } : Geldbusse)
def case_geld_above_two_million_without_advantage : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-above-two-million-without-advantage" "Geldbuße 2 000 001 Euro, kein Vorteil." (in_geld_above_two_million_without_advantage.findings) in_geld_above_two_million_without_advantage.atTime.tick?
def in_geld_above_two_million_with_advantage : Geldbusse := ({ b_geld with fineEuro := 2000001, advantageEuro := 2000000 } : Geldbusse)
def case_geld_above_two_million_with_advantage : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-above-two-million-with-advantage" "Geldbuße 2 000 001 Euro bei einem Vorteil von 2 Millionen Euro." (in_geld_above_two_million_with_advantage.findings) in_geld_above_two_million_with_advantage.atTime.tick?
def in_geld_association_fine_10_million : Geldbusse := ({ b_geld with verbandsgeldbusse := true, fineEuro := 10000000, advantageEuro := 0, turnoverEuro := 0 } : Geldbusse)
def case_geld_association_fine_10_million : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-association-fine-10-million" "Verbandsgeldbuße genau 10 Millionen Euro." (in_geld_association_fine_10_million.findings) in_geld_association_fine_10_million.atTime.tick?
def in_geld_association_fine_above_10_million : Geldbusse := ({ b_geld with verbandsgeldbusse := true, fineEuro := 10000001, advantageEuro := 0, turnoverEuro := 0 } : Geldbusse)
def case_geld_association_fine_above_10_million : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-association-fine-above-10-million" "Verbandsgeldbuße 10 000 001 Euro, ohne Umsatz und Vorteil." (in_geld_association_fine_above_10_million.findings) in_geld_association_fine_above_10_million.atTime.tick?
def in_geld_association_fine_five_percent : Geldbusse := ({ b_geld with verbandsgeldbusse := true, fineEuro := 15000000, advantageEuro := 0, turnoverEuro := 300000000 } : Geldbusse)
def case_geld_association_fine_five_percent : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-association-fine-five-percent" "Verbandsgeldbuße genau 5 Prozent von 300 Millionen Euro Umsatz." (in_geld_association_fine_five_percent.findings) in_geld_association_fine_five_percent.atTime.tick?
def in_geld_association_fine_above_five_percent : Geldbusse := ({ b_geld with verbandsgeldbusse := true, fineEuro := 15000001, advantageEuro := 0, turnoverEuro := 300000000 } : Geldbusse)
def case_geld_association_fine_above_five_percent : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-association-fine-above-five-percent" "Verbandsgeldbuße 15 000 001 Euro bei 300 Millionen Euro Umsatz." (in_geld_association_fine_above_five_percent.findings) in_geld_association_fine_above_five_percent.atTime.tick?
def in_geld_association_fine_twice_the_advantage : Geldbusse := ({ b_geld with verbandsgeldbusse := true, fineEuro := 20000000, advantageEuro := 10000000, turnoverEuro := 100000000 } : Geldbusse)
def case_geld_association_fine_twice_the_advantage : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-association-fine-twice-the-advantage" "Verbandsgeldbuße 20 Millionen Euro bei einem Vorteil von 10 Millionen Euro." (in_geld_association_fine_twice_the_advantage.findings) in_geld_association_fine_twice_the_advantage.atTime.tick?
def in_geld_association_fine_for_the_certificate : Geldbusse := ({ b_geld with tat := .abs2n1, verbandsgeldbusse := true, owig30Applied := true, fineEuro := 500000 } : Geldbusse)
def case_geld_association_fine_for_the_certificate : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-association-fine-for-the-certificate" "Verbandsgeldbuße im Fall des Bestätigungsvermerks mit angewandtem § 30 Absatz 2 Satz 3." (in_geld_association_fine_for_the_certificate.findings) in_geld_association_fine_for_the_certificate.atTime.tick?
def in_geld_association_fine_without_section_30_3 : Geldbusse := ({ b_geld with tat := .abs2s2, verbandsgeldbusse := true, owig30Applied := false } : Geldbusse)
def case_geld_association_fine_without_section_30_3 : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-association-fine-without-section-30-3" "§ 30 Absatz 2 Satz 3 ist nicht angewandt." (in_geld_association_fine_without_section_30_3.findings) in_geld_association_fine_without_section_30_3.atTime.tick?
def in_geld_association_fine_for_another_company : Geldbusse := ({ b_geld with tat := .abs2n2, verbandsgeldbusse := true, owig30Applied := true } : Geldbusse)
def case_geld_association_fine_for_another_company : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-association-fine-for-another-company" "Verbandsgeldbuße im Fall des Absatzes 2 Satz 1 Nummer 2." (in_geld_association_fine_for_another_company.findings) in_geld_association_fine_for_another_company.atTime.tick?
def in_geld_turnover_of_an_eu_company : Geldbusse := b_geld
def case_geld_turnover_of_an_eu_company : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-turnover-of-an-eu-company" "Der Jahresabschluss folgt der Richtlinie 2013/34/EU; die Umsatzerlöse sind maßgeblich." (in_geld_turnover_of_an_eu_company.findings) in_geld_turnover_of_an_eu_company.atTime.tick?
def in_geld_turnover_net_revenue : Geldbusse := ({ b_geld with basis := .nettoUmsatzNational } : Geldbusse)
def case_geld_turnover_net_revenue : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-turnover-net-revenue" "Maßgeblich sind die Nettoumsatzerlöse." (in_geld_turnover_net_revenue.findings) in_geld_turnover_net_revenue.atTime.tick?
def in_geld_turnover_national_rules : Geldbusse := ({ b_geld with euAccounts := false, basis := .nationaleGrundsaetze } : Geldbusse)
def case_geld_turnover_national_rules : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-turnover-national-rules" "Der Jahresabschluss folgt nicht der Richtlinie; maßgeblich sind die nationalen Grundsätze." (in_geld_turnover_national_rules.findings) in_geld_turnover_national_rules.atTime.tick?
def in_geld_turnover_of_the_group : Geldbusse := ({ b_geld with groupRelation := true, basis := .konzernGroessterKreis } : Geldbusse)
def case_geld_turnover_of_the_group : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-turnover-of-the-group" "Die Gesellschaft ist Tochterunternehmen; maßgeblich ist der Konzernumsatz." (in_geld_turnover_of_the_group.findings) in_geld_turnover_of_the_group.atTime.tick?
def in_geld_turnover_of_a_subsidiary_taken_alone : Geldbusse := ({ b_geld with groupRelation := true, basis := .umsatzerloese277 } : Geldbusse)
def case_geld_turnover_of_a_subsidiary_taken_alone : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-turnover-of-a-subsidiary-taken-alone" "Die Gesellschaft ist Tochterunternehmen, es wird aber ihr eigener Umsatz angesetzt." (in_geld_turnover_of_a_subsidiary_taken_alone.findings) in_geld_turnover_of_a_subsidiary_taken_alone.atTime.tick?
def in_geld_turnover_of_the_preceding_year : Geldbusse := ({ b_geld with currentAvailable := false, basis := .vorjahr } : Geldbusse)
def case_geld_turnover_of_the_preceding_year : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-turnover-of-the-preceding-year" "Der Abschluss des Geschäftsjahrs fehlt; der des Vorjahrs liegt vor." (in_geld_turnover_of_the_preceding_year.findings) in_geld_turnover_of_the_preceding_year.atTime.tick?
def in_geld_current_year_used_although_unavailable : Geldbusse := ({ b_geld with currentAvailable := false } : Geldbusse)
def case_geld_current_year_used_although_unavailable : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-current-year-used-although-unavailable" "Der Abschluss fehlt, es wird dennoch der des laufenden Jahres angesetzt." (in_geld_current_year_used_although_unavailable.findings) in_geld_current_year_used_although_unavailable.atTime.tick?
def in_geld_turnover_estimated : Geldbusse := ({ b_geld with currentAvailable := false, priorAvailable := false, basis := .geschaetzt } : Geldbusse)
def case_geld_turnover_estimated : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-turnover-estimated" "Weder Geschäftsjahr noch Vorjahr liegen vor; der Umsatz wird geschätzt." (in_geld_turnover_estimated.findings) in_geld_turnover_estimated.atTime.tick?
def in_geld_estimated_although_prior_year_available : Geldbusse := ({ b_geld with currentAvailable := false, priorAvailable := true, basis := .geschaetzt } : Geldbusse)
def case_geld_estimated_although_prior_year_available : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-estimated-although-prior-year-available" "Der Umsatz wird geschätzt, obwohl der Vorjahresabschluss vorliegt." (in_geld_estimated_although_prior_year_available.findings) in_geld_estimated_although_prior_year_available.atTime.tick?
def in_geld_crypto_institute : Geldbusse := ({ b_geld with capMarket := .no, kmaInstitute := .yes, authority := .bafin } : Geldbusse)
def case_geld_crypto_institute : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-crypto-institute" "Die Gesellschaft ist ein Kryptoinstitut ohne Kapitalmarktorientierung; die Bundesanstalt ist zuständig." (in_geld_crypto_institute.findings) in_geld_crypto_institute.atTime.tick?
def in_geld_wrong_authority_for_a_capital_market_company : Geldbusse := ({ b_geld with authority := .bfj } : Geldbusse)
def case_geld_wrong_authority_for_a_capital_market_company : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-wrong-authority-for-a-capital-market-company" "Das Bundesamt führt das Verfahren gegen eine kapitalmarktorientierte Gesellschaft." (in_geld_wrong_authority_for_a_capital_market_company.findings) in_geld_wrong_authority_for_a_capital_market_company.atTime.tick?
def in_geld_capital_market_unknown : Geldbusse := ({ b_geld with capMarket := .unknown } : Geldbusse)
def case_geld_capital_market_unknown : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-capital-market-unknown" "Ob die Gesellschaft kapitalmarktorientiert ist, ist nicht festgestellt." (in_geld_capital_market_unknown.findings) in_geld_capital_market_unknown.atTime.tick?
def in_geld_other_version : Geldbusse := ({ b_geld with pinnedVersionApplies := .no } : Geldbusse)
def case_geld_other_version : PackageCase := mkCase "Geprüft sind Höchstbeträge der Geldbuße, der maßgebliche Gesamtumsatz und die zuständige Verwaltungsbehörde nach § 334 Absätze 3 bis 4; Beträge in Euro werden gerechnet." "geld-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_geld_other_version.findings) in_geld_other_version.atTime.tick?

def in_ord_full : Ordnungsgeld := b_ord
def case_ord_full : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-full" "Das Bundesamt führt ein Verfahren wegen § 325 gegen die Gesellschaft; alle Verfahrensschritte sind eingehalten." (in_ord_full.findings) in_ord_full.atTime.tick?
def in_ord_branch_duty : Ordnungsgeld := ({ b_ord with duty := .hauptniederlassung325a } : Ordnungsgeld)
def case_ord_branch_duty : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-branch-duty" "Verfahren wegen § 325a." (in_ord_branch_duty.findings) in_ord_branch_duty.atTime.tick?
def in_ord_other_duty : Ordnungsgeld := ({ b_ord with duty := .sonstige } : Ordnungsgeld)
def case_ord_other_duty : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-other-duty" "Die verletzte Pflicht fällt nicht unter § 325 oder § 325a." (in_ord_other_duty.findings) in_ord_other_duty.atTime.tick?
def in_ord_no_proceeding_against_the_company : Ordnungsgeld := ({ b_ord with againstCompany := false } : Ordnungsgeld)
def case_ord_no_proceeding_against_the_company : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-no-proceeding-against-the-company" "Das Verfahren richtet sich nur gegen die Organmitglieder." (in_ord_no_proceeding_against_the_company.findings) in_ord_no_proceeding_against_the_company.atTime.tick?
def in_ord_not_followed_unknown : Ordnungsgeld := ({ b_ord with notFollowed := .unknown } : Ordnungsgeld)
def case_ord_not_followed_unknown : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-not-followed-unknown" "Ob die Pflicht unbefolgt blieb, ist nicht festgestellt." (in_ord_not_followed_unknown.findings) in_ord_not_followed_unknown.atTime.tick?
def in_ord_another_authority : Ordnungsgeld := ({ b_ord with bfj := false } : Ordnungsgeld)
def case_ord_another_authority : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-another-authority" "Ein anderes Amt führt das Verfahren." (in_ord_another_authority.findings) in_ord_another_authority.atTime.tick?
def in_ord_fine_2499 : Ordnungsgeld := ({ b_ord with fineEuro := 2499 } : Ordnungsgeld)
def case_ord_fine_2499 : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-fine-2499" "Das Ordnungsgeld beträgt 2 499 Euro." (in_ord_fine_2499.findings) in_ord_fine_2499.atTime.tick?
def in_ord_fine_2500 : Ordnungsgeld := ({ b_ord with fineEuro := 2500 } : Ordnungsgeld)
def case_ord_fine_2500 : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-fine-2500" "Das Ordnungsgeld beträgt genau 2 500 Euro." (in_ord_fine_2500.findings) in_ord_fine_2500.atTime.tick?
def in_ord_fine_25000 : Ordnungsgeld := ({ b_ord with fineEuro := 25000 } : Ordnungsgeld)
def case_ord_fine_25000 : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-fine-25000" "Das Ordnungsgeld beträgt genau 25 000 Euro." (in_ord_fine_25000.findings) in_ord_fine_25000.atTime.tick?
def in_ord_fine_25001 : Ordnungsgeld := ({ b_ord with fineEuro := 25001 } : Ordnungsgeld)
def case_ord_fine_25001 : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-fine-25001" "Das Ordnungsgeld beträgt 25 001 Euro." (in_ord_fine_25001.findings) in_ord_fine_25001.atTime.tick?
def in_ord_fine_below_the_minimum_after_reduction : Ordnungsgeld := ({ b_ord with fineEuro := 500, reduced := true } : Ordnungsgeld)
def case_ord_fine_below_the_minimum_after_reduction : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-fine-below-the-minimum-after-reduction" "Das Ordnungsgeld von 500 Euro ist nach Absatz 4 herabgesetzt." (in_ord_fine_below_the_minimum_after_reduction.findings) in_ord_fine_below_the_minimum_after_reduction.atTime.tick?
def in_ord_capital_market_10_million : Ordnungsgeld := ({ b_ord with capMarket := .yes, fineEuro := 10000000 } : Ordnungsgeld)
def case_ord_capital_market_10_million : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-capital-market-10-million" "Kapitalmarktorientierte Gesellschaft; Ordnungsgeld genau 10 Millionen Euro." (in_ord_capital_market_10_million.findings) in_ord_capital_market_10_million.atTime.tick?
def in_ord_capital_market_above_10_million : Ordnungsgeld := ({ b_ord with capMarket := .yes, fineEuro := 10000001 } : Ordnungsgeld)
def case_ord_capital_market_above_10_million : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-capital-market-above-10-million" "Ordnungsgeld 10 000 001 Euro ohne Umsatz und Vorteil." (in_ord_capital_market_above_10_million.findings) in_ord_capital_market_above_10_million.atTime.tick?
def in_ord_capital_market_five_percent : Ordnungsgeld := ({ b_ord with capMarket := .yes, fineEuro := 15000000, turnoverEuro := 300000000 } : Ordnungsgeld)
def case_ord_capital_market_five_percent : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-capital-market-five-percent" "Ordnungsgeld genau 5 Prozent von 300 Millionen Euro Umsatz." (in_ord_capital_market_five_percent.findings) in_ord_capital_market_five_percent.atTime.tick?
def in_ord_capital_market_above_five_percent : Ordnungsgeld := ({ b_ord with capMarket := .yes, fineEuro := 15000001, turnoverEuro := 300000000 } : Ordnungsgeld)
def case_ord_capital_market_above_five_percent : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-capital-market-above-five-percent" "Ordnungsgeld 15 000 001 Euro bei 300 Millionen Euro Umsatz." (in_ord_capital_market_above_five_percent.findings) in_ord_capital_market_above_five_percent.atTime.tick?
def in_ord_capital_market_twice_the_advantage : Ordnungsgeld := ({ b_ord with capMarket := .yes, fineEuro := 20000000, advantageEuro := 10000000 } : Ordnungsgeld)
def case_ord_capital_market_twice_the_advantage : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-capital-market-twice-the-advantage" "Ordnungsgeld 20 Millionen Euro bei 10 Millionen Euro Vorteil." (in_ord_capital_market_twice_the_advantage.findings) in_ord_capital_market_twice_the_advantage.atTime.tick?
def in_ord_capital_market_member_2_million : Ordnungsgeld := ({ b_ord with capMarket := .yes, addressee := .mitglied, fineEuro := 2000000 } : Ordnungsgeld)
def case_ord_capital_market_member_2_million : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-capital-market-member-2-million" "Gegen ein Mitglied angedrohtes Ordnungsgeld genau 2 Millionen Euro." (in_ord_capital_market_member_2_million.findings) in_ord_capital_market_member_2_million.atTime.tick?
def in_ord_capital_market_member_above_2_million : Ordnungsgeld := ({ b_ord with capMarket := .yes, addressee := .mitglied, fineEuro := 2000001 } : Ordnungsgeld)
def case_ord_capital_market_member_above_2_million : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-capital-market-member-above-2-million" "Gegen ein Mitglied angedrohtes Ordnungsgeld 2 000 001 Euro, kein Vorteil." (in_ord_capital_market_member_above_2_million.findings) in_ord_capital_market_member_above_2_million.atTime.tick?
def in_ord_capital_market_member_twice_the_advantage : Ordnungsgeld := ({ b_ord with capMarket := .yes, addressee := .mitglied, fineEuro := 3000000, advantageEuro := 2000000 } : Ordnungsgeld)
def case_ord_capital_market_member_twice_the_advantage : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-capital-market-member-twice-the-advantage" "Gegen ein Mitglied angedrohtes Ordnungsgeld 3 Millionen Euro bei 2 Millionen Euro Vorteil." (in_ord_capital_market_member_twice_the_advantage.findings) in_ord_capital_market_member_twice_the_advantage.atTime.tick?
def in_ord_no_discretion : Ordnungsgeld := ({ b_ord with discretion := false } : Ordnungsgeld)
def case_ord_no_discretion : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-no-discretion" "Dem Bundesamt steht kein Ermessen bei der Höhe zu." (in_ord_no_discretion.findings) in_ord_no_discretion.atTime.tick?
def in_ord_earlier_breaches_ignored : Ordnungsgeld := ({ b_ord with priorConsidered := false } : Ordnungsgeld)
def case_ord_earlier_breaches_ignored : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-earlier-breaches-ignored" "Frühere Verstöße sind nicht berücksichtigt." (in_ord_earlier_breaches_ignored.findings) in_ord_earlier_breaches_ignored.atTime.tick?
def in_ord_threat_with_five_weeks : Ordnungsgeld := ({ b_ord with deadlineDays := 35 } : Ordnungsgeld)
def case_ord_threat_with_five_weeks : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-threat-with-five-weeks" "Die Androhung setzt fünf Wochen Frist." (in_ord_threat_with_five_weeks.findings) in_ord_threat_with_five_weeks.atTime.tick?
def in_ord_threat_with_seven_weeks : Ordnungsgeld := ({ b_ord with deadlineDays := 49 } : Ordnungsgeld)
def case_ord_threat_with_seven_weeks : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-threat-with-seven-weeks" "Die Androhung setzt sieben Wochen Frist." (in_ord_threat_with_seven_weeks.findings) in_ord_threat_with_seven_weeks.atTime.tick?
def in_ord_threat_without_a_fixed_amount : Ordnungsgeld := ({ b_ord with threatFixedAmount := false } : Ordnungsgeld)
def case_ord_threat_without_a_fixed_amount : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-threat-without-a-fixed-amount" "Die Androhung nennt keine bestimmte Höhe." (in_ord_threat_without_a_fixed_amount.findings) in_ord_threat_without_a_fixed_amount.atTime.tick?
def in_ord_costs_not_imposed : Ordnungsgeld := ({ b_ord with costsImposed := false } : Ordnungsgeld)
def case_ord_costs_not_imposed : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-costs-not-imposed" "Die Kosten sind nicht auferlegt." (in_ord_costs_not_imposed.findings) in_ord_costs_not_imposed.atTime.tick?
def in_ord_objection_suspends : Ordnungsgeld := ({ b_ord with objectionSuspends := true } : Ordnungsgeld)
def case_ord_objection_suspends : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-objection-suspends" "Dem Einspruch ist aufschiebende Wirkung zuerkannt." (in_ord_objection_suspends.findings) in_ord_objection_suspends.atTime.tick?
def in_ord_no_objection : Ordnungsgeld := ({ b_ord with objectionFiled := false } : Ordnungsgeld)
def case_ord_no_objection : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-no-objection" "Es ist kein Einspruch eingelegt." (in_ord_no_objection.findings) in_ord_no_objection.atTime.tick?
def in_ord_fixed_on_day_42 : Ordnungsgeld := ({ b_ord with daysSinceThreat := 42 } : Ordnungsgeld)
def case_ord_fixed_on_day_42 : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-fixed-on-day-42" "Am 42. Tag ist das Ordnungsgeld noch nicht festzusetzen." (in_ord_fixed_on_day_42.findings) in_ord_fixed_on_day_42.atTime.tick?
def in_ord_fixed_on_day_43 : Ordnungsgeld := ({ b_ord with daysSinceThreat := 43 } : Ordnungsgeld)
def case_ord_fixed_on_day_43 : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-fixed-on-day-43" "Am 43. Tag ist das Ordnungsgeld festgesetzt." (in_ord_fixed_on_day_43.findings) in_ord_fixed_on_day_43.atTime.tick?
def in_ord_complied_in_time : Ordnungsgeld := ({ b_ord with complied := true } : Ordnungsgeld)
def case_ord_complied_in_time : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-complied-in-time" "Die Pflicht ist rechtzeitig erfüllt." (in_ord_complied_in_time.findings) in_ord_complied_in_time.atTime.tick?
def in_ord_micro_company_late : Ordnungsgeld := ({ b_ord with microUse := .yes, fineEuro := 500 } : Ordnungsgeld)
def case_ord_micro_company_late : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-micro-company-late" "Kleinstkapitalgesellschaft hat verspätet erfüllt; Ordnungsgeld auf 500 Euro herabgesetzt." (in_ord_micro_company_late.findings) in_ord_micro_company_late.atTime.tick?
def in_ord_micro_company_not_reduced : Ordnungsgeld := ({ b_ord with microUse := .yes, fineEuro := 1000 } : Ordnungsgeld)
def case_ord_micro_company_not_reduced : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-micro-company-not-reduced" "Kleinstkapitalgesellschaft, Ordnungsgeld nur auf 1 000 Euro herabgesetzt." (in_ord_micro_company_not_reduced.findings) in_ord_micro_company_not_reduced.atTime.tick?
def in_ord_small_company_late : Ordnungsgeld := ({ b_ord with small := .yes, fineEuro := 1000 } : Ordnungsgeld)
def case_ord_small_company_late : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-small-company-late" "Kleine Kapitalgesellschaft hat verspätet erfüllt; Ordnungsgeld auf 1 000 Euro herabgesetzt." (in_ord_small_company_late.findings) in_ord_small_company_late.atTime.tick?
def in_ord_medium_company_late : Ordnungsgeld := ({ b_ord with threatenedEuro := 10000, fineEuro := 2500 } : Ordnungsgeld)
def case_ord_medium_company_late : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-medium-company-late" "Größere Gesellschaft; höheres Ordnungsgeld angedroht, auf 2 500 Euro herabgesetzt." (in_ord_medium_company_late.findings) in_ord_medium_company_late.atTime.tick?
def in_ord_threat_of_exactly_2500 : Ordnungsgeld := ({ b_ord with threatenedEuro := 2500, fineEuro := 2500 } : Ordnungsgeld)
def case_ord_threat_of_exactly_2500 : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-threat-of-exactly-2500" "Angedroht waren genau 2 500 Euro." (in_ord_threat_of_exactly_2500.findings) in_ord_threat_of_exactly_2500.atTime.tick?
def in_ord_slight_exceeding : Ordnungsgeld := ({ b_ord with slightExceed := true, ceilingEuro := 2500, fineEuro := 1000 } : Ordnungsgeld)
def case_ord_slight_exceeding : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-slight-exceeding" "Die Frist ist nur geringfügig überschritten; das Ordnungsgeld liegt unter dem Höchstbetrag." (in_ord_slight_exceeding.findings) in_ord_slight_exceeding.atTime.tick?
def in_ord_slight_exceeding_without_reduction : Ordnungsgeld := ({ b_ord with slightExceed := true, ceilingEuro := 2500, fineEuro := 2500 } : Ordnungsgeld)
def case_ord_slight_exceeding_without_reduction : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-slight-exceeding-without-reduction" "Die Frist ist nur geringfügig überschritten, das Ordnungsgeld ist nicht gemindert." (in_ord_slight_exceeding_without_reduction.findings) in_ord_slight_exceeding_without_reduction.atTime.tick?
def in_ord_earlier_circumstances_only : Ordnungsgeld := ({ b_ord with reduced := true, earlierOnly := true } : Ordnungsgeld)
def case_ord_earlier_circumstances_only : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-earlier-circumstances-only" "Bei der Herabsetzung zählen nur frühere Umstände." (in_ord_earlier_circumstances_only.findings) in_ord_earlier_circumstances_only.atTime.tick?
def in_ord_later_circumstances_considered : Ordnungsgeld := ({ b_ord with reduced := true, earlierOnly := false } : Ordnungsgeld)
def case_ord_later_circumstances_considered : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-later-circumstances-considered" "Spätere Umstände sind bei der Herabsetzung berücksichtigt." (in_ord_later_circumstances_considered.findings) in_ord_later_circumstances_considered.atTime.tick?
def in_ord_restoration_without_fault : Ordnungsgeld := b_ord
def case_ord_restoration_without_fault : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-restoration-without-fault" "Die Beteiligten waren unverschuldet verhindert und haben Wiedereinsetzung beantragt." (in_ord_restoration_without_fault.findings) in_ord_restoration_without_fault.atTime.tick?
def in_ord_restoration_with_fault : Ordnungsgeld := ({ b_ord with faultless := .no } : Ordnungsgeld)
def case_ord_restoration_with_fault : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-restoration-with-fault" "Das Hindernis war verschuldet." (in_ord_restoration_with_fault.findings) in_ord_restoration_with_fault.atTime.tick?
def in_ord_restoration_fault_unknown : Ordnungsgeld := ({ b_ord with faultless := .unknown } : Ordnungsgeld)
def case_ord_restoration_fault_unknown : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-restoration-fault-unknown" "Ob die Beteiligten schuldlos waren, ist nicht festgestellt." (in_ord_restoration_fault_unknown.findings) in_ord_restoration_fault_unknown.atTime.tick?
def in_ord_application_on_day_14 : Ordnungsgeld := ({ b_ord with applicationDays := 14 } : Ordnungsgeld)
def case_ord_application_on_day_14 : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-application-on-day-14" "Der Antrag geht am 14. Tag ein." (in_ord_application_on_day_14.findings) in_ord_application_on_day_14.atTime.tick?
def in_ord_application_on_day_15 : Ordnungsgeld := ({ b_ord with applicationDays := 15 } : Ordnungsgeld)
def case_ord_application_on_day_15 : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-application-on-day-15" "Der Antrag geht am 15. Tag ein." (in_ord_application_on_day_15.findings) in_ord_application_on_day_15.atTime.tick?
def in_ord_application_oral : Ordnungsgeld := ({ b_ord with applicationWritten := false } : Ordnungsgeld)
def case_ord_application_oral : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-application-oral" "Der Antrag ist nur mündlich gestellt." (in_ord_application_oral.findings) in_ord_application_oral.atTime.tick?
def in_ord_catch_up_on_day_42 : Ordnungsgeld := ({ b_ord with catchUpDays := 42 } : Ordnungsgeld)
def case_ord_catch_up_on_day_42 : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-catch-up-on-day-42" "Die Handlung wird am 42. Tag nachgeholt." (in_ord_catch_up_on_day_42.findings) in_ord_catch_up_on_day_42.atTime.tick?
def in_ord_catch_up_on_day_43 : Ordnungsgeld := ({ b_ord with catchUpDays := 43 } : Ordnungsgeld)
def case_ord_catch_up_on_day_43 : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-catch-up-on-day-43" "Die Handlung wird am 43. Tag nachgeholt." (in_ord_catch_up_on_day_43.findings) in_ord_catch_up_on_day_43.atTime.tick?
def in_ord_one_year_lapsed : Ordnungsgeld := ({ b_ord with applied := false, monthsSinceExpiry := 13, caughtUp := false } : Ordnungsgeld)
def case_ord_one_year_lapsed : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-one-year-lapsed" "Nach 13 Monaten ist weder beantragt noch nachgeholt." (in_ord_one_year_lapsed.findings) in_ord_one_year_lapsed.atTime.tick?
def in_ord_exactly_twelve_months : Ordnungsgeld := ({ b_ord with applied := false, monthsSinceExpiry := 12 } : Ordnungsgeld)
def case_ord_exactly_twelve_months : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-exactly-twelve-months" "Nach genau 12 Monaten ist weder beantragt noch nachgeholt." (in_ord_exactly_twelve_months.findings) in_ord_exactly_twelve_months.atTime.tick?
def in_ord_applied_after_thirteen_months : Ordnungsgeld := ({ b_ord with applied := true, monthsSinceExpiry := 13 } : Ordnungsgeld)
def case_ord_applied_after_thirteen_months : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-applied-after-thirteen-months" "Nach 13 Monaten ist Wiedereinsetzung beantragt." (in_ord_applied_after_thirteen_months.findings) in_ord_applied_after_thirteen_months.atTime.tick?
def in_ord_caught_up_after_thirteen_months : Ordnungsgeld := ({ b_ord with applied := false, monthsSinceExpiry := 13, caughtUp := true } : Ordnungsgeld)
def case_ord_caught_up_after_thirteen_months : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-caught-up-after-thirteen-months" "Die Handlung ist nachgeholt." (in_ord_caught_up_after_thirteen_months.findings) in_ord_caught_up_after_thirteen_months.atTime.tick?
def in_ord_size_indication_requested : Ordnungsgeld := ({ b_ord with indicationOmitted := true, reliefsPresumedUnavailable := true } : Ordnungsgeld)
def case_ord_size_indication_requested : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-size-indication-requested" "Es liegen keine Anhaltspunkte zur Größe vor; die Angaben sind aufgegeben und unterblieben." (in_ord_size_indication_requested.findings) in_ord_size_indication_requested.atTime.tick?
def in_ord_size_known : Ordnungsgeld := ({ b_ord with classificationUnknown := .no } : Ordnungsgeld)
def case_ord_size_known : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-size-known" "Die Einstufung ist bekannt." (in_ord_size_known.findings) in_ord_size_known.atTime.tick?
def in_ord_indication_not_requested : Ordnungsgeld := ({ b_ord with indicationRequested := false, indicationOmitted := true, reliefsPresumedUnavailable := true } : Ordnungsgeld)
def case_ord_indication_not_requested : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-indication-not-requested" "Die Angaben sind nicht aufgegeben." (in_ord_indication_not_requested.findings) in_ord_indication_not_requested.atTime.tick?
def in_ord_relief_not_presumed : Ordnungsgeld := ({ b_ord with indicationOmitted := true, reliefsPresumedUnavailable := false } : Ordnungsgeld)
def case_ord_relief_not_presumed : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-relief-not-presumed" "Die Vermutung ist nicht angewandt." (in_ord_relief_not_presumed.findings) in_ord_relief_not_presumed.atTime.tick?
def in_ord_other_version : Ordnungsgeld := ({ b_ord with pinnedVersionApplies := .no } : Ordnungsgeld)
def case_ord_other_version : PackageCase := mkCase "Geprüft ist das Ordnungsgeldverfahren nach § 335 mit Höchstbeträgen, Fristen und Herabsetzung; Beträge in Euro und Fristen in Tagen werden gerechnet." "ord-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_ord_other_version.findings) in_ord_other_version.atTime.tick?

def in_besch_full : Beschwerde := b_besch
def case_besch_full : PackageCase := mkCase "Geprüft sind Beschwerde und Rechtsbeschwerde nach § 335a; Fristen in Tagen werden gerechnet." "besch-full" "Gegen die Festsetzung ist binnen 14 Tagen Beschwerde eingelegt; das Landgericht hat die Rechtsbeschwerde zugelassen." (in_besch_full.findings) in_besch_full.atTime.tick?
def in_besch_dismissed_objection : Beschwerde := ({ b_besch with decision := .einspruchVerworfen, suspensive := false } : Beschwerde)
def case_besch_dismissed_objection : PackageCase := mkCase "Geprüft sind Beschwerde und Rechtsbeschwerde nach § 335a; Fristen in Tagen werden gerechnet." "besch-dismissed-objection" "Die Beschwerde richtet sich gegen die Verwerfung des Einspruchs." (in_besch_dismissed_objection.findings) in_besch_dismissed_objection.atTime.tick?
def in_besch_complaint_against_the_threat : Beschwerde := ({ b_besch with decision := .androhung } : Beschwerde)
def case_besch_complaint_against_the_threat : PackageCase := mkCase "Geprüft sind Beschwerde und Rechtsbeschwerde nach § 335a; Fristen in Tagen werden gerechnet." "besch-complaint-against-the-threat" "Die Beschwerde richtet sich gegen die bloße Androhung." (in_besch_complaint_against_the_threat.findings) in_besch_complaint_against_the_threat.atTime.tick?
def in_besch_no_suspensive_effect : Beschwerde := ({ b_besch with suspensive := false } : Beschwerde)
def case_besch_no_suspensive_effect : PackageCase := mkCase "Geprüft sind Beschwerde und Rechtsbeschwerde nach § 335a; Fristen in Tagen werden gerechnet." "besch-no-suspensive-effect" "Der Beschwerde ist keine aufschiebende Wirkung zuerkannt." (in_besch_no_suspensive_effect.findings) in_besch_no_suspensive_effect.atTime.tick?
def in_besch_complaint_on_day_15 : Beschwerde := ({ b_besch with complaintDays := 15 } : Beschwerde)
def case_besch_complaint_on_day_15 : PackageCase := mkCase "Geprüft sind Beschwerde und Rechtsbeschwerde nach § 335a; Fristen in Tagen werden gerechnet." "besch-complaint-on-day-15" "Die Beschwerde geht am 15. Tag ein." (in_besch_complaint_on_day_15.findings) in_besch_complaint_on_day_15.atTime.tick?
def in_besch_another_court : Beschwerde := ({ b_besch with court := .sonstige } : Beschwerde)
def case_besch_another_court : PackageCase := mkCase "Geprüft sind Beschwerde und Rechtsbeschwerde nach § 335a; Fristen in Tagen werden gerechnet." "besch-another-court" "Ein anderes Gericht entscheidet." (in_besch_another_court.findings) in_besch_another_court.atTime.tick?
def in_besch_not_admitted : Beschwerde := ({ b_besch with admitted := false } : Beschwerde)
def case_besch_not_admitted : PackageCase := mkCase "Geprüft sind Beschwerde und Rechtsbeschwerde nach § 335a; Fristen in Tagen werden gerechnet." "besch-not-admitted" "Die Rechtsbeschwerde ist nicht zugelassen." (in_besch_not_admitted.findings) in_besch_not_admitted.atTime.tick?
def in_besch_office_without_a_lawyer : Beschwerde := ({ b_besch with lawyerBeforeHigherCourt := false, partyIsBundesamt := true } : Beschwerde)
def case_besch_office_without_a_lawyer : PackageCase := mkCase "Geprüft sind Beschwerde und Rechtsbeschwerde nach § 335a; Fristen in Tagen werden gerechnet." "besch-office-without-a-lawyer" "Das Bundesamt tritt ohne Rechtsanwalt auf." (in_besch_office_without_a_lawyer.findings) in_besch_office_without_a_lawyer.atTime.tick?
def in_besch_party_without_a_lawyer : Beschwerde := ({ b_besch with lawyerBeforeHigherCourt := false, partyIsBundesamt := false } : Beschwerde)
def case_besch_party_without_a_lawyer : PackageCase := mkCase "Geprüft sind Beschwerde und Rechtsbeschwerde nach § 335a; Fristen in Tagen werden gerechnet." "besch-party-without-a-lawyer" "Ein Beteiligter tritt ohne Rechtsanwalt auf." (in_besch_party_without_a_lawyer.findings) in_besch_party_without_a_lawyer.atTime.tick?
def in_besch_other_version : Beschwerde := ({ b_besch with pinnedVersionApplies := .no } : Beschwerde)
def case_besch_other_version : PackageCase := mkCase "Geprüft sind Beschwerde und Rechtsbeschwerde nach § 335a; Fristen in Tagen werden gerechnet." "besch-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_besch_other_version.findings) in_besch_other_version.atTime.tick?

def in_erstr_full : Erstreckung := b_erstr
def case_erstr_full : PackageCase := mkCase "Geprüft ist die Erstreckung der Vorschriften der §§ 331 bis 335 auf Gesellschaften im Sinn des § 264a Absatz 1." "erstr-full" "Verfahren nach § 335 gegen die persönlich haftenden Gesellschafter einer Gesellschaft nach § 264a." (in_erstr_full.findings) in_erstr_full.atTime.tick?
def in_erstr_against_the_partnership : Erstreckung := ({ b_erstr with proceedingAgainst := .gesellschaft } : Erstreckung)
def case_erstr_against_the_partnership : PackageCase := mkCase "Geprüft ist die Erstreckung der Vorschriften der §§ 331 bis 335 auf Gesellschaften im Sinn des § 264a Absatz 1." "erstr-against-the-partnership" "Das Verfahren richtet sich gegen die Gesellschaft selbst." (in_erstr_against_the_partnership.findings) in_erstr_against_the_partnership.atTime.tick?
def in_erstr_against_the_board_of_the_general_partner : Erstreckung := ({ b_erstr with proceedingAgainst := .organPhg } : Erstreckung)
def case_erstr_against_the_board_of_the_general_partner : PackageCase := mkCase "Geprüft ist die Erstreckung der Vorschriften der §§ 331 bis 335 auf Gesellschaften im Sinn des § 264a Absatz 1." "erstr-against-the-board-of-the-general-partner" "Das Verfahren richtet sich gegen Organmitglieder der persönlich haftenden Gesellschaft." (in_erstr_against_the_board_of_the_general_partner.findings) in_erstr_against_the_board_of_the_general_partner.atTime.tick?
def in_erstr_against_another_person : Erstreckung := ({ b_erstr with proceedingAgainst := .sonstige } : Erstreckung)
def case_erstr_against_another_person : PackageCase := mkCase "Geprüft ist die Erstreckung der Vorschriften der §§ 331 bis 335 auf Gesellschaften im Sinn des § 264a Absatz 1." "erstr-against-another-person" "Das Verfahren richtet sich gegen einen Kommanditisten." (in_erstr_against_another_person.findings) in_erstr_against_another_person.atTime.tick?
def in_erstr_not_a_partnership_under_264a : Erstreckung := ({ b_erstr with ohgKg := .no } : Erstreckung)
def case_erstr_not_a_partnership_under_264a : PackageCase := mkCase "Geprüft ist die Erstreckung der Vorschriften der §§ 331 bis 335 auf Gesellschaften im Sinn des § 264a Absatz 1." "erstr-not-a-partnership-under-264a" "Es handelt sich nicht um eine Gesellschaft im Sinn des § 264a." (in_erstr_not_a_partnership_under_264a.findings) in_erstr_not_a_partnership_under_264a.atTime.tick?
def in_erstr_partnership_unknown : Erstreckung := ({ b_erstr with ohgKg := .unknown } : Erstreckung)
def case_erstr_partnership_unknown : PackageCase := mkCase "Geprüft ist die Erstreckung der Vorschriften der §§ 331 bis 335 auf Gesellschaften im Sinn des § 264a Absatz 1." "erstr-partnership-unknown" "Ob § 264a Absatz 1 greift, ist nicht festgestellt." (in_erstr_partnership_unknown.findings) in_erstr_partnership_unknown.atTime.tick?
def in_erstr_provision_333 : Erstreckung := ({ b_erstr with provision := 333 } : Erstreckung)
def case_erstr_provision_333 : PackageCase := mkCase "Geprüft ist die Erstreckung der Vorschriften der §§ 331 bis 335 auf Gesellschaften im Sinn des § 264a Absatz 1." "erstr-provision-333" "Angewandt ist § 333." (in_erstr_provision_333.findings) in_erstr_provision_333.atTime.tick?
def in_erstr_provision_336 : Erstreckung := ({ b_erstr with provision := 336 } : Erstreckung)
def case_erstr_provision_336 : PackageCase := mkCase "Geprüft ist die Erstreckung der Vorschriften der §§ 331 bis 335 auf Gesellschaften im Sinn des § 264a Absatz 1." "erstr-provision-336" "Angewandt wird § 336." (in_erstr_provision_336.findings) in_erstr_provision_336.atTime.tick?
def in_erstr_section_335a_not_applied : Erstreckung := ({ b_erstr with s335aApplied := false } : Erstreckung)
def case_erstr_section_335a_not_applied : PackageCase := mkCase "Geprüft ist die Erstreckung der Vorschriften der §§ 331 bis 335 auf Gesellschaften im Sinn des § 264a Absatz 1." "erstr-section-335a-not-applied" "§ 335a ist nicht entsprechend angewandt." (in_erstr_section_335a_not_applied.findings) in_erstr_section_335a_not_applied.atTime.tick?
def in_erstr_other_version : Erstreckung := ({ b_erstr with pinnedVersionApplies := .no } : Erstreckung)
def case_erstr_other_version : PackageCase := mkCase "Geprüft ist die Erstreckung der Vorschriften der §§ 331 bis 335 auf Gesellschaften im Sinn des § 264a Absatz 1." "erstr-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_erstr_other_version.findings) in_erstr_other_version.atTime.tick?

def in_mitt_full : Mitteilung := b_mitt
def case_mitt_full : PackageCase := mkCase "Geprüft sind die Mitteilungspflichten des Bundesamts für Justiz und der Staatsanwaltschaft nach § 335c." "mitt-full" "Bußgeldentscheidungen und die Entscheidung im Strafverfahren nach § 332 sind mit Rechtsmittelhinweis übermittelt." (in_mitt_full.findings) in_mitt_full.atTime.tick?
def in_mitt_fines_not_transmitted : Mitteilung := ({ b_mitt with transmittedFines := false } : Mitteilung)
def case_mitt_fines_not_transmitted : PackageCase := mkCase "Geprüft sind die Mitteilungspflichten des Bundesamts für Justiz und der Staatsanwaltschaft nach § 335c." "mitt-fines-not-transmitted" "Die Bußgeldentscheidungen sind nicht übermittelt." (in_mitt_fines_not_transmitted.findings) in_mitt_fines_not_transmitted.atTime.tick?
def in_mitt_no_fine_decision_known : Mitteilung := ({ b_mitt with fineUnder2a := .unknown } : Mitteilung)
def case_mitt_no_fine_decision_known : PackageCase := mkCase "Geprüft sind die Mitteilungspflichten des Bundesamts für Justiz und der Staatsanwaltschaft nach § 335c." "mitt-no-fine-decision-known" "Ob eine Bußgeldentscheidung vorliegt, ist nicht festgestellt." (in_mitt_no_fine_decision_known.findings) in_mitt_no_fine_decision_known.atTime.tick?
def in_mitt_decision_not_transmitted : Mitteilung := ({ b_mitt with decisionTransmitted := false } : Mitteilung)
def case_mitt_decision_not_transmitted : PackageCase := mkCase "Geprüft sind die Mitteilungspflichten des Bundesamts für Justiz und der Staatsanwaltschaft nach § 335c." "mitt-decision-not-transmitted" "Die Staatsanwaltschaft übermittelt die Entscheidung nicht." (in_mitt_decision_not_transmitted.findings) in_mitt_decision_not_transmitted.atTime.tick?
def in_mitt_offence_333a : Mitteilung := ({ b_mitt with offence := .s333a } : Mitteilung)
def case_mitt_offence_333a : PackageCase := mkCase "Geprüft sind die Mitteilungspflichten des Bundesamts für Justiz und der Staatsanwaltschaft nach § 335c." "mitt-offence-333a" "Gegenstand ist § 333a." (in_mitt_offence_333a.findings) in_mitt_offence_333a.atTime.tick?
def in_mitt_offence_331 : Mitteilung := ({ b_mitt with offence := .sonstige } : Mitteilung)
def case_mitt_offence_331 : PackageCase := mkCase "Geprüft sind die Mitteilungspflichten des Bundesamts für Justiz und der Staatsanwaltschaft nach § 335c." "mitt-offence-331" "Gegenstand ist eine Straftat nach § 331." (in_mitt_offence_331.findings) in_mitt_offence_331.atTime.tick?
def in_mitt_no_public_prosecution : Mitteilung := ({ b_mitt with publicProsecution := false } : Mitteilung)
def case_mitt_no_public_prosecution : PackageCase := mkCase "Geprüft sind die Mitteilungspflichten des Bundesamts für Justiz und der Staatsanwaltschaft nach § 335c." "mitt-no-public-prosecution" "Es ist keine öffentliche Klage erhoben." (in_mitt_no_public_prosecution.findings) in_mitt_no_public_prosecution.atTime.tick?
def in_mitt_appeal_without_note : Mitteilung := ({ b_mitt with appealNoted := false } : Mitteilung)
def case_mitt_appeal_without_note : PackageCase := mkCase "Geprüft sind die Mitteilungspflichten des Bundesamts für Justiz und der Staatsanwaltschaft nach § 335c." "mitt-appeal-without-note" "Das Rechtsmittel ist eingelegt, aber im Hinweis nicht genannt." (in_mitt_appeal_without_note.findings) in_mitt_appeal_without_note.atTime.tick?
def in_mitt_no_appeal : Mitteilung := ({ b_mitt with appealFiled := false } : Mitteilung)
def case_mitt_no_appeal : PackageCase := mkCase "Geprüft sind die Mitteilungspflichten des Bundesamts für Justiz und der Staatsanwaltschaft nach § 335c." "mitt-no-appeal" "Es ist kein Rechtsmittel eingelegt." (in_mitt_no_appeal.findings) in_mitt_no_appeal.atTime.tick?
def in_mitt_other_version : Mitteilung := ({ b_mitt with pinnedVersionApplies := .no } : Mitteilung)
def case_mitt_other_version : PackageCase := mkCase "Geprüft sind die Mitteilungspflichten des Bundesamts für Justiz und der Staatsanwaltschaft nach § 335c." "mitt-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_mitt_other_version.findings) in_mitt_other_version.atTime.tick?

def cases : List PackageCase := [
  case_erm_full,
  case_erm_no_deviation_needed,
  case_erm_deviation_unknown,
  case_erm_not_equivalent,
  case_erm_stricter_without_eu_act,
  case_erm_stricter_with_eu_act,
  case_erm_no_agreement,
  case_erm_no_regulation,
  case_erm_account_form_not_permitted,
  case_erm_credit_institution,
  case_erm_credit_institution_exempt,
  case_erm_credit_institution_exemption_unknown,
  case_erm_financial_services_institution,
  case_erm_securities_institution,
  case_erm_payment_institution,
  case_erm_third_country_branch,
  case_erm_third_country_branch_not_an_institution,
  case_erm_no_consultation_with_the_bundesbank,
  case_erm_insurer,
  case_erm_insurer_without_bundesrat,
  case_erm_pension_fund,
  case_erm_other_version,
  case_dar_full,
  case_dar_sentence_of_37_months,
  case_dar_sentence_of_61_months,
  case_dar_supervisory_board_member,
  case_dar_subsidiary_representative,
  case_dar_not_a_capital_company,
  case_dar_unknown_misstatement,
  case_dar_reckless_disclosure,
  case_dar_reckless_for_13_months,
  case_dar_reckless_for_25_months,
  case_dar_reckless_misstatement_in_the_accounts,
  case_dar_no_fault,
  case_dar_affirmation_under_another_provision,
  case_dar_affirmation_unknown,
  case_dar_affirmation_under_section_315,
  case_dar_other_version,
  case_ber_full,
  case_ber_assistant,
  case_ber_another_person,
  case_ber_sentence_of_37_months,
  case_ber_sentence_of_61_months,
  case_ber_no_pay_and_no_intent,
  case_ber_intent_to_harm_only,
  case_ber_not_a_public_interest_entity,
  case_ber_reckless_certificate,
  case_ber_reckless_for_25_months,
  case_ber_reckless_for_an_ordinary_company,
  case_ber_concealment_only,
  case_ber_audit_of_another_company,
  case_ber_certificate_unknown,
  case_ber_no_fault,
  case_ber_other_version,
  case_geh_full,
  case_geh_sentence_of_13_months,
  case_geh_sentence_of_25_months,
  case_geh_authorised_disclosure,
  case_geh_no_complaint,
  case_geh_disclosure_without_pay,
  case_geh_exploitation_only,
  case_geh_learned_outside_the_audit,
  case_geh_not_a_secret,
  case_geh_unauthorised_unknown,
  case_geh_no_intent,
  case_geh_other_version,
  case_aus_full,
  case_aus_advantage_only,
  case_aus_repetition_only,
  case_aus_neither_advantage_nor_repetition,
  case_aus_sentence_of_13_months,
  case_aus_not_a_committee_member,
  case_aus_act_unknown,
  case_aus_no_intent,
  case_aus_other_version,
  case_bus_full,
  case_bus_ordinary_company_certificate,
  case_bus_exempt_credit_institution,
  case_bus_exempt_financial_services_institution,
  case_bus_exempt_securities_institution,
  case_bus_exempt_payment_institution,
  case_bus_exempt_insurer,
  case_bus_exempt_pension_fund,
  case_bus_no_intent,
  case_bus_reckless,
  case_bus_not_an_organ_member,
  case_bus_not_a_registered_person,
  case_bus_valuation_breach_unknown,
  case_bus_classification_complied_with,
  case_bus_group_valuation_complied_with,
  case_bus_regulation_without_reference,
  case_bus_determinations_made,
  case_bus_governance_breach_unknown,
  case_bus_excluded_auditor_unknown,
  case_bus_no_certificate,
  case_bus_accounts_not_audited_by_law,
  case_bus_no_breach_of_the_eu_regulation,
  case_bus_not_a_committee_member,
  case_bus_independence_monitored,
  case_bus_other_version,
  case_geld_full,
  case_geld_ordinary_company_50000,
  case_geld_ordinary_company_50001,
  case_geld_capital_market_company_capped_at_50000,
  case_geld_certificate_public_interest_500000,
  case_geld_certificate_public_interest_500001,
  case_geld_certificate_other_company_50000,
  case_geld_certificate_other_company_50001,
  case_geld_certificate_regulation_breach_500000,
  case_geld_committee_member_500000,
  case_geld_committee_member_wrong_authority,
  case_geld_two_million_euro_without_advantage,
  case_geld_above_two_million_without_advantage,
  case_geld_above_two_million_with_advantage,
  case_geld_association_fine_10_million,
  case_geld_association_fine_above_10_million,
  case_geld_association_fine_five_percent,
  case_geld_association_fine_above_five_percent,
  case_geld_association_fine_twice_the_advantage,
  case_geld_association_fine_for_the_certificate,
  case_geld_association_fine_without_section_30_3,
  case_geld_association_fine_for_another_company,
  case_geld_turnover_of_an_eu_company,
  case_geld_turnover_net_revenue,
  case_geld_turnover_national_rules,
  case_geld_turnover_of_the_group,
  case_geld_turnover_of_a_subsidiary_taken_alone,
  case_geld_turnover_of_the_preceding_year,
  case_geld_current_year_used_although_unavailable,
  case_geld_turnover_estimated,
  case_geld_estimated_although_prior_year_available,
  case_geld_crypto_institute,
  case_geld_wrong_authority_for_a_capital_market_company,
  case_geld_capital_market_unknown,
  case_geld_other_version,
  case_ord_full,
  case_ord_branch_duty,
  case_ord_other_duty,
  case_ord_no_proceeding_against_the_company,
  case_ord_not_followed_unknown,
  case_ord_another_authority,
  case_ord_fine_2499,
  case_ord_fine_2500,
  case_ord_fine_25000,
  case_ord_fine_25001,
  case_ord_fine_below_the_minimum_after_reduction,
  case_ord_capital_market_10_million,
  case_ord_capital_market_above_10_million,
  case_ord_capital_market_five_percent,
  case_ord_capital_market_above_five_percent,
  case_ord_capital_market_twice_the_advantage,
  case_ord_capital_market_member_2_million,
  case_ord_capital_market_member_above_2_million,
  case_ord_capital_market_member_twice_the_advantage,
  case_ord_no_discretion,
  case_ord_earlier_breaches_ignored,
  case_ord_threat_with_five_weeks,
  case_ord_threat_with_seven_weeks,
  case_ord_threat_without_a_fixed_amount,
  case_ord_costs_not_imposed,
  case_ord_objection_suspends,
  case_ord_no_objection,
  case_ord_fixed_on_day_42,
  case_ord_fixed_on_day_43,
  case_ord_complied_in_time,
  case_ord_micro_company_late,
  case_ord_micro_company_not_reduced,
  case_ord_small_company_late,
  case_ord_medium_company_late,
  case_ord_threat_of_exactly_2500,
  case_ord_slight_exceeding,
  case_ord_slight_exceeding_without_reduction,
  case_ord_earlier_circumstances_only,
  case_ord_later_circumstances_considered,
  case_ord_restoration_without_fault,
  case_ord_restoration_with_fault,
  case_ord_restoration_fault_unknown,
  case_ord_application_on_day_14,
  case_ord_application_on_day_15,
  case_ord_application_oral,
  case_ord_catch_up_on_day_42,
  case_ord_catch_up_on_day_43,
  case_ord_one_year_lapsed,
  case_ord_exactly_twelve_months,
  case_ord_applied_after_thirteen_months,
  case_ord_caught_up_after_thirteen_months,
  case_ord_size_indication_requested,
  case_ord_size_known,
  case_ord_indication_not_requested,
  case_ord_relief_not_presumed,
  case_ord_other_version,
  case_besch_full,
  case_besch_dismissed_objection,
  case_besch_complaint_against_the_threat,
  case_besch_no_suspensive_effect,
  case_besch_complaint_on_day_15,
  case_besch_another_court,
  case_besch_not_admitted,
  case_besch_office_without_a_lawyer,
  case_besch_party_without_a_lawyer,
  case_besch_other_version,
  case_erstr_full,
  case_erstr_against_the_partnership,
  case_erstr_against_the_board_of_the_general_partner,
  case_erstr_against_another_person,
  case_erstr_not_a_partnership_under_264a,
  case_erstr_partnership_unknown,
  case_erstr_provision_333,
  case_erstr_provision_336,
  case_erstr_section_335a_not_applied,
  case_erstr_other_version,
  case_mitt_full,
  case_mitt_fines_not_transmitted,
  case_mitt_no_fine_decision_known,
  case_mitt_decision_not_transmitted,
  case_mitt_offence_333a,
  case_mitt_offence_331,
  case_mitt_no_public_prosecution,
  case_mitt_appeal_without_note,
  case_mitt_no_appeal,
  case_mitt_other_version]

/-! #### Nachweise -/

theorem regulation_power_depends_on_branch_agreement_and_institution_type :
    (in_erm_full.rule_330_1_1.established &&
    in_erm_full.rule_330_1_2.established &&
    in_erm_full.rule_330_1_3.established &&
    in_erm_full.rule_330_1_4.established &&
    !(in_erm_full.rule_330_2_1_1.established) &&
    !(in_erm_full.rule_330_2_1_2.established) &&
    !(in_erm_full.rule_330_2_1_3.established) &&
    !(in_erm_full.rule_330_2_1_4.established) &&
    !(in_erm_full.rule_330_2_2.established) &&
    !(in_erm_full.rule_330_2_3.established) &&
    !(in_erm_full.rule_330_3_1.established) &&
    !(in_erm_full.rule_330_3_3.established) &&
    !(in_erm_full.rule_330_5_1.established) &&
    !(in_erm_full.rule_330_1_5.established) &&
    in_erm_no_deviation_needed.rule_330_1_5.established &&
    in_erm_no_deviation_needed.rule_330_1_2.established &&
    !(in_erm_no_deviation_needed.rule_330_1_1.established) &&
    !(in_erm_no_deviation_needed.rule_330_1_4.established) &&
    !(in_erm_deviation_unknown.rule_330_1_1.established) &&
    !(in_erm_deviation_unknown.rule_330_1_4.established) &&
    !(in_erm_deviation_unknown.rule_330_1_5.established) &&
    in_erm_not_equivalent.rule_330_1_1.established &&
    !(in_erm_not_equivalent.rule_330_1_2.established) &&
    in_erm_stricter_without_eu_act.rule_330_1_1.established &&
    !(in_erm_stricter_without_eu_act.rule_330_1_3.established) &&
    in_erm_stricter_with_eu_act.rule_330_1_3.established &&
    in_erm_no_agreement.rule_330_1_2.established &&
    !(in_erm_no_agreement.rule_330_1_1.established) &&
    !(in_erm_no_regulation.rule_330_1_1.established) &&
    !(in_erm_no_regulation.rule_330_1_2.established) &&
    !(in_erm_no_regulation.rule_330_1_3.established) &&
    !(in_erm_no_regulation.rule_330_1_4.established) &&
    in_erm_account_form_not_permitted.rule_330_1_1.established &&
    !(in_erm_account_form_not_permitted.rule_330_1_4.established) &&
    !(in_erm_account_form_not_permitted.rule_330_1_5.established) &&
    in_erm_credit_institution.rule_330_2_1_1.established &&
    in_erm_credit_institution.rule_330_2_3.established &&
    !(in_erm_credit_institution.rule_330_2_1_2.established) &&
    !(in_erm_credit_institution.rule_330_2_1_3.established) &&
    !(in_erm_credit_institution.rule_330_2_1_4.established)) = true := by
  decide +kernel

theorem regulation_power_depends_on_branch_agreement_and_institution_type_part_2 :
    (!(in_erm_credit_institution.rule_330_1_1.established) &&
    !(in_erm_credit_institution.rule_330_3_1.established) &&
    !(in_erm_credit_institution_exempt.rule_330_2_1_1.established) &&
    !(in_erm_credit_institution_exemption_unknown.rule_330_2_1_1.established) &&
    in_erm_financial_services_institution.rule_330_2_1_2.established &&
    !(in_erm_financial_services_institution.rule_330_2_1_1.established) &&
    in_erm_securities_institution.rule_330_2_1_3.established &&
    !(in_erm_securities_institution.rule_330_2_1_1.established) &&
    in_erm_payment_institution.rule_330_2_1_4.established &&
    !(in_erm_payment_institution.rule_330_2_1_1.established) &&
    in_erm_third_country_branch.rule_330_2_2.established &&
    in_erm_third_country_branch.rule_330_2_3.established &&
    in_erm_third_country_branch_not_an_institution.rule_330_2_3.established &&
    !(in_erm_third_country_branch_not_an_institution.rule_330_2_2.established) &&
    in_erm_no_consultation_with_the_bundesbank.rule_330_2_1_1.established &&
    !(in_erm_no_consultation_with_the_bundesbank.rule_330_2_3.established) &&
    in_erm_insurer.rule_330_3_1.established &&
    in_erm_insurer.rule_330_3_3.established &&
    !(in_erm_insurer.rule_330_1_1.established) &&
    !(in_erm_insurer.rule_330_2_3.established) &&
    in_erm_insurer_without_bundesrat.rule_330_3_1.established &&
    !(in_erm_insurer_without_bundesrat.rule_330_3_3.established) &&
    in_erm_pension_fund.rule_330_5_1.established &&
    !(in_erm_pension_fund.rule_330_3_1.established) &&
    !(in_erm_other_version.rule_330_1_1.established) &&
    !(in_erm_other_version.rule_330_1_2.established)) = true := by
  decide +kernel

theorem misstatement_offences_need_intent_and_stay_within_the_sentence_frames :
    (in_dar_full.rule_331_1_1.established &&
    in_dar_full.rule_331_1_1_1.established &&
    in_dar_full.rule_331_1_1_1a.established &&
    in_dar_full.rule_331_1_1_2.established &&
    in_dar_full.rule_331_1_1_3.established &&
    in_dar_full.rule_331_1_1_4.established &&
    in_dar_full.rule_331a_1_1.established &&
    !(in_dar_full.rule_331_2_1.established) &&
    !(in_dar_full.rule_331a_2_1.established) &&
    in_dar_sentence_of_37_months.rule_331_1_1_1.established &&
    in_dar_sentence_of_37_months.rule_331a_1_1.established &&
    !(in_dar_sentence_of_37_months.rule_331_1_1.established) &&
    in_dar_sentence_of_61_months.rule_331_1_1_1.established &&
    !(in_dar_sentence_of_61_months.rule_331_1_1.established) &&
    !(in_dar_sentence_of_61_months.rule_331a_1_1.established) &&
    in_dar_supervisory_board_member.rule_331_1_1_1.established &&
    in_dar_supervisory_board_member.rule_331_1_1_2.established &&
    in_dar_supervisory_board_member.rule_331_1_1.established &&
    !(in_dar_supervisory_board_member.rule_331_1_1_1a.established) &&
    !(in_dar_supervisory_board_member.rule_331_1_1_3.established) &&
    !(in_dar_supervisory_board_member.rule_331_1_1_4.established) &&
    in_dar_subsidiary_representative.rule_331_1_1_4.established &&
    !(in_dar_subsidiary_representative.rule_331_1_1_1.established) &&
    !(in_dar_subsidiary_representative.rule_331_1_1_2.established) &&
    !(in_dar_subsidiary_representative.rule_331_1_1_1a.established) &&
    !(in_dar_subsidiary_representative.rule_331_1_1_3.established) &&
    !(in_dar_not_a_capital_company.rule_331_1_1.established) &&
    !(in_dar_not_a_capital_company.rule_331_1_1_1.established) &&
    !(in_dar_not_a_capital_company.rule_331_1_1_1a.established) &&
    !(in_dar_not_a_capital_company.rule_331_1_1_2.established) &&
    !(in_dar_not_a_capital_company.rule_331_1_1_3.established) &&
    !(in_dar_not_a_capital_company.rule_331_1_1_4.established) &&
    in_dar_unknown_misstatement.rule_331_1_1_2.established &&
    in_dar_unknown_misstatement.rule_331_1_1.established &&
    !(in_dar_unknown_misstatement.rule_331_1_1_1.established) &&
    in_dar_reckless_disclosure.rule_331_2_1.established &&
    in_dar_reckless_disclosure.rule_331a_2_1.established &&
    !(in_dar_reckless_disclosure.rule_331_1_1.established) &&
    !(in_dar_reckless_disclosure.rule_331_1_1_1a.established) &&
    !(in_dar_reckless_disclosure.rule_331_1_1_3.established)) = true := by
  decide +kernel

theorem misstatement_offences_need_intent_and_stay_within_the_sentence_frames_part_2 :
    (!(in_dar_reckless_disclosure.rule_331a_1_1.established) &&
    in_dar_reckless_for_13_months.rule_331a_2_1.established &&
    !(in_dar_reckless_for_13_months.rule_331_2_1.established) &&
    !(in_dar_reckless_for_25_months.rule_331_2_1.established) &&
    !(in_dar_reckless_for_25_months.rule_331a_2_1.established) &&
    !(in_dar_reckless_misstatement_in_the_accounts.rule_331_2_1.established) &&
    !(in_dar_reckless_misstatement_in_the_accounts.rule_331_1_1_1.established) &&
    !(in_dar_reckless_misstatement_in_the_accounts.rule_331_1_1.established) &&
    !(in_dar_no_fault.rule_331_1_1.established) &&
    !(in_dar_no_fault.rule_331_1_1_1.established) &&
    !(in_dar_no_fault.rule_331_1_1_2.established) &&
    !(in_dar_no_fault.rule_331_1_1_4.established) &&
    !(in_dar_no_fault.rule_331a_1_1.established) &&
    !(in_dar_no_fault.rule_331a_2_1.established) &&
    !(in_dar_no_fault.rule_331_2_1.established) &&
    in_dar_affirmation_under_another_provision.rule_331_1_1.established &&
    !(in_dar_affirmation_under_another_provision.rule_331a_1_1.established) &&
    !(in_dar_affirmation_unknown.rule_331a_1_1.established) &&
    in_dar_affirmation_under_section_315.rule_331a_1_1.established &&
    !(in_dar_other_version.rule_331_1_1.established) &&
    !(in_dar_other_version.rule_331a_1_1.established)) = true := by
  decide +kernel

theorem reporting_offences_need_auditor_status_and_scale_with_motive :
    (in_ber_full.rule_332_1_1.established &&
    in_ber_full.rule_332_1_2.established &&
    in_ber_full.rule_332_1_3.established &&
    in_ber_full.rule_332_2_1.established &&
    in_ber_full.rule_332_2_2.established &&
    !(in_ber_full.rule_332_3_1.established) &&
    in_ber_assistant.rule_332_1_1.established &&
    in_ber_assistant.rule_332_1_2.established &&
    in_ber_assistant.rule_332_2_1.established &&
    in_ber_another_person.rule_332_2_2.established &&
    !(in_ber_another_person.rule_332_1_1.established) &&
    !(in_ber_another_person.rule_332_1_2.established) &&
    !(in_ber_another_person.rule_332_1_3.established) &&
    !(in_ber_another_person.rule_332_2_1.established) &&
    in_ber_sentence_of_37_months.rule_332_2_1.established &&
    in_ber_sentence_of_37_months.rule_332_2_2.established &&
    !(in_ber_sentence_of_37_months.rule_332_1_1.established) &&
    !(in_ber_sentence_of_37_months.rule_332_1_2.established) &&
    !(in_ber_sentence_of_37_months.rule_332_1_3.established) &&
    !(in_ber_sentence_of_61_months.rule_332_2_1.established) &&
    !(in_ber_sentence_of_61_months.rule_332_2_2.established) &&
    in_ber_no_pay_and_no_intent.rule_332_1_1.established &&
    !(in_ber_no_pay_and_no_intent.rule_332_2_1.established) &&
    in_ber_intent_to_harm_only.rule_332_2_1.established &&
    in_ber_not_a_public_interest_entity.rule_332_1_3.established &&
    in_ber_not_a_public_interest_entity.rule_332_2_1.established &&
    !(in_ber_not_a_public_interest_entity.rule_332_2_2.established) &&
    !(in_ber_not_a_public_interest_entity.rule_332_3_1.established) &&
    in_ber_reckless_certificate.rule_332_3_1.established &&
    !(in_ber_reckless_certificate.rule_332_1_1.established) &&
    !(in_ber_reckless_certificate.rule_332_1_3.established) &&
    !(in_ber_reckless_certificate.rule_332_2_1.established) &&
    !(in_ber_reckless_certificate.rule_332_2_2.established) &&
    !(in_ber_reckless_for_25_months.rule_332_3_1.established) &&
    !(in_ber_reckless_for_an_ordinary_company.rule_332_3_1.established) &&
    !(in_ber_reckless_for_an_ordinary_company.rule_332_1_3.established) &&
    in_ber_concealment_only.rule_332_1_2.established &&
    in_ber_concealment_only.rule_332_2_1.established &&
    !(in_ber_concealment_only.rule_332_1_1.established) &&
    !(in_ber_concealment_only.rule_332_1_3.established)) = true := by
  decide +kernel

theorem reporting_offences_need_auditor_status_and_scale_with_motive_part_2 :
    (!(in_ber_concealment_only.rule_332_2_2.established) &&
    !(in_ber_concealment_only.rule_332_3_1.established) &&
    in_ber_audit_of_another_company.rule_332_2_2.established &&
    !(in_ber_audit_of_another_company.rule_332_1_1.established) &&
    !(in_ber_audit_of_another_company.rule_332_1_2.established) &&
    !(in_ber_audit_of_another_company.rule_332_1_3.established) &&
    !(in_ber_audit_of_another_company.rule_332_2_1.established) &&
    in_ber_certificate_unknown.rule_332_1_1.established &&
    !(in_ber_certificate_unknown.rule_332_1_3.established) &&
    !(in_ber_certificate_unknown.rule_332_2_2.established) &&
    !(in_ber_no_fault.rule_332_1_1.established) &&
    !(in_ber_no_fault.rule_332_1_2.established) &&
    !(in_ber_no_fault.rule_332_1_3.established) &&
    !(in_ber_no_fault.rule_332_2_1.established) &&
    !(in_ber_no_fault.rule_332_2_2.established) &&
    !(in_ber_no_fault.rule_332_3_1.established) &&
    !(in_ber_other_version.rule_332_1_1.established)) = true := by
  decide +kernel

theorem secrecy_offence_needs_unauthorised_conduct_and_a_complaint :
    (in_geh_full.rule_333_1_1.established &&
    in_geh_full.rule_333_2_1.established &&
    in_geh_full.rule_333_2_2.established &&
    in_geh_full.rule_333_3_1.established &&
    in_geh_sentence_of_13_months.rule_333_2_1.established &&
    in_geh_sentence_of_13_months.rule_333_2_2.established &&
    !(in_geh_sentence_of_13_months.rule_333_1_1.established) &&
    in_geh_sentence_of_25_months.rule_333_3_1.established &&
    !(in_geh_sentence_of_25_months.rule_333_1_1.established) &&
    !(in_geh_sentence_of_25_months.rule_333_2_1.established) &&
    !(in_geh_sentence_of_25_months.rule_333_2_2.established) &&
    !(in_geh_authorised_disclosure.rule_333_1_1.established) &&
    !(in_geh_authorised_disclosure.rule_333_2_1.established) &&
    !(in_geh_authorised_disclosure.rule_333_2_2.established) &&
    !(in_geh_authorised_disclosure.rule_333_3_1.established) &&
    in_geh_no_complaint.rule_333_1_1.established &&
    !(in_geh_no_complaint.rule_333_3_1.established) &&
    in_geh_disclosure_without_pay.rule_333_1_1.established &&
    !(in_geh_disclosure_without_pay.rule_333_2_1.established) &&
    in_geh_exploitation_only.rule_333_2_2.established &&
    in_geh_exploitation_only.rule_333_3_1.established &&
    !(in_geh_exploitation_only.rule_333_1_1.established) &&
    !(in_geh_exploitation_only.rule_333_2_1.established) &&
    !(in_geh_learned_outside_the_audit.rule_333_1_1.established) &&
    !(in_geh_learned_outside_the_audit.rule_333_2_1.established) &&
    !(in_geh_learned_outside_the_audit.rule_333_2_2.established) &&
    !(in_geh_learned_outside_the_audit.rule_333_3_1.established) &&
    !(in_geh_not_a_secret.rule_333_1_1.established) &&
    !(in_geh_not_a_secret.rule_333_2_2.established) &&
    !(in_geh_unauthorised_unknown.rule_333_1_1.established) &&
    !(in_geh_no_intent.rule_333_1_1.established) &&
    !(in_geh_no_intent.rule_333_2_1.established) &&
    !(in_geh_no_intent.rule_333_2_2.established) &&
    !(in_geh_no_intent.rule_333_3_1.established) &&
    !(in_geh_other_version.rule_333_1_1.established)) = true := by
  decide +kernel

theorem committee_offence_needs_advantage_or_persistent_repetition :
    (in_aus_full.rule_333a_1_1.established &&
    in_aus_full.rule_333a_1_1_1.established &&
    in_aus_full.rule_333a_1_1_2.established &&
    in_aus_advantage_only.rule_333a_1_1.established &&
    in_aus_advantage_only.rule_333a_1_1_1.established &&
    !(in_aus_advantage_only.rule_333a_1_1_2.established) &&
    in_aus_repetition_only.rule_333a_1_1.established &&
    in_aus_repetition_only.rule_333a_1_1_2.established &&
    !(in_aus_repetition_only.rule_333a_1_1_1.established) &&
    !(in_aus_neither_advantage_nor_repetition.rule_333a_1_1.established) &&
    !(in_aus_neither_advantage_nor_repetition.rule_333a_1_1_1.established) &&
    !(in_aus_neither_advantage_nor_repetition.rule_333a_1_1_2.established) &&
    in_aus_sentence_of_13_months.rule_333a_1_1_1.established &&
    !(in_aus_sentence_of_13_months.rule_333a_1_1.established) &&
    !(in_aus_not_a_committee_member.rule_333a_1_1.established) &&
    !(in_aus_not_a_committee_member.rule_333a_1_1_1.established) &&
    !(in_aus_not_a_committee_member.rule_333a_1_1_2.established) &&
    !(in_aus_act_unknown.rule_333a_1_1.established) &&
    !(in_aus_act_unknown.rule_333a_1_1_1.established) &&
    !(in_aus_act_unknown.rule_333a_1_1_2.established) &&
    !(in_aus_no_intent.rule_333a_1_1.established) &&
    !(in_aus_no_intent.rule_333a_1_1_1.established) &&
    !(in_aus_other_version.rule_333a_1_1.established)) = true := by
  decide +kernel

theorem administrative_offences_need_intent_and_exclude_listed_institutions :
    (in_bus_full.rule_334_1_1_1_a.established &&
    in_bus_full.rule_334_1_1_1_b.established &&
    in_bus_full.rule_334_1_1_1_c.established &&
    in_bus_full.rule_334_1_1_1_d.established &&
    in_bus_full.rule_334_1_1_2_a.established &&
    in_bus_full.rule_334_1_1_2_b.established &&
    in_bus_full.rule_334_1_1_2_c.established &&
    in_bus_full.rule_334_1_1_2_d.established &&
    in_bus_full.rule_334_1_1_2_e.established &&
    in_bus_full.rule_334_1_1_2_f.established &&
    in_bus_full.rule_334_1_1_3.established &&
    in_bus_full.rule_334_1_1_3a.established &&
    in_bus_full.rule_334_1_1_4.established &&
    in_bus_full.rule_334_1_1_5.established &&
    in_bus_full.rule_334_1_1_6.established &&
    in_bus_full.rule_334_1_2.established &&
    in_bus_full.rule_334_1_3.established &&
    in_bus_full.rule_334_2_1_1.established &&
    in_bus_full.rule_334_2_2_1.established &&
    in_bus_full.rule_334_2_2_2.established &&
    in_bus_full.rule_334_2_3.established &&
    in_bus_full.rule_334_2a_1_1.established &&
    in_bus_full.rule_334_2a_1_2.established &&
    in_bus_full.rule_334_2a_1_3.established &&
    !(in_bus_full.rule_334_2_1_2.established) &&
    !(in_bus_full.rule_334_5_1_1.established) &&
    !(in_bus_full.rule_334_5_1_2.established) &&
    !(in_bus_full.rule_334_5_1_3.established) &&
    !(in_bus_full.rule_334_5_1_4.established) &&
    !(in_bus_full.rule_334_5_1_5.established) &&
    !(in_bus_full.rule_334_5_1_6.established) &&
    in_bus_ordinary_company_certificate.rule_334_2_1_2.established &&
    !(in_bus_ordinary_company_certificate.rule_334_2_1_1.established) &&
    !(in_bus_ordinary_company_certificate.rule_334_2_2_1.established) &&
    !(in_bus_ordinary_company_certificate.rule_334_2_2_2.established) &&
    in_bus_exempt_credit_institution.rule_334_5_1_1.established &&
    !(in_bus_exempt_credit_institution.rule_334_1_1_1_a.established) &&
    !(in_bus_exempt_credit_institution.rule_334_2_1_1.established) &&
    !(in_bus_exempt_credit_institution.rule_334_2a_1_1.established) &&
    !(in_bus_exempt_credit_institution.rule_334_1_1_6.established)) = true := by
  decide +kernel

theorem administrative_offences_need_intent_and_exclude_listed_institutions_part_2 :
    (in_bus_exempt_financial_services_institution.rule_334_5_1_2.established &&
    !(in_bus_exempt_financial_services_institution.rule_334_1_1_1_b.established) &&
    in_bus_exempt_securities_institution.rule_334_5_1_3.established &&
    !(in_bus_exempt_securities_institution.rule_334_1_1_1_b.established) &&
    in_bus_exempt_payment_institution.rule_334_5_1_4.established &&
    !(in_bus_exempt_payment_institution.rule_334_1_1_1_b.established) &&
    in_bus_exempt_insurer.rule_334_5_1_5.established &&
    !(in_bus_exempt_insurer.rule_334_1_1_1_b.established) &&
    in_bus_exempt_pension_fund.rule_334_5_1_6.established &&
    !(in_bus_exempt_pension_fund.rule_334_1_1_1_b.established) &&
    in_bus_no_intent.rule_334_2_3.established &&
    !(in_bus_no_intent.rule_334_1_1_1_a.established) &&
    !(in_bus_no_intent.rule_334_1_1_5.established) &&
    !(in_bus_no_intent.rule_334_2_1_1.established) &&
    !(in_bus_no_intent.rule_334_2a_1_1.established) &&
    !(in_bus_reckless.rule_334_1_1_3.established) &&
    !(in_bus_reckless.rule_334_2_2_1.established) &&
    !(in_bus_reckless.rule_334_2a_1_3.established) &&
    in_bus_not_an_organ_member.rule_334_1_1_5.established &&
    !(in_bus_not_an_organ_member.rule_334_1_1_1_a.established) &&
    !(in_bus_not_an_organ_member.rule_334_1_1_4.established) &&
    !(in_bus_not_an_organ_member.rule_334_1_1_6.established) &&
    !(in_bus_not_an_organ_member.rule_334_1_2.established) &&
    !(in_bus_not_an_organ_member.rule_334_1_3.established) &&
    in_bus_not_a_registered_person.rule_334_1_1_1_a.established &&
    !(in_bus_not_a_registered_person.rule_334_1_1_5.established) &&
    in_bus_valuation_breach_unknown.rule_334_1_1_1_a.established &&
    in_bus_valuation_breach_unknown.rule_334_1_1_1_c.established &&
    !(in_bus_valuation_breach_unknown.rule_334_1_1_1_b.established) &&
    in_bus_classification_complied_with.rule_334_1_1_1_d.established &&
    !(in_bus_classification_complied_with.rule_334_1_1_1_c.established) &&
    in_bus_group_valuation_complied_with.rule_334_1_1_2_c.established &&
    !(in_bus_group_valuation_complied_with.rule_334_1_1_2_d.established) &&
    in_bus_regulation_without_reference.rule_334_1_1_5.established &&
    !(in_bus_regulation_without_reference.rule_334_1_1_6.established) &&
    in_bus_determinations_made.rule_334_1_1_3.established &&
    in_bus_determinations_made.rule_334_1_1_4.established &&
    !(in_bus_determinations_made.rule_334_1_2.established) &&
    !(in_bus_determinations_made.rule_334_1_3.established) &&
    in_bus_governance_breach_unknown.rule_334_1_1_3a.established) = true := by
  decide +kernel

theorem administrative_offences_need_intent_and_exclude_listed_institutions_part_3 :
    (!(in_bus_governance_breach_unknown.rule_334_1_2.established) &&
    !(in_bus_governance_breach_unknown.rule_334_1_3.established) &&
    in_bus_excluded_auditor_unknown.rule_334_2_2_1.established &&
    in_bus_excluded_auditor_unknown.rule_334_2_3.established &&
    !(in_bus_excluded_auditor_unknown.rule_334_2_1_1.established) &&
    in_bus_no_certificate.rule_334_2_3.established &&
    !(in_bus_no_certificate.rule_334_2_1_1.established) &&
    !(in_bus_no_certificate.rule_334_2_2_1.established) &&
    !(in_bus_no_certificate.rule_334_2_2_2.established) &&
    !(in_bus_accounts_not_audited_by_law.rule_334_2_3.established) &&
    !(in_bus_accounts_not_audited_by_law.rule_334_2_1_1.established) &&
    !(in_bus_accounts_not_audited_by_law.rule_334_2_2_2.established) &&
    in_bus_no_breach_of_the_eu_regulation.rule_334_2_1_1.established &&
    !(in_bus_no_breach_of_the_eu_regulation.rule_334_2_2_1.established) &&
    !(in_bus_no_breach_of_the_eu_regulation.rule_334_2_2_2.established) &&
    !(in_bus_not_a_committee_member.rule_334_2a_1_1.established) &&
    !(in_bus_not_a_committee_member.rule_334_2a_1_2.established) &&
    !(in_bus_not_a_committee_member.rule_334_2a_1_3.established) &&
    in_bus_independence_monitored.rule_334_2a_1_2.established &&
    !(in_bus_independence_monitored.rule_334_2a_1_1.established) &&
    !(in_bus_independence_monitored.rule_334_2a_1_3.established) &&
    !(in_bus_other_version.rule_334_1_1_1_a.established) &&
    !(in_bus_other_version.rule_334_2_3.established)) = true := by
  decide +kernel

theorem fine_ceilings_follow_the_offence_and_capital_market_status :
    (in_geld_full.rule_334_3_2_1.established &&
    in_geld_full.rule_334_3_2_2.established &&
    in_geld_full.rule_334_3_2.established &&
    in_geld_full.rule_334_3b_1_1.established &&
    in_geld_full.rule_334_4_1.established &&
    !(in_geld_full.rule_334_3_1_a.established) &&
    !(in_geld_full.rule_334_3_1_b.established) &&
    !(in_geld_full.rule_334_3a_1.established) &&
    !(in_geld_full.rule_334_3a_1_1.established) &&
    !(in_geld_full.rule_334_3a_1_2.established) &&
    !(in_geld_full.rule_334_3a_1_3.established) &&
    !(in_geld_full.rule_334_3a_2.established) &&
    !(in_geld_full.rule_334_3b_1_2.established) &&
    !(in_geld_full.rule_334_3b_2.established) &&
    !(in_geld_full.rule_334_3b_3_1.established) &&
    !(in_geld_full.rule_334_3b_3_2.established) &&
    !(in_geld_full.rule_334_4_2_a.established) &&
    !(in_geld_full.rule_334_4_2_b.established) &&
    !(in_geld_full.rule_334_4_3.established) &&
    in_geld_ordinary_company_50000.rule_334_3_1_b.established &&
    in_geld_ordinary_company_50000.rule_334_4_2_a.established &&
    !(in_geld_ordinary_company_50000.rule_334_3_2.established) &&
    !(in_geld_ordinary_company_50000.rule_334_3_2_1.established) &&
    !(in_geld_ordinary_company_50000.rule_334_3_2_2.established) &&
    !(in_geld_ordinary_company_50000.rule_334_4_1.established) &&
    !(in_geld_ordinary_company_50001.rule_334_3_1_b.established) &&
    in_geld_capital_market_company_capped_at_50000.rule_334_3_2_1.established &&
    !(in_geld_capital_market_company_capped_at_50000.rule_334_3_1_b.established) &&
    in_geld_certificate_public_interest_500000.rule_334_3_1_a.established &&
    in_geld_certificate_public_interest_500000.rule_334_4_3.established &&
    !(in_geld_certificate_public_interest_500000.rule_334_3_1_b.established) &&
    !(in_geld_certificate_public_interest_500000.rule_334_4_1.established) &&
    !(in_geld_certificate_public_interest_500000.rule_334_3_2.established) &&
    in_geld_certificate_public_interest_500001.rule_334_4_3.established &&
    !(in_geld_certificate_public_interest_500001.rule_334_3_1_a.established) &&
    in_geld_certificate_other_company_50000.rule_334_3_1_b.established &&
    in_geld_certificate_other_company_50000.rule_334_4_3.established &&
    !(in_geld_certificate_other_company_50000.rule_334_3_1_a.established) &&
    !(in_geld_certificate_other_company_50001.rule_334_3_1_b.established) &&
    in_geld_certificate_regulation_breach_500000.rule_334_3_1_a.established) = true := by
  decide +kernel

theorem fine_ceilings_follow_the_offence_and_capital_market_status_part_2 :
    (in_geld_certificate_regulation_breach_500000.rule_334_4_3.established &&
    in_geld_committee_member_500000.rule_334_3_1_a.established &&
    in_geld_committee_member_500000.rule_334_4_2_b.established &&
    !(in_geld_committee_member_500000.rule_334_4_3.established) &&
    !(in_geld_committee_member_500000.rule_334_4_2_a.established) &&
    !(in_geld_committee_member_wrong_authority.rule_334_4_2_b.established) &&
    !(in_geld_committee_member_wrong_authority.rule_334_4_3.established) &&
    in_geld_two_million_euro_without_advantage.rule_334_3_2.established &&
    in_geld_two_million_euro_without_advantage.rule_334_3_2_1.established &&
    !(in_geld_two_million_euro_without_advantage.rule_334_3_2_2.established) &&
    !(in_geld_above_two_million_without_advantage.rule_334_3_2.established) &&
    !(in_geld_above_two_million_without_advantage.rule_334_3_2_1.established) &&
    !(in_geld_above_two_million_without_advantage.rule_334_3_2_2.established) &&
    in_geld_above_two_million_with_advantage.rule_334_3_2.established &&
    in_geld_above_two_million_with_advantage.rule_334_3_2_2.established &&
    !(in_geld_above_two_million_with_advantage.rule_334_3_2_1.established) &&
    in_geld_association_fine_10_million.rule_334_3a_1.established &&
    in_geld_association_fine_10_million.rule_334_3a_1_1.established &&
    !(in_geld_association_fine_10_million.rule_334_3a_1_2.established) &&
    !(in_geld_association_fine_10_million.rule_334_3a_1_3.established) &&
    !(in_geld_association_fine_10_million.rule_334_3_2.established) &&
    !(in_geld_association_fine_above_10_million.rule_334_3a_1.established) &&
    !(in_geld_association_fine_above_10_million.rule_334_3a_1_1.established) &&
    !(in_geld_association_fine_above_10_million.rule_334_3a_1_2.established) &&
    !(in_geld_association_fine_above_10_million.rule_334_3a_1_3.established) &&
    in_geld_association_fine_five_percent.rule_334_3a_1.established &&
    in_geld_association_fine_five_percent.rule_334_3a_1_2.established &&
    !(in_geld_association_fine_five_percent.rule_334_3a_1_1.established) &&
    !(in_geld_association_fine_above_five_percent.rule_334_3a_1.established) &&
    !(in_geld_association_fine_above_five_percent.rule_334_3a_1_2.established) &&
    in_geld_association_fine_twice_the_advantage.rule_334_3a_1.established &&
    in_geld_association_fine_twice_the_advantage.rule_334_3a_1_3.established &&
    !(in_geld_association_fine_twice_the_advantage.rule_334_3a_1_1.established) &&
    !(in_geld_association_fine_twice_the_advantage.rule_334_3a_1_2.established) &&
    in_geld_association_fine_for_the_certificate.rule_334_3a_2.established &&
    !(in_geld_association_fine_for_the_certificate.rule_334_3a_1.established) &&
    !(in_geld_association_fine_for_the_certificate.rule_334_3_1_a.established) &&
    !(in_geld_association_fine_without_section_30_3.rule_334_3a_2.established) &&
    !(in_geld_association_fine_for_another_company.rule_334_3a_2.established) &&
    in_geld_turnover_of_an_eu_company.rule_334_3b_1_1.established) = true := by
  decide +kernel

theorem fine_ceilings_follow_the_offence_and_capital_market_status_part_3 :
    (!(in_geld_turnover_of_an_eu_company.rule_334_3b_1_2.established) &&
    !(in_geld_turnover_of_an_eu_company.rule_334_3b_2.established) &&
    in_geld_turnover_net_revenue.rule_334_3b_1_1.established &&
    in_geld_turnover_national_rules.rule_334_3b_1_2.established &&
    !(in_geld_turnover_national_rules.rule_334_3b_1_1.established) &&
    in_geld_turnover_of_the_group.rule_334_3b_2.established &&
    !(in_geld_turnover_of_the_group.rule_334_3b_1_1.established) &&
    !(in_geld_turnover_of_a_subsidiary_taken_alone.rule_334_3b_2.established) &&
    !(in_geld_turnover_of_a_subsidiary_taken_alone.rule_334_3b_1_1.established) &&
    in_geld_turnover_of_the_preceding_year.rule_334_3b_3_1.established &&
    !(in_geld_turnover_of_the_preceding_year.rule_334_3b_3_2.established) &&
    !(in_geld_current_year_used_although_unavailable.rule_334_3b_3_1.established) &&
    in_geld_turnover_estimated.rule_334_3b_3_2.established &&
    !(in_geld_turnover_estimated.rule_334_3b_3_1.established) &&
    !(in_geld_estimated_although_prior_year_available.rule_334_3b_3_2.established) &&
    in_geld_crypto_institute.rule_334_4_1.established &&
    !(in_geld_crypto_institute.rule_334_4_2_a.established) &&
    !(in_geld_wrong_authority_for_a_capital_market_company.rule_334_4_1.established) &&
    !(in_geld_wrong_authority_for_a_capital_market_company.rule_334_4_2_a.established) &&
    !(in_geld_capital_market_unknown.rule_334_3_2.established) &&
    !(in_geld_capital_market_unknown.rule_334_4_1.established) &&
    !(in_geld_capital_market_unknown.rule_334_4_2_a.established) &&
    !(in_geld_other_version.rule_334_3_2.established) &&
    !(in_geld_other_version.rule_334_3b_1_1.established)) = true := by
  decide +kernel

theorem regulatory_fine_procedure_has_amount_bands_and_deadlines :
    (in_ord_full.rule_335_1_1_1.established &&
    in_ord_full.rule_335_1_2.established &&
    in_ord_full.rule_335_1_3.established &&
    in_ord_full.rule_335_1_4.established &&
    in_ord_full.rule_335_1c_1.established &&
    in_ord_full.rule_335_3_1.established &&
    in_ord_full.rule_335_3_2.established &&
    in_ord_full.rule_335_3_4.established &&
    in_ord_full.rule_335_4_1.established &&
    in_ord_full.rule_335_5_1.established &&
    in_ord_full.rule_335_5_4.established &&
    in_ord_full.rule_335_5_6.established &&
    in_ord_full.rule_335_6_1.established &&
    !(in_ord_full.rule_335_1_1_2.established) &&
    !(in_ord_full.rule_335_1a_1.established) &&
    !(in_ord_full.rule_335_1a_1_1.established) &&
    !(in_ord_full.rule_335_1a_1_2.established) &&
    !(in_ord_full.rule_335_1a_1_3.established) &&
    !(in_ord_full.rule_335_1a_2.established) &&
    !(in_ord_full.rule_335_1a_2_1.established) &&
    !(in_ord_full.rule_335_1a_2_2.established) &&
    !(in_ord_full.rule_335_4_2_1.established) &&
    !(in_ord_full.rule_335_4_2_2.established) &&
    !(in_ord_full.rule_335_4_2_3.established) &&
    !(in_ord_full.rule_335_4_2_4.established) &&
    !(in_ord_full.rule_335_4_3.established) &&
    !(in_ord_full.rule_335_5_7.established) &&
    !(in_ord_full.rule_335_6_2.established) &&
    in_ord_branch_duty.rule_335_1_1_2.established &&
    in_ord_branch_duty.rule_335_1_2.established &&
    !(in_ord_branch_duty.rule_335_1_1_1.established) &&
    !(in_ord_other_duty.rule_335_1_1_1.established) &&
    !(in_ord_other_duty.rule_335_1_1_2.established) &&
    !(in_ord_other_duty.rule_335_1_2.established) &&
    !(in_ord_other_duty.rule_335_1_3.established) &&
    in_ord_no_proceeding_against_the_company.rule_335_1_1_1.established &&
    !(in_ord_no_proceeding_against_the_company.rule_335_1_2.established) &&
    !(in_ord_not_followed_unknown.rule_335_1_1_1.established) &&
    !(in_ord_not_followed_unknown.rule_335_1_3.established) &&
    !(in_ord_not_followed_unknown.rule_335_1_4.established)) = true := by
  decide +kernel

theorem regulatory_fine_procedure_has_amount_bands_and_deadlines_part_2 :
    (!(in_ord_another_authority.rule_335_1_1_1.established) &&
    !(in_ord_another_authority.rule_335_1_4.established) &&
    !(in_ord_fine_2499.rule_335_1_4.established) &&
    in_ord_fine_2500.rule_335_1_4.established &&
    in_ord_fine_25000.rule_335_1_4.established &&
    !(in_ord_fine_25001.rule_335_1_4.established) &&
    in_ord_fine_below_the_minimum_after_reduction.rule_335_1_4.established &&
    in_ord_fine_below_the_minimum_after_reduction.rule_335_4_3.established &&
    in_ord_capital_market_10_million.rule_335_1a_1.established &&
    in_ord_capital_market_10_million.rule_335_1a_1_1.established &&
    !(in_ord_capital_market_10_million.rule_335_1_4.established) &&
    !(in_ord_capital_market_10_million.rule_335_1a_1_2.established) &&
    !(in_ord_capital_market_10_million.rule_335_1a_1_3.established) &&
    !(in_ord_capital_market_10_million.rule_335_1a_2.established) &&
    !(in_ord_capital_market_above_10_million.rule_335_1a_1.established) &&
    !(in_ord_capital_market_above_10_million.rule_335_1a_1_1.established) &&
    !(in_ord_capital_market_above_10_million.rule_335_1a_1_2.established) &&
    !(in_ord_capital_market_above_10_million.rule_335_1a_1_3.established) &&
    in_ord_capital_market_five_percent.rule_335_1a_1.established &&
    in_ord_capital_market_five_percent.rule_335_1a_1_2.established &&
    !(in_ord_capital_market_five_percent.rule_335_1a_1_1.established) &&
    !(in_ord_capital_market_above_five_percent.rule_335_1a_1_2.established) &&
    !(in_ord_capital_market_above_five_percent.rule_335_1a_1.established) &&
    in_ord_capital_market_twice_the_advantage.rule_335_1a_1.established &&
    in_ord_capital_market_twice_the_advantage.rule_335_1a_1_3.established &&
    !(in_ord_capital_market_twice_the_advantage.rule_335_1a_1_1.established) &&
    !(in_ord_capital_market_twice_the_advantage.rule_335_1a_1_2.established) &&
    in_ord_capital_market_member_2_million.rule_335_1a_2.established &&
    in_ord_capital_market_member_2_million.rule_335_1a_2_1.established &&
    !(in_ord_capital_market_member_2_million.rule_335_1a_1.established) &&
    !(in_ord_capital_market_member_2_million.rule_335_1a_1_1.established) &&
    !(in_ord_capital_market_member_2_million.rule_335_1a_2_2.established) &&
    !(in_ord_capital_market_member_above_2_million.rule_335_1a_2.established) &&
    !(in_ord_capital_market_member_above_2_million.rule_335_1a_2_1.established) &&
    !(in_ord_capital_market_member_above_2_million.rule_335_1a_2_2.established) &&
    in_ord_capital_market_member_twice_the_advantage.rule_335_1a_2.established &&
    in_ord_capital_market_member_twice_the_advantage.rule_335_1a_2_2.established &&
    !(in_ord_capital_market_member_twice_the_advantage.rule_335_1a_2_1.established) &&
    !(in_ord_no_discretion.rule_335_1c_1.established) &&
    !(in_ord_earlier_breaches_ignored.rule_335_1c_1.established)) = true := by
  decide +kernel

theorem regulatory_fine_procedure_has_amount_bands_and_deadlines_part_3 :
    (in_ord_threat_with_five_weeks.rule_335_3_2.established &&
    !(in_ord_threat_with_five_weeks.rule_335_3_1.established) &&
    !(in_ord_threat_with_seven_weeks.rule_335_3_1.established) &&
    !(in_ord_threat_without_a_fixed_amount.rule_335_3_1.established) &&
    !(in_ord_threat_without_a_fixed_amount.rule_335_3_2.established) &&
    in_ord_costs_not_imposed.rule_335_3_1.established &&
    !(in_ord_costs_not_imposed.rule_335_3_2.established) &&
    !(in_ord_objection_suspends.rule_335_3_4.established) &&
    !(in_ord_no_objection.rule_335_3_4.established) &&
    !(in_ord_fixed_on_day_42.rule_335_4_1.established) &&
    in_ord_fixed_on_day_43.rule_335_4_1.established &&
    !(in_ord_complied_in_time.rule_335_4_1.established) &&
    in_ord_micro_company_late.rule_335_4_2_1.established &&
    !(in_ord_micro_company_late.rule_335_4_2_2.established) &&
    !(in_ord_micro_company_late.rule_335_4_2_3.established) &&
    !(in_ord_micro_company_not_reduced.rule_335_4_2_1.established) &&
    !(in_ord_micro_company_not_reduced.rule_335_4_2_2.established) &&
    in_ord_small_company_late.rule_335_4_2_2.established &&
    !(in_ord_small_company_late.rule_335_4_2_1.established) &&
    !(in_ord_small_company_late.rule_335_4_2_3.established) &&
    in_ord_medium_company_late.rule_335_4_2_3.established &&
    !(in_ord_medium_company_late.rule_335_4_2_1.established) &&
    !(in_ord_medium_company_late.rule_335_4_2_2.established) &&
    !(in_ord_threat_of_exactly_2500.rule_335_4_2_3.established) &&
    in_ord_slight_exceeding.rule_335_4_2_4.established &&
    !(in_ord_slight_exceeding_without_reduction.rule_335_4_2_4.established) &&
    in_ord_earlier_circumstances_only.rule_335_4_3.established &&
    !(in_ord_later_circumstances_considered.rule_335_4_3.established) &&
    in_ord_restoration_without_fault.rule_335_5_1.established &&
    in_ord_restoration_without_fault.rule_335_5_4.established &&
    in_ord_restoration_without_fault.rule_335_5_6.established &&
    in_ord_restoration_with_fault.rule_335_5_4.established &&
    !(in_ord_restoration_with_fault.rule_335_5_1.established) &&
    !(in_ord_restoration_fault_unknown.rule_335_5_1.established) &&
    in_ord_application_on_day_14.rule_335_5_4.established &&
    !(in_ord_application_on_day_15.rule_335_5_4.established) &&
    !(in_ord_application_oral.rule_335_5_4.established) &&
    in_ord_catch_up_on_day_42.rule_335_5_6.established &&
    !(in_ord_catch_up_on_day_43.rule_335_5_6.established) &&
    in_ord_one_year_lapsed.rule_335_5_7.established) = true := by
  decide +kernel

theorem regulatory_fine_procedure_has_amount_bands_and_deadlines_part_4 :
    (!(in_ord_one_year_lapsed.rule_335_5_1.established) &&
    !(in_ord_exactly_twelve_months.rule_335_5_7.established) &&
    !(in_ord_applied_after_thirteen_months.rule_335_5_7.established) &&
    !(in_ord_caught_up_after_thirteen_months.rule_335_5_7.established) &&
    in_ord_size_indication_requested.rule_335_6_1.established &&
    in_ord_size_indication_requested.rule_335_6_2.established &&
    !(in_ord_size_known.rule_335_6_1.established) &&
    !(in_ord_indication_not_requested.rule_335_6_1.established) &&
    !(in_ord_indication_not_requested.rule_335_6_2.established) &&
    !(in_ord_relief_not_presumed.rule_335_6_2.established) &&
    !(in_ord_other_version.rule_335_1_1_1.established) &&
    !(in_ord_other_version.rule_335_1_4.established)) = true := by
  decide +kernel

theorem complaint_needs_the_right_decision_deadline_and_court :
    (in_besch_full.rule_335a_1_1.established &&
    in_besch_full.rule_335a_1_2.established &&
    in_besch_full.rule_335a_2_1_1.established &&
    in_besch_full.rule_335a_2_1_2.established &&
    in_besch_full.rule_335a_3_1.established &&
    in_besch_full.rule_335a_3_5.established &&
    in_besch_dismissed_objection.rule_335a_1_1.established &&
    !(in_besch_dismissed_objection.rule_335a_1_2.established) &&
    !(in_besch_complaint_against_the_threat.rule_335a_1_1.established) &&
    !(in_besch_complaint_against_the_threat.rule_335a_1_2.established) &&
    !(in_besch_no_suspensive_effect.rule_335a_1_2.established) &&
    !(in_besch_complaint_on_day_15.rule_335a_2_1_1.established) &&
    !(in_besch_another_court.rule_335a_2_1_2.established) &&
    !(in_besch_not_admitted.rule_335a_3_1.established) &&
    in_besch_office_without_a_lawyer.rule_335a_3_5.established &&
    !(in_besch_party_without_a_lawyer.rule_335a_3_5.established) &&
    !(in_besch_other_version.rule_335a_1_1.established) &&
    !(in_besch_other_version.rule_335a_3_1.established)) = true := by
  decide +kernel

theorem extension_to_partnerships_needs_section_264a_status :
    (in_erstr_full.rule_335b_1.established &&
    in_erstr_full.rule_335b_2.established &&
    in_erstr_full.rule_335b_4.established &&
    !(in_erstr_full.rule_335b_3.established) &&
    in_erstr_against_the_partnership.rule_335b_3.established &&
    !(in_erstr_against_the_partnership.rule_335b_2.established) &&
    in_erstr_against_the_board_of_the_general_partner.rule_335b_2.established &&
    !(in_erstr_against_another_person.rule_335b_2.established) &&
    !(in_erstr_against_another_person.rule_335b_3.established) &&
    !(in_erstr_not_a_partnership_under_264a.rule_335b_1.established) &&
    !(in_erstr_not_a_partnership_under_264a.rule_335b_2.established) &&
    !(in_erstr_not_a_partnership_under_264a.rule_335b_3.established) &&
    !(in_erstr_not_a_partnership_under_264a.rule_335b_4.established) &&
    !(in_erstr_partnership_unknown.rule_335b_1.established) &&
    in_erstr_provision_333.rule_335b_1.established &&
    !(in_erstr_provision_336.rule_335b_1.established) &&
    !(in_erstr_section_335a_not_applied.rule_335b_4.established) &&
    !(in_erstr_other_version.rule_335b_1.established)) = true := by
  decide +kernel

theorem notifications_follow_offence_and_appeal :
    (in_mitt_full.rule_335c_1_1.established &&
    in_mitt_full.rule_335c_2_1.established &&
    in_mitt_full.rule_335c_2_2.established &&
    !(in_mitt_fines_not_transmitted.rule_335c_1_1.established) &&
    !(in_mitt_no_fine_decision_known.rule_335c_1_1.established) &&
    !(in_mitt_decision_not_transmitted.rule_335c_2_1.established) &&
    !(in_mitt_decision_not_transmitted.rule_335c_2_2.established) &&
    in_mitt_offence_333a.rule_335c_2_1.established &&
    !(in_mitt_offence_331.rule_335c_2_1.established) &&
    !(in_mitt_offence_331.rule_335c_2_2.established) &&
    !(in_mitt_no_public_prosecution.rule_335c_2_1.established) &&
    !(in_mitt_no_public_prosecution.rule_335c_2_2.established) &&
    in_mitt_appeal_without_note.rule_335c_2_1.established &&
    !(in_mitt_appeal_without_note.rule_335c_2_2.established) &&
    in_mitt_no_appeal.rule_335c_2_1.established &&
    !(in_mitt_no_appeal.rule_335c_2_2.established) &&
    !(in_mitt_other_version.rule_335c_1_1.established)) = true := by
  decide +kernel

end Examples

def package : Package :=
  ⟨"accounting-sanctions", "Straf-, Bußgeld- und Ordnungsgeldvorschriften zur Rechnungslegung: Verordnungsermächtigung, unrichtige Darstellung, Berichts- und Geheimhaltungspflichten, Ordnungswidrigkeiten, Ordnungsgeld und Mitteilungen nach §§ 330 bis 335c HGB", Examples.cases⟩

end GermanLegalLean.HGB.AccountingSanctions
