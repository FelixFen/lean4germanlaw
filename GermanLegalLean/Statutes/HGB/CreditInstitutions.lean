import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.HGB.CreditInstitutions

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)

/-! ### Quellen -/

abbrev src_340_1_1 := "hgb.340.1.1.credit-institutions-and-deemed-branches"
abbrev src_340_1_2 := "hgb.340.1.2.section-340l-applies-to-eu-branches-with-banking-business"
abbrev src_340_1_3 := "hgb.340.1.3.additional-requirements-of-the-credit-institution-remain"
abbrev src_340_2_1 := "hgb.340.2.1.other-banking-business-of-public-law-undertakings"
abbrev src_340_3_1 := "hgb.340.3.1.not-applicable-to-housing-companies-with-savings-facilities"
abbrev src_340_4_1 := "hgb.340.4.1.financial-services-institutions-and-deemed-branches"
abbrev src_340_4_2 := "hgb.340.4.2.section-340c-1-excluded-for-financial-services-and-trading-credit-institutions"
abbrev src_340_4_3 := "hgb.340.4.3.additional-requirements-of-the-financial-services-institution-remain"
abbrev src_340_4a_1 := "hgb.340.4a.1.securities-institutions"
abbrev src_340_4a_2 := "hgb.340.4a.2.section-340c-1-excluded-for-securities-institutions-trading-on-the-floor"
abbrev src_340_4a_3 := "hgb.340.4a.3.additional-requirements-of-the-securities-institution-remain"
abbrev src_340_5_1 := "hgb.340.5.1.payment-institutions"
abbrev src_340_5_2 := "hgb.340.5.2.additional-requirements-of-the-payment-institution-remain"
abbrev src_340a_1_1 := "hgb.340a.1.1.large-company-rules-for-the-annual-accounts"
abbrev src_340a_1_2 := "hgb.340a.1.2.management-report-as-for-large-companies"
abbrev src_340a_1a_1 := "hgb.340a.1a.1.non-financial-statement-above-500-employees"
abbrev src_340a_1a_2 := "hgb.340a.1a.2.cross-reference-to-non-financial-information-elsewhere"
abbrev src_340a_1a_3 := "hgb.340a.1a.3.sections-289b-to-289e-apply-accordingly"
abbrev src_340a_1b_1 := "hgb.340a.1b.1.governance-statement-with-the-information-under-289f-2-no-6"
abbrev src_340a_1b_2 := "hgb.340a.1b.2.cooperative-banks-apply-289f-4-as-the-cooperatives-act-provides"
abbrev src_340a_2_1 := "hgb.340a.2.1.listed-provisions-not-applied"
abbrev src_340a_2_2 := "hgb.340a.2.2.forms-and-other-rules-replace-the-listed-provisions"
abbrev src_340a_2_3 := "hgb.340a.2.3.section-246-2-not-applied-where-other-rules-exist"
abbrev src_340a_2_4 := "hgb.340a.2.4.extraordinary-items-are-those-outside-ordinary-activities"
abbrev src_340a_2_5 := "hgb.340a.2.5.extraordinary-items-explained-in-the-notes"
abbrev src_340a_4_1_1 := "hgb.340a.4.1.1.all-supervisory-board-mandates-in-large-companies-stated"
abbrev src_340a_4_1_2 := "hgb.340a.4.1.2.all-holdings-above-five-percent-of-the-votes-stated"
abbrev src_340b_1_1 := "hgb.340b.1.1.repurchase-agreement-defined"
abbrev src_340b_2_1 := "hgb.340b.2.1.genuine-repurchase-agreement"
abbrev src_340b_3_1 := "hgb.340b.3.1.non-genuine-repurchase-agreement"
abbrev src_340b_4_1 := "hgb.340b.4.1.giver-keeps-the-assets-on-the-balance-sheet"
abbrev src_340b_4_2 := "hgb.340b.4.2.giver-shows-a-liability-for-the-amount-received"
abbrev src_340b_4_3 := "hgb.340b.4.3.giver-spreads-a-difference-over-the-term"
abbrev src_340b_4_4 := "hgb.340b.4.4.giver-states-the-book-value-in-the-notes"
abbrev src_340b_4_5 := "hgb.340b.4.5.taker-shows-a-receivable-not-the-assets"
abbrev src_340b_4_6 := "hgb.340b.4.6.taker-spreads-a-difference-over-the-term"
abbrev src_340b_5_1 := "hgb.340b.5.1.taker-shows-the-assets-of-a-non-genuine-agreement"
abbrev src_340b_5_2 := "hgb.340b.5.2.giver-states-the-agreed-return-amount-below-the-balance-sheet"
abbrev src_340b_6_1 := "hgb.340b.6.1.forward-and-similar-deals-are-no-repurchase-agreements"
abbrev src_340c_1_1 := "hgb.340c.1.1.trading-result-shown-as-one-net-item"
abbrev src_340c_1_2 := "hgb.340c.1.2.provisions-for-trading-losses-included-in-the-offset"
abbrev src_340c_2_1 := "hgb.340c.2.1.write-downs-on-holdings-may-be-offset-with-write-ups"
abbrev src_340c_2_2 := "hgb.340c.2.2.dealings-in-such-assets-may-be-included"
abbrev src_340c_3_1 := "hgb.340c.3.1.unrealised-reserves-stated-in-the-notes"
abbrev src_340d_1 := "hgb.340d.1.receivables-and-liabilities-broken-down-by-maturity"
abbrev src_340d_2 := "hgb.340d.2.remaining-term-at-the-balance-sheet-date-decides"
abbrev src_340e_1_1 := "hgb.340e.1.1.listed-fixed-assets-valued-as-fixed-assets-unless-not-permanent"
abbrev src_340e_1_2 := "hgb.340e.1.2.other-assets-valued-as-current-assets-unless-permanent"
abbrev src_340e_1_3 := "hgb.340e.1.3.section-253-3-6-only-for-holdings-and-permanent-securities-and-receivables"
abbrev src_340e_2_1 := "hgb.340e.2.1.receivables-may-be-carried-at-nominal-value"
abbrev src_340e_2_2 := "hgb.340e.2.2.excess-of-nominal-value-goes-to-the-liability-side-deferral"
abbrev src_340e_2_3 := "hgb.340e.2.3.shortfall-of-nominal-value-may-go-to-the-asset-side-deferral"
abbrev src_340e_3_1 := "hgb.340e.3.1.trading-book-at-fair-value-less-a-risk-discount"
abbrev src_340e_3_2 := "hgb.340e.3.2.no-reclassification-into-the-trading-book"
abbrev src_340e_3_3 := "hgb.340e.3.3.reclassification-out-only-in-exceptional-circumstances"
abbrev src_340e_3_4 := "hgb.340e.3.4.trading-instruments-may-join-a-hedge-and-return-when-it-ends"
abbrev src_340e_4_1 := "hgb.340e.4.1.fund-allocation-of-at-least-10-percent-of-net-trading-income"
abbrev src_340e_4_2_1 := "hgb.340e.4.2.1.dissolution-to-cover-net-trading-expenses"
abbrev src_340e_4_2_2 := "hgb.340e.4.2.2.dissolution-to-cover-an-annual-loss-not-covered-by-profit-carried-forward"
abbrev src_340e_4_2_3 := "hgb.340e.4.2.3.dissolution-to-cover-a-loss-carried-forward-not-covered-by-profit"
abbrev src_340e_4_2_4 := "hgb.340e.4.2.4.dissolution-of-the-excess-over-half-the-five-year-average"
abbrev src_340e_4_3 := "hgb.340e.4.3.dissolutions-stated-and-explained-in-the-notes"
abbrev src_340f_1_1 := "hgb.340f.1.1.lower-value-as-a-precaution-against-general-banking-risks"
abbrev src_340f_1_2 := "hgb.340f.1.2.reserves-limited-to-four-percent"
abbrev src_340f_1_3 := "hgb.340f.1.3.lower-value-may-be-kept"
abbrev src_340f_3_1 := "hgb.340f.3.1.securities-and-credit-items-may-be-offset-in-one-item"
abbrev src_340f_4_1 := "hgb.340f.4.1.details-on-reserves-and-offsets-need-not-be-given"
abbrev src_340g_1_1 := "hgb.340g.1.1.fund-for-general-banking-risks-may-be-formed"
abbrev src_340g_2_1 := "hgb.340g.2.1.allocations-and-releases-shown-separately"
abbrev src_340h_1 := "hgb.340h.1.translation-income-recognised-where-covered-in-the-same-currency"
abbrev src_340i_1_1 := "hgb.340i.1.1.group-accounts-and-group-management-report-regardless-of-size"
abbrev src_340i_1_2 := "hgb.340i.1.2.additional-requirements-of-the-legal-form-remain"
abbrev src_340i_2_1 := "hgb.340i.2.1.sections-340a-to-340g-apply-to-the-group-accounts"
abbrev src_340i_2_2 := "hgb.340i.2.2.listed-provisions-not-applied-to-the-group-accounts"
abbrev src_340i_2_3 := "hgb.340i.2.3.ifrs-group-accounts-apply-only-sections-290-to-292-and-315e"
abbrev src_340i_2_4 := "hgb.340i.2.4.kreditinstitute-accounting-ordinance-replaces-314-1-no-6-c"
abbrev src_340i_2_5 := "hgb.340i.2.5.ordinance-not-applied-otherwise-to-ifrs-group-accounts"
abbrev src_340i_3_1 := "hgb.340i.3.1.holding-companies-of-credit-institutions-count-as-credit-institutions"
abbrev src_340i_5_1 := "hgb.340i.5.1.group-non-financial-statement-for-large-groups"
abbrev src_340i_5_1_1 := "hgb.340i.5.1.1.feature-no-size-relief"
abbrev src_340i_5_1_2 := "hgb.340i.5.1.2.feature-more-than-500-employees"
abbrev src_340i_5_2 := "hgb.340i.5.2.sections-267-298-315b-and-315c-apply-accordingly"
abbrev src_340i_5_3 := "hgb.340i.5.3.cross-reference-in-the-group-management-report"
abbrev src_340i_6_1 := "hgb.340i.6.1.group-governance-statement-with-the-information-under-289f-2-no-6"
abbrev src_340j_1 := "hgb.340j.1.supported-subsidiary-statements-attached-and-support-described"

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

/-- Art des Unternehmens; die Einstufung nach KWG, WpIG und ZAG ist Eingabe. -/
inductive Kind where
  | creditInstitute | financialServices | securitiesInstitution | paymentInstitution
  | thirdCountryBranch | euBranch | housingWithSavings | publicLaw | other
  deriving BEq, DecidableEq

/-- Größenklasse nach § 267; für § 340i ohne Bedeutung, aber Eingabe der Prüfung. -/
inductive Size where
  | small | medium | large
  deriving BEq, DecidableEq

/-! ### § 340 -/

/-! Eingaben des § 340. -/
structure Scope extends Ctx where
  kind : Kind := .other
  /-- Ausnahme von der Anwendung nach § 2 KWG (Absatz 1, 4 und 5 beziehungsweise 6 und 10) oder § 3 WpIG. -/
  exempt : Evidence := .unknown
  deemedCreditInstitute : Evidence := .unknown
  deemedFinancialServices : Evidence := .unknown
  bankingBusiness : Evidence := .unknown
  otherBankingBusiness : Bool := false
  extraRequirements : Bool := false
  extraObserved : Bool := false
  scontro : Evidence := .unknown
  crrInstitute : Evidence := .unknown

/-- Zusätzliche Anforderungen aus Rechtsform oder für Zweigniederlassungen bleiben unberührt. -/
def Scope.extra (a : Scope) (src : String) (kinds : List Kind) : Guard := .all [
  a.base src,
  .check "Der Unterabschnitt gilt für diese Art von Unternehmen" (kinds.contains a.kind),
  .check "Es bestehen zusätzliche Anforderungen wegen der Rechtsform oder für Zweigniederlassungen" a.extraRequirements,
  .check "Die zusätzlichen Anforderungen sind neben dem Unterabschnitt beachtet" a.extraObserved]

def Scope.rule_340_1_1 (a : Scope) : Guard := .all [
  a.base src_340_1_1,
  .any [.all [.check "Das Unternehmen ist ein Kreditinstitut im Sinne des § 1 Absatz 1 KWG" (a.kind == .creditInstitute),
             .neg (.fact "Das Kreditinstitut ist nach § 2 Absatz 1, 4 oder 5 KWG von der Anwendung ausgenommen" a.exempt [src_340_1_1])],
          .all [.check "Es ist die Zweigniederlassung eines Unternehmens mit Sitz in einem Drittstaat" (a.kind == .thirdCountryBranch),
             .fact "Die Zweigniederlassung gilt nach § 53 Absatz 1 KWG als Kreditinstitut" a.deemedCreditInstitute [src_340_1_1]]]]

def Scope.rule_340_1_2 (a : Scope) : Guard := .all [
  a.base src_340_1_2,
  .check "Es ist eine Zweigniederlassung im Sinne des § 53b KWG" (a.kind == .euBranch),
  .fact "Die Zweigniederlassung betreibt Bankgeschäfte nach § 1 Absatz 1 Satz 2 Nummer 1 bis 5 und 7 bis 12 KWG" a.bankingBusiness [src_340_1_2]]

def Scope.rule_340_1_3 (a : Scope) : Guard := a.extra src_340_1_3 [.creditInstitute, .thirdCountryBranch, .euBranch]

def Scope.rule_340_2_1 (a : Scope) : Guard := .all [
  a.base src_340_2_1,
  .check "Das Unternehmen ist ein Unternehmen der in § 2 Absatz 1 Nummer 4 und 5 KWG bezeichneten Art" (a.kind == .publicLaw),
  .check "Es betreibt Bankgeschäfte, die nicht zu den ihm eigentümlichen Geschäften gehören" a.otherBankingBusiness]

def Scope.rule_340_3_1 (a : Scope) : Guard := .all [
  a.base src_340_3_1,
  .check "Das Unternehmen ist ein Wohnungsunternehmen mit Spareinrichtung" (a.kind == .housingWithSavings)]

def Scope.rule_340_4_1 (a : Scope) : Guard := .all [
  a.base src_340_4_1,
  .any [.all [.check "Das Unternehmen ist ein Finanzdienstleistungsinstitut im Sinne des § 1 Absatz 1a KWG" (a.kind == .financialServices),
             .neg (.fact "Das Institut ist nach § 2 Absatz 6 oder 10 KWG von der Anwendung ausgenommen" a.exempt [src_340_4_1])],
          .all [.check "Es ist die Zweigniederlassung eines Unternehmens mit Sitz in einem Drittstaat" (a.kind == .thirdCountryBranch),
             .fact "Die Zweigniederlassung gilt nach § 53 Absatz 1 KWG als Finanzdienstleistungsinstitut" a.deemedFinancialServices [src_340_4_1]]]]

def Scope.rule_340_4_2 (a : Scope) : Guard := .all [
  a.base src_340_4_2,
  .any [.all [.check "Das Unternehmen ist ein Finanzdienstleistungsinstitut" (a.kind == .financialServices),
             .neg (.fact "Das Institut ist von der Anwendung ausgenommen" a.exempt [src_340_4_2])],
          .all [.check "Das Unternehmen ist ein Kreditinstitut" (a.kind == .creditInstitute),
             .fact "Das Kreditinstitut ist Skontroführer im Sinne des § 27 Absatz 1 Satz 1 BörsG" a.scontro [src_340_4_2],
             .neg (.fact "Das Kreditinstitut ist CRR-Kreditinstitut im Sinne des § 1 Absatz 3d Satz 1 KWG" a.crrInstitute [src_340_4_2])]]]

def Scope.rule_340_4_3 (a : Scope) : Guard := a.extra src_340_4_3 [.financialServices, .thirdCountryBranch]

def Scope.rule_340_4a_1 (a : Scope) : Guard := .all [
  a.base src_340_4a_1,
  .check "Das Unternehmen ist ein Wertpapierinstitut im Sinne des § 2 Absatz 1 WpIG" (a.kind == .securitiesInstitution),
  .neg (.fact "Das Institut ist nach § 3 WpIG von der Anwendung ausgenommen" a.exempt [src_340_4a_1])]

def Scope.rule_340_4a_2 (a : Scope) : Guard := .all [
  a.base src_340_4a_2,
  .check "Das Unternehmen ist ein Wertpapierinstitut" (a.kind == .securitiesInstitution),
  .fact "Das Wertpapierinstitut ist Skontroführer im Sinne des § 27 Absatz 1 Satz 1 BörsG" a.scontro [src_340_4a_2]]

def Scope.rule_340_4a_3 (a : Scope) : Guard := a.extra src_340_4a_3 [.securitiesInstitution]

def Scope.rule_340_5_1 (a : Scope) : Guard := .all [
  a.base src_340_5_1,
  .check "Das Unternehmen ist ein Institut im Sinne des § 1 Absatz 3 ZAG" (a.kind == .paymentInstitution)]

def Scope.rule_340_5_2 (a : Scope) : Guard := a.extra src_340_5_2 [.paymentInstitution]

def Scope.findings340 (a : Scope) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "credit-institutions-and-deemed-branches" [src_340_1_1] "Der Unterabschnitt ist auf das Kreditinstitut oder die als Kreditinstitut geltende Zweigniederlassung anzuwenden" a.rule_340_1_1,
   b "section-340l-applies-to-eu-branches-with-banking-business" [src_340_1_2] "§ 340l Absatz 2 und 3 ist auf die Zweigniederlassung anzuwenden" a.rule_340_1_2,
   b "additional-requirements-of-the-credit-institution-remain" [src_340_1_3] "Zusätzliche Anforderungen wegen der Rechtsform oder für Zweigniederlassungen bleiben neben dem Unterabschnitt bestehen" a.rule_340_1_3,
   b "other-banking-business-of-public-law-undertakings" [src_340_2_1] "Der Unterabschnitt ist auf das Unternehmen ergänzend anzuwenden, soweit es nicht eigentümliche Bankgeschäfte betreibt" a.rule_340_2_1,
   b "not-applicable-to-housing-companies-with-savings-facilities" [src_340_3_1] "Der Unterabschnitt ist auf das Wohnungsunternehmen mit Spareinrichtung nicht anzuwenden" a.rule_340_3_1,
   b "financial-services-institutions-and-deemed-branches" [src_340_4_1] "Der Unterabschnitt ist auf das Finanzdienstleistungsinstitut oder die als Finanzdienstleistungsinstitut geltende Zweigniederlassung anzuwenden" a.rule_340_4_1,
   b "section-340c-1-excluded-for-financial-services-and-trading-credit-institutions" [src_340_4_2] "§ 340c Absatz 1 ist auf das Institut nicht anzuwenden" a.rule_340_4_2,
   b "additional-requirements-of-the-financial-services-institution-remain" [src_340_4_3] "Zusätzliche Anforderungen wegen der Rechtsform oder für Zweigniederlassungen bleiben neben dem Unterabschnitt bestehen" a.rule_340_4_3,
   b "securities-institutions" [src_340_4a_1] "Der Unterabschnitt ist auf das Wertpapierinstitut anzuwenden" a.rule_340_4a_1,
   b "section-340c-1-excluded-for-securities-institutions-trading-on-the-floor" [src_340_4a_2] "§ 340c Absatz 1 ist auf das Wertpapierinstitut nicht anzuwenden" a.rule_340_4a_2,
   b "additional-requirements-of-the-securities-institution-remain" [src_340_4a_3] "Zusätzliche Anforderungen wegen der Rechtsform bleiben neben dem Unterabschnitt bestehen" a.rule_340_4a_3,
   b "payment-institutions" [src_340_5_1] "Der Unterabschnitt ist auf das Institut im Sinne des Zahlungsdiensteaufsichtsgesetzes anzuwenden" a.rule_340_5_1,
   b "additional-requirements-of-the-payment-institution-remain" [src_340_5_2] "Zusätzliche Anforderungen wegen der Rechtsform oder für Zweigniederlassungen bleiben neben dem Unterabschnitt bestehen" a.rule_340_5_2]

/-! ### § 340a -/

/-- Eine Beteiligung an einer Kapitalgesellschaft. -/
structure Holding where
  name : String
  /-- Anteil an den Stimmrechten in Promille. -/
  pm : Nat
  large : Bool := true
  listed : Bool := false

/-- Angabepflichtig sind Beteiligungen an großen Kapitalgesellschaften über fünf vom Hundert (mehr als 50 Promille). -/
def Holding.reportable (h : Holding) : Bool := h.large && 50 < h.pm

/-! Eingaben des § 340a. -/
structure Annual extends Ctx where
  kind : Kind := .creditInstitute
  largeRulesApplied : Bool := false
  managementReportLarge : Bool := false
  /-- Das Kreditinstitut gilt in entsprechender Anwendung des § 267 Absatz 3 Satz 1 und Absatz 4 bis 5 als groß. -/
  largeBySize : Bool := false
  employees : Nat := 0
  nfeIncluded : Bool := false
  nfeOwnSection : Bool := false
  nfeCrossReference : Bool := false
  nfeRulesApplied : Bool := false
  governanceRequired : Bool := false
  governanceItem6 : Bool := false
  cooperative : Bool := false
  cooperativeRuleApplied : Bool := false
  excludedApplied : Bool := false
  formblattApplied : Bool := false
  deviatingRules : Bool := false
  s246Applied : Bool := false
  nr31Applied : Bool := false
  extraordinaryOutside : Bool := false
  extraordinaryShown : Bool := false
  extraordinaryExplained : Bool := false
  immaterial : Evidence := .unknown
  mandates : Nat := 0
  mandatesListed : Nat := 0
  holdings : List Holding := []

def Annual.credit (a : Annual) : Guard := .check "Das Unternehmen ist ein Kreditinstitut" (a.kind == .creditInstitute)

def Annual.rule_340a_1_1 (a : Annual) : Guard := .all [
  a.base src_340a_1_1,
  a.credit,
  .check "Die für große Kapitalgesellschaften geltenden Vorschriften sind angewandt" a.largeRulesApplied]

def Annual.rule_340a_1_2 (a : Annual) : Guard := .all [
  a.base src_340a_1_2,
  a.credit,
  .check "Der Lagebericht ist nach den für große Kapitalgesellschaften geltenden Bestimmungen aufgestellt" a.managementReportLarge]

def Annual.rule_340a_1a_1 (a : Annual) : Guard := .all [
  a.base src_340a_1a_1,
  a.credit,
  .check "Das Kreditinstitut gilt in entsprechender Anwendung des § 267 Absatz 3 Satz 1 und Absatz 4 bis 5 als groß" a.largeBySize,
  .check "Im Jahresdurchschnitt sind mehr als 500 Arbeitnehmer beschäftigt" (500 < a.employees),
  .check "Der Lagebericht ist um eine nichtfinanzielle Erklärung erweitert" a.nfeIncluded]

def Annual.rule_340a_1a_2 (a : Annual) : Guard := .all [
  a.base src_340a_1a_2,
  a.credit,
  .check "Die nichtfinanzielle Erklärung bildet einen besonderen Abschnitt des Lageberichts" (a.nfeIncluded && a.nfeOwnSection),
  .check "Auf Angaben an anderer Stelle im Lagebericht ist verwiesen" a.nfeCrossReference]

def Annual.rule_340a_1a_3 (a : Annual) : Guard := .all [
  a.base src_340a_1a_3,
  a.credit,
  .check "Die nichtfinanzielle Erklärung ist abgegeben" a.nfeIncluded,
  .check "§ 289b Absatz 2 bis 4 und §§ 289c bis 289e sind entsprechend angewandt" a.nfeRulesApplied]

def Annual.rule_340a_1b_1 (a : Annual) : Guard := .all [
  a.base src_340a_1b_1,
  a.credit,
  .check "Das Kreditinstitut hat nach § 289f Absatz 1 eine Erklärung zur Unternehmensführung zu erstellen" a.governanceRequired,
  .check "Das Kreditinstitut gilt in entsprechender Anwendung des § 267 Absatz 3 Satz 1 und Absatz 4 bis 5 als groß" a.largeBySize,
  .check "Die Angaben nach § 289f Absatz 2 Nummer 6 sind aufgenommen" a.governanceItem6]

def Annual.rule_340a_1b_2 (a : Annual) : Guard := .all [
  a.base src_340a_1b_2,
  a.credit,
  .check "Das Kreditinstitut ist eine Genossenschaft" a.cooperative,
  .check "§ 289f Absatz 4 ist nach Maßgabe des § 9 Absatz 3 und 4 GenG angewandt" a.cooperativeRuleApplied]

def Annual.rule_340a_2_1 (a : Annual) : Guard := .all [
  a.base src_340a_2_1,
  a.credit,
  .check "Keine der aufgezählten Vorschriften ist angewandt" (!a.excludedApplied)]

def Annual.rule_340a_2_2 (a : Annual) : Guard := .all [
  a.base src_340a_2_2,
  a.credit,
  .check "Die durch Rechtsverordnung erlassenen Formblätter und anderen Vorschriften sind angewandt" a.formblattApplied]

def Annual.rule_340a_2_3 (a : Annual) : Guard := .all [
  a.base src_340a_2_3,
  a.credit,
  .check "Es bestehen abweichende Vorschriften" a.deviatingRules,
  .check "§ 246 Absatz 2 ist nicht angewandt" (!a.s246Applied)]

def Annual.rule_340a_2_4 (a : Annual) : Guard := .all [
  a.base src_340a_2_4,
  a.credit,
  .check "§ 285 Nummer 31 ist nicht angewandt" (!a.nr31Applied),
  .check "Unter den außerordentlichen Posten sind Erträge und Aufwendungen außerhalb der gewöhnlichen Geschäftstätigkeit ausgewiesen" a.extraordinaryOutside]

def Annual.rule_340a_2_5 (a : Annual) : Guard := .all [
  a.base src_340a_2_5,
  a.credit,
  .check "Außerordentliche Posten sind ausgewiesen" a.extraordinaryShown,
  .any [.fact "Die Beträge sind für die Beurteilung der Ertragslage von untergeordneter Bedeutung" a.immaterial [src_340a_2_5],
        .check "Die Posten sind im Anhang nach Betrag und Art erläutert" a.extraordinaryExplained]]

def Annual.rule_340a_4_1_1 (a : Annual) : Guard := .all [
  a.base src_340a_4_1_1,
  a.credit,
  .check "Es bestehen Mandate in gesetzlich zu bildenden Aufsichtsgremien großer Kapitalgesellschaften" (0 < a.mandates),
  .check "Alle Mandate sind angegeben" (a.mandatesListed == a.mandates)]

def Annual.rule_340a_4_1_2 (a : Annual) : Guard := .all [
  a.base src_340a_4_1_2,
  a.credit,
  .check "Es besteht mindestens eine Beteiligung an einer großen Kapitalgesellschaft über fünf vom Hundert der Stimmrechte" (a.holdings.any (·.reportable)),
  .all (a.holdings.map fun h => .check s!"{h.name}: nicht angabepflichtig oder im Anhang angegeben" (!h.reportable || h.listed))]

def Annual.findings340a (a : Annual) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "large-company-rules-for-the-annual-accounts" [src_340a_1_1] "Das Kreditinstitut hat auf seinen Jahresabschluss die Vorschriften für große Kapitalgesellschaften angewandt, auch ohne die Rechtsform einer Kapitalgesellschaft" a.rule_340a_1_1,
   b "management-report-as-for-large-companies" [src_340a_1_2] "Das Kreditinstitut hat einen Lagebericht nach den Bestimmungen für große Kapitalgesellschaften aufgestellt" a.rule_340a_1_2,
   b "non-financial-statement-above-500-employees" [src_340a_1a_1] "Der Lagebericht des großen Kreditinstituts mit mehr als 500 Arbeitnehmern ist um die nichtfinanzielle Erklärung erweitert" a.rule_340a_1a_1,
   b "cross-reference-to-non-financial-information-elsewhere" [src_340a_1a_2] "Das Kreditinstitut darf auf die an anderer Stelle im Lagebericht enthaltenen nichtfinanziellen Angaben verweisen" a.rule_340a_1a_2,
   b "sections-289b-to-289e-apply-accordingly" [src_340a_1a_3] "Auf die nichtfinanzielle Erklärung sind § 289b Absatz 2 bis 4 und die §§ 289c bis 289e entsprechend angewandt" a.rule_340a_1a_3,
   b "governance-statement-with-the-information-under-289f-2-no-6" [src_340a_1b_1] "Die Erklärung zur Unternehmensführung des großen Kreditinstituts enthält die Angaben nach § 289f Absatz 2 Nummer 6" a.rule_340a_1b_1,
   b "cooperative-banks-apply-289f-4-as-the-cooperatives-act-provides" [src_340a_1b_2] "Die Genossenschaft hat § 289f Absatz 4 nach Maßgabe des § 9 Absatz 3 und 4 des Genossenschaftsgesetzes angewandt" a.rule_340a_1b_2,
   b "listed-provisions-not-applied" [src_340a_2_1] "Die in Absatz 2 Satz 1 aufgezählten Vorschriften sind auf das Kreditinstitut nicht angewandt" a.rule_340a_2_1,
   b "forms-and-other-rules-replace-the-listed-provisions" [src_340a_2_2] "Anstelle der aufgezählten Vorschriften sind die durch Rechtsverordnung erlassenen Formblätter und anderen Vorschriften angewandt" a.rule_340a_2_2,
   b "section-246-2-not-applied-where-other-rules-exist" [src_340a_2_3] "§ 246 Absatz 2 ist wegen abweichender Vorschriften nicht angewandt" a.rule_340a_2_3,
   b "extraordinary-items-are-those-outside-ordinary-activities" [src_340a_2_4] "§ 285 Nummer 31 ist nicht angewandt; als außerordentlich sind nur Erträge und Aufwendungen außerhalb der gewöhnlichen Geschäftstätigkeit ausgewiesen" a.rule_340a_2_4,
   b "extraordinary-items-explained-in-the-notes" [src_340a_2_5] "Die außerordentlichen Posten sind im Anhang nach Betrag und Art erläutert oder von untergeordneter Bedeutung" a.rule_340a_2_5,
   b "all-supervisory-board-mandates-in-large-companies-stated" [src_340a_4_1_1] "Alle Mandate in gesetzlich zu bildenden Aufsichtsgremien großer Kapitalgesellschaften sind im Anhang angegeben" a.rule_340a_4_1_1,
   b "all-holdings-above-five-percent-of-the-votes-stated" [src_340a_4_1_2] "Alle Beteiligungen an großen Kapitalgesellschaften über fünf vom Hundert der Stimmrechte sind im Anhang angegeben" a.rule_340a_4_1_2]

/-! ### § 340b -/

inductive Retransfer where
  | obligation | option | none
  deriving BEq, DecidableEq

inductive Deal where
  | transfer | fxForward | financialFuture | ownShortBond
  deriving BEq, DecidableEq

/-! Eingaben des § 340b. -/
structure Repo extends Ctx where
  deal : Deal := .transfer
  giverOk : Bool := false
  takerOk : Bool := false
  paidTransfer : Bool := false
  retransfer : Retransfer := .none
  receivedAmount : Nat := 0
  returnAmount : Nat := 0
  giverShowsAssets : Bool := false
  giverLiability : Nat := 0
  giverSpreads : Bool := false
  bookValueInNotes : Bool := false
  takerShowsAssets : Bool := false
  takerReceivable : Nat := 0
  takerSpreads : Bool := false
  belowLineAmount : Nat := 0
  treatedAsRepo : Bool := false

/-- Pensionsgeschäft im Sinne des Absatzes 1. -/
def Repo.isRepo (a : Repo) : Bool :=
  a.deal == .transfer && a.giverOk && a.takerOk && a.paidTransfer && a.retransfer != .none

def Repo.genuine (a : Repo) : Guard := .all [
  .check "Es liegt ein Pensionsgeschäft im Sinne des Absatzes 1 vor" a.isRepo,
  .check "Der Pensionsnehmer ist zur Rückübertragung verpflichtet (echtes Pensionsgeschäft)" (a.retransfer == .obligation)]

def Repo.nonGenuine (a : Repo) : Guard := .all [
  .check "Es liegt ein Pensionsgeschäft im Sinne des Absatzes 1 vor" a.isRepo,
  .check "Der Pensionsnehmer ist nur zur Rückübertragung berechtigt (unechtes Pensionsgeschäft)" (a.retransfer == .option)]

def Repo.rule_340b_1_1 (a : Repo) : Guard := .all [
  a.base src_340b_1_1,
  .check "Der Vertrag ist keines der in Absatz 6 genannten Geschäfte" (a.deal == .transfer),
  .check "Pensionsgeber ist ein Kreditinstitut oder der Kunde eines Kreditinstituts" a.giverOk,
  .check "Pensionsnehmer ist ein anderes Kreditinstitut oder einer seiner Kunden" a.takerOk,
  .check "Die Vermögensgegenstände sind gegen Zahlung eines Betrags übertragen" a.paidTransfer,
  .check "Eine spätere Rückübertragung ist gleichzeitig vereinbart" (a.retransfer != .none)]

def Repo.rule_340b_2_1 (a : Repo) : Guard := a.genuine

def Repo.rule_340b_3_1 (a : Repo) : Guard := a.nonGenuine

def Repo.rule_340b_4_1 (a : Repo) : Guard := .all [
  a.base src_340b_4_1,
  a.genuine,
  .check "Die Vermögensgegenstände sind in der Bilanz des Pensionsgebers weiter ausgewiesen" a.giverShowsAssets]

def Repo.rule_340b_4_2 (a : Repo) : Guard := .all [
  a.base src_340b_4_2,
  a.genuine,
  .check "Es ist ein Betrag erhalten" (0 < a.receivedAmount),
  .check "Die Verbindlichkeit entspricht dem erhaltenen Betrag" (a.giverLiability == a.receivedAmount)]

def Repo.rule_340b_4_3 (a : Repo) : Guard := .all [
  a.base src_340b_4_3,
  a.genuine,
  .check "Für die Rückübertragung ist ein anderer Betrag als der erhaltene vereinbart" (a.returnAmount != a.receivedAmount),
  .check "Der Unterschiedsbetrag ist über die Laufzeit verteilt" a.giverSpreads]

def Repo.rule_340b_4_4 (a : Repo) : Guard := .all [
  a.base src_340b_4_4,
  a.genuine,
  .check "Der Buchwert ist im Anhang angegeben" a.bookValueInNotes]

def Repo.rule_340b_4_5 (a : Repo) : Guard := .all [
  a.base src_340b_4_5,
  a.genuine,
  .check "Die Vermögensgegenstände sind nicht in der Bilanz des Pensionsnehmers ausgewiesen" (!a.takerShowsAssets),
  .check "Die Forderung entspricht dem gezahlten Betrag" (0 < a.receivedAmount && a.takerReceivable == a.receivedAmount)]

def Repo.rule_340b_4_6 (a : Repo) : Guard := .all [
  a.base src_340b_4_6,
  a.genuine,
  .check "Für die Rückübertragung ist ein anderer Betrag als der gezahlte vereinbart" (a.returnAmount != a.receivedAmount),
  .check "Der Unterschiedsbetrag ist über die Laufzeit verteilt" a.takerSpreads]

def Repo.rule_340b_5_1 (a : Repo) : Guard := .all [
  a.base src_340b_5_1,
  a.nonGenuine,
  .check "Die Vermögensgegenstände sind nicht in der Bilanz des Pensionsgebers ausgewiesen" (!a.giverShowsAssets),
  .check "Die Vermögensgegenstände sind in der Bilanz des Pensionsnehmers ausgewiesen" a.takerShowsAssets]

def Repo.rule_340b_5_2 (a : Repo) : Guard := .all [
  a.base src_340b_5_2,
  a.nonGenuine,
  .check "Der Rückübertragungsbetrag ist unter der Bilanz angegeben" (0 < a.returnAmount && a.belowLineAmount == a.returnAmount)]

def Repo.rule_340b_6_1 (a : Repo) : Guard := .all [
  a.base src_340b_6_1,
  .check "Das Geschäft ist ein Devisentermingeschäft, Finanztermingeschäft, ähnliches Geschäft oder die Ausgabe eigener Schuldverschreibungen auf abgekürzte Zeit" (a.deal != .transfer),
  .check "Das Geschäft ist nicht als Pensionsgeschäft behandelt" (!a.treatedAsRepo)]

def Repo.findings340b (a : Repo) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "repurchase-agreement-defined" [src_340b_1_1] "Der Vertrag ist ein Pensionsgeschäft" a.rule_340b_1_1,
   b "genuine-repurchase-agreement" [src_340b_2_1] "Das Geschäft ist ein echtes Pensionsgeschäft" a.rule_340b_2_1,
   b "non-genuine-repurchase-agreement" [src_340b_3_1] "Das Geschäft ist ein unechtes Pensionsgeschäft" a.rule_340b_3_1,
   b "giver-keeps-the-assets-on-the-balance-sheet" [src_340b_4_1] "Der Pensionsgeber weist die übertragenen Vermögensgegenstände weiterhin in seiner Bilanz aus" a.rule_340b_4_1,
   b "giver-shows-a-liability-for-the-amount-received" [src_340b_4_2] "Der Pensionsgeber weist in Höhe des erhaltenen Betrags eine Verbindlichkeit aus" a.rule_340b_4_2,
   b "giver-spreads-a-difference-over-the-term" [src_340b_4_3] "Der Pensionsgeber verteilt den Unterschiedsbetrag über die Laufzeit" a.rule_340b_4_3,
   b "giver-states-the-book-value-in-the-notes" [src_340b_4_4] "Der Pensionsgeber gibt den Buchwert der in Pension gegebenen Vermögensgegenstände im Anhang an" a.rule_340b_4_4,
   b "taker-shows-a-receivable-not-the-assets" [src_340b_4_5] "Der Pensionsnehmer weist die Vermögensgegenstände nicht aus, sondern eine Forderung in Höhe des gezahlten Betrags" a.rule_340b_4_5,
   b "taker-spreads-a-difference-over-the-term" [src_340b_4_6] "Der Pensionsnehmer verteilt den Unterschiedsbetrag über die Laufzeit" a.rule_340b_4_6,
   b "taker-shows-the-assets-of-a-non-genuine-agreement" [src_340b_5_1] "Der Pensionsnehmer weist die Vermögensgegenstände in seiner Bilanz aus, nicht der Pensionsgeber" a.rule_340b_5_1,
   b "giver-states-the-agreed-return-amount-below-the-balance-sheet" [src_340b_5_2] "Der Pensionsgeber gibt unter der Bilanz den für die Rückübertragung vereinbarten Betrag an" a.rule_340b_5_2,
   b "forward-and-similar-deals-are-no-repurchase-agreements" [src_340b_6_1] "Das Geschäft gilt nicht als Pensionsgeschäft" a.rule_340b_6_1]

/-! ### § 340c -/

/-! Eingaben des § 340c. -/
structure Pl extends Ctx where
  /-- § 340c Absatz 1 ist nach § 340 Absatz 4 oder 4a nicht anzuwenden. -/
  s340c1Excluded : Bool := false
  tradingIncome : Nat := 0
  tradingExpense : Nat := 0
  writeUps : Nat := 0
  writeDowns : Nat := 0
  singleItem : Bool := false
  netShown : Int := 0
  provisionsIncluded : Bool := false
  provisionExpense : Nat := 0
  provisionRelease : Nat := 0
  provisionNetShown : Int := 0
  fixedEligible : Bool := false
  fixedWriteDowns : Nat := 0
  fixedWriteUps : Nat := 0
  fixedOffset : Bool := false
  fixedNetShown : Int := 0
  fixedDealsIncluded : Bool := false
  unrealisedReserves : Bool := false
  reservesAmount : Nat := 0
  reservesDisclosed : Nat := 0

def Pl.rule_340c_1_1 (a : Pl) : Guard := .all [
  a.base src_340c_1_1,
  .check "§ 340c Absatz 1 ist nicht nach § 340 Absatz 4 oder 4a ausgeschlossen" (!a.s340c1Excluded),
  .check "Der Handelsbestand ist als ein Posten ausgewiesen" a.singleItem,
  .check "Der Saldo entspricht Erträgen und Zuschreibungen abzüglich Aufwendungen und Abschreibungen" (a.netShown == (a.tradingIncome + a.writeUps : Int) - (a.tradingExpense + a.writeDowns : Int))]

def Pl.rule_340c_1_2 (a : Pl) : Guard := .all [
  a.base src_340c_1_2,
  .check "§ 340c Absatz 1 ist nicht nach § 340 Absatz 4 oder 4a ausgeschlossen" (!a.s340c1Excluded),
  .check "Bildung und Auflösung der Rückstellungen sind in den Posten einbezogen" a.provisionsIncluded,
  .check "Der einbezogene Betrag entspricht Auflösungserträgen abzüglich Bildungsaufwand" (a.provisionNetShown == (a.provisionRelease : Int) - a.provisionExpense)]

def Pl.rule_340c_2_1 (a : Pl) : Guard := .all [
  a.base src_340c_2_1,
  .check "Es handelt sich um Beteiligungen, Anteile an verbundenen Unternehmen oder wie Anlagevermögen behandelte Wertpapiere" a.fixedEligible,
  .check "Die Verrechnung ist vorgenommen" a.fixedOffset,
  .check "Der ausgewiesene Saldo entspricht Zuschreibungen abzüglich Abschreibungen" (a.fixedNetShown == (a.fixedWriteUps : Int) - a.fixedWriteDowns)]

def Pl.rule_340c_2_2 (a : Pl) : Guard := .all [
  a.base src_340c_2_2,
  .check "Es handelt sich um Beteiligungen, Anteile an verbundenen Unternehmen oder wie Anlagevermögen behandelte Wertpapiere" a.fixedEligible,
  .check "Die Verrechnung nach Satz 1 ist vorgenommen" a.fixedOffset,
  .check "Aufwendungen und Erträge aus Geschäften mit diesen Vermögensgegenständen sind einbezogen" a.fixedDealsIncluded]

def Pl.rule_340c_3_1 (a : Pl) : Guard := .all [
  a.base src_340c_3_1,
  .check "Nicht realisierte Reserven werden dem haftenden Eigenkapital zugerechnet" a.unrealisedReserves,
  .check "Der zugerechnete Betrag ist im Anhang angegeben" (0 < a.reservesAmount && a.reservesDisclosed == a.reservesAmount)]

def Pl.findings340c (a : Pl) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "trading-result-shown-as-one-net-item" [src_340c_1_1] "Der Handelsbestand ist als ein Saldo aus Erträgen, Aufwendungen, Zuschreibungen und Abschreibungen ausgewiesen" a.rule_340c_1_1,
   b "provisions-for-trading-losses-included-in-the-offset" [src_340c_1_2] "Die Rückstellungen für drohende Verluste und ihre Auflösung sind in die Verrechnung einbezogen" a.rule_340c_1_2,
   b "write-downs-on-holdings-may-be-offset-with-write-ups" [src_340c_2_1] "Die Abschreibungen auf Beteiligungen, Anteile und Anlagewertpapiere dürfen mit den Zuschreibungen verrechnet in einem Posten ausgewiesen werden" a.rule_340c_2_1,
   b "dealings-in-such-assets-may-be-included" [src_340c_2_2] "Die Aufwendungen und Erträge aus Geschäften mit solchen Vermögensgegenständen dürfen in die Verrechnung einbezogen werden" a.rule_340c_2_2,
   b "unrealised-reserves-stated-in-the-notes" [src_340c_3_1] "Der Betrag der dem haftenden Eigenkapital zugerechneten nicht realisierten Reserven ist im Anhang angegeben" a.rule_340c_3_1]

/-! ### § 340d -/

/-! Eingaben des § 340d. -/
structure Maturity extends Ctx where
  receivablesBroken : Bool := false
  liabilitiesBroken : Bool := false
  /-- Ursprungslaufzeit des Geschäfts in Tagen. -/
  originalTerm : Nat := 0
  /-- Bis zum Bilanzstichtag verstrichene Zeit in Tagen. -/
  elapsed : Nat := 0
  /-- Für die Gliederung angesetzte Laufzeit in Tagen. -/
  reportedTerm : Nat := 0

def Maturity.rule_340d_1 (a : Maturity) : Guard := .all [
  a.base src_340d_1,
  .check "Die Forderungen sind im Anhang nach der Fristigkeit gegliedert" a.receivablesBroken,
  .check "Die Verbindlichkeiten sind im Anhang nach der Fristigkeit gegliedert" a.liabilitiesBroken]

def Maturity.rule_340d_2 (a : Maturity) : Guard := .all [
  a.base src_340d_2,
  .check "Das Geschäft war am Bilanzstichtag noch nicht abgelaufen" (a.elapsed < a.originalTerm),
  .check "Die angesetzte Laufzeit ist die Restlaufzeit am Bilanzstichtag" (a.reportedTerm == a.originalTerm - a.elapsed)]

def Maturity.findings340d (a : Maturity) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "receivables-and-liabilities-broken-down-by-maturity" [src_340d_1] "Die Forderungen und Verbindlichkeiten sind im Anhang nach der Fristigkeit gegliedert" a.rule_340d_1,
   b "remaining-term-at-the-balance-sheet-date-decides" [src_340d_2] "Die Gliederung richtet sich nach der Restlaufzeit am Bilanzstichtag" a.rule_340d_2]

/-! ### § 340e -/

inductive AssetClass where
  | fixedListed | other
  deriving BEq, DecidableEq

inductive Regime where
  | fixed | current
  deriving BEq, DecidableEq

inductive Purpose where
  | tradingLoss | annualLoss | lossCarry | excess | other
  deriving BEq, DecidableEq

/-! Eingaben des § 340e. -/
structure Val extends Ctx where
  assetClass : AssetClass := .other
  participation : Bool := false
  securitiesOrReceivable : Bool := false
  permanent : Bool := false
  valuedAs : Regime := .current
  s253Applied : Bool := false
  isReceivable : Bool := false
  interestLike : Bool := false
  atNominal : Bool := false
  nominal : Nat := 0
  payout : Nat := 0
  passiveDeferral : Nat := 0
  activeDeferral : Nat := 0
  scheduledRelease : Bool := false
  shownSeparately : Bool := false
  trading : Bool := false
  fairValue : Nat := 0
  riskDiscount : Nat := 0
  carrying : Nat := 0
  reclassIn : Bool := false
  reclassOut : Bool := false
  exceptional : Evidence := .unknown
  intentAbandoned : Bool := false
  inHedge : Bool := false
  hedgeEnded : Bool := false
  reclassBack : Bool := false
  netTradingIncome : Nat := 0
  allocation : Nat := 0
  fundShownSeparately : Bool := false
  dissolution : Nat := 0
  purpose : Purpose := .other
  tradingNetExpense : Nat := 0
  annualLoss : Nat := 0
  profitCarry : Nat := 0
  lossCarry : Nat := 0
  annualProfit : Nat := 0
  fundBalance : Nat := 0
  fiveYearAverage : Nat := 0
  notesDisclosed : Bool := false
  notesExplained : Bool := false

/-- Bewertungsrecht nach der Zweckbestimmung: Anlagevermögen, wenn dauernd bestimmt, sonst Umlaufvermögen. -/
def Val.regime (a : Val) : Regime := if a.permanent then .fixed else .current

/-- Voraussetzungen des Absatzes 2 Satz 1. -/
def Val.nominalOption (a : Val) : Guard := .all [
  .check "Es handelt sich um ein Hypothekendarlehen oder eine andere Forderung" a.isReceivable,
  .check "Der Unterschiedsbetrag zwischen Nennbetrag und Auszahlungsbetrag hat Zinscharakter" a.interestLike,
  .check "Die Forderung ist mit dem Nennbetrag angesetzt" a.atNominal]

def Val.rule_340e_1_1 (a : Val) : Guard := .all [
  a.base src_340e_1_1,
  .check "Der Vermögensgegenstand gehört zu den in Satz 1 aufgezählten" (a.assetClass == .fixedListed),
  .check "Er ist nach den Vorschriften für das Anlagevermögen bewertet, wenn er dauernd dem Geschäftsbetrieb zu dienen bestimmt ist, sonst nach denen für das Umlaufvermögen" (a.valuedAs == a.regime)]

def Val.rule_340e_1_2 (a : Val) : Guard := .all [
  a.base src_340e_1_2,
  .check "Der Vermögensgegenstand ist ein anderer, insbesondere eine Forderung oder ein Wertpapier" (a.assetClass == .other),
  .check "Er ist nach den Vorschriften für das Umlaufvermögen bewertet, wenn er nicht dauernd dem Geschäftsbetrieb zu dienen bestimmt ist, sonst nach denen für das Anlagevermögen" (a.valuedAs == a.regime)]

def Val.rule_340e_1_3 (a : Val) : Guard := .all [
  a.base src_340e_1_3,
  .check "§ 253 Absatz 3 Satz 6 ist angewandt" a.s253Applied,
  .check "Der Vermögensgegenstand ist eine Beteiligung oder ein Anteil an einem verbundenen Unternehmen, oder ein dauernd dem Geschäftsbetrieb dienendes Wertpapier oder eine solche Forderung" ((a.assetClass == .fixedListed && a.participation) || (a.assetClass == .other && a.securitiesOrReceivable && a.permanent))]

def Val.rule_340e_2_1 (a : Val) : Guard := a.nominalOption

def Val.rule_340e_2_2 (a : Val) : Guard := .all [
  a.base src_340e_2_2,
  a.nominalOption,
  .check "Der Nennbetrag ist höher als der Auszahlungsbetrag" (a.payout < a.nominal),
  .check "Der passive Rechnungsabgrenzungsposten entspricht dem Unterschiedsbetrag" (a.passiveDeferral == a.nominal - a.payout),
  .check "Der Posten wird planmäßig aufgelöst" a.scheduledRelease,
  .check "Er ist in Bilanz oder Anhang gesondert angegeben" a.shownSeparately]

def Val.rule_340e_2_3 (a : Val) : Guard := .all [
  a.base src_340e_2_3,
  a.nominalOption,
  .check "Der Nennbetrag ist niedriger als der Auszahlungsbetrag" (a.nominal < a.payout),
  .check "Der aktive Rechnungsabgrenzungsposten entspricht dem Unterschiedsbetrag" (a.activeDeferral == a.payout - a.nominal),
  .check "Der Posten wird planmäßig aufgelöst" a.scheduledRelease,
  .check "Er ist in Bilanz oder Anhang gesondert angegeben" a.shownSeparately]

def Val.rule_340e_3_1 (a : Val) : Guard := .all [
  a.base src_340e_3_1,
  .check "Das Finanzinstrument gehört zum Handelsbestand" a.trading,
  .check "Ein Risikoabschlag ist abgezogen" (0 < a.riskDiscount),
  .check "Der Wertansatz entspricht dem beizulegenden Zeitwert abzüglich des Risikoabschlags" (a.carrying + a.riskDiscount == a.fairValue)]

def Val.rule_340e_3_2 (a : Val) : Guard := .all [
  a.base src_340e_3_2,
  .check "Es ist nicht in den Handelsbestand umgegliedert" (!a.reclassIn)]

def Val.rule_340e_3_3 (a : Val) : Guard := .all [
  a.base src_340e_3_3,
  .any [.check "Es ist nicht aus dem Handelsbestand umgegliedert" (!a.reclassOut),
        .all [.check "Es ist aus dem Handelsbestand umgegliedert" a.reclassOut,
              .fact "Außergewöhnliche Umstände, insbesondere schwerwiegende Beeinträchtigungen der Handelbarkeit, liegen vor" a.exceptional [src_340e_3_3],
              .check "Die Handelsabsicht ist aufgegeben" a.intentAbandoned]]]

def Val.rule_340e_3_4 (a : Val) : Guard := .all [
  a.base src_340e_3_4,
  .check "Das Finanzinstrument ist nachträglich in eine Bewertungseinheit einbezogen" a.inHedge,
  .check "Bei Beendigung der Bewertungseinheit ist es wieder in den Handelsbestand umgegliedert" (!a.hedgeEnded || a.reclassBack)]

def Val.rule_340e_4_1 (a : Val) : Guard := .all [
  a.base src_340e_4_1,
  .check "Der Handelsbestand hat Nettoerträge" (0 < a.netTradingIncome),
  .check "Die Zuführung beträgt mindestens 100 Promille der Nettoerträge" (100 * a.netTradingIncome ≤ 1000 * a.allocation),
  .check "Die Zuführung ist gesondert ausgewiesen" a.fundShownSeparately]

def Val.rule_340e_4_2_1 (a : Val) : Guard := .all [
  a.base src_340e_4_2_1,
  .check "Der Sonderposten wird aufgelöst" (0 < a.dissolution),
  .check "Der Zweck ist der Ausgleich von Nettoaufwendungen des Handelsbestands" (a.purpose == .tradingLoss),
  .check "Die Auflösung übersteigt die Nettoaufwendungen nicht" (a.dissolution ≤ a.tradingNetExpense)]

def Val.rule_340e_4_2_2 (a : Val) : Guard := .all [
  a.base src_340e_4_2_2,
  .check "Der Sonderposten wird aufgelöst" (0 < a.dissolution),
  .check "Der Zweck ist der Ausgleich eines Jahresfehlbetrags" (a.purpose == .annualLoss),
  .check "Die Auflösung übersteigt den nicht durch Gewinnvortrag gedeckten Fehlbetrag nicht" (a.dissolution ≤ a.annualLoss - a.profitCarry)]

def Val.rule_340e_4_2_3 (a : Val) : Guard := .all [
  a.base src_340e_4_2_3,
  .check "Der Sonderposten wird aufgelöst" (0 < a.dissolution),
  .check "Der Zweck ist der Ausgleich eines Verlustvortrags" (a.purpose == .lossCarry),
  .check "Die Auflösung übersteigt den nicht durch Jahresüberschuss gedeckten Verlustvortrag nicht" (a.dissolution ≤ a.lossCarry - a.annualProfit)]

def Val.rule_340e_4_2_4 (a : Val) : Guard := .all [
  a.base src_340e_4_2_4,
  .check "Der Sonderposten wird aufgelöst" (0 < a.dissolution),
  .check "Der Zweck ist die Auflösung des übersteigenden Teils" (a.purpose == .excess),
  .check "Der Posten übersteigt die Auflösung nicht" (a.dissolution ≤ a.fundBalance),
  .check "Nach der Auflösung verbleiben mindestens 500 Promille des Durchschnitts der letzten fünf Nettoerträge" (500 * a.fiveYearAverage ≤ 1000 * (a.fundBalance - a.dissolution))]

def Val.rule_340e_4_3 (a : Val) : Guard := .all [
  a.base src_340e_4_3,
  .check "Der Sonderposten wird aufgelöst" (0 < a.dissolution),
  .check "Die Auflösung ist im Anhang angegeben" a.notesDisclosed,
  .check "Die Auflösung ist im Anhang erläutert" a.notesExplained]

def Val.findings340e (a : Val) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "listed-fixed-assets-valued-as-fixed-assets-unless-not-permanent" [src_340e_1_1] "Die aufgezählten Vermögensgegenstände sind nach der Zweckbestimmung nach Anlage- oder Umlaufvermögen bewertet" a.rule_340e_1_1,
   b "other-assets-valued-as-current-assets-unless-permanent" [src_340e_1_2] "Die anderen Vermögensgegenstände sind nach der Zweckbestimmung nach Umlauf- oder Anlagevermögen bewertet" a.rule_340e_1_2,
   b "section-253-3-6-only-for-holdings-and-permanent-securities-and-receivables" [src_340e_1_3] "§ 253 Absatz 3 Satz 6 ist nur auf Beteiligungen und dauernd bestimmte Wertpapiere und Forderungen angewandt" a.rule_340e_1_3,
   b "receivables-may-be-carried-at-nominal-value" [src_340e_2_1] "Die Forderung darf mit dem Nennbetrag angesetzt werden" a.rule_340e_2_1,
   b "excess-of-nominal-value-goes-to-the-liability-side-deferral" [src_340e_2_2] "Der Unterschiedsbetrag ist in den passiven Rechnungsabgrenzungsposten aufgenommen, planmäßig aufgelöst und gesondert angegeben" a.rule_340e_2_2,
   b "shortfall-of-nominal-value-may-go-to-the-asset-side-deferral" [src_340e_2_3] "Der Unterschiedsbetrag darf in den aktiven Rechnungsabgrenzungsposten aufgenommen werden; er ist planmäßig aufgelöst und gesondert angegeben" a.rule_340e_2_3,
   b "trading-book-at-fair-value-less-a-risk-discount" [src_340e_3_1] "Das Finanzinstrument des Handelsbestands ist zum beizulegenden Zeitwert abzüglich eines Risikoabschlags bewertet" a.rule_340e_3_1,
   b "no-reclassification-into-the-trading-book" [src_340e_3_2] "Eine Umgliederung in den Handelsbestand ist unterblieben" a.rule_340e_3_2,
   b "reclassification-out-only-in-exceptional-circumstances" [src_340e_3_3] "Eine Umgliederung aus dem Handelsbestand ist unterblieben oder beruht auf der Aufgabe der Handelsabsicht wegen außergewöhnlicher Umstände" a.rule_340e_3_3,
   b "trading-instruments-may-join-a-hedge-and-return-when-it-ends" [src_340e_3_4] "Das Finanzinstrument ist nachträglich in eine Bewertungseinheit einbezogen und bei deren Beendigung wieder in den Handelsbestand umgegliedert" a.rule_340e_3_4,
   b "fund-allocation-of-at-least-10-percent-of-net-trading-income" [src_340e_4_1] "Dem Fonds für allgemeine Bankrisiken ist mindestens 10 vom Hundert der Nettoerträge des Handelsbestands zugeführt und gesondert ausgewiesen" a.rule_340e_4_1,
   b "dissolution-to-cover-net-trading-expenses" [src_340e_4_2_1] "Die Auflösung des Sonderpostens dient dem Ausgleich von Nettoaufwendungen des Handelsbestands" a.rule_340e_4_2_1,
   b "dissolution-to-cover-an-annual-loss-not-covered-by-profit-carried-forward" [src_340e_4_2_2] "Die Auflösung des Sonderpostens dient dem Ausgleich des nicht durch Gewinnvortrag gedeckten Jahresfehlbetrags" a.rule_340e_4_2_2,
   b "dissolution-to-cover-a-loss-carried-forward-not-covered-by-profit" [src_340e_4_2_3] "Die Auflösung des Sonderpostens dient dem Ausgleich des nicht durch Jahresüberschuss gedeckten Verlustvortrags" a.rule_340e_4_2_3,
   b "dissolution-of-the-excess-over-half-the-five-year-average" [src_340e_4_2_4] "Die Auflösung betrifft nur den Teil, der 50 vom Hundert des Durchschnitts der letzten fünf Nettoerträge übersteigt" a.rule_340e_4_2_4,
   b "dissolutions-stated-and-explained-in-the-notes" [src_340e_4_3] "Die Auflösungen sind im Anhang angegeben und erläutert" a.rule_340e_4_3]

/-! ### § 340f -/

inductive Position where
  | receivable | fixedIncome | equity | other
  deriving BEq, DecidableEq

/-! Eingaben des § 340f. -/
structure Reserve extends Ctx where
  position : Position := .other
  treatedAsFixedAsset : Bool := false
  tradingBook : Bool := false
  necessary : Evidence := .unknown
  reserves : Nat := 0
  /-- Gesamtbetrag der Vermögensgegenstände nach § 253 Absatz 1 Satz 1 und Absatz 4. -/
  baseTotal : Nat := 0
  formerlyLower : Bool := false
  kept : Bool := false
  offsetApplied : Bool := false
  oneItem : Bool := false
  securitiesAreParagraph1 : Bool := false
  reserveActivity : Bool := false
  omittedOnlyReservesAndOffsets : Bool := false

def Reserve.rule_340f_1_1 (a : Reserve) : Guard := .all [
  a.base src_340f_1_1,
  .check "Es handelt sich um eine Forderung, ein festverzinsliches oder ein nicht festverzinsliches Wertpapier" (a.position != .other),
  .check "Der Gegenstand wird nicht wie Anlagevermögen behandelt" (!a.treatedAsFixedAsset),
  .check "Der Gegenstand ist nicht Teil des Handelsbestands" (!a.tradingBook),
  .fact "Der niedrigere Ansatz ist nach vernünftiger kaufmännischer Beurteilung zur Sicherung gegen die besonderen Risiken des Geschäftszweigs notwendig" a.necessary [src_340f_1_1]]

def Reserve.rule_340f_1_2 (a : Reserve) : Guard := .all [
  a.base src_340f_1_2,
  .check "Es besteht ein Gesamtbetrag der Vermögensgegenstände" (0 < a.baseTotal),
  .check "Die Vorsorgereserven betragen höchstens 40 Promille des Gesamtbetrags" (1000 * a.reserves ≤ 40 * a.baseTotal)]

def Reserve.rule_340f_1_3 (a : Reserve) : Guard := .all [
  a.base src_340f_1_3,
  .check "Ein niedrigerer Wertansatz besteht aus früherer Vorsorge" a.formerlyLower,
  .check "Er ist beibehalten" a.kept]

def Reserve.rule_340f_3_1 (a : Reserve) : Guard := .all [
  a.base src_340f_3_1,
  .check "Die Verrechnung ist vorgenommen" a.offsetApplied,
  .check "Die einbezogenen Wertpapiere sind die des Absatzes 1" a.securitiesAreParagraph1,
  .check "Das Ergebnis ist in einem Aufwand- oder Ertragsposten ausgewiesen" a.oneItem]

def Reserve.rule_340f_4_1 (a : Reserve) : Guard := .all [
  a.base src_340f_4_1,
  .check "Vorsorgereserven sind gebildet oder aufgelöst oder Verrechnungen sind vorgenommen" a.reserveActivity,
  .check "Die unterbliebenen Angaben betreffen nur Bildung und Auflösung nach Absatz 1 und Verrechnungen nach Absatz 3" a.omittedOnlyReservesAndOffsets]

def Reserve.findings340f (a : Reserve) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "lower-value-as-a-precaution-against-general-banking-risks" [src_340f_1_1] "Die Forderung oder das Wertpapier darf mit einem niedrigeren Wert als dem vorgeschriebenen angesetzt werden" a.rule_340f_1_1,
   b "reserves-limited-to-four-percent" [src_340f_1_2] "Die Vorsorgereserven übersteigen vier vom Hundert des Gesamtbetrags nicht" a.rule_340f_1_2,
   b "lower-value-may-be-kept" [src_340f_1_3] "Der niedrigere Wertansatz darf beibehalten werden" a.rule_340f_1_3,
   b "securities-and-credit-items-may-be-offset-in-one-item" [src_340f_3_1] "Die Aufwendungen und Erträge aus Vorsorge und Wertpapieren dürfen mit denen des Kreditgeschäfts verrechnet in einem Posten ausgewiesen werden" a.rule_340f_3_1,
   b "details-on-reserves-and-offsets-need-not-be-given" [src_340f_4_1] "Angaben über Bildung und Auflösung von Vorsorgereserven und über Verrechnungen dürfen unterbleiben" a.rule_340f_4_1]

/-! ### § 340g -/

/-! Eingaben des § 340g. -/
structure FundItem extends Ctx where
  kind : Kind := .creditInstitute
  formed : Bool := false
  necessary : Evidence := .unknown
  movement : Bool := false
  shownSeparately : Bool := false

def FundItem.rule_340g_1_1 (a : FundItem) : Guard := .all [
  a.base src_340g_1_1,
  .check "Das Unternehmen ist ein Kreditinstitut" (a.kind == .creditInstitute),
  .check "Der Sonderposten ist auf der Passivseite der Bilanz gebildet" a.formed,
  .fact "Die Bildung ist nach vernünftiger kaufmännischer Beurteilung wegen der besonderen Risiken des Geschäftszweigs notwendig" a.necessary [src_340g_1_1]]

def FundItem.rule_340g_2_1 (a : FundItem) : Guard := .all [
  a.base src_340g_2_1,
  .check "Es sind Zuführungen oder Auflösungen angefallen" a.movement,
  .check "Sie sind in der Gewinn- und Verlustrechnung gesondert ausgewiesen" a.shownSeparately]

def FundItem.findings340g (a : FundItem) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "fund-for-general-banking-risks-may-be-formed" [src_340g_1_1] "Das Kreditinstitut darf den Sonderposten Fonds für allgemeine Bankrisiken bilden" a.rule_340g_1_1,
   b "allocations-and-releases-shown-separately" [src_340g_2_1] "Die Zuführungen oder die Erträge aus der Auflösung sind in der Gewinn- und Verlustrechnung gesondert ausgewiesen" a.rule_340g_2_1]

/-! ### § 340h -/

/-! Eingaben des § 340h. -/
structure Currency extends Ctx where
  /-- Der Erfolg aus der Währungsumrechnung insgesamt. -/
  translationIncome : Nat := 0
  /-- Der Teil, der durch Gegenstände in derselben Währung besonders gedeckt ist. -/
  coveredIncome : Nat := 0
  covered : Evidence := .unknown
  /-- Der in der Gewinn- und Verlustrechnung berücksichtigte Ertrag. -/
  recognised : Nat := 0

def Currency.rule_340h_1 (a : Currency) : Guard := .all [
  a.base src_340h_1,
  .check "Es sind gedeckte Erträge aus der Währungsumrechnung entstanden" (0 < a.coveredIncome && a.coveredIncome ≤ a.translationIncome),
  .fact "Die Vermögensgegenstände, Schulden oder Termingeschäfte sind in derselben Währung besonders gedeckt" a.covered [src_340h_1],
  .check "Mindestens der gedeckte Ertrag ist in der Gewinn- und Verlustrechnung berücksichtigt" (a.coveredIncome ≤ a.recognised)]

def Currency.findings340h (a : Currency) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "translation-income-recognised-where-covered-in-the-same-currency" [src_340h_1] "Die Erträge aus der Währungsumrechnung sind soweit in der Gewinn- und Verlustrechnung berücksichtigt, wie sie in derselben Währung besonders gedeckt sind" a.rule_340h_1]

/-! ### § 340i -/

/-! Eingaben des § 340i. -/
structure Group extends Ctx where
  kind : Kind := .creditInstitute
  size : Size := .small
  isParent : Bool := false
  groupAccounts : Bool := false
  groupReport : Bool := false
  extraRequirements : Bool := false
  extraObserved : Bool := false
  subsectionApplied : Bool := false
  peculiarity : Bool := false
  domesticRulesApplied : Bool := false
  excludedApplied : Bool := false
  ifrsGroup : Bool := false
  onlyCoreProvisions : Bool := false
  s340jApplied : Bool := false
  refersTo314Nr6c : Bool := false
  replacementApplied : Bool := false
  rechKredVApplied : Bool := false
  soleHoldingPurpose : Bool := false
  subsidiaries : Nat := 0
  bankSubsidiaries : Nat := 0
  noSizeRelief : Bool := false
  employees : Nat := 0
  groupStatementIncluded : Bool := false
  groupStatementRulesApplied : Bool := false
  groupStatementOwnSection : Bool := false
  groupStatementCrossReference : Bool := false
  governanceRequired : Bool := false
  governanceItem6 : Bool := false

def Group.credit (a : Group) : Guard := .check "Das Unternehmen ist ein Kreditinstitut" (a.kind == .creditInstitute)

def Group.rule_340i_1_1 (a : Group) : Guard := .all [
  a.base src_340i_1_1,
  a.credit,
  .check "Das Kreditinstitut ist Mutterunternehmen" a.isParent,
  .check "Ein Konzernabschluss ist aufgestellt" a.groupAccounts,
  .check "Ein Konzernlagebericht ist aufgestellt" a.groupReport]

def Group.rule_340i_1_2 (a : Group) : Guard := .all [
  a.base src_340i_1_2,
  .check "Es bestehen zusätzliche Anforderungen wegen der Rechtsform" a.extraRequirements,
  .check "Die zusätzlichen Anforderungen sind neben dem Unterabschnitt beachtet" a.extraObserved]

def Group.rule_340i_2_1 (a : Group) : Guard := .all [
  a.base src_340i_2_1,
  a.credit,
  .any [.check "Die §§ 340a bis 340g sind entsprechend angewandt" a.subsectionApplied, .check "Die Eigenart des Konzernabschlusses bedingt eine Abweichung" a.peculiarity],
  .check "Die für Rechtsform und Geschäftszweig der inländischen einbezogenen Unternehmen geltenden Vorschriften sind entsprechend angewandt" a.domesticRulesApplied]

def Group.rule_340i_2_2 (a : Group) : Guard := .all [
  a.base src_340i_2_2,
  a.credit,
  .check "Keine der aufgezählten Vorschriften ist angewandt" (!a.excludedApplied)]

def Group.rule_340i_2_3 (a : Group) : Guard := .all [
  a.base src_340i_2_3,
  .check "Es liegt ein Fall des § 315e Absatz 1 vor" a.ifrsGroup,
  .check "Von den in Absatz 1 genannten Vorschriften sind nur die §§ 290 bis 292 und 315e angewandt" a.onlyCoreProvisions,
  .check "§ 340j ist nicht angewandt" (!a.s340jApplied)]

def Group.rule_340i_2_4 (a : Group) : Guard := .all [
  a.base src_340i_2_4,
  .check "Es liegt ein Fall des § 315e Absatz 1 vor" a.ifrsGroup,
  .check "§ 315e Absatz 1 verweist auf § 314 Absatz 1 Nummer 6 Buchstabe c" a.refersTo314Nr6c,
  .check "Stattdessen sind § 34 Absatz 2 Nummer 2 und § 37 RechKredV angewandt" a.replacementApplied]

def Group.rule_340i_2_5 (a : Group) : Guard := .all [
  a.base src_340i_2_5,
  .check "Es liegt ein Fall des § 315e Absatz 1 vor" a.ifrsGroup,
  .check "Die Kreditinstituts-Rechnungslegungsverordnung ist im Übrigen nicht angewandt" (!a.rechKredVApplied)]

def Group.rule_340i_3_1 (a : Group) : Guard := .all [
  a.base src_340i_3_1,
  .check "Der einzige Zweck ist, Beteiligungen an Tochterunternehmen zu erwerben, zu verwalten und zu verwerten" a.soleHoldingPurpose,
  .check "Es bestehen Tochterunternehmen" (0 < a.subsidiaries),
  .check "Die Tochterunternehmen sind ausschließlich oder überwiegend (mehr als die Hälfte) Kreditinstitute" (a.subsidiaries < 2 * a.bankSubsidiaries)]

def Group.rule_340i_5_1 (a : Group) : Guard := .all [
  a.base src_340i_5_1,
  a.credit,
  .check "Das Kreditinstitut ist Mutterunternehmen" a.isParent,
  .check "Die einzubeziehenden Unternehmen erfüllen die Voraussetzungen der Befreiung nicht" a.noSizeRelief,
  .check "Bei ihnen sind insgesamt mehr als 500 Arbeitnehmer beschäftigt" (500 < a.employees),
  .check "Der Konzernlagebericht ist um die nichtfinanzielle Konzernerklärung erweitert" a.groupStatementIncluded]

def Group.rule_340i_5_1_1 (a : Group) : Guard := .all [
  a.base src_340i_5_1_1,
  .check "Die einzubeziehenden Unternehmen erfüllen die Voraussetzungen des § 293 Absatz 1 Satz 1 Nummer 1 oder 2 nicht" a.noSizeRelief]

def Group.rule_340i_5_1_2 (a : Group) : Guard := .all [
  a.base src_340i_5_1_2,
  .check "Im Jahresdurchschnitt sind insgesamt mehr als 500 Arbeitnehmer beschäftigt" (500 < a.employees)]

def Group.rule_340i_5_2 (a : Group) : Guard := .all [
  a.base src_340i_5_2,
  .check "Die nichtfinanzielle Konzernerklärung ist abgegeben" a.groupStatementIncluded,
  .check "Die genannten Vorschriften sind entsprechend angewandt" a.groupStatementRulesApplied]

def Group.rule_340i_5_3 (a : Group) : Guard := .all [
  a.base src_340i_5_3,
  a.credit,
  .check "Die nichtfinanzielle Konzernerklärung bildet einen besonderen Abschnitt des Konzernlageberichts" (a.groupStatementIncluded && a.groupStatementOwnSection),
  .check "Auf Angaben an anderer Stelle im Konzernlagebericht ist verwiesen" a.groupStatementCrossReference]

def Group.rule_340i_6_1 (a : Group) : Guard := .all [
  a.base src_340i_6_1,
  a.credit,
  .check "Das Kreditinstitut hat nach § 315d eine Konzernerklärung zur Unternehmensführung zu erstellen" a.governanceRequired,
  .check "Die einzubeziehenden Unternehmen erfüllen die Voraussetzungen der Befreiung nicht" a.noSizeRelief,
  .check "Die Angaben nach § 289f Absatz 2 Nummer 6 sind aufgenommen" a.governanceItem6]

def Group.findings340i (a : Group) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "group-accounts-and-group-management-report-regardless-of-size" [src_340i_1_1] "Das Kreditinstitut hat unabhängig von seiner Größe einen Konzernabschluss und einen Konzernlagebericht aufgestellt" a.rule_340i_1_1,
   b "additional-requirements-of-the-legal-form-remain" [src_340i_1_2] "Zusätzliche Anforderungen wegen der Rechtsform bleiben neben dem Unterabschnitt bestehen" a.rule_340i_1_2,
   b "sections-340a-to-340g-apply-to-the-group-accounts" [src_340i_2_1] "Auf den Konzernabschluss sind die §§ 340a bis 340g und die Vorschriften der inländischen einbezogenen Unternehmen entsprechend angewandt, soweit nicht die Eigenart eine Abweichung bedingt" a.rule_340i_2_1,
   b "listed-provisions-not-applied-to-the-group-accounts" [src_340i_2_2] "Die aufgezählten Vorschriften sind auf den Konzernabschluss nicht angewandt" a.rule_340i_2_2,
   b "ifrs-group-accounts-apply-only-sections-290-to-292-and-315e" [src_340i_2_3] "Beim Konzernabschluss nach internationalen Standards sind nur die §§ 290 bis 292 und 315e angewandt, nicht die Sätze 1 und 2 und nicht § 340j" a.rule_340i_2_3,
   b "kreditinstitute-accounting-ordinance-replaces-314-1-no-6-c" [src_340i_2_4] "An die Stelle des § 314 Absatz 1 Nummer 6 Buchstabe c tritt § 34 Absatz 2 Nummer 2 in Verbindung mit § 37 RechKredV" a.rule_340i_2_4,
   b "ordinance-not-applied-otherwise-to-ifrs-group-accounts" [src_340i_2_5] "Im Übrigen ist die Kreditinstituts-Rechnungslegungsverordnung nicht angewandt" a.rule_340i_2_5,
   b "holding-companies-of-credit-institutions-count-as-credit-institutions" [src_340i_3_1] "Das Mutterunternehmen gilt als Kreditinstitut im Sinne des Titels" a.rule_340i_3_1,
   b "group-non-financial-statement-for-large-groups" [src_340i_5_1] "Der Konzernlagebericht des Mutterunternehmens ist um die nichtfinanzielle Konzernerklärung erweitert" a.rule_340i_5_1,
   b "feature-no-size-relief" [src_340i_5_1_1] "Das Merkmal trifft zu: Die einzubeziehenden Unternehmen erfüllen die Voraussetzungen der größenabhängigen Befreiung nicht" a.rule_340i_5_1_1,
   b "feature-more-than-500-employees" [src_340i_5_1_2] "Das Merkmal trifft zu: Bei den einzubeziehenden Unternehmen sind im Jahresdurchschnitt mehr als 500 Arbeitnehmer beschäftigt" a.rule_340i_5_1_2,
   b "sections-267-298-315b-and-315c-apply-accordingly" [src_340i_5_2] "Auf die nichtfinanzielle Konzernerklärung sind die genannten Vorschriften entsprechend angewandt" a.rule_340i_5_2,
   b "cross-reference-in-the-group-management-report" [src_340i_5_3] "Das Kreditinstitut darf auf die an anderer Stelle im Konzernlagebericht enthaltenen nichtfinanziellen Angaben verweisen" a.rule_340i_5_3,
   b "group-governance-statement-with-the-information-under-289f-2-no-6" [src_340i_6_1] "Die Konzernerklärung zur Unternehmensführung enthält die Angaben nach § 289f Absatz 2 Nummer 6" a.rule_340i_6_1]

/-! ### § 340j -/

/-! Eingaben des § 340j. -/
structure Support extends Ctx where
  parentIsCreditInstitute : Bool := false
  subsidiaryIsCreditInstitute : Bool := false
  excludedBySection296 : Bool := false
  dueToSupportAction : Evidence := .unknown
  statementsAttached : Bool := false
  notesStated : Bool := false

def Support.rule_340j_1 (a : Support) : Guard := .all [
  a.base src_340j_1,
  .check "Das Mutterunternehmen ist ein Kreditinstitut" a.parentIsCreditInstitute,
  .check "Das nicht einbezogene Tochterunternehmen ist ein Kreditinstitut" a.subsidiaryIsCreditInstitute,
  .check "Das Tochterunternehmen ist nach § 296 Absatz 1 Nummer 3 nicht einbezogen" a.excludedBySection296,
  .fact "Der vorübergehende Besitz der Anteile ist auf eine finanzielle Stützungsaktion zur Sanierung oder Rettung zurückzuführen" a.dueToSupportAction [src_340j_1],
  .check "Der Jahresabschluss des Tochterunternehmens ist dem Konzernabschluss beigefügt" a.statementsAttached,
  .check "Im Konzernanhang sind Art und Bedingungen der Stützungsaktion angegeben" a.notesStated]

def Support.findings340j (a : Support) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "supported-subsidiary-statements-attached-and-support-described" [src_340j_1] "Der Jahresabschluss des nicht einbezogenen Tochter-Kreditinstituts ist dem Konzernabschluss beigefügt und die Stützungsaktion im Konzernanhang beschrieben" a.rule_340j_1]

namespace Examples

def evaluation : Moment := ⟨date("2027-03-01"), 0⟩

def ctx : Ctx :=
  { name := "Jahresabschluss 2026", atTime := evaluation, pinnedVersionApplies := .yes }

private def mkCase (note id description : String) (findings : List (Branch String)) (t : Option Tick) : PackageCase :=
  ⟨"hgb-credit-institutions-" ++ id, description, findings, t, [], [note]⟩

/-! #### § 340 -/

def exScope : Scope :=
  { ctx with
    kind := .creditInstitute, exempt := .no, deemedCreditInstitute := .no, deemedFinancialServices := .no,
    bankingBusiness := .no, otherBankingBusiness := false, extraRequirements := true, extraObserved := true,
    scontro := .no, crrInstitute := .no }

def in_340_credit_institution : Scope := exScope
def case_340_credit_institution : PackageCase := mkCase "Geprüft ist der Anwendungsbereich des § 340; Einstufung, Ausnahmen und Belege sind Eingaben, unbekannte Belege begründen keine Anwendung." "340-credit-institution" "Ein Kreditinstitut ist nicht nach § 2 KWG ausgenommen und beachtet die zusätzlichen Anforderungen seiner Rechtsform." (in_340_credit_institution.findings340) in_340_credit_institution.atTime.tick?
def in_340_credit_institution_exempt : Scope := ({ exScope with exempt := .yes } : Scope)
def case_340_credit_institution_exempt : PackageCase := mkCase "Geprüft ist der Anwendungsbereich des § 340; Einstufung, Ausnahmen und Belege sind Eingaben, unbekannte Belege begründen keine Anwendung." "340-credit-institution-exempt" "Das Kreditinstitut ist nach § 2 Absatz 1, 4 oder 5 KWG von der Anwendung ausgenommen." (in_340_credit_institution_exempt.findings340) in_340_credit_institution_exempt.atTime.tick?
def in_340_exemption_unknown : Scope := ({ exScope with exempt := .unknown } : Scope)
def case_340_exemption_unknown : PackageCase := mkCase "Geprüft ist der Anwendungsbereich des § 340; Einstufung, Ausnahmen und Belege sind Eingaben, unbekannte Belege begründen keine Anwendung." "340-exemption-unknown" "Ob eine Ausnahme nach § 2 KWG besteht, ist nicht festgestellt." (in_340_exemption_unknown.findings340) in_340_exemption_unknown.atTime.tick?
def in_340_third_country_branch : Scope := ({ exScope with kind := .thirdCountryBranch, deemedCreditInstitute := .yes, deemedFinancialServices := .yes } : Scope)
def case_340_third_country_branch : PackageCase := mkCase "Geprüft ist der Anwendungsbereich des § 340; Einstufung, Ausnahmen und Belege sind Eingaben, unbekannte Belege begründen keine Anwendung." "340-third-country-branch" "Die Zweigniederlassung eines Unternehmens aus einem Drittstaat gilt nach § 53 Absatz 1 KWG als Kreditinstitut und als Finanzdienstleistungsinstitut." (in_340_third_country_branch.findings340) in_340_third_country_branch.atTime.tick?
def in_340_third_country_branch_not_deemed : Scope := ({ exScope with kind := .thirdCountryBranch, deemedCreditInstitute := .no, deemedFinancialServices := .no } : Scope)
def case_340_third_country_branch_not_deemed : PackageCase := mkCase "Geprüft ist der Anwendungsbereich des § 340; Einstufung, Ausnahmen und Belege sind Eingaben, unbekannte Belege begründen keine Anwendung." "340-third-country-branch-not-deemed" "Die Zweigniederlassung gilt nach § 53 Absatz 1 KWG weder als Kreditinstitut noch als Finanzdienstleistungsinstitut." (in_340_third_country_branch_not_deemed.findings340) in_340_third_country_branch_not_deemed.atTime.tick?
def in_340_eu_branch_banking_business : Scope := ({ exScope with kind := .euBranch, bankingBusiness := .yes } : Scope)
def case_340_eu_branch_banking_business : PackageCase := mkCase "Geprüft ist der Anwendungsbereich des § 340; Einstufung, Ausnahmen und Belege sind Eingaben, unbekannte Belege begründen keine Anwendung." "340-eu-branch-banking-business" "Die Zweigniederlassung nach § 53b KWG betreibt Bankgeschäfte nach § 1 Absatz 1 Satz 2 Nummer 1 bis 5 und 7 bis 12." (in_340_eu_branch_banking_business.findings340) in_340_eu_branch_banking_business.atTime.tick?
def in_340_eu_branch_other_business : Scope := ({ exScope with kind := .euBranch, bankingBusiness := .no } : Scope)
def case_340_eu_branch_other_business : PackageCase := mkCase "Geprüft ist der Anwendungsbereich des § 340; Einstufung, Ausnahmen und Belege sind Eingaben, unbekannte Belege begründen keine Anwendung." "340-eu-branch-other-business" "Die Zweigniederlassung betreibt keine der genannten Bankgeschäfte." (in_340_eu_branch_other_business.findings340) in_340_eu_branch_other_business.atTime.tick?
def in_340_eu_branch_business_unknown : Scope := ({ exScope with kind := .euBranch, bankingBusiness := .unknown } : Scope)
def case_340_eu_branch_business_unknown : PackageCase := mkCase "Geprüft ist der Anwendungsbereich des § 340; Einstufung, Ausnahmen und Belege sind Eingaben, unbekannte Belege begründen keine Anwendung." "340-eu-branch-business-unknown" "Welche Bankgeschäfte die Zweigniederlassung betreibt, ist nicht festgestellt." (in_340_eu_branch_business_unknown.findings340) in_340_eu_branch_business_unknown.atTime.tick?
def in_340_public_law_other_banking_business : Scope := ({ exScope with kind := .publicLaw, otherBankingBusiness := true } : Scope)
def case_340_public_law_other_banking_business : PackageCase := mkCase "Geprüft ist der Anwendungsbereich des § 340; Einstufung, Ausnahmen und Belege sind Eingaben, unbekannte Belege begründen keine Anwendung." "340-public-law-other-banking-business" "Ein Unternehmen nach § 2 Absatz 1 Nummer 4 und 5 KWG betreibt Bankgeschäfte außerhalb seiner eigentümlichen Geschäfte." (in_340_public_law_other_banking_business.findings340) in_340_public_law_other_banking_business.atTime.tick?
def in_340_public_law_own_business_only : Scope := ({ exScope with kind := .publicLaw, otherBankingBusiness := false } : Scope)
def case_340_public_law_own_business_only : PackageCase := mkCase "Geprüft ist der Anwendungsbereich des § 340; Einstufung, Ausnahmen und Belege sind Eingaben, unbekannte Belege begründen keine Anwendung." "340-public-law-own-business-only" "Das Unternehmen betreibt nur die ihm eigentümlichen Geschäfte." (in_340_public_law_own_business_only.findings340) in_340_public_law_own_business_only.atTime.tick?
def in_340_housing_company_with_savings : Scope := ({ exScope with kind := .housingWithSavings } : Scope)
def case_340_housing_company_with_savings : PackageCase := mkCase "Geprüft ist der Anwendungsbereich des § 340; Einstufung, Ausnahmen und Belege sind Eingaben, unbekannte Belege begründen keine Anwendung." "340-housing-company-with-savings" "Ein Wohnungsunternehmen mit Spareinrichtung ist vom Unterabschnitt ausgenommen." (in_340_housing_company_with_savings.findings340) in_340_housing_company_with_savings.atTime.tick?
def in_340_financial_services_institution : Scope := ({ exScope with kind := .financialServices } : Scope)
def case_340_financial_services_institution : PackageCase := mkCase "Geprüft ist der Anwendungsbereich des § 340; Einstufung, Ausnahmen und Belege sind Eingaben, unbekannte Belege begründen keine Anwendung." "340-financial-services-institution" "Ein Finanzdienstleistungsinstitut ist nicht ausgenommen; § 340c Absatz 1 gilt für es nicht." (in_340_financial_services_institution.findings340) in_340_financial_services_institution.atTime.tick?
def in_340_financial_services_exempt : Scope := ({ exScope with kind := .financialServices, exempt := .yes } : Scope)
def case_340_financial_services_exempt : PackageCase := mkCase "Geprüft ist der Anwendungsbereich des § 340; Einstufung, Ausnahmen und Belege sind Eingaben, unbekannte Belege begründen keine Anwendung." "340-financial-services-exempt" "Das Finanzdienstleistungsinstitut ist nach § 2 Absatz 6 oder 10 KWG ausgenommen." (in_340_financial_services_exempt.findings340) in_340_financial_services_exempt.atTime.tick?
def in_340_trading_credit_institution : Scope := ({ exScope with scontro := .yes, crrInstitute := .no } : Scope)
def case_340_trading_credit_institution : PackageCase := mkCase "Geprüft ist der Anwendungsbereich des § 340; Einstufung, Ausnahmen und Belege sind Eingaben, unbekannte Belege begründen keine Anwendung." "340-trading-credit-institution" "Ein Kreditinstitut ist Skontroführer und kein CRR-Kreditinstitut." (in_340_trading_credit_institution.findings340) in_340_trading_credit_institution.atTime.tick?
def in_340_trading_crr_institution : Scope := ({ exScope with scontro := .yes, crrInstitute := .yes } : Scope)
def case_340_trading_crr_institution : PackageCase := mkCase "Geprüft ist der Anwendungsbereich des § 340; Einstufung, Ausnahmen und Belege sind Eingaben, unbekannte Belege begründen keine Anwendung." "340-trading-crr-institution" "Das Kreditinstitut ist Skontroführer, aber CRR-Kreditinstitut." (in_340_trading_crr_institution.findings340) in_340_trading_crr_institution.atTime.tick?
def in_340_crr_status_unknown : Scope := ({ exScope with scontro := .yes, crrInstitute := .unknown } : Scope)
def case_340_crr_status_unknown : PackageCase := mkCase "Geprüft ist der Anwendungsbereich des § 340; Einstufung, Ausnahmen und Belege sind Eingaben, unbekannte Belege begründen keine Anwendung." "340-crr-status-unknown" "Ob das Kreditinstitut CRR-Kreditinstitut ist, ist nicht festgestellt." (in_340_crr_status_unknown.findings340) in_340_crr_status_unknown.atTime.tick?
def in_340_credit_institution_not_trading : Scope := ({ exScope with scontro := .no } : Scope)
def case_340_credit_institution_not_trading : PackageCase := mkCase "Geprüft ist der Anwendungsbereich des § 340; Einstufung, Ausnahmen und Belege sind Eingaben, unbekannte Belege begründen keine Anwendung." "340-credit-institution-not-trading" "Das Kreditinstitut ist nicht Skontroführer." (in_340_credit_institution_not_trading.findings340) in_340_credit_institution_not_trading.atTime.tick?
def in_340_securities_institution : Scope := ({ exScope with kind := .securitiesInstitution, scontro := .yes } : Scope)
def case_340_securities_institution : PackageCase := mkCase "Geprüft ist der Anwendungsbereich des § 340; Einstufung, Ausnahmen und Belege sind Eingaben, unbekannte Belege begründen keine Anwendung." "340-securities-institution" "Ein Wertpapierinstitut ist nicht nach § 3 WpIG ausgenommen und Skontroführer." (in_340_securities_institution.findings340) in_340_securities_institution.atTime.tick?
def in_340_securities_institution_exempt : Scope := ({ exScope with kind := .securitiesInstitution, exempt := .yes } : Scope)
def case_340_securities_institution_exempt : PackageCase := mkCase "Geprüft ist der Anwendungsbereich des § 340; Einstufung, Ausnahmen und Belege sind Eingaben, unbekannte Belege begründen keine Anwendung." "340-securities-institution-exempt" "Das Wertpapierinstitut ist nach § 3 WpIG ausgenommen." (in_340_securities_institution_exempt.findings340) in_340_securities_institution_exempt.atTime.tick?
def in_340_securities_institution_not_trading : Scope := ({ exScope with kind := .securitiesInstitution, scontro := .no } : Scope)
def case_340_securities_institution_not_trading : PackageCase := mkCase "Geprüft ist der Anwendungsbereich des § 340; Einstufung, Ausnahmen und Belege sind Eingaben, unbekannte Belege begründen keine Anwendung." "340-securities-institution-not-trading" "Das Wertpapierinstitut ist nicht Skontroführer." (in_340_securities_institution_not_trading.findings340) in_340_securities_institution_not_trading.atTime.tick?
def in_340_payment_institution : Scope := ({ exScope with kind := .paymentInstitution } : Scope)
def case_340_payment_institution : PackageCase := mkCase "Geprüft ist der Anwendungsbereich des § 340; Einstufung, Ausnahmen und Belege sind Eingaben, unbekannte Belege begründen keine Anwendung." "340-payment-institution" "Ein Institut im Sinne des Zahlungsdiensteaufsichtsgesetzes beachtet seine zusätzlichen Anforderungen." (in_340_payment_institution.findings340) in_340_payment_institution.atTime.tick?
def in_340_other_undertaking : Scope := ({ exScope with kind := .other } : Scope)
def case_340_other_undertaking : PackageCase := mkCase "Geprüft ist der Anwendungsbereich des § 340; Einstufung, Ausnahmen und Belege sind Eingaben, unbekannte Belege begründen keine Anwendung." "340-other-undertaking" "Ein sonstiges Unternehmen fällt nicht in den Anwendungsbereich." (in_340_other_undertaking.findings340) in_340_other_undertaking.atTime.tick?
def in_340_additional_requirements_ignored : Scope := ({ exScope with extraObserved := false } : Scope)
def case_340_additional_requirements_ignored : PackageCase := mkCase "Geprüft ist der Anwendungsbereich des § 340; Einstufung, Ausnahmen und Belege sind Eingaben, unbekannte Belege begründen keine Anwendung." "340-additional-requirements-ignored" "Die zusätzlichen Anforderungen der Rechtsform sind nicht beachtet." (in_340_additional_requirements_ignored.findings340) in_340_additional_requirements_ignored.atTime.tick?
def in_340_no_additional_requirements : Scope := ({ exScope with extraRequirements := false } : Scope)
def case_340_no_additional_requirements : PackageCase := mkCase "Geprüft ist der Anwendungsbereich des § 340; Einstufung, Ausnahmen und Belege sind Eingaben, unbekannte Belege begründen keine Anwendung." "340-no-additional-requirements" "Es bestehen keine zusätzlichen Anforderungen." (in_340_no_additional_requirements.findings340) in_340_no_additional_requirements.atTime.tick?
def in_340_other_version : Scope := ({ exScope with pinnedVersionApplies := .no } : Scope)
def case_340_other_version : PackageCase := mkCase "Geprüft ist der Anwendungsbereich des § 340; Einstufung, Ausnahmen und Belege sind Eingaben, unbekannte Belege begründen keine Anwendung." "340-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_340_other_version.findings340) in_340_other_version.atTime.tick?

/-! #### § 340a -/

def hA : Holding := { name := "Beteiligung A", pm := 120, listed := true }
def hB : Holding := { name := "Beteiligung B", pm := 50 }
def hC : Holding := { name := "Beteiligung C", pm := 80, listed := true }

/-- Große Genossenschaftsbank mit allen Angaben; Beteiligung B liegt genau bei fünf vom Hundert und ist nicht angabepflichtig. -/
def exAnnual : Annual :=
  { ctx with
    kind := .creditInstitute, largeRulesApplied := true, managementReportLarge := true, largeBySize := true, employees := 1200,
    nfeIncluded := true, nfeOwnSection := true, nfeCrossReference := true, nfeRulesApplied := true,
    governanceRequired := true, governanceItem6 := true, cooperative := true, cooperativeRuleApplied := true,
    excludedApplied := false, formblattApplied := true, deviatingRules := true, s246Applied := false, nr31Applied := false,
    extraordinaryOutside := true, extraordinaryShown := true, extraordinaryExplained := true, immaterial := .no,
    mandates := 3, mandatesListed := 3, holdings := [hA, hB, hC] }

def in_340a_full : Annual := exAnnual
def case_340a_full : PackageCase := mkCase "Geprüft ist die Anwendung der Vorschriften für große Kapitalgesellschaften nach § 340a; Größenmerkmale und Mengen sind Eingaben, die Wesentlichkeit ist ein Beleg." "340a-full" "Eine große Genossenschaftsbank erfüllt alle Angaben des § 340a; die Beteiligung von genau fünf vom Hundert ist nicht angabepflichtig." (in_340a_full.findings340a) in_340a_full.atTime.tick?
def in_340a_large_rules_not_applied : Annual := ({ exAnnual with largeRulesApplied := false } : Annual)
def case_340a_large_rules_not_applied : PackageCase := mkCase "Geprüft ist die Anwendung der Vorschriften für große Kapitalgesellschaften nach § 340a; Größenmerkmale und Mengen sind Eingaben, die Wesentlichkeit ist ein Beleg." "340a-large-rules-not-applied" "Auf den Jahresabschluss sind die Vorschriften für große Kapitalgesellschaften nicht angewandt." (in_340a_large_rules_not_applied.findings340a) in_340a_large_rules_not_applied.atTime.tick?
def in_340a_management_report_not_large : Annual := ({ exAnnual with managementReportLarge := false } : Annual)
def case_340a_management_report_not_large : PackageCase := mkCase "Geprüft ist die Anwendung der Vorschriften für große Kapitalgesellschaften nach § 340a; Größenmerkmale und Mengen sind Eingaben, die Wesentlichkeit ist ein Beleg." "340a-management-report-not-large" "Der Lagebericht ist nicht nach den Bestimmungen für große Kapitalgesellschaften aufgestellt." (in_340a_management_report_not_large.findings340a) in_340a_management_report_not_large.atTime.tick?
def in_340a_not_a_credit_institution : Annual := ({ exAnnual with kind := .other } : Annual)
def case_340a_not_a_credit_institution : PackageCase := mkCase "Geprüft ist die Anwendung der Vorschriften für große Kapitalgesellschaften nach § 340a; Größenmerkmale und Mengen sind Eingaben, die Wesentlichkeit ist ein Beleg." "340a-not-a-credit-institution" "Das Unternehmen ist kein Kreditinstitut." (in_340a_not_a_credit_institution.findings340a) in_340a_not_a_credit_institution.atTime.tick?
def in_340a_exactly_500_employees : Annual := ({ exAnnual with employees := 500 } : Annual)
def case_340a_exactly_500_employees : PackageCase := mkCase "Geprüft ist die Anwendung der Vorschriften für große Kapitalgesellschaften nach § 340a; Größenmerkmale und Mengen sind Eingaben, die Wesentlichkeit ist ein Beleg." "340a-exactly-500-employees" "Das Kreditinstitut beschäftigt genau 500 Arbeitnehmer, nicht mehr als 500." (in_340a_exactly_500_employees.findings340a) in_340a_exactly_500_employees.atTime.tick?
def in_340a_501_employees : Annual := ({ exAnnual with employees := 501 } : Annual)
def case_340a_501_employees : PackageCase := mkCase "Geprüft ist die Anwendung der Vorschriften für große Kapitalgesellschaften nach § 340a; Größenmerkmale und Mengen sind Eingaben, die Wesentlichkeit ist ein Beleg." "340a-501-employees" "Das Kreditinstitut beschäftigt 501 Arbeitnehmer." (in_340a_501_employees.findings340a) in_340a_501_employees.atTime.tick?
def in_340a_statement_missing : Annual := ({ exAnnual with nfeIncluded := false } : Annual)
def case_340a_statement_missing : PackageCase := mkCase "Geprüft ist die Anwendung der Vorschriften für große Kapitalgesellschaften nach § 340a; Größenmerkmale und Mengen sind Eingaben, die Wesentlichkeit ist ein Beleg." "340a-statement-missing" "Der Lagebericht enthält keine nichtfinanzielle Erklärung." (in_340a_statement_missing.findings340a) in_340a_statement_missing.atTime.tick?
def in_340a_small_bank_without_statement : Annual := ({ exAnnual with largeBySize := false, nfeIncluded := false } : Annual)
def case_340a_small_bank_without_statement : PackageCase := mkCase "Geprüft ist die Anwendung der Vorschriften für große Kapitalgesellschaften nach § 340a; Größenmerkmale und Mengen sind Eingaben, die Wesentlichkeit ist ein Beleg." "340a-small-bank-without-statement" "Das Kreditinstitut gilt nicht als groß." (in_340a_small_bank_without_statement.findings340a) in_340a_small_bank_without_statement.atTime.tick?
def in_340a_reference_without_own_section : Annual := ({ exAnnual with nfeOwnSection := false } : Annual)
def case_340a_reference_without_own_section : PackageCase := mkCase "Geprüft ist die Anwendung der Vorschriften für große Kapitalgesellschaften nach § 340a; Größenmerkmale und Mengen sind Eingaben, die Wesentlichkeit ist ein Beleg." "340a-reference-without-own-section" "Die nichtfinanzielle Erklärung bildet keinen besonderen Abschnitt, es wird dennoch verwiesen." (in_340a_reference_without_own_section.findings340a) in_340a_reference_without_own_section.atTime.tick?
def in_340a_statement_rules_not_applied : Annual := ({ exAnnual with nfeRulesApplied := false } : Annual)
def case_340a_statement_rules_not_applied : PackageCase := mkCase "Geprüft ist die Anwendung der Vorschriften für große Kapitalgesellschaften nach § 340a; Größenmerkmale und Mengen sind Eingaben, die Wesentlichkeit ist ein Beleg." "340a-statement-rules-not-applied" "Die §§ 289b bis 289e sind auf die Erklärung nicht angewandt." (in_340a_statement_rules_not_applied.findings340a) in_340a_statement_rules_not_applied.atTime.tick?
def in_340a_governance_item_missing : Annual := ({ exAnnual with governanceItem6 := false } : Annual)
def case_340a_governance_item_missing : PackageCase := mkCase "Geprüft ist die Anwendung der Vorschriften für große Kapitalgesellschaften nach § 340a; Größenmerkmale und Mengen sind Eingaben, die Wesentlichkeit ist ein Beleg." "340a-governance-item-missing" "Die Erklärung zur Unternehmensführung enthält die Angaben nach § 289f Absatz 2 Nummer 6 nicht." (in_340a_governance_item_missing.findings340a) in_340a_governance_item_missing.atTime.tick?
def in_340a_not_a_cooperative : Annual := ({ exAnnual with cooperative := false, cooperativeRuleApplied := false } : Annual)
def case_340a_not_a_cooperative : PackageCase := mkCase "Geprüft ist die Anwendung der Vorschriften für große Kapitalgesellschaften nach § 340a; Größenmerkmale und Mengen sind Eingaben, die Wesentlichkeit ist ein Beleg." "340a-not-a-cooperative" "Das Kreditinstitut ist keine Genossenschaft." (in_340a_not_a_cooperative.findings340a) in_340a_not_a_cooperative.atTime.tick?
def in_340a_cooperative_rule_not_applied : Annual := ({ exAnnual with cooperativeRuleApplied := false } : Annual)
def case_340a_cooperative_rule_not_applied : PackageCase := mkCase "Geprüft ist die Anwendung der Vorschriften für große Kapitalgesellschaften nach § 340a; Größenmerkmale und Mengen sind Eingaben, die Wesentlichkeit ist ein Beleg." "340a-cooperative-rule-not-applied" "Die Genossenschaft wendet § 289f Absatz 4 nicht nach dem Genossenschaftsgesetz an." (in_340a_cooperative_rule_not_applied.findings340a) in_340a_cooperative_rule_not_applied.atTime.tick?
def in_340a_excluded_provision_applied : Annual := ({ exAnnual with excludedApplied := true } : Annual)
def case_340a_excluded_provision_applied : PackageCase := mkCase "Geprüft ist die Anwendung der Vorschriften für große Kapitalgesellschaften nach § 340a; Größenmerkmale und Mengen sind Eingaben, die Wesentlichkeit ist ein Beleg." "340a-excluded-provision-applied" "Eine der aufgezählten Vorschriften ist angewandt." (in_340a_excluded_provision_applied.findings340a) in_340a_excluded_provision_applied.atTime.tick?
def in_340a_forms_not_used : Annual := ({ exAnnual with formblattApplied := false } : Annual)
def case_340a_forms_not_used : PackageCase := mkCase "Geprüft ist die Anwendung der Vorschriften für große Kapitalgesellschaften nach § 340a; Größenmerkmale und Mengen sind Eingaben, die Wesentlichkeit ist ein Beleg." "340a-forms-not-used" "Die Formblätter sind nicht angewandt." (in_340a_forms_not_used.findings340a) in_340a_forms_not_used.atTime.tick?
def in_340a_section_246_2_applied : Annual := ({ exAnnual with s246Applied := true } : Annual)
def case_340a_section_246_2_applied : PackageCase := mkCase "Geprüft ist die Anwendung der Vorschriften für große Kapitalgesellschaften nach § 340a; Größenmerkmale und Mengen sind Eingaben, die Wesentlichkeit ist ein Beleg." "340a-section-246-2-applied" "§ 246 Absatz 2 ist trotz abweichender Vorschriften angewandt." (in_340a_section_246_2_applied.findings340a) in_340a_section_246_2_applied.atTime.tick?
def in_340a_no_deviating_rules : Annual := ({ exAnnual with deviatingRules := false } : Annual)
def case_340a_no_deviating_rules : PackageCase := mkCase "Geprüft ist die Anwendung der Vorschriften für große Kapitalgesellschaften nach § 340a; Größenmerkmale und Mengen sind Eingaben, die Wesentlichkeit ist ein Beleg." "340a-no-deviating-rules" "Es bestehen keine abweichenden Vorschriften." (in_340a_no_deviating_rules.findings340a) in_340a_no_deviating_rules.atTime.tick?
def in_340a_number_31_applied : Annual := ({ exAnnual with nr31Applied := true } : Annual)
def case_340a_number_31_applied : PackageCase := mkCase "Geprüft ist die Anwendung der Vorschriften für große Kapitalgesellschaften nach § 340a; Größenmerkmale und Mengen sind Eingaben, die Wesentlichkeit ist ein Beleg." "340a-number-31-applied" "§ 285 Nummer 31 ist angewandt." (in_340a_number_31_applied.findings340a) in_340a_number_31_applied.atTime.tick?
def in_340a_extraordinary_inside_ordinary_activities : Annual := ({ exAnnual with extraordinaryOutside := false } : Annual)
def case_340a_extraordinary_inside_ordinary_activities : PackageCase := mkCase "Geprüft ist die Anwendung der Vorschriften für große Kapitalgesellschaften nach § 340a; Größenmerkmale und Mengen sind Eingaben, die Wesentlichkeit ist ein Beleg." "340a-extraordinary-inside-ordinary-activities" "Unter den außerordentlichen Posten stehen Erträge aus der gewöhnlichen Geschäftstätigkeit." (in_340a_extraordinary_inside_ordinary_activities.findings340a) in_340a_extraordinary_inside_ordinary_activities.atTime.tick?
def in_340a_extraordinary_unexplained_but_immaterial : Annual := ({ exAnnual with extraordinaryExplained := false, immaterial := .yes } : Annual)
def case_340a_extraordinary_unexplained_but_immaterial : PackageCase := mkCase "Geprüft ist die Anwendung der Vorschriften für große Kapitalgesellschaften nach § 340a; Größenmerkmale und Mengen sind Eingaben, die Wesentlichkeit ist ein Beleg." "340a-extraordinary-unexplained-but-immaterial" "Die außerordentlichen Posten sind nicht erläutert, aber von untergeordneter Bedeutung." (in_340a_extraordinary_unexplained_but_immaterial.findings340a) in_340a_extraordinary_unexplained_but_immaterial.atTime.tick?
def in_340a_extraordinary_unexplained : Annual := ({ exAnnual with extraordinaryExplained := false, immaterial := .no } : Annual)
def case_340a_extraordinary_unexplained : PackageCase := mkCase "Geprüft ist die Anwendung der Vorschriften für große Kapitalgesellschaften nach § 340a; Größenmerkmale und Mengen sind Eingaben, die Wesentlichkeit ist ein Beleg." "340a-extraordinary-unexplained" "Die außerordentlichen Posten sind nicht erläutert und nicht von untergeordneter Bedeutung." (in_340a_extraordinary_unexplained.findings340a) in_340a_extraordinary_unexplained.atTime.tick?
def in_340a_immateriality_unknown : Annual := ({ exAnnual with extraordinaryExplained := false, immaterial := .unknown } : Annual)
def case_340a_immateriality_unknown : PackageCase := mkCase "Geprüft ist die Anwendung der Vorschriften für große Kapitalgesellschaften nach § 340a; Größenmerkmale und Mengen sind Eingaben, die Wesentlichkeit ist ein Beleg." "340a-immateriality-unknown" "Ob die Beträge von untergeordneter Bedeutung sind, ist nicht festgestellt; erläutert sind sie nicht." (in_340a_immateriality_unknown.findings340a) in_340a_immateriality_unknown.atTime.tick?
def in_340a_mandate_missing : Annual := ({ exAnnual with mandatesListed := 2 } : Annual)
def case_340a_mandate_missing : PackageCase := mkCase "Geprüft ist die Anwendung der Vorschriften für große Kapitalgesellschaften nach § 340a; Größenmerkmale und Mengen sind Eingaben, die Wesentlichkeit ist ein Beleg." "340a-mandate-missing" "Von drei Mandaten sind nur zwei angegeben." (in_340a_mandate_missing.findings340a) in_340a_mandate_missing.atTime.tick?
def in_340a_no_mandates : Annual := ({ exAnnual with mandates := 0, mandatesListed := 0 } : Annual)
def case_340a_no_mandates : PackageCase := mkCase "Geprüft ist die Anwendung der Vorschriften für große Kapitalgesellschaften nach § 340a; Größenmerkmale und Mengen sind Eingaben, die Wesentlichkeit ist ein Beleg." "340a-no-mandates" "Es bestehen keine Mandate." (in_340a_no_mandates.findings340a) in_340a_no_mandates.atTime.tick?
def in_340a_holding_above_five_percent_missing : Annual := ({ exAnnual with holdings := [hA, { hB with pm := 51 }] } : Annual)
def case_340a_holding_above_five_percent_missing : PackageCase := mkCase "Geprüft ist die Anwendung der Vorschriften für große Kapitalgesellschaften nach § 340a; Größenmerkmale und Mengen sind Eingaben, die Wesentlichkeit ist ein Beleg." "340a-holding-above-five-percent-missing" "Eine Beteiligung von 51 Promille an einer großen Kapitalgesellschaft ist nicht angegeben." (in_340a_holding_above_five_percent_missing.findings340a) in_340a_holding_above_five_percent_missing.atTime.tick?
def in_340a_holding_exactly_five_percent : Annual := ({ exAnnual with holdings := [hB] } : Annual)
def case_340a_holding_exactly_five_percent : PackageCase := mkCase "Geprüft ist die Anwendung der Vorschriften für große Kapitalgesellschaften nach § 340a; Größenmerkmale und Mengen sind Eingaben, die Wesentlichkeit ist ein Beleg." "340a-holding-exactly-five-percent" "Es besteht nur eine Beteiligung von genau fünf vom Hundert; sie ist nicht angabepflichtig." (in_340a_holding_exactly_five_percent.findings340a) in_340a_holding_exactly_five_percent.atTime.tick?
def in_340a_holding_in_a_small_company : Annual := ({ exAnnual with holdings := [hA, { hB with pm := 300, large := false }] } : Annual)
def case_340a_holding_in_a_small_company : PackageCase := mkCase "Geprüft ist die Anwendung der Vorschriften für große Kapitalgesellschaften nach § 340a; Größenmerkmale und Mengen sind Eingaben, die Wesentlichkeit ist ein Beleg." "340a-holding-in-a-small-company" "Die Beteiligung über fünf vom Hundert besteht an einer nicht großen Kapitalgesellschaft; die große ist angegeben." (in_340a_holding_in_a_small_company.findings340a) in_340a_holding_in_a_small_company.atTime.tick?
def in_340a_other_version : Annual := ({ exAnnual with pinnedVersionApplies := .no } : Annual)
def case_340a_other_version : PackageCase := mkCase "Geprüft ist die Anwendung der Vorschriften für große Kapitalgesellschaften nach § 340a; Größenmerkmale und Mengen sind Eingaben, die Wesentlichkeit ist ein Beleg." "340a-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_340a_other_version.findings340a) in_340a_other_version.atTime.tick?

/-! #### § 340b -/

/-- Echtes Pensionsgeschäft über 1.000.000 Euro mit vereinbartem Rückkaufpreis von 1.020.000 Euro; beide Seiten bilanzieren richtig. -/
def exGenuine : Repo :=
  { ctx with
    deal := .transfer, giverOk := true, takerOk := true, paidTransfer := true, retransfer := .obligation,
    receivedAmount := 1000000, returnAmount := 1020000, giverShowsAssets := true, giverLiability := 1000000, giverSpreads := true,
    bookValueInNotes := true, takerShowsAssets := false, takerReceivable := 1000000, takerSpreads := true, belowLineAmount := 0 }

/-- Unechtes Pensionsgeschäft: Der Pensionsnehmer bilanziert die Vermögensgegenstände, der Pensionsgeber gibt den Rückübertragungsbetrag unter der Bilanz an. -/
def exNonGenuine : Repo :=
  { exGenuine with
    retransfer := .option, giverShowsAssets := false, giverLiability := 0, giverSpreads := false, bookValueInNotes := false,
    takerShowsAssets := true, takerReceivable := 0, takerSpreads := false, belowLineAmount := 1020000 }

def in_340b_genuine_repurchase_agreement : Repo := exGenuine
def case_340b_genuine_repurchase_agreement : PackageCase := mkCase "Geprüft sind Begriff, Einteilung und Bilanzierung des Pensionsgeschäfts nach § 340b; Beträge sind ganze Euro, die Einstufung der Parteien ist Eingabe." "340b-genuine-repurchase-agreement" "Ein echtes Pensionsgeschäft über 1.000.000 Euro mit Rückkaufpreis 1.020.000 Euro ist auf beiden Seiten richtig bilanziert." (in_340b_genuine_repurchase_agreement.findings340b) in_340b_genuine_repurchase_agreement.atTime.tick?
def in_340b_non_genuine_repurchase_agreement : Repo := exNonGenuine
def case_340b_non_genuine_repurchase_agreement : PackageCase := mkCase "Geprüft sind Begriff, Einteilung und Bilanzierung des Pensionsgeschäfts nach § 340b; Beträge sind ganze Euro, die Einstufung der Parteien ist Eingabe." "340b-non-genuine-repurchase-agreement" "Beim unechten Pensionsgeschäft bilanziert der Pensionsnehmer die Vermögensgegenstände." (in_340b_non_genuine_repurchase_agreement.findings340b) in_340b_non_genuine_repurchase_agreement.atTime.tick?
def in_340b_giver_removes_the_assets : Repo := ({ exGenuine with giverShowsAssets := false } : Repo)
def case_340b_giver_removes_the_assets : PackageCase := mkCase "Geprüft sind Begriff, Einteilung und Bilanzierung des Pensionsgeschäfts nach § 340b; Beträge sind ganze Euro, die Einstufung der Parteien ist Eingabe." "340b-giver-removes-the-assets" "Der Pensionsgeber weist die Vermögensgegenstände nicht mehr aus." (in_340b_giver_removes_the_assets.findings340b) in_340b_giver_removes_the_assets.atTime.tick?
def in_340b_liability_too_low : Repo := ({ exGenuine with giverLiability := 900000 } : Repo)
def case_340b_liability_too_low : PackageCase := mkCase "Geprüft sind Begriff, Einteilung und Bilanzierung des Pensionsgeschäfts nach § 340b; Beträge sind ganze Euro, die Einstufung der Parteien ist Eingabe." "340b-liability-too-low" "Die Verbindlichkeit des Pensionsgebers beträgt nur 900.000 Euro." (in_340b_liability_too_low.findings340b) in_340b_liability_too_low.atTime.tick?
def in_340b_same_return_amount : Repo := ({ exGenuine with returnAmount := 1000000 } : Repo)
def case_340b_same_return_amount : PackageCase := mkCase "Geprüft sind Begriff, Einteilung und Bilanzierung des Pensionsgeschäfts nach § 340b; Beträge sind ganze Euro, die Einstufung der Parteien ist Eingabe." "340b-same-return-amount" "Es ist derselbe Betrag zurückzuzahlen; ein Unterschiedsbetrag besteht nicht." (in_340b_same_return_amount.findings340b) in_340b_same_return_amount.atTime.tick?
def in_340b_giver_does_not_spread : Repo := ({ exGenuine with giverSpreads := false } : Repo)
def case_340b_giver_does_not_spread : PackageCase := mkCase "Geprüft sind Begriff, Einteilung und Bilanzierung des Pensionsgeschäfts nach § 340b; Beträge sind ganze Euro, die Einstufung der Parteien ist Eingabe." "340b-giver-does-not-spread" "Der Pensionsgeber verteilt den Unterschiedsbetrag nicht." (in_340b_giver_does_not_spread.findings340b) in_340b_giver_does_not_spread.atTime.tick?
def in_340b_book_value_missing : Repo := ({ exGenuine with bookValueInNotes := false } : Repo)
def case_340b_book_value_missing : PackageCase := mkCase "Geprüft sind Begriff, Einteilung und Bilanzierung des Pensionsgeschäfts nach § 340b; Beträge sind ganze Euro, die Einstufung der Parteien ist Eingabe." "340b-book-value-missing" "Der Buchwert der in Pension gegebenen Vermögensgegenstände fehlt im Anhang." (in_340b_book_value_missing.findings340b) in_340b_book_value_missing.atTime.tick?
def in_340b_taker_shows_the_assets : Repo := ({ exGenuine with takerShowsAssets := true } : Repo)
def case_340b_taker_shows_the_assets : PackageCase := mkCase "Geprüft sind Begriff, Einteilung und Bilanzierung des Pensionsgeschäfts nach § 340b; Beträge sind ganze Euro, die Einstufung der Parteien ist Eingabe." "340b-taker-shows-the-assets" "Der Pensionsnehmer weist die Vermögensgegenstände in seiner Bilanz aus." (in_340b_taker_shows_the_assets.findings340b) in_340b_taker_shows_the_assets.atTime.tick?
def in_340b_taker_receivable_wrong : Repo := ({ exGenuine with takerReceivable := 1020000 } : Repo)
def case_340b_taker_receivable_wrong : PackageCase := mkCase "Geprüft sind Begriff, Einteilung und Bilanzierung des Pensionsgeschäfts nach § 340b; Beträge sind ganze Euro, die Einstufung der Parteien ist Eingabe." "340b-taker-receivable-wrong" "Der Pensionsnehmer weist eine Forderung in Höhe des Rückkaufpreises statt des gezahlten Betrags aus." (in_340b_taker_receivable_wrong.findings340b) in_340b_taker_receivable_wrong.atTime.tick?
def in_340b_taker_does_not_spread : Repo := ({ exGenuine with takerSpreads := false } : Repo)
def case_340b_taker_does_not_spread : PackageCase := mkCase "Geprüft sind Begriff, Einteilung und Bilanzierung des Pensionsgeschäfts nach § 340b; Beträge sind ganze Euro, die Einstufung der Parteien ist Eingabe." "340b-taker-does-not-spread" "Der Pensionsnehmer verteilt den Unterschiedsbetrag nicht." (in_340b_taker_does_not_spread.findings340b) in_340b_taker_does_not_spread.atTime.tick?
def in_340b_below_line_amount_wrong : Repo := ({ exNonGenuine with belowLineAmount := 1000000 } : Repo)
def case_340b_below_line_amount_wrong : PackageCase := mkCase "Geprüft sind Begriff, Einteilung und Bilanzierung des Pensionsgeschäfts nach § 340b; Beträge sind ganze Euro, die Einstufung der Parteien ist Eingabe." "340b-below-line-amount-wrong" "Unter der Bilanz ist nur der erhaltene Betrag statt des Rückübertragungsbetrags angegeben." (in_340b_below_line_amount_wrong.findings340b) in_340b_below_line_amount_wrong.atTime.tick?
def in_340b_assets_stay_with_the_giver : Repo := ({ exNonGenuine with giverShowsAssets := true } : Repo)
def case_340b_assets_stay_with_the_giver : PackageCase := mkCase "Geprüft sind Begriff, Einteilung und Bilanzierung des Pensionsgeschäfts nach § 340b; Beträge sind ganze Euro, die Einstufung der Parteien ist Eingabe." "340b-assets-stay-with-the-giver" "Beim unechten Geschäft weist der Pensionsgeber die Vermögensgegenstände weiter aus." (in_340b_assets_stay_with_the_giver.findings340b) in_340b_assets_stay_with_the_giver.atTime.tick?
def in_340b_currency_forward : Repo := ({ exGenuine with deal := .fxForward, treatedAsRepo := false } : Repo)
def case_340b_currency_forward : PackageCase := mkCase "Geprüft sind Begriff, Einteilung und Bilanzierung des Pensionsgeschäfts nach § 340b; Beträge sind ganze Euro, die Einstufung der Parteien ist Eingabe." "340b-currency-forward" "Ein Devisentermingeschäft ist kein Pensionsgeschäft und nicht als solches behandelt." (in_340b_currency_forward.findings340b) in_340b_currency_forward.atTime.tick?
def in_340b_currency_forward_treated_as_repo : Repo := ({ exGenuine with deal := .fxForward, treatedAsRepo := true } : Repo)
def case_340b_currency_forward_treated_as_repo : PackageCase := mkCase "Geprüft sind Begriff, Einteilung und Bilanzierung des Pensionsgeschäfts nach § 340b; Beträge sind ganze Euro, die Einstufung der Parteien ist Eingabe." "340b-currency-forward-treated-as-repo" "Das Devisentermingeschäft ist dennoch als Pensionsgeschäft behandelt." (in_340b_currency_forward_treated_as_repo.findings340b) in_340b_currency_forward_treated_as_repo.atTime.tick?
def in_340b_own_short_bond : Repo := ({ exGenuine with deal := .ownShortBond } : Repo)
def case_340b_own_short_bond : PackageCase := mkCase "Geprüft sind Begriff, Einteilung und Bilanzierung des Pensionsgeschäfts nach § 340b; Beträge sind ganze Euro, die Einstufung der Parteien ist Eingabe." "340b-own-short-bond" "Die Ausgabe eigener Schuldverschreibungen auf abgekürzte Zeit ist kein Pensionsgeschäft." (in_340b_own_short_bond.findings340b) in_340b_own_short_bond.atTime.tick?
def in_340b_counterparty_not_a_bank_customer : Repo := ({ exGenuine with giverOk := false } : Repo)
def case_340b_counterparty_not_a_bank_customer : PackageCase := mkCase "Geprüft sind Begriff, Einteilung und Bilanzierung des Pensionsgeschäfts nach § 340b; Beträge sind ganze Euro, die Einstufung der Parteien ist Eingabe." "340b-counterparty-not-a-bank-customer" "Der Pensionsgeber ist weder Kreditinstitut noch dessen Kunde." (in_340b_counterparty_not_a_bank_customer.findings340b) in_340b_counterparty_not_a_bank_customer.atTime.tick?
def in_340b_no_retransfer_agreed : Repo := ({ exGenuine with retransfer := .none } : Repo)
def case_340b_no_retransfer_agreed : PackageCase := mkCase "Geprüft sind Begriff, Einteilung und Bilanzierung des Pensionsgeschäfts nach § 340b; Beträge sind ganze Euro, die Einstufung der Parteien ist Eingabe." "340b-no-retransfer-agreed" "Eine Rückübertragung ist nicht vereinbart." (in_340b_no_retransfer_agreed.findings340b) in_340b_no_retransfer_agreed.atTime.tick?
def in_340b_no_payment : Repo := ({ exGenuine with paidTransfer := false } : Repo)
def case_340b_no_payment : PackageCase := mkCase "Geprüft sind Begriff, Einteilung und Bilanzierung des Pensionsgeschäfts nach § 340b; Beträge sind ganze Euro, die Einstufung der Parteien ist Eingabe." "340b-no-payment" "Die Vermögensgegenstände sind ohne Zahlung übertragen." (in_340b_no_payment.findings340b) in_340b_no_payment.atTime.tick?
def in_340b_other_version : Repo := ({ exGenuine with pinnedVersionApplies := .no } : Repo)
def case_340b_other_version : PackageCase := mkCase "Geprüft sind Begriff, Einteilung und Bilanzierung des Pensionsgeschäfts nach § 340b; Beträge sind ganze Euro, die Einstufung der Parteien ist Eingabe." "340b-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_340b_other_version.findings340b) in_340b_other_version.atTime.tick?

/-! #### § 340c -/

def exPl : Pl :=
  { ctx with
    s340c1Excluded := false, tradingIncome := 900, tradingExpense := 400, writeUps := 50, writeDowns := 20, singleItem := true, netShown := 530,
    provisionsIncluded := true, provisionExpense := 30, provisionRelease := 10, provisionNetShown := -20,
    fixedEligible := true, fixedWriteDowns := 40, fixedWriteUps := 15, fixedOffset := true, fixedNetShown := -25, fixedDealsIncluded := true,
    unrealisedReserves := true, reservesAmount := 500, reservesDisclosed := 500 }

def in_340c_full : Pl := exPl
def case_340c_full : PackageCase := mkCase "Geprüft sind Handelsergebnis, Verrechnungen und Angaben zu nicht realisierten Reserven nach § 340c; Beträge sind ganze Euro." "340c-full" "Das Kreditinstitut weist das Handelsergebnis (530), die einbezogenen Rückstellungen (-20), den Beteiligungssaldo (-25) und die Reserven im Anhang richtig aus." (in_340c_full.findings340c) in_340c_full.atTime.tick?
def in_340c_excluded_by_340_4 : Pl := ({ exPl with s340c1Excluded := true } : Pl)
def case_340c_excluded_by_340_4 : PackageCase := mkCase "Geprüft sind Handelsergebnis, Verrechnungen und Angaben zu nicht realisierten Reserven nach § 340c; Beträge sind ganze Euro." "340c-excluded-by-340-4" "§ 340c Absatz 1 ist für das Institut nach § 340 Absatz 4 ausgeschlossen." (in_340c_excluded_by_340_4.findings340c) in_340c_excluded_by_340_4.atTime.tick?
def in_340c_gross_presentation : Pl := ({ exPl with singleItem := false } : Pl)
def case_340c_gross_presentation : PackageCase := mkCase "Geprüft sind Handelsergebnis, Verrechnungen und Angaben zu nicht realisierten Reserven nach § 340c; Beträge sind ganze Euro." "340c-gross-presentation" "Die Erträge und Aufwendungen des Handelsbestands sind brutto ausgewiesen." (in_340c_gross_presentation.findings340c) in_340c_gross_presentation.atTime.tick?
def in_340c_net_shown_wrongly : Pl := ({ exPl with netShown := 520 } : Pl)
def case_340c_net_shown_wrongly : PackageCase := mkCase "Geprüft sind Handelsergebnis, Verrechnungen und Angaben zu nicht realisierten Reserven nach § 340c; Beträge sind ganze Euro." "340c-net-shown-wrongly" "Der ausgewiesene Saldo beträgt 520 statt 530." (in_340c_net_shown_wrongly.findings340c) in_340c_net_shown_wrongly.atTime.tick?
def in_340c_provisions_left_out : Pl := ({ exPl with provisionsIncluded := false } : Pl)
def case_340c_provisions_left_out : PackageCase := mkCase "Geprüft sind Handelsergebnis, Verrechnungen und Angaben zu nicht realisierten Reserven nach § 340c; Beträge sind ganze Euro." "340c-provisions-left-out" "Die Rückstellungen sind nicht in die Verrechnung einbezogen." (in_340c_provisions_left_out.findings340c) in_340c_provisions_left_out.atTime.tick?
def in_340c_provisions_net_wrong : Pl := ({ exPl with provisionNetShown := 20 } : Pl)
def case_340c_provisions_net_wrong : PackageCase := mkCase "Geprüft sind Handelsergebnis, Verrechnungen und Angaben zu nicht realisierten Reserven nach § 340c; Beträge sind ganze Euro." "340c-provisions-net-wrong" "Der Saldo der Rückstellungen ist mit +20 statt -20 einbezogen." (in_340c_provisions_net_wrong.findings340c) in_340c_provisions_net_wrong.atTime.tick?
def in_340c_not_a_holding : Pl := ({ exPl with fixedEligible := false } : Pl)
def case_340c_not_a_holding : PackageCase := mkCase "Geprüft sind Handelsergebnis, Verrechnungen und Angaben zu nicht realisierten Reserven nach § 340c; Beträge sind ganze Euro." "340c-not-a-holding" "Die Vermögensgegenstände sind keine Beteiligungen, Anteile oder Anlagewertpapiere." (in_340c_not_a_holding.findings340c) in_340c_not_a_holding.atTime.tick?
def in_340c_not_offset : Pl := ({ exPl with fixedOffset := false } : Pl)
def case_340c_not_offset : PackageCase := mkCase "Geprüft sind Handelsergebnis, Verrechnungen und Angaben zu nicht realisierten Reserven nach § 340c; Beträge sind ganze Euro." "340c-not-offset" "Abschreibungen und Zuschreibungen sind nicht verrechnet." (in_340c_not_offset.findings340c) in_340c_not_offset.atTime.tick?
def in_340c_offset_balance_wrong : Pl := ({ exPl with fixedNetShown := -40 } : Pl)
def case_340c_offset_balance_wrong : PackageCase := mkCase "Geprüft sind Handelsergebnis, Verrechnungen und Angaben zu nicht realisierten Reserven nach § 340c; Beträge sind ganze Euro." "340c-offset-balance-wrong" "Der verrechnete Saldo beträgt -40 statt -25." (in_340c_offset_balance_wrong.findings340c) in_340c_offset_balance_wrong.atTime.tick?
def in_340c_dealings_not_included : Pl := ({ exPl with fixedDealsIncluded := false } : Pl)
def case_340c_dealings_not_included : PackageCase := mkCase "Geprüft sind Handelsergebnis, Verrechnungen und Angaben zu nicht realisierten Reserven nach § 340c; Beträge sind ganze Euro." "340c-dealings-not-included" "Die Geschäfte mit solchen Vermögensgegenständen sind nicht einbezogen." (in_340c_dealings_not_included.findings340c) in_340c_dealings_not_included.atTime.tick?
def in_340c_reserves_not_attributed : Pl := ({ exPl with unrealisedReserves := false } : Pl)
def case_340c_reserves_not_attributed : PackageCase := mkCase "Geprüft sind Handelsergebnis, Verrechnungen und Angaben zu nicht realisierten Reserven nach § 340c; Beträge sind ganze Euro." "340c-reserves-not-attributed" "Nicht realisierte Reserven werden dem haftenden Eigenkapital nicht zugerechnet." (in_340c_reserves_not_attributed.findings340c) in_340c_reserves_not_attributed.atTime.tick?
def in_340c_reserves_amount_differs : Pl := ({ exPl with reservesDisclosed := 400 } : Pl)
def case_340c_reserves_amount_differs : PackageCase := mkCase "Geprüft sind Handelsergebnis, Verrechnungen und Angaben zu nicht realisierten Reserven nach § 340c; Beträge sind ganze Euro." "340c-reserves-amount-differs" "Im Anhang sind nur 400 statt 500 angegeben." (in_340c_reserves_amount_differs.findings340c) in_340c_reserves_amount_differs.atTime.tick?
def in_340c_other_version : Pl := ({ exPl with pinnedVersionApplies := .no } : Pl)
def case_340c_other_version : PackageCase := mkCase "Geprüft sind Handelsergebnis, Verrechnungen und Angaben zu nicht realisierten Reserven nach § 340c; Beträge sind ganze Euro." "340c-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_340c_other_version.findings340c) in_340c_other_version.atTime.tick?

/-! #### § 340d -/

def exMaturity : Maturity :=
  { ctx with receivablesBroken := true, liabilitiesBroken := true, originalTerm := 720, elapsed := 400, reportedTerm := 320 }

def in_340d_full : Maturity := exMaturity
def case_340d_full : PackageCase := mkCase "Geprüft ist die Fristengliederung nach § 340d; Laufzeiten sind in Tagen angegeben." "340d-full" "Eine Forderung mit Ursprungslaufzeit 720 Tage ist nach 400 Tagen mit 320 Tagen Restlaufzeit gegliedert." (in_340d_full.findings340d) in_340d_full.atTime.tick?
def in_340d_only_receivables : Maturity := ({ exMaturity with liabilitiesBroken := false } : Maturity)
def case_340d_only_receivables : PackageCase := mkCase "Geprüft ist die Fristengliederung nach § 340d; Laufzeiten sind in Tagen angegeben." "340d-only-receivables" "Nur die Forderungen sind gegliedert, die Verbindlichkeiten nicht." (in_340d_only_receivables.findings340d) in_340d_only_receivables.atTime.tick?
def in_340d_only_liabilities : Maturity := ({ exMaturity with receivablesBroken := false } : Maturity)
def case_340d_only_liabilities : PackageCase := mkCase "Geprüft ist die Fristengliederung nach § 340d; Laufzeiten sind in Tagen angegeben." "340d-only-liabilities" "Nur die Verbindlichkeiten sind gegliedert, die Forderungen nicht." (in_340d_only_liabilities.findings340d) in_340d_only_liabilities.atTime.tick?
def in_340d_original_term_used : Maturity := ({ exMaturity with reportedTerm := 720 } : Maturity)
def case_340d_original_term_used : PackageCase := mkCase "Geprüft ist die Fristengliederung nach § 340d; Laufzeiten sind in Tagen angegeben." "340d-original-term-used" "Es ist die Ursprungslaufzeit statt der Restlaufzeit angesetzt." (in_340d_original_term_used.findings340d) in_340d_original_term_used.atTime.tick?
def in_340d_elapsed_term_used : Maturity := ({ exMaturity with reportedTerm := 400 } : Maturity)
def case_340d_elapsed_term_used : PackageCase := mkCase "Geprüft ist die Fristengliederung nach § 340d; Laufzeiten sind in Tagen angegeben." "340d-elapsed-term-used" "Es ist die verstrichene Zeit statt der Restlaufzeit angesetzt." (in_340d_elapsed_term_used.findings340d) in_340d_elapsed_term_used.atTime.tick?
def in_340d_already_matured : Maturity := ({ exMaturity with elapsed := 720, reportedTerm := 0 } : Maturity)
def case_340d_already_matured : PackageCase := mkCase "Geprüft ist die Fristengliederung nach § 340d; Laufzeiten sind in Tagen angegeben." "340d-already-matured" "Das Geschäft ist am Bilanzstichtag bereits abgelaufen." (in_340d_already_matured.findings340d) in_340d_already_matured.atTime.tick?
def in_340d_other_version : Maturity := ({ exMaturity with pinnedVersionApplies := .no } : Maturity)
def case_340d_other_version : PackageCase := mkCase "Geprüft ist die Fristengliederung nach § 340d; Laufzeiten sind in Tagen angegeben." "340d-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_340d_other_version.findings340d) in_340d_other_version.atTime.tick?

/-! #### § 340e -/

/-- Beteiligung, dauernd dem Geschäftsbetrieb zu dienen bestimmt; Nennbetrag 100.000 über Auszahlung 95.000; Handelsbestand 1.000 mit Risikoabschlag 20; Zuführung 100 bei Nettoerträgen 1.000; Auflösung 80 zum Ausgleich von Nettoaufwendungen. -/
def exVal : Val :=
  { ctx with
    assetClass := .fixedListed, participation := true, securitiesOrReceivable := false, permanent := true, valuedAs := .fixed, s253Applied := true,
    isReceivable := true, interestLike := true, atNominal := true, nominal := 100000, payout := 95000, passiveDeferral := 5000, activeDeferral := 0,
    scheduledRelease := true, shownSeparately := true, trading := true, fairValue := 1000, riskDiscount := 20, carrying := 980,
    reclassIn := false, reclassOut := false, exceptional := .unknown, intentAbandoned := false, inHedge := true, hedgeEnded := true, reclassBack := true,
    netTradingIncome := 1000, allocation := 100, fundShownSeparately := true, dissolution := 80, purpose := .tradingLoss, tradingNetExpense := 100,
    annualLoss := 0, profitCarry := 0, lossCarry := 0, annualProfit := 0, fundBalance := 1000, fiveYearAverage := 1200,
    notesDisclosed := true, notesExplained := true }

def in_340e_full_with_a_holding_and_a_discount : Val := exVal
def case_340e_full_with_a_holding_and_a_discount : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-full-with-a-holding-and-a-discount" "Eine dauernd dem Geschäftsbetrieb dienende Beteiligung, eine Forderung mit Disagio, der Handelsbestand mit Risikoabschlag und eine Auflösung des Fonds sind richtig behandelt." (in_340e_full_with_a_holding_and_a_discount.findings340e) in_340e_full_with_a_holding_and_a_discount.atTime.tick?
def in_340e_other_asset_held_permanently : Val := ({ exVal with assetClass := .other, participation := false, securitiesOrReceivable := true } : Val)
def case_340e_other_asset_held_permanently : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-other-asset-held-permanently" "Ein Wertpapier ist dauernd dem Geschäftsbetrieb zu dienen bestimmt und nach Anlagevermögen bewertet." (in_340e_other_asset_held_permanently.findings340e) in_340e_other_asset_held_permanently.atTime.tick?
def in_340e_other_asset_not_permanent : Val := ({ exVal with assetClass := .other, securitiesOrReceivable := true, permanent := false, valuedAs := .current } : Val)
def case_340e_other_asset_not_permanent : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-other-asset-not-permanent" "Eine Forderung ist nicht dauernd bestimmt und nach Umlaufvermögen bewertet." (in_340e_other_asset_not_permanent.findings340e) in_340e_other_asset_not_permanent.atTime.tick?
def in_340e_other_asset_wrongly_valued_as_fixed : Val := ({ exVal with assetClass := .other, securitiesOrReceivable := true, permanent := false, valuedAs := .fixed } : Val)
def case_340e_other_asset_wrongly_valued_as_fixed : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-other-asset-wrongly-valued-as-fixed" "Ein nicht dauernd bestimmtes Wertpapier ist nach Anlagevermögen bewertet." (in_340e_other_asset_wrongly_valued_as_fixed.findings340e) in_340e_other_asset_wrongly_valued_as_fixed.atTime.tick?
def in_340e_fixed_asset_not_permanent_valued_as_fixed : Val := ({ exVal with permanent := false, valuedAs := .fixed } : Val)
def case_340e_fixed_asset_not_permanent_valued_as_fixed : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-fixed-asset-not-permanent-valued-as-fixed" "Eine nicht dauernd bestimmte Beteiligung ist dennoch nach Anlagevermögen bewertet." (in_340e_fixed_asset_not_permanent_valued_as_fixed.findings340e) in_340e_fixed_asset_not_permanent_valued_as_fixed.atTime.tick?
def in_340e_fixed_asset_not_permanent_valued_as_current : Val := ({ exVal with permanent := false, valuedAs := .current } : Val)
def case_340e_fixed_asset_not_permanent_valued_as_current : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-fixed-asset-not-permanent-valued-as-current" "Eine nicht dauernd bestimmte Beteiligung ist nach Umlaufvermögen bewertet." (in_340e_fixed_asset_not_permanent_valued_as_current.findings340e) in_340e_fixed_asset_not_permanent_valued_as_current.atTime.tick?
def in_340e_section_253_on_another_fixed_asset : Val := ({ exVal with participation := false } : Val)
def case_340e_section_253_on_another_fixed_asset : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-section-253-on-another-fixed-asset" "§ 253 Absatz 3 Satz 6 ist auf einen anderen Gegenstand des Anlagevermögens angewandt." (in_340e_section_253_on_another_fixed_asset.findings340e) in_340e_section_253_on_another_fixed_asset.atTime.tick?
def in_340e_section_253_not_applied : Val := ({ exVal with s253Applied := false } : Val)
def case_340e_section_253_not_applied : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-section-253-not-applied" "§ 253 Absatz 3 Satz 6 ist nicht angewandt." (in_340e_section_253_not_applied.findings340e) in_340e_section_253_not_applied.atTime.tick?
def in_340e_premium_active_deferral : Val := ({ exVal with payout := 105000, passiveDeferral := 0, activeDeferral := 5000 } : Val)
def case_340e_premium_active_deferral : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-premium-active-deferral" "Der Nennbetrag liegt unter dem Auszahlungsbetrag; der Unterschiedsbetrag von 5.000 ist aktiv abgegrenzt." (in_340e_premium_active_deferral.findings340e) in_340e_premium_active_deferral.atTime.tick?
def in_340e_premium_wrong_deferral : Val := ({ exVal with payout := 105000, passiveDeferral := 0, activeDeferral := 4000 } : Val)
def case_340e_premium_wrong_deferral : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-premium-wrong-deferral" "Der aktive Rechnungsabgrenzungsposten beträgt nur 4.000 statt 5.000." (in_340e_premium_wrong_deferral.findings340e) in_340e_premium_wrong_deferral.atTime.tick?
def in_340e_discount_not_released : Val := ({ exVal with scheduledRelease := false } : Val)
def case_340e_discount_not_released : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-discount-not-released" "Der passive Rechnungsabgrenzungsposten wird nicht planmäßig aufgelöst." (in_340e_discount_not_released.findings340e) in_340e_discount_not_released.atTime.tick?
def in_340e_discount_not_shown_separately : Val := ({ exVal with shownSeparately := false } : Val)
def case_340e_discount_not_shown_separately : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-discount-not-shown-separately" "Der Unterschiedsbetrag ist weder in der Bilanz noch im Anhang gesondert angegeben." (in_340e_discount_not_shown_separately.findings340e) in_340e_discount_not_shown_separately.atTime.tick?
def in_340e_difference_has_no_interest_character : Val := ({ exVal with interestLike := false } : Val)
def case_340e_difference_has_no_interest_character : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-difference-has-no-interest-character" "Der Unterschiedsbetrag hat keinen Zinscharakter." (in_340e_difference_has_no_interest_character.findings340e) in_340e_difference_has_no_interest_character.atTime.tick?
def in_340e_trading_without_risk_discount : Val := ({ exVal with riskDiscount := 0, carrying := 1000 } : Val)
def case_340e_trading_without_risk_discount : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-trading-without-risk-discount" "Der Handelsbestand ist ohne Risikoabschlag zum Zeitwert angesetzt." (in_340e_trading_without_risk_discount.findings340e) in_340e_trading_without_risk_discount.atTime.tick?
def in_340e_trading_carrying_wrong : Val := ({ exVal with carrying := 1000 } : Val)
def case_340e_trading_carrying_wrong : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-trading-carrying-wrong" "Der Wertansatz beträgt 1.000 trotz eines Risikoabschlags von 20." (in_340e_trading_carrying_wrong.findings340e) in_340e_trading_carrying_wrong.atTime.tick?
def in_340e_reclassification_into_trading : Val := ({ exVal with reclassIn := true } : Val)
def case_340e_reclassification_into_trading : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-reclassification-into-trading" "Ein Finanzinstrument ist in den Handelsbestand umgegliedert." (in_340e_reclassification_into_trading.findings340e) in_340e_reclassification_into_trading.atTime.tick?
def in_340e_reclassification_out_in_exceptional_circumstances : Val := ({ exVal with reclassOut := true, exceptional := .yes, intentAbandoned := true } : Val)
def case_340e_reclassification_out_in_exceptional_circumstances : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-reclassification-out-in-exceptional-circumstances" "Die Handelbarkeit ist schwerwiegend beeinträchtigt; die Handelsabsicht ist aufgegeben." (in_340e_reclassification_out_in_exceptional_circumstances.findings340e) in_340e_reclassification_out_in_exceptional_circumstances.atTime.tick?
def in_340e_reclassification_out_without_exceptional_circumstances : Val := ({ exVal with reclassOut := true, exceptional := .no, intentAbandoned := true } : Val)
def case_340e_reclassification_out_without_exceptional_circumstances : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-reclassification-out-without-exceptional-circumstances" "Es ist aus dem Handelsbestand umgegliedert, ohne dass außergewöhnliche Umstände vorliegen." (in_340e_reclassification_out_without_exceptional_circumstances.findings340e) in_340e_reclassification_out_without_exceptional_circumstances.atTime.tick?
def in_340e_reclassification_out_circumstances_unknown : Val := ({ exVal with reclassOut := true, exceptional := .unknown, intentAbandoned := true } : Val)
def case_340e_reclassification_out_circumstances_unknown : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-reclassification-out-circumstances-unknown" "Ob außergewöhnliche Umstände vorliegen, ist nicht festgestellt." (in_340e_reclassification_out_circumstances_unknown.findings340e) in_340e_reclassification_out_circumstances_unknown.atTime.tick?
def in_340e_hedge_ended_without_return : Val := ({ exVal with reclassBack := false } : Val)
def case_340e_hedge_ended_without_return : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-hedge-ended-without-return" "Die Bewertungseinheit ist beendet; das Instrument ist nicht in den Handelsbestand zurückgegliedert." (in_340e_hedge_ended_without_return.findings340e) in_340e_hedge_ended_without_return.atTime.tick?
def in_340e_allocation_below_ten_percent : Val := ({ exVal with allocation := 90 } : Val)
def case_340e_allocation_below_ten_percent : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-allocation-below-ten-percent" "Dem Fonds sind nur 90 bei Nettoerträgen von 1.000 zugeführt." (in_340e_allocation_below_ten_percent.findings340e) in_340e_allocation_below_ten_percent.atTime.tick?
def in_340e_allocation_not_shown_separately : Val := ({ exVal with fundShownSeparately := false } : Val)
def case_340e_allocation_not_shown_separately : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-allocation-not-shown-separately" "Die Zuführung ist nicht gesondert ausgewiesen." (in_340e_allocation_not_shown_separately.findings340e) in_340e_allocation_not_shown_separately.atTime.tick?
def in_340e_dissolution_exceeds_net_expenses : Val := ({ exVal with dissolution := 120 } : Val)
def case_340e_dissolution_exceeds_net_expenses : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-dissolution-exceeds-net-expenses" "Es sind 120 aufgelöst, die Nettoaufwendungen betragen 100." (in_340e_dissolution_exceeds_net_expenses.findings340e) in_340e_dissolution_exceeds_net_expenses.atTime.tick?
def in_340e_dissolution_for_an_annual_loss : Val := ({ exVal with purpose := .annualLoss, annualLoss := 300, profitCarry := 100, dissolution := 200 } : Val)
def case_340e_dissolution_for_an_annual_loss : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-dissolution-for-an-annual-loss" "Zum Ausgleich eines Jahresfehlbetrags von 300 bei einem Gewinnvortrag von 100 sind 200 aufgelöst." (in_340e_dissolution_for_an_annual_loss.findings340e) in_340e_dissolution_for_an_annual_loss.atTime.tick?
def in_340e_dissolution_beyond_the_annual_loss : Val := ({ exVal with purpose := .annualLoss, annualLoss := 300, profitCarry := 100, dissolution := 250 } : Val)
def case_340e_dissolution_beyond_the_annual_loss : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-dissolution-beyond-the-annual-loss" "Es sind 250 aufgelöst, der nicht gedeckte Fehlbetrag beträgt 200." (in_340e_dissolution_beyond_the_annual_loss.findings340e) in_340e_dissolution_beyond_the_annual_loss.atTime.tick?
def in_340e_dissolution_for_a_loss_carried_forward : Val := ({ exVal with purpose := .lossCarry, lossCarry := 300, annualProfit := 100, dissolution := 200 } : Val)
def case_340e_dissolution_for_a_loss_carried_forward : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-dissolution-for-a-loss-carried-forward" "Zum Ausgleich eines Verlustvortrags von 300 bei einem Jahresüberschuss von 100 sind 200 aufgelöst." (in_340e_dissolution_for_a_loss_carried_forward.findings340e) in_340e_dissolution_for_a_loss_carried_forward.atTime.tick?
def in_340e_dissolution_beyond_the_loss_carried_forward : Val := ({ exVal with purpose := .lossCarry, lossCarry := 300, annualProfit := 100, dissolution := 250 } : Val)
def case_340e_dissolution_beyond_the_loss_carried_forward : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-dissolution-beyond-the-loss-carried-forward" "Es sind 250 aufgelöst, der nicht gedeckte Verlustvortrag beträgt 200." (in_340e_dissolution_beyond_the_loss_carried_forward.findings340e) in_340e_dissolution_beyond_the_loss_carried_forward.atTime.tick?
def in_340e_dissolution_of_the_excess : Val := ({ exVal with purpose := .excess, dissolution := 400 } : Val)
def case_340e_dissolution_of_the_excess : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-dissolution-of-the-excess" "Der Posten von 1.000 übersteigt die Hälfte des Fünf-Jahres-Durchschnitts von 1.200; 400 sind aufgelöst, 600 verbleiben." (in_340e_dissolution_of_the_excess.findings340e) in_340e_dissolution_of_the_excess.atTime.tick?
def in_340e_dissolution_of_the_excess_too_large : Val := ({ exVal with purpose := .excess, dissolution := 401 } : Val)
def case_340e_dissolution_of_the_excess_too_large : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-dissolution-of-the-excess-too-large" "Es sind 401 aufgelöst; es verbleiben weniger als die Hälfte des Durchschnitts." (in_340e_dissolution_of_the_excess_too_large.findings340e) in_340e_dissolution_of_the_excess_too_large.atTime.tick?
def in_340e_dissolution_not_stated_in_the_notes : Val := ({ exVal with notesDisclosed := false } : Val)
def case_340e_dissolution_not_stated_in_the_notes : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-dissolution-not-stated-in-the-notes" "Die Auflösung ist im Anhang nicht angegeben." (in_340e_dissolution_not_stated_in_the_notes.findings340e) in_340e_dissolution_not_stated_in_the_notes.atTime.tick?
def in_340e_dissolution_not_explained : Val := ({ exVal with notesExplained := false } : Val)
def case_340e_dissolution_not_explained : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-dissolution-not-explained" "Die Auflösung ist im Anhang nicht erläutert." (in_340e_dissolution_not_explained.findings340e) in_340e_dissolution_not_explained.atTime.tick?
def in_340e_no_dissolution : Val := ({ exVal with dissolution := 0 } : Val)
def case_340e_no_dissolution : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-no-dissolution" "Der Sonderposten wird nicht aufgelöst." (in_340e_no_dissolution.findings340e) in_340e_no_dissolution.atTime.tick?
def in_340e_other_version : Val := ({ exVal with pinnedVersionApplies := .no } : Val)
def case_340e_other_version : PackageCase := mkCase "Geprüft ist die Bewertung nach § 340e; Beträge sind ganze Euro, die Zweckbestimmung der Vermögensgegenstände ist Eingabe." "340e-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_340e_other_version.findings340e) in_340e_other_version.atTime.tick?

/-! #### § 340f -/

def exReserve : Reserve :=
  { ctx with
    position := .receivable, treatedAsFixedAsset := false, tradingBook := false, necessary := .yes, reserves := 400, baseTotal := 10000,
    formerlyLower := true, kept := true, offsetApplied := true, oneItem := true, securitiesAreParagraph1 := true,
    reserveActivity := true, omittedOnlyReservesAndOffsets := true }

def in_340f_full : Reserve := exReserve
def case_340f_full : PackageCase := mkCase "Geprüft sind die Vorsorgereserven nach § 340f; Beträge sind ganze Euro, die Grenze von vier vom Hundert ist in Promille gerechnet." "340f-full" "Vorsorgereserven von genau vier vom Hundert werden für Forderungen gebildet, beibehalten, verrechnet und nicht angegeben." (in_340f_full.findings340f) in_340f_full.atTime.tick?
def in_340f_treated_as_fixed_asset : Reserve := ({ exReserve with treatedAsFixedAsset := true } : Reserve)
def case_340f_treated_as_fixed_asset : PackageCase := mkCase "Geprüft sind die Vorsorgereserven nach § 340f; Beträge sind ganze Euro, die Grenze von vier vom Hundert ist in Promille gerechnet." "340f-treated-as-fixed-asset" "Die Forderung wird wie Anlagevermögen behandelt." (in_340f_treated_as_fixed_asset.findings340f) in_340f_treated_as_fixed_asset.atTime.tick?
def in_340f_part_of_the_trading_book : Reserve := ({ exReserve with tradingBook := true } : Reserve)
def case_340f_part_of_the_trading_book : PackageCase := mkCase "Geprüft sind die Vorsorgereserven nach § 340f; Beträge sind ganze Euro, die Grenze von vier vom Hundert ist in Promille gerechnet." "340f-part-of-the-trading-book" "Das Wertpapier ist Teil des Handelsbestands." (in_340f_part_of_the_trading_book.findings340f) in_340f_part_of_the_trading_book.atTime.tick?
def in_340f_other_asset : Reserve := ({ exReserve with position := .other } : Reserve)
def case_340f_other_asset : PackageCase := mkCase "Geprüft sind die Vorsorgereserven nach § 340f; Beträge sind ganze Euro, die Grenze von vier vom Hundert ist in Promille gerechnet." "340f-other-asset" "Es handelt sich um einen anderen Vermögensgegenstand." (in_340f_other_asset.findings340f) in_340f_other_asset.atTime.tick?
def in_340f_equity_security : Reserve := ({ exReserve with position := .equity } : Reserve)
def case_340f_equity_security : PackageCase := mkCase "Geprüft sind die Vorsorgereserven nach § 340f; Beträge sind ganze Euro, die Grenze von vier vom Hundert ist in Promille gerechnet." "340f-equity-security" "Es handelt sich um eine Aktie." (in_340f_equity_security.findings340f) in_340f_equity_security.atTime.tick?
def in_340f_necessity_unknown : Reserve := ({ exReserve with necessary := .unknown } : Reserve)
def case_340f_necessity_unknown : PackageCase := mkCase "Geprüft sind die Vorsorgereserven nach § 340f; Beträge sind ganze Euro, die Grenze von vier vom Hundert ist in Promille gerechnet." "340f-necessity-unknown" "Ob der niedrigere Ansatz notwendig ist, ist nicht festgestellt." (in_340f_necessity_unknown.findings340f) in_340f_necessity_unknown.atTime.tick?
def in_340f_necessity_denied : Reserve := ({ exReserve with necessary := .no } : Reserve)
def case_340f_necessity_denied : PackageCase := mkCase "Geprüft sind die Vorsorgereserven nach § 340f; Beträge sind ganze Euro, die Grenze von vier vom Hundert ist in Promille gerechnet." "340f-necessity-denied" "Der niedrigere Ansatz ist nicht notwendig." (in_340f_necessity_denied.findings340f) in_340f_necessity_denied.atTime.tick?
def in_340f_reserves_above_four_percent : Reserve := ({ exReserve with reserves := 401 } : Reserve)
def case_340f_reserves_above_four_percent : PackageCase := mkCase "Geprüft sind die Vorsorgereserven nach § 340f; Beträge sind ganze Euro, die Grenze von vier vom Hundert ist in Promille gerechnet." "340f-reserves-above-four-percent" "Die Vorsorgereserven betragen 401 bei einem Gesamtbetrag von 10.000." (in_340f_reserves_above_four_percent.findings340f) in_340f_reserves_above_four_percent.atTime.tick?
def in_340f_no_asset_base : Reserve := ({ exReserve with baseTotal := 0, reserves := 0 } : Reserve)
def case_340f_no_asset_base : PackageCase := mkCase "Geprüft sind die Vorsorgereserven nach § 340f; Beträge sind ganze Euro, die Grenze von vier vom Hundert ist in Promille gerechnet." "340f-no-asset-base" "Es besteht kein Gesamtbetrag der Vermögensgegenstände." (in_340f_no_asset_base.findings340f) in_340f_no_asset_base.atTime.tick?
def in_340f_lower_value_given_up : Reserve := ({ exReserve with kept := false } : Reserve)
def case_340f_lower_value_given_up : PackageCase := mkCase "Geprüft sind die Vorsorgereserven nach § 340f; Beträge sind ganze Euro, die Grenze von vier vom Hundert ist in Promille gerechnet." "340f-lower-value-given-up" "Der niedrigere Wertansatz ist nicht beibehalten." (in_340f_lower_value_given_up.findings340f) in_340f_lower_value_given_up.atTime.tick?
def in_340f_no_former_reserve : Reserve := ({ exReserve with formerlyLower := false } : Reserve)
def case_340f_no_former_reserve : PackageCase := mkCase "Geprüft sind die Vorsorgereserven nach § 340f; Beträge sind ganze Euro, die Grenze von vier vom Hundert ist in Promille gerechnet." "340f-no-former-reserve" "Es besteht kein niedrigerer Wertansatz aus früherer Vorsorge." (in_340f_no_former_reserve.findings340f) in_340f_no_former_reserve.atTime.tick?
def in_340f_offset_not_made : Reserve := ({ exReserve with offsetApplied := false } : Reserve)
def case_340f_offset_not_made : PackageCase := mkCase "Geprüft sind die Vorsorgereserven nach § 340f; Beträge sind ganze Euro, die Grenze von vier vom Hundert ist in Promille gerechnet." "340f-offset-not-made" "Aufwendungen und Erträge sind nicht verrechnet." (in_340f_offset_not_made.findings340f) in_340f_offset_not_made.atTime.tick?
def in_340f_two_items : Reserve := ({ exReserve with oneItem := false } : Reserve)
def case_340f_two_items : PackageCase := mkCase "Geprüft sind die Vorsorgereserven nach § 340f; Beträge sind ganze Euro, die Grenze von vier vom Hundert ist in Promille gerechnet." "340f-two-items" "Das Ergebnis der Verrechnung ist nicht in einem Posten ausgewiesen." (in_340f_two_items.findings340f) in_340f_two_items.atTime.tick?
def in_340f_securities_beyond_paragraph_1 : Reserve := ({ exReserve with securitiesAreParagraph1 := false } : Reserve)
def case_340f_securities_beyond_paragraph_1 : PackageCase := mkCase "Geprüft sind die Vorsorgereserven nach § 340f; Beträge sind ganze Euro, die Grenze von vier vom Hundert ist in Promille gerechnet." "340f-securities-beyond-paragraph-1" "In die Verrechnung sind andere Wertpapiere als die des Absatzes 1 einbezogen." (in_340f_securities_beyond_paragraph_1.findings340f) in_340f_securities_beyond_paragraph_1.atTime.tick?
def in_340f_no_reserve_activity : Reserve := ({ exReserve with reserveActivity := false } : Reserve)
def case_340f_no_reserve_activity : PackageCase := mkCase "Geprüft sind die Vorsorgereserven nach § 340f; Beträge sind ganze Euro, die Grenze von vier vom Hundert ist in Promille gerechnet." "340f-no-reserve-activity" "Vorsorgereserven sind weder gebildet noch aufgelöst noch verrechnet." (in_340f_no_reserve_activity.findings340f) in_340f_no_reserve_activity.atTime.tick?
def in_340f_omission_goes_further : Reserve := ({ exReserve with omittedOnlyReservesAndOffsets := false } : Reserve)
def case_340f_omission_goes_further : PackageCase := mkCase "Geprüft sind die Vorsorgereserven nach § 340f; Beträge sind ganze Euro, die Grenze von vier vom Hundert ist in Promille gerechnet." "340f-omission-goes-further" "Es unterbleiben auch andere Angaben als die über Vorsorgereserven und Verrechnungen." (in_340f_omission_goes_further.findings340f) in_340f_omission_goes_further.atTime.tick?
def in_340f_other_version : Reserve := ({ exReserve with pinnedVersionApplies := .no } : Reserve)
def case_340f_other_version : PackageCase := mkCase "Geprüft sind die Vorsorgereserven nach § 340f; Beträge sind ganze Euro, die Grenze von vier vom Hundert ist in Promille gerechnet." "340f-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_340f_other_version.findings340f) in_340f_other_version.atTime.tick?

/-! #### § 340g -/

def exFund : FundItem :=
  { ctx with kind := .creditInstitute, formed := true, necessary := .yes, movement := true, shownSeparately := true }

def in_340g_full : FundItem := exFund
def case_340g_full : PackageCase := mkCase "Geprüft ist der Sonderposten für allgemeine Bankrisiken nach § 340g; die Notwendigkeit ist ein Beleg." "340g-full" "Ein Kreditinstitut bildet den Sonderposten, weil es notwendig ist, und weist die Zuführung gesondert aus." (in_340g_full.findings340g) in_340g_full.atTime.tick?
def in_340g_not_a_credit_institution : FundItem := ({ exFund with kind := .other } : FundItem)
def case_340g_not_a_credit_institution : PackageCase := mkCase "Geprüft ist der Sonderposten für allgemeine Bankrisiken nach § 340g; die Notwendigkeit ist ein Beleg." "340g-not-a-credit-institution" "Das Unternehmen ist kein Kreditinstitut." (in_340g_not_a_credit_institution.findings340g) in_340g_not_a_credit_institution.atTime.tick?
def in_340g_fund_not_formed : FundItem := ({ exFund with formed := false } : FundItem)
def case_340g_fund_not_formed : PackageCase := mkCase "Geprüft ist der Sonderposten für allgemeine Bankrisiken nach § 340g; die Notwendigkeit ist ein Beleg." "340g-fund-not-formed" "Der Sonderposten ist nicht gebildet." (in_340g_fund_not_formed.findings340g) in_340g_fund_not_formed.atTime.tick?
def in_340g_necessity_unknown : FundItem := ({ exFund with necessary := .unknown } : FundItem)
def case_340g_necessity_unknown : PackageCase := mkCase "Geprüft ist der Sonderposten für allgemeine Bankrisiken nach § 340g; die Notwendigkeit ist ein Beleg." "340g-necessity-unknown" "Die Notwendigkeit ist nicht festgestellt." (in_340g_necessity_unknown.findings340g) in_340g_necessity_unknown.atTime.tick?
def in_340g_necessity_denied : FundItem := ({ exFund with necessary := .no } : FundItem)
def case_340g_necessity_denied : PackageCase := mkCase "Geprüft ist der Sonderposten für allgemeine Bankrisiken nach § 340g; die Notwendigkeit ist ein Beleg." "340g-necessity-denied" "Die Bildung ist nach kaufmännischer Beurteilung nicht notwendig." (in_340g_necessity_denied.findings340g) in_340g_necessity_denied.atTime.tick?
def in_340g_not_shown_separately : FundItem := ({ exFund with shownSeparately := false } : FundItem)
def case_340g_not_shown_separately : PackageCase := mkCase "Geprüft ist der Sonderposten für allgemeine Bankrisiken nach § 340g; die Notwendigkeit ist ein Beleg." "340g-not-shown-separately" "Die Zuführung ist nicht gesondert ausgewiesen." (in_340g_not_shown_separately.findings340g) in_340g_not_shown_separately.atTime.tick?
def in_340g_no_movement : FundItem := ({ exFund with movement := false, shownSeparately := false } : FundItem)
def case_340g_no_movement : PackageCase := mkCase "Geprüft ist der Sonderposten für allgemeine Bankrisiken nach § 340g; die Notwendigkeit ist ein Beleg." "340g-no-movement" "Es gibt weder Zuführung noch Auflösung." (in_340g_no_movement.findings340g) in_340g_no_movement.atTime.tick?
def in_340g_other_version : FundItem := ({ exFund with pinnedVersionApplies := .no } : FundItem)
def case_340g_other_version : PackageCase := mkCase "Geprüft ist der Sonderposten für allgemeine Bankrisiken nach § 340g; die Notwendigkeit ist ein Beleg." "340g-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_340g_other_version.findings340g) in_340g_other_version.atTime.tick?

/-! #### § 340h -/

def exCurrency : Currency :=
  { ctx with translationIncome := 500, coveredIncome := 300, covered := .yes, recognised := 300 }

def in_340h_full : Currency := exCurrency
def case_340h_full : PackageCase := mkCase "Geprüft ist die Währungsumrechnung nach § 340h; Beträge sind ganze Euro, die besondere Deckung ist ein Beleg." "340h-full" "Von 500 Währungserträgen sind 300 besonders gedeckt und in voller Höhe berücksichtigt." (in_340h_full.findings340h) in_340h_full.atTime.tick?
def in_340h_not_covered : Currency := ({ exCurrency with covered := .no } : Currency)
def case_340h_not_covered : PackageCase := mkCase "Geprüft ist die Währungsumrechnung nach § 340h; Beträge sind ganze Euro, die besondere Deckung ist ein Beleg." "340h-not-covered" "Die Währungserträge sind nicht besonders gedeckt." (in_340h_not_covered.findings340h) in_340h_not_covered.atTime.tick?
def in_340h_cover_unknown : Currency := ({ exCurrency with covered := .unknown } : Currency)
def case_340h_cover_unknown : PackageCase := mkCase "Geprüft ist die Währungsumrechnung nach § 340h; Beträge sind ganze Euro, die besondere Deckung ist ein Beleg." "340h-cover-unknown" "Ob eine besondere Deckung besteht, ist nicht festgestellt." (in_340h_cover_unknown.findings340h) in_340h_cover_unknown.atTime.tick?
def in_340h_recognised_too_little : Currency := ({ exCurrency with recognised := 200 } : Currency)
def case_340h_recognised_too_little : PackageCase := mkCase "Geprüft ist die Währungsumrechnung nach § 340h; Beträge sind ganze Euro, die besondere Deckung ist ein Beleg." "340h-recognised-too-little" "Es sind nur 200 der gedeckten 300 berücksichtigt." (in_340h_recognised_too_little.findings340h) in_340h_recognised_too_little.atTime.tick?
def in_340h_no_covered_income : Currency := ({ exCurrency with coveredIncome := 0, recognised := 0 } : Currency)
def case_340h_no_covered_income : PackageCase := mkCase "Geprüft ist die Währungsumrechnung nach § 340h; Beträge sind ganze Euro, die besondere Deckung ist ein Beleg." "340h-no-covered-income" "Es ist kein gedeckter Ertrag entstanden." (in_340h_no_covered_income.findings340h) in_340h_no_covered_income.atTime.tick?
def in_340h_covered_exceeds_income : Currency := ({ exCurrency with coveredIncome := 600, recognised := 600 } : Currency)
def case_340h_covered_exceeds_income : PackageCase := mkCase "Geprüft ist die Währungsumrechnung nach § 340h; Beträge sind ganze Euro, die besondere Deckung ist ein Beleg." "340h-covered-exceeds-income" "Der als gedeckt angesetzte Ertrag übersteigt den Gesamtertrag." (in_340h_covered_exceeds_income.findings340h) in_340h_covered_exceeds_income.atTime.tick?
def in_340h_other_version : Currency := ({ exCurrency with pinnedVersionApplies := .no } : Currency)
def case_340h_other_version : PackageCase := mkCase "Geprüft ist die Währungsumrechnung nach § 340h; Beträge sind ganze Euro, die besondere Deckung ist ein Beleg." "340h-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_340h_other_version.findings340h) in_340h_other_version.atTime.tick?

/-! #### § 340i -/

/-- Kleines Kreditinstitut, das Mutterunternehmen ist; die Größe ändert die Pflicht nicht. -/
def exGroup : Group :=
  { ctx with
    kind := .creditInstitute, size := .small, isParent := true, groupAccounts := true, groupReport := true, extraRequirements := true, extraObserved := true,
    subsectionApplied := true, peculiarity := false, domesticRulesApplied := true, excludedApplied := false, ifrsGroup := true, onlyCoreProvisions := true,
    s340jApplied := false, refersTo314Nr6c := true, replacementApplied := true, rechKredVApplied := false,
    soleHoldingPurpose := true, subsidiaries := 4, bankSubsidiaries := 4, noSizeRelief := true, employees := 800,
    groupStatementIncluded := true, groupStatementRulesApplied := true, groupStatementOwnSection := true, groupStatementCrossReference := true,
    governanceRequired := true, governanceItem6 := true }

def in_340i_small_institution_still_prepares_group_accounts : Group := exGroup
def case_340i_small_institution_still_prepares_group_accounts : PackageCase := mkCase "Geprüft sind Pflicht und Inhalt des Konzernabschlusses nach § 340i; die Größe ist ohne Bedeutung, Mengen sind Eingaben." "340i-small-institution-still-prepares-group-accounts" "Ein kleines Kreditinstitut als Mutterunternehmen stellt Konzernabschluss und Konzernlagebericht auf; die Größe ist ohne Bedeutung." (in_340i_small_institution_still_prepares_group_accounts.findings340i) in_340i_small_institution_still_prepares_group_accounts.atTime.tick?
def in_340i_no_group_accounts : Group := ({ exGroup with groupAccounts := false } : Group)
def case_340i_no_group_accounts : PackageCase := mkCase "Geprüft sind Pflicht und Inhalt des Konzernabschlusses nach § 340i; die Größe ist ohne Bedeutung, Mengen sind Eingaben." "340i-no-group-accounts" "Der Konzernabschluss ist nicht aufgestellt." (in_340i_no_group_accounts.findings340i) in_340i_no_group_accounts.atTime.tick?
def in_340i_no_group_report : Group := ({ exGroup with groupReport := false } : Group)
def case_340i_no_group_report : PackageCase := mkCase "Geprüft sind Pflicht und Inhalt des Konzernabschlusses nach § 340i; die Größe ist ohne Bedeutung, Mengen sind Eingaben." "340i-no-group-report" "Der Konzernlagebericht ist nicht aufgestellt." (in_340i_no_group_report.findings340i) in_340i_no_group_report.atTime.tick?
def in_340i_not_a_parent : Group := ({ exGroup with isParent := false } : Group)
def case_340i_not_a_parent : PackageCase := mkCase "Geprüft sind Pflicht und Inhalt des Konzernabschlusses nach § 340i; die Größe ist ohne Bedeutung, Mengen sind Eingaben." "340i-not-a-parent" "Das Kreditinstitut ist kein Mutterunternehmen." (in_340i_not_a_parent.findings340i) in_340i_not_a_parent.atTime.tick?
def in_340i_legal_form_requirements_ignored : Group := ({ exGroup with extraObserved := false } : Group)
def case_340i_legal_form_requirements_ignored : PackageCase := mkCase "Geprüft sind Pflicht und Inhalt des Konzernabschlusses nach § 340i; die Größe ist ohne Bedeutung, Mengen sind Eingaben." "340i-legal-form-requirements-ignored" "Die zusätzlichen Anforderungen der Rechtsform sind nicht beachtet." (in_340i_legal_form_requirements_ignored.findings340i) in_340i_legal_form_requirements_ignored.atTime.tick?
def in_340i_sections_by_peculiarity_not_applied : Group := ({ exGroup with subsectionApplied := false, peculiarity := true } : Group)
def case_340i_sections_by_peculiarity_not_applied : PackageCase := mkCase "Geprüft sind Pflicht und Inhalt des Konzernabschlusses nach § 340i; die Größe ist ohne Bedeutung, Mengen sind Eingaben." "340i-sections-by-peculiarity-not-applied" "Die §§ 340a bis 340g sind nicht angewandt, weil die Eigenart des Konzernabschlusses dies bedingt." (in_340i_sections_by_peculiarity_not_applied.findings340i) in_340i_sections_by_peculiarity_not_applied.atTime.tick?
def in_340i_sections_neither_applied_nor_excused : Group := ({ exGroup with subsectionApplied := false, peculiarity := false } : Group)
def case_340i_sections_neither_applied_nor_excused : PackageCase := mkCase "Geprüft sind Pflicht und Inhalt des Konzernabschlusses nach § 340i; die Größe ist ohne Bedeutung, Mengen sind Eingaben." "340i-sections-neither-applied-nor-excused" "Die §§ 340a bis 340g sind weder angewandt noch durch die Eigenart entschuldigt." (in_340i_sections_neither_applied_nor_excused.findings340i) in_340i_sections_neither_applied_nor_excused.atTime.tick?
def in_340i_domestic_rules_missing : Group := ({ exGroup with domesticRulesApplied := false } : Group)
def case_340i_domestic_rules_missing : PackageCase := mkCase "Geprüft sind Pflicht und Inhalt des Konzernabschlusses nach § 340i; die Größe ist ohne Bedeutung, Mengen sind Eingaben." "340i-domestic-rules-missing" "Die Vorschriften der inländischen einbezogenen Unternehmen sind nicht angewandt." (in_340i_domestic_rules_missing.findings340i) in_340i_domestic_rules_missing.atTime.tick?
def in_340i_excluded_provision_applied : Group := ({ exGroup with excludedApplied := true } : Group)
def case_340i_excluded_provision_applied : PackageCase := mkCase "Geprüft sind Pflicht und Inhalt des Konzernabschlusses nach § 340i; die Größe ist ohne Bedeutung, Mengen sind Eingaben." "340i-excluded-provision-applied" "Eine der in Satz 2 aufgezählten Vorschriften ist angewandt." (in_340i_excluded_provision_applied.findings340i) in_340i_excluded_provision_applied.atTime.tick?
def in_340i_ifrs_group_with_340j : Group := ({ exGroup with s340jApplied := true } : Group)
def case_340i_ifrs_group_with_340j : PackageCase := mkCase "Geprüft sind Pflicht und Inhalt des Konzernabschlusses nach § 340i; die Größe ist ohne Bedeutung, Mengen sind Eingaben." "340i-ifrs-group-with-340j" "Beim Konzernabschluss nach internationalen Standards ist § 340j angewandt." (in_340i_ifrs_group_with_340j.findings340i) in_340i_ifrs_group_with_340j.atTime.tick?
def in_340i_ifrs_group_with_further_provisions : Group := ({ exGroup with onlyCoreProvisions := false } : Group)
def case_340i_ifrs_group_with_further_provisions : PackageCase := mkCase "Geprüft sind Pflicht und Inhalt des Konzernabschlusses nach § 340i; die Größe ist ohne Bedeutung, Mengen sind Eingaben." "340i-ifrs-group-with-further-provisions" "Es sind weitere Vorschriften des Absatzes 1 angewandt." (in_340i_ifrs_group_with_further_provisions.findings340i) in_340i_ifrs_group_with_further_provisions.atTime.tick?
def in_340i_not_an_ifrs_group : Group := ({ exGroup with ifrsGroup := false } : Group)
def case_340i_not_an_ifrs_group : PackageCase := mkCase "Geprüft sind Pflicht und Inhalt des Konzernabschlusses nach § 340i; die Größe ist ohne Bedeutung, Mengen sind Eingaben." "340i-not-an-ifrs-group" "Es liegt kein Fall des § 315e Absatz 1 vor." (in_340i_not_an_ifrs_group.findings340i) in_340i_not_an_ifrs_group.atTime.tick?
def in_340i_replacement_rule_not_applied : Group := ({ exGroup with replacementApplied := false } : Group)
def case_340i_replacement_rule_not_applied : PackageCase := mkCase "Geprüft sind Pflicht und Inhalt des Konzernabschlusses nach § 340i; die Größe ist ohne Bedeutung, Mengen sind Eingaben." "340i-replacement-rule-not-applied" "Statt § 314 Absatz 1 Nummer 6 Buchstabe c sind § 34 Absatz 2 Nummer 2 und § 37 RechKredV nicht angewandt." (in_340i_replacement_rule_not_applied.findings340i) in_340i_replacement_rule_not_applied.atTime.tick?
def in_340i_no_reference_to_314_nr_6c : Group := ({ exGroup with refersTo314Nr6c := false } : Group)
def case_340i_no_reference_to_314_nr_6c : PackageCase := mkCase "Geprüft sind Pflicht und Inhalt des Konzernabschlusses nach § 340i; die Größe ist ohne Bedeutung, Mengen sind Eingaben." "340i-no-reference-to-314-nr-6c" "§ 315e Absatz 1 verweist nicht auf § 314 Absatz 1 Nummer 6 Buchstabe c." (in_340i_no_reference_to_314_nr_6c.findings340i) in_340i_no_reference_to_314_nr_6c.atTime.tick?
def in_340i_ordinance_applied_in_ifrs_group : Group := ({ exGroup with rechKredVApplied := true } : Group)
def case_340i_ordinance_applied_in_ifrs_group : PackageCase := mkCase "Geprüft sind Pflicht und Inhalt des Konzernabschlusses nach § 340i; die Größe ist ohne Bedeutung, Mengen sind Eingaben." "340i-ordinance-applied-in-ifrs-group" "Die Rechnungslegungsverordnung ist im Übrigen angewandt." (in_340i_ordinance_applied_in_ifrs_group.findings340i) in_340i_ordinance_applied_in_ifrs_group.atTime.tick?
def in_340i_holding_company_with_only_banks : Group := ({ exGroup with subsidiaries := 3, bankSubsidiaries := 3 } : Group)
def case_340i_holding_company_with_only_banks : PackageCase := mkCase "Geprüft sind Pflicht und Inhalt des Konzernabschlusses nach § 340i; die Größe ist ohne Bedeutung, Mengen sind Eingaben." "340i-holding-company-with-only-banks" "Ein Mutterunternehmen mit dem einzigen Zweck der Beteiligungsverwaltung hat drei Tochterunternehmen, alle Kreditinstitute." (in_340i_holding_company_with_only_banks.findings340i) in_340i_holding_company_with_only_banks.atTime.tick?
def in_340i_holding_company_half_banks : Group := ({ exGroup with subsidiaries := 4, bankSubsidiaries := 2 } : Group)
def case_340i_holding_company_half_banks : PackageCase := mkCase "Geprüft sind Pflicht und Inhalt des Konzernabschlusses nach § 340i; die Größe ist ohne Bedeutung, Mengen sind Eingaben." "340i-holding-company-half-banks" "Von vier Tochterunternehmen sind zwei Kreditinstitute; das ist nicht überwiegend." (in_340i_holding_company_half_banks.findings340i) in_340i_holding_company_half_banks.atTime.tick?
def in_340i_holding_company_mostly_banks : Group := ({ exGroup with subsidiaries := 4, bankSubsidiaries := 3 } : Group)
def case_340i_holding_company_mostly_banks : PackageCase := mkCase "Geprüft sind Pflicht und Inhalt des Konzernabschlusses nach § 340i; die Größe ist ohne Bedeutung, Mengen sind Eingaben." "340i-holding-company-mostly-banks" "Von vier Tochterunternehmen sind drei Kreditinstitute." (in_340i_holding_company_mostly_banks.findings340i) in_340i_holding_company_mostly_banks.atTime.tick?
def in_340i_holding_company_with_other_purposes : Group := ({ exGroup with soleHoldingPurpose := false } : Group)
def case_340i_holding_company_with_other_purposes : PackageCase := mkCase "Geprüft sind Pflicht und Inhalt des Konzernabschlusses nach § 340i; die Größe ist ohne Bedeutung, Mengen sind Eingaben." "340i-holding-company-with-other-purposes" "Das Mutterunternehmen verfolgt auch andere Zwecke." (in_340i_holding_company_with_other_purposes.findings340i) in_340i_holding_company_with_other_purposes.atTime.tick?
def in_340i_exactly_500_employees : Group := ({ exGroup with employees := 500 } : Group)
def case_340i_exactly_500_employees : PackageCase := mkCase "Geprüft sind Pflicht und Inhalt des Konzernabschlusses nach § 340i; die Größe ist ohne Bedeutung, Mengen sind Eingaben." "340i-exactly-500-employees" "Bei den einzubeziehenden Unternehmen sind genau 500 Arbeitnehmer beschäftigt." (in_340i_exactly_500_employees.findings340i) in_340i_exactly_500_employees.atTime.tick?
def in_340i_size_relief_available : Group := ({ exGroup with noSizeRelief := false } : Group)
def case_340i_size_relief_available : PackageCase := mkCase "Geprüft sind Pflicht und Inhalt des Konzernabschlusses nach § 340i; die Größe ist ohne Bedeutung, Mengen sind Eingaben." "340i-size-relief-available" "Die einzubeziehenden Unternehmen erfüllen die Voraussetzungen der größenabhängigen Befreiung." (in_340i_size_relief_available.findings340i) in_340i_size_relief_available.atTime.tick?
def in_340i_group_statement_missing : Group := ({ exGroup with groupStatementIncluded := false } : Group)
def case_340i_group_statement_missing : PackageCase := mkCase "Geprüft sind Pflicht und Inhalt des Konzernabschlusses nach § 340i; die Größe ist ohne Bedeutung, Mengen sind Eingaben." "340i-group-statement-missing" "Der Konzernlagebericht enthält keine nichtfinanzielle Konzernerklärung." (in_340i_group_statement_missing.findings340i) in_340i_group_statement_missing.atTime.tick?
def in_340i_group_statement_rules_not_applied : Group := ({ exGroup with groupStatementRulesApplied := false } : Group)
def case_340i_group_statement_rules_not_applied : PackageCase := mkCase "Geprüft sind Pflicht und Inhalt des Konzernabschlusses nach § 340i; die Größe ist ohne Bedeutung, Mengen sind Eingaben." "340i-group-statement-rules-not-applied" "Die genannten Vorschriften sind auf die Konzernerklärung nicht angewandt." (in_340i_group_statement_rules_not_applied.findings340i) in_340i_group_statement_rules_not_applied.atTime.tick?
def in_340i_no_own_section_for_the_statement : Group := ({ exGroup with groupStatementOwnSection := false } : Group)
def case_340i_no_own_section_for_the_statement : PackageCase := mkCase "Geprüft sind Pflicht und Inhalt des Konzernabschlusses nach § 340i; die Größe ist ohne Bedeutung, Mengen sind Eingaben." "340i-no-own-section-for-the-statement" "Die Konzernerklärung bildet keinen besonderen Abschnitt." (in_340i_no_own_section_for_the_statement.findings340i) in_340i_no_own_section_for_the_statement.atTime.tick?
def in_340i_group_governance_item_missing : Group := ({ exGroup with governanceItem6 := false } : Group)
def case_340i_group_governance_item_missing : PackageCase := mkCase "Geprüft sind Pflicht und Inhalt des Konzernabschlusses nach § 340i; die Größe ist ohne Bedeutung, Mengen sind Eingaben." "340i-group-governance-item-missing" "Die Angaben nach § 289f Absatz 2 Nummer 6 fehlen." (in_340i_group_governance_item_missing.findings340i) in_340i_group_governance_item_missing.atTime.tick?
def in_340i_other_version : Group := ({ exGroup with pinnedVersionApplies := .no } : Group)
def case_340i_other_version : PackageCase := mkCase "Geprüft sind Pflicht und Inhalt des Konzernabschlusses nach § 340i; die Größe ist ohne Bedeutung, Mengen sind Eingaben." "340i-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_340i_other_version.findings340i) in_340i_other_version.atTime.tick?

/-! #### § 340j -/

def exSupport : Support :=
  { ctx with
    parentIsCreditInstitute := true, subsidiaryIsCreditInstitute := true, excludedBySection296 := true, dueToSupportAction := .yes,
    statementsAttached := true, notesStated := true }

def in_340j_full : Support := exSupport
def case_340j_full : PackageCase := mkCase "Geprüft ist die Beifügung des Jahresabschlusses eines nicht einbezogenen Kreditinstituts nach § 340j." "340j-full" "Ein Kreditinstitut verzichtet auf die Einbeziehung eines gestützten Tochter-Kreditinstituts, fügt dessen Jahresabschluss bei und beschreibt die Stützungsaktion." (in_340j_full.findings340j) in_340j_full.atTime.tick?
def in_340j_parent_not_a_credit_institution : Support := ({ exSupport with parentIsCreditInstitute := false } : Support)
def case_340j_parent_not_a_credit_institution : PackageCase := mkCase "Geprüft ist die Beifügung des Jahresabschlusses eines nicht einbezogenen Kreditinstituts nach § 340j." "340j-parent-not-a-credit-institution" "Das Mutterunternehmen ist kein Kreditinstitut." (in_340j_parent_not_a_credit_institution.findings340j) in_340j_parent_not_a_credit_institution.atTime.tick?
def in_340j_subsidiary_not_a_credit_institution : Support := ({ exSupport with subsidiaryIsCreditInstitute := false } : Support)
def case_340j_subsidiary_not_a_credit_institution : PackageCase := mkCase "Geprüft ist die Beifügung des Jahresabschlusses eines nicht einbezogenen Kreditinstituts nach § 340j." "340j-subsidiary-not-a-credit-institution" "Das Tochterunternehmen ist kein Kreditinstitut." (in_340j_subsidiary_not_a_credit_institution.findings340j) in_340j_subsidiary_not_a_credit_institution.atTime.tick?
def in_340j_subsidiary_included : Support := ({ exSupport with excludedBySection296 := false } : Support)
def case_340j_subsidiary_included : PackageCase := mkCase "Geprüft ist die Beifügung des Jahresabschlusses eines nicht einbezogenen Kreditinstituts nach § 340j." "340j-subsidiary-included" "Das Tochterunternehmen ist in den Konzernabschluss einbezogen." (in_340j_subsidiary_included.findings340j) in_340j_subsidiary_included.atTime.tick?
def in_340j_support_action_unknown : Support := ({ exSupport with dueToSupportAction := .unknown } : Support)
def case_340j_support_action_unknown : PackageCase := mkCase "Geprüft ist die Beifügung des Jahresabschlusses eines nicht einbezogenen Kreditinstituts nach § 340j." "340j-support-action-unknown" "Ob der Besitz auf eine Stützungsaktion zurückgeht, ist nicht festgestellt." (in_340j_support_action_unknown.findings340j) in_340j_support_action_unknown.atTime.tick?
def in_340j_no_support_action : Support := ({ exSupport with dueToSupportAction := .no } : Support)
def case_340j_no_support_action : PackageCase := mkCase "Geprüft ist die Beifügung des Jahresabschlusses eines nicht einbezogenen Kreditinstituts nach § 340j." "340j-no-support-action" "Der Besitz geht nicht auf eine Stützungsaktion zurück." (in_340j_no_support_action.findings340j) in_340j_no_support_action.atTime.tick?
def in_340j_statements_not_attached : Support := ({ exSupport with statementsAttached := false } : Support)
def case_340j_statements_not_attached : PackageCase := mkCase "Geprüft ist die Beifügung des Jahresabschlusses eines nicht einbezogenen Kreditinstituts nach § 340j." "340j-statements-not-attached" "Der Jahresabschluss des Tochterunternehmens ist nicht beigefügt." (in_340j_statements_not_attached.findings340j) in_340j_statements_not_attached.atTime.tick?
def in_340j_notes_missing : Support := ({ exSupport with notesStated := false } : Support)
def case_340j_notes_missing : PackageCase := mkCase "Geprüft ist die Beifügung des Jahresabschlusses eines nicht einbezogenen Kreditinstituts nach § 340j." "340j-notes-missing" "Der Konzernanhang beschreibt die Stützungsaktion nicht." (in_340j_notes_missing.findings340j) in_340j_notes_missing.atTime.tick?
def in_340j_other_version : Support := ({ exSupport with pinnedVersionApplies := .no } : Support)
def case_340j_other_version : PackageCase := mkCase "Geprüft ist die Beifügung des Jahresabschlusses eines nicht einbezogenen Kreditinstituts nach § 340j." "340j-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (in_340j_other_version.findings340j) in_340j_other_version.atTime.tick?

def cases : List PackageCase := [
  case_340_credit_institution,
  case_340_credit_institution_exempt,
  case_340_exemption_unknown,
  case_340_third_country_branch,
  case_340_third_country_branch_not_deemed,
  case_340_eu_branch_banking_business,
  case_340_eu_branch_other_business,
  case_340_eu_branch_business_unknown,
  case_340_public_law_other_banking_business,
  case_340_public_law_own_business_only,
  case_340_housing_company_with_savings,
  case_340_financial_services_institution,
  case_340_financial_services_exempt,
  case_340_trading_credit_institution,
  case_340_trading_crr_institution,
  case_340_crr_status_unknown,
  case_340_credit_institution_not_trading,
  case_340_securities_institution,
  case_340_securities_institution_exempt,
  case_340_securities_institution_not_trading,
  case_340_payment_institution,
  case_340_other_undertaking,
  case_340_additional_requirements_ignored,
  case_340_no_additional_requirements,
  case_340_other_version,
  case_340a_full,
  case_340a_large_rules_not_applied,
  case_340a_management_report_not_large,
  case_340a_not_a_credit_institution,
  case_340a_exactly_500_employees,
  case_340a_501_employees,
  case_340a_statement_missing,
  case_340a_small_bank_without_statement,
  case_340a_reference_without_own_section,
  case_340a_statement_rules_not_applied,
  case_340a_governance_item_missing,
  case_340a_not_a_cooperative,
  case_340a_cooperative_rule_not_applied,
  case_340a_excluded_provision_applied,
  case_340a_forms_not_used,
  case_340a_section_246_2_applied,
  case_340a_no_deviating_rules,
  case_340a_number_31_applied,
  case_340a_extraordinary_inside_ordinary_activities,
  case_340a_extraordinary_unexplained_but_immaterial,
  case_340a_extraordinary_unexplained,
  case_340a_immateriality_unknown,
  case_340a_mandate_missing,
  case_340a_no_mandates,
  case_340a_holding_above_five_percent_missing,
  case_340a_holding_exactly_five_percent,
  case_340a_holding_in_a_small_company,
  case_340a_other_version,
  case_340b_genuine_repurchase_agreement,
  case_340b_non_genuine_repurchase_agreement,
  case_340b_giver_removes_the_assets,
  case_340b_liability_too_low,
  case_340b_same_return_amount,
  case_340b_giver_does_not_spread,
  case_340b_book_value_missing,
  case_340b_taker_shows_the_assets,
  case_340b_taker_receivable_wrong,
  case_340b_taker_does_not_spread,
  case_340b_below_line_amount_wrong,
  case_340b_assets_stay_with_the_giver,
  case_340b_currency_forward,
  case_340b_currency_forward_treated_as_repo,
  case_340b_own_short_bond,
  case_340b_counterparty_not_a_bank_customer,
  case_340b_no_retransfer_agreed,
  case_340b_no_payment,
  case_340b_other_version,
  case_340c_full,
  case_340c_excluded_by_340_4,
  case_340c_gross_presentation,
  case_340c_net_shown_wrongly,
  case_340c_provisions_left_out,
  case_340c_provisions_net_wrong,
  case_340c_not_a_holding,
  case_340c_not_offset,
  case_340c_offset_balance_wrong,
  case_340c_dealings_not_included,
  case_340c_reserves_not_attributed,
  case_340c_reserves_amount_differs,
  case_340c_other_version,
  case_340d_full,
  case_340d_only_receivables,
  case_340d_only_liabilities,
  case_340d_original_term_used,
  case_340d_elapsed_term_used,
  case_340d_already_matured,
  case_340d_other_version,
  case_340e_full_with_a_holding_and_a_discount,
  case_340e_other_asset_held_permanently,
  case_340e_other_asset_not_permanent,
  case_340e_other_asset_wrongly_valued_as_fixed,
  case_340e_fixed_asset_not_permanent_valued_as_fixed,
  case_340e_fixed_asset_not_permanent_valued_as_current,
  case_340e_section_253_on_another_fixed_asset,
  case_340e_section_253_not_applied,
  case_340e_premium_active_deferral,
  case_340e_premium_wrong_deferral,
  case_340e_discount_not_released,
  case_340e_discount_not_shown_separately,
  case_340e_difference_has_no_interest_character,
  case_340e_trading_without_risk_discount,
  case_340e_trading_carrying_wrong,
  case_340e_reclassification_into_trading,
  case_340e_reclassification_out_in_exceptional_circumstances,
  case_340e_reclassification_out_without_exceptional_circumstances,
  case_340e_reclassification_out_circumstances_unknown,
  case_340e_hedge_ended_without_return,
  case_340e_allocation_below_ten_percent,
  case_340e_allocation_not_shown_separately,
  case_340e_dissolution_exceeds_net_expenses,
  case_340e_dissolution_for_an_annual_loss,
  case_340e_dissolution_beyond_the_annual_loss,
  case_340e_dissolution_for_a_loss_carried_forward,
  case_340e_dissolution_beyond_the_loss_carried_forward,
  case_340e_dissolution_of_the_excess,
  case_340e_dissolution_of_the_excess_too_large,
  case_340e_dissolution_not_stated_in_the_notes,
  case_340e_dissolution_not_explained,
  case_340e_no_dissolution,
  case_340e_other_version,
  case_340f_full,
  case_340f_treated_as_fixed_asset,
  case_340f_part_of_the_trading_book,
  case_340f_other_asset,
  case_340f_equity_security,
  case_340f_necessity_unknown,
  case_340f_necessity_denied,
  case_340f_reserves_above_four_percent,
  case_340f_no_asset_base,
  case_340f_lower_value_given_up,
  case_340f_no_former_reserve,
  case_340f_offset_not_made,
  case_340f_two_items,
  case_340f_securities_beyond_paragraph_1,
  case_340f_no_reserve_activity,
  case_340f_omission_goes_further,
  case_340f_other_version,
  case_340g_full,
  case_340g_not_a_credit_institution,
  case_340g_fund_not_formed,
  case_340g_necessity_unknown,
  case_340g_necessity_denied,
  case_340g_not_shown_separately,
  case_340g_no_movement,
  case_340g_other_version,
  case_340h_full,
  case_340h_not_covered,
  case_340h_cover_unknown,
  case_340h_recognised_too_little,
  case_340h_no_covered_income,
  case_340h_covered_exceeds_income,
  case_340h_other_version,
  case_340i_small_institution_still_prepares_group_accounts,
  case_340i_no_group_accounts,
  case_340i_no_group_report,
  case_340i_not_a_parent,
  case_340i_legal_form_requirements_ignored,
  case_340i_sections_by_peculiarity_not_applied,
  case_340i_sections_neither_applied_nor_excused,
  case_340i_domestic_rules_missing,
  case_340i_excluded_provision_applied,
  case_340i_ifrs_group_with_340j,
  case_340i_ifrs_group_with_further_provisions,
  case_340i_not_an_ifrs_group,
  case_340i_replacement_rule_not_applied,
  case_340i_no_reference_to_314_nr_6c,
  case_340i_ordinance_applied_in_ifrs_group,
  case_340i_holding_company_with_only_banks,
  case_340i_holding_company_half_banks,
  case_340i_holding_company_mostly_banks,
  case_340i_holding_company_with_other_purposes,
  case_340i_exactly_500_employees,
  case_340i_size_relief_available,
  case_340i_group_statement_missing,
  case_340i_group_statement_rules_not_applied,
  case_340i_no_own_section_for_the_statement,
  case_340i_group_governance_item_missing,
  case_340i_other_version,
  case_340j_full,
  case_340j_parent_not_a_credit_institution,
  case_340j_subsidiary_not_a_credit_institution,
  case_340j_subsidiary_included,
  case_340j_support_action_unknown,
  case_340j_no_support_action,
  case_340j_statements_not_attached,
  case_340j_notes_missing,
  case_340j_other_version]

/-! #### Nachweise -/

theorem the_subsection_applies_to_credit_institutions_financial_services_securities_and_payment_institutions_with_their_exceptions :
    (in_340_credit_institution.rule_340_1_1.established &&
    in_340_credit_institution.rule_340_1_3.established &&
    in_340_credit_institution.rule_340_1_2.established false &&
    in_340_credit_institution.rule_340_2_1.established false &&
    in_340_credit_institution.rule_340_3_1.established false &&
    in_340_credit_institution.rule_340_4_1.established false &&
    in_340_credit_institution.rule_340_4_2.established false &&
    in_340_credit_institution.rule_340_4a_1.established false &&
    in_340_credit_institution.rule_340_5_1.established false &&
    in_340_credit_institution_exempt.rule_340_1_1.established false &&
    !(in_340_exemption_unknown.rule_340_1_1.established) &&
    in_340_third_country_branch.rule_340_1_1.established &&
    in_340_third_country_branch.rule_340_4_1.established &&
    in_340_third_country_branch.rule_340_1_3.established &&
    in_340_third_country_branch.rule_340_4_3.established &&
    in_340_third_country_branch.rule_340_4_2.established false &&
    in_340_third_country_branch_not_deemed.rule_340_1_1.established false &&
    in_340_third_country_branch_not_deemed.rule_340_4_1.established false &&
    in_340_eu_branch_banking_business.rule_340_1_2.established &&
    in_340_eu_branch_banking_business.rule_340_1_1.established false &&
    in_340_eu_branch_other_business.rule_340_1_2.established false &&
    !(in_340_eu_branch_business_unknown.rule_340_1_2.established) &&
    in_340_public_law_other_banking_business.rule_340_2_1.established &&
    in_340_public_law_other_banking_business.rule_340_1_1.established false &&
    in_340_public_law_own_business_only.rule_340_2_1.established false &&
    in_340_housing_company_with_savings.rule_340_3_1.established &&
    in_340_housing_company_with_savings.rule_340_1_1.established false &&
    in_340_financial_services_institution.rule_340_4_1.established) = true := by
  decide +kernel

theorem the_subsection_applies_to_credit_institutions_financial_services_securities_and_payment_institutions_with_their_exceptions_part_2 :
    (in_340_financial_services_institution.rule_340_4_2.established &&
    in_340_financial_services_institution.rule_340_4_3.established &&
    in_340_financial_services_institution.rule_340_1_1.established false &&
    in_340_financial_services_institution.rule_340_4a_1.established false &&
    in_340_financial_services_exempt.rule_340_4_1.established false &&
    in_340_financial_services_exempt.rule_340_4_2.established false &&
    in_340_trading_credit_institution.rule_340_4_2.established &&
    in_340_trading_credit_institution.rule_340_1_1.established &&
    in_340_trading_crr_institution.rule_340_4_2.established false &&
    !(in_340_crr_status_unknown.rule_340_4_2.established) &&
    in_340_credit_institution_not_trading.rule_340_4_2.established false &&
    in_340_securities_institution.rule_340_4a_1.established &&
    in_340_securities_institution.rule_340_4a_2.established &&
    in_340_securities_institution.rule_340_4a_3.established &&
    in_340_securities_institution.rule_340_1_1.established false &&
    in_340_securities_institution_exempt.rule_340_4a_1.established false &&
    in_340_securities_institution_not_trading.rule_340_4a_2.established false &&
    in_340_payment_institution.rule_340_5_1.established &&
    in_340_payment_institution.rule_340_5_2.established &&
    in_340_payment_institution.rule_340_1_1.established false &&
    in_340_other_undertaking.rule_340_1_1.established false &&
    in_340_other_undertaking.rule_340_4_1.established false &&
    in_340_other_undertaking.rule_340_4a_1.established false &&
    in_340_other_undertaking.rule_340_5_1.established false &&
    in_340_additional_requirements_ignored.rule_340_1_3.established false &&
    in_340_no_additional_requirements.rule_340_1_3.established false &&
    in_340_other_version.rule_340_1_1.established false) = true := by
  decide +kernel

theorem credit_institutions_apply_the_large_company_rules_with_the_statement_of_non_financial_matters_the_exclusions_and_the_notes :
    (in_340a_full.rule_340a_1_1.established &&
    in_340a_full.rule_340a_1_2.established &&
    in_340a_full.rule_340a_1a_1.established &&
    in_340a_full.rule_340a_1a_2.established &&
    in_340a_full.rule_340a_1a_3.established &&
    in_340a_full.rule_340a_1b_1.established &&
    in_340a_full.rule_340a_1b_2.established &&
    in_340a_full.rule_340a_2_1.established &&
    in_340a_full.rule_340a_2_2.established &&
    in_340a_full.rule_340a_2_3.established &&
    in_340a_full.rule_340a_2_4.established &&
    in_340a_full.rule_340a_2_5.established &&
    in_340a_full.rule_340a_4_1_1.established &&
    in_340a_full.rule_340a_4_1_2.established &&
    in_340a_large_rules_not_applied.rule_340a_1_1.established false &&
    in_340a_management_report_not_large.rule_340a_1_2.established false &&
    in_340a_not_a_credit_institution.rule_340a_1_1.established false &&
    in_340a_not_a_credit_institution.rule_340a_1_2.established false &&
    in_340a_not_a_credit_institution.rule_340a_4_1_1.established false &&
    in_340a_exactly_500_employees.rule_340a_1a_1.established false &&
    in_340a_501_employees.rule_340a_1a_1.established &&
    in_340a_statement_missing.rule_340a_1a_1.established false &&
    in_340a_statement_missing.rule_340a_1a_2.established false &&
    in_340a_statement_missing.rule_340a_1a_3.established false &&
    in_340a_small_bank_without_statement.rule_340a_1a_1.established false &&
    in_340a_small_bank_without_statement.rule_340a_1b_1.established false &&
    in_340a_reference_without_own_section.rule_340a_1a_2.established false &&
    in_340a_statement_rules_not_applied.rule_340a_1a_3.established false) = true := by
  decide +kernel

theorem credit_institutions_apply_the_large_company_rules_with_the_statement_of_non_financial_matters_the_exclusions_and_the_notes_part_2 :
    (in_340a_governance_item_missing.rule_340a_1b_1.established false &&
    in_340a_not_a_cooperative.rule_340a_1b_2.established false &&
    in_340a_cooperative_rule_not_applied.rule_340a_1b_2.established false &&
    in_340a_excluded_provision_applied.rule_340a_2_1.established false &&
    in_340a_forms_not_used.rule_340a_2_2.established false &&
    in_340a_section_246_2_applied.rule_340a_2_3.established false &&
    in_340a_no_deviating_rules.rule_340a_2_3.established false &&
    in_340a_number_31_applied.rule_340a_2_4.established false &&
    in_340a_extraordinary_inside_ordinary_activities.rule_340a_2_4.established false &&
    in_340a_extraordinary_unexplained_but_immaterial.rule_340a_2_5.established &&
    in_340a_extraordinary_unexplained.rule_340a_2_5.established false &&
    !(in_340a_immateriality_unknown.rule_340a_2_5.established) &&
    in_340a_mandate_missing.rule_340a_4_1_1.established false &&
    in_340a_no_mandates.rule_340a_4_1_1.established false &&
    in_340a_holding_above_five_percent_missing.rule_340a_4_1_2.established false &&
    in_340a_holding_exactly_five_percent.rule_340a_4_1_2.established false &&
    in_340a_holding_in_a_small_company.rule_340a_4_1_2.established &&
    in_340a_other_version.rule_340a_1_1.established false) = true := by
  decide +kernel

theorem repurchase_agreements_are_classified_and_booked_as_genuine_or_non_genuine_and_the_listed_deals_are_no_repos :
    (in_340b_genuine_repurchase_agreement.rule_340b_1_1.established &&
    in_340b_genuine_repurchase_agreement.rule_340b_2_1.established &&
    in_340b_genuine_repurchase_agreement.rule_340b_3_1.established false &&
    in_340b_genuine_repurchase_agreement.rule_340b_4_1.established &&
    in_340b_genuine_repurchase_agreement.rule_340b_4_2.established &&
    in_340b_genuine_repurchase_agreement.rule_340b_4_3.established &&
    in_340b_genuine_repurchase_agreement.rule_340b_4_4.established &&
    in_340b_genuine_repurchase_agreement.rule_340b_4_5.established &&
    in_340b_genuine_repurchase_agreement.rule_340b_4_6.established &&
    in_340b_genuine_repurchase_agreement.rule_340b_5_1.established false &&
    in_340b_genuine_repurchase_agreement.rule_340b_5_2.established false &&
    in_340b_genuine_repurchase_agreement.rule_340b_6_1.established false &&
    in_340b_non_genuine_repurchase_agreement.rule_340b_1_1.established &&
    in_340b_non_genuine_repurchase_agreement.rule_340b_3_1.established &&
    in_340b_non_genuine_repurchase_agreement.rule_340b_2_1.established false &&
    in_340b_non_genuine_repurchase_agreement.rule_340b_4_1.established false &&
    in_340b_non_genuine_repurchase_agreement.rule_340b_5_1.established &&
    in_340b_non_genuine_repurchase_agreement.rule_340b_5_2.established &&
    in_340b_non_genuine_repurchase_agreement.rule_340b_6_1.established false &&
    in_340b_giver_removes_the_assets.rule_340b_4_1.established false &&
    in_340b_liability_too_low.rule_340b_4_2.established false &&
    in_340b_same_return_amount.rule_340b_4_3.established false &&
    in_340b_same_return_amount.rule_340b_4_6.established false &&
    in_340b_same_return_amount.rule_340b_4_2.established &&
    in_340b_giver_does_not_spread.rule_340b_4_3.established false &&
    in_340b_giver_does_not_spread.rule_340b_4_6.established &&
    in_340b_book_value_missing.rule_340b_4_4.established false &&
    in_340b_taker_shows_the_assets.rule_340b_4_5.established false) = true := by
  decide +kernel

theorem repurchase_agreements_are_classified_and_booked_as_genuine_or_non_genuine_and_the_listed_deals_are_no_repos_part_2 :
    (in_340b_taker_receivable_wrong.rule_340b_4_5.established false &&
    in_340b_taker_does_not_spread.rule_340b_4_6.established false &&
    in_340b_taker_does_not_spread.rule_340b_4_3.established &&
    in_340b_below_line_amount_wrong.rule_340b_5_2.established false &&
    in_340b_assets_stay_with_the_giver.rule_340b_5_1.established false &&
    in_340b_currency_forward.rule_340b_1_1.established false &&
    in_340b_currency_forward.rule_340b_6_1.established &&
    in_340b_currency_forward.rule_340b_2_1.established false &&
    in_340b_currency_forward_treated_as_repo.rule_340b_6_1.established false &&
    in_340b_own_short_bond.rule_340b_6_1.established &&
    in_340b_counterparty_not_a_bank_customer.rule_340b_1_1.established false &&
    in_340b_counterparty_not_a_bank_customer.rule_340b_4_1.established false &&
    in_340b_no_retransfer_agreed.rule_340b_1_1.established false &&
    in_340b_no_retransfer_agreed.rule_340b_2_1.established false &&
    in_340b_no_retransfer_agreed.rule_340b_3_1.established false &&
    in_340b_no_payment.rule_340b_1_1.established false &&
    in_340b_other_version.rule_340b_1_1.established false) = true := by
  decide +kernel

theorem trading_result_offsets_and_unrealised_reserves_follow_their_conditions :
    (in_340c_full.rule_340c_1_1.established &&
    in_340c_full.rule_340c_1_2.established &&
    in_340c_full.rule_340c_2_1.established &&
    in_340c_full.rule_340c_2_2.established &&
    in_340c_full.rule_340c_3_1.established &&
    in_340c_excluded_by_340_4.rule_340c_1_1.established false &&
    in_340c_excluded_by_340_4.rule_340c_1_2.established false &&
    in_340c_gross_presentation.rule_340c_1_1.established false &&
    in_340c_net_shown_wrongly.rule_340c_1_1.established false &&
    in_340c_provisions_left_out.rule_340c_1_2.established false &&
    in_340c_provisions_net_wrong.rule_340c_1_2.established false &&
    in_340c_not_a_holding.rule_340c_2_1.established false &&
    in_340c_not_a_holding.rule_340c_2_2.established false &&
    in_340c_not_offset.rule_340c_2_1.established false &&
    in_340c_not_offset.rule_340c_2_2.established false &&
    in_340c_offset_balance_wrong.rule_340c_2_1.established false &&
    in_340c_dealings_not_included.rule_340c_2_2.established false &&
    in_340c_dealings_not_included.rule_340c_2_1.established &&
    in_340c_reserves_not_attributed.rule_340c_3_1.established false &&
    in_340c_reserves_amount_differs.rule_340c_3_1.established false &&
    in_340c_other_version.rule_340c_1_1.established false) = true := by
  decide +kernel

theorem receivables_and_liabilities_are_broken_down_by_remaining_maturity_at_the_balance_sheet_date :
    (in_340d_full.rule_340d_1.established &&
    in_340d_full.rule_340d_2.established &&
    in_340d_only_receivables.rule_340d_1.established false &&
    in_340d_only_liabilities.rule_340d_1.established false &&
    in_340d_original_term_used.rule_340d_2.established false &&
    in_340d_elapsed_term_used.rule_340d_2.established false &&
    in_340d_already_matured.rule_340d_2.established false &&
    in_340d_other_version.rule_340d_1.established false) = true := by
  decide +kernel

theorem assets_are_valued_by_their_purpose_deferrals_trading_book_and_the_fund_follow_their_conditions :
    (in_340e_full_with_a_holding_and_a_discount.rule_340e_1_1.established &&
    in_340e_full_with_a_holding_and_a_discount.rule_340e_1_2.established false &&
    in_340e_full_with_a_holding_and_a_discount.rule_340e_1_3.established &&
    in_340e_full_with_a_holding_and_a_discount.rule_340e_2_1.established &&
    in_340e_full_with_a_holding_and_a_discount.rule_340e_2_2.established &&
    in_340e_full_with_a_holding_and_a_discount.rule_340e_2_3.established false &&
    in_340e_full_with_a_holding_and_a_discount.rule_340e_3_1.established &&
    in_340e_full_with_a_holding_and_a_discount.rule_340e_3_2.established &&
    in_340e_full_with_a_holding_and_a_discount.rule_340e_3_3.established &&
    in_340e_full_with_a_holding_and_a_discount.rule_340e_3_4.established &&
    in_340e_full_with_a_holding_and_a_discount.rule_340e_4_1.established &&
    in_340e_full_with_a_holding_and_a_discount.rule_340e_4_2_1.established &&
    in_340e_full_with_a_holding_and_a_discount.rule_340e_4_2_2.established false &&
    in_340e_full_with_a_holding_and_a_discount.rule_340e_4_2_3.established false &&
    in_340e_full_with_a_holding_and_a_discount.rule_340e_4_2_4.established false &&
    in_340e_full_with_a_holding_and_a_discount.rule_340e_4_3.established &&
    in_340e_other_asset_held_permanently.rule_340e_1_2.established &&
    in_340e_other_asset_held_permanently.rule_340e_1_1.established false &&
    in_340e_other_asset_held_permanently.rule_340e_1_3.established &&
    in_340e_other_asset_not_permanent.rule_340e_1_2.established &&
    in_340e_other_asset_not_permanent.rule_340e_1_3.established false &&
    in_340e_other_asset_wrongly_valued_as_fixed.rule_340e_1_2.established false &&
    in_340e_fixed_asset_not_permanent_valued_as_fixed.rule_340e_1_1.established false &&
    in_340e_fixed_asset_not_permanent_valued_as_current.rule_340e_1_1.established &&
    in_340e_section_253_on_another_fixed_asset.rule_340e_1_3.established false &&
    in_340e_section_253_not_applied.rule_340e_1_3.established false &&
    in_340e_premium_active_deferral.rule_340e_2_3.established &&
    in_340e_premium_active_deferral.rule_340e_2_2.established false) = true := by
  decide +kernel

theorem assets_are_valued_by_their_purpose_deferrals_trading_book_and_the_fund_follow_their_conditions_part_2 :
    (in_340e_premium_wrong_deferral.rule_340e_2_3.established false &&
    in_340e_discount_not_released.rule_340e_2_2.established false &&
    in_340e_discount_not_shown_separately.rule_340e_2_2.established false &&
    in_340e_difference_has_no_interest_character.rule_340e_2_1.established false &&
    in_340e_difference_has_no_interest_character.rule_340e_2_2.established false &&
    in_340e_trading_without_risk_discount.rule_340e_3_1.established false &&
    in_340e_trading_carrying_wrong.rule_340e_3_1.established false &&
    in_340e_reclassification_into_trading.rule_340e_3_2.established false &&
    in_340e_reclassification_out_in_exceptional_circumstances.rule_340e_3_3.established &&
    in_340e_reclassification_out_without_exceptional_circumstances.rule_340e_3_3.established false &&
    !(in_340e_reclassification_out_circumstances_unknown.rule_340e_3_3.established) &&
    in_340e_hedge_ended_without_return.rule_340e_3_4.established false &&
    in_340e_allocation_below_ten_percent.rule_340e_4_1.established false &&
    in_340e_allocation_not_shown_separately.rule_340e_4_1.established false &&
    in_340e_dissolution_exceeds_net_expenses.rule_340e_4_2_1.established false &&
    in_340e_dissolution_for_an_annual_loss.rule_340e_4_2_2.established &&
    in_340e_dissolution_for_an_annual_loss.rule_340e_4_2_1.established false &&
    in_340e_dissolution_beyond_the_annual_loss.rule_340e_4_2_2.established false &&
    in_340e_dissolution_for_a_loss_carried_forward.rule_340e_4_2_3.established &&
    in_340e_dissolution_beyond_the_loss_carried_forward.rule_340e_4_2_3.established false &&
    in_340e_dissolution_of_the_excess.rule_340e_4_2_4.established &&
    in_340e_dissolution_of_the_excess.rule_340e_4_2_1.established false &&
    in_340e_dissolution_of_the_excess_too_large.rule_340e_4_2_4.established false &&
    in_340e_dissolution_not_stated_in_the_notes.rule_340e_4_3.established false &&
    in_340e_dissolution_not_explained.rule_340e_4_3.established false &&
    in_340e_no_dissolution.rule_340e_4_3.established false &&
    in_340e_no_dissolution.rule_340e_4_2_1.established false &&
    in_340e_other_version.rule_340e_1_1.established false) = true := by
  decide +kernel

theorem general_banking_risk_reserves_stay_within_four_percent_and_may_be_offset_and_left_unstated :
    (in_340f_full.rule_340f_1_1.established &&
    in_340f_full.rule_340f_1_2.established &&
    in_340f_full.rule_340f_1_3.established &&
    in_340f_full.rule_340f_3_1.established &&
    in_340f_full.rule_340f_4_1.established &&
    in_340f_treated_as_fixed_asset.rule_340f_1_1.established false &&
    in_340f_part_of_the_trading_book.rule_340f_1_1.established false &&
    in_340f_other_asset.rule_340f_1_1.established false &&
    in_340f_equity_security.rule_340f_1_1.established &&
    !(in_340f_necessity_unknown.rule_340f_1_1.established) &&
    in_340f_necessity_denied.rule_340f_1_1.established false &&
    in_340f_reserves_above_four_percent.rule_340f_1_2.established false &&
    in_340f_no_asset_base.rule_340f_1_2.established false &&
    in_340f_lower_value_given_up.rule_340f_1_3.established false &&
    in_340f_no_former_reserve.rule_340f_1_3.established false &&
    in_340f_offset_not_made.rule_340f_3_1.established false &&
    in_340f_two_items.rule_340f_3_1.established false &&
    in_340f_securities_beyond_paragraph_1.rule_340f_3_1.established false &&
    in_340f_no_reserve_activity.rule_340f_4_1.established false &&
    in_340f_omission_goes_further.rule_340f_4_1.established false &&
    in_340f_other_version.rule_340f_1_1.established false) = true := by
  decide +kernel

theorem the_special_item_for_general_banking_risks_may_be_formed_and_is_shown_separately :
    (in_340g_full.rule_340g_1_1.established &&
    in_340g_full.rule_340g_2_1.established &&
    in_340g_not_a_credit_institution.rule_340g_1_1.established false &&
    in_340g_fund_not_formed.rule_340g_1_1.established false &&
    !(in_340g_necessity_unknown.rule_340g_1_1.established) &&
    in_340g_necessity_denied.rule_340g_1_1.established false &&
    in_340g_not_shown_separately.rule_340g_2_1.established false &&
    in_340g_no_movement.rule_340g_2_1.established false &&
    in_340g_other_version.rule_340g_1_1.established false) = true := by
  decide +kernel

theorem currency_translation_income_is_recognised_where_it_is_specially_covered_in_the_same_currency :
    (in_340h_full.rule_340h_1.established &&
    in_340h_not_covered.rule_340h_1.established false &&
    !(in_340h_cover_unknown.rule_340h_1.established) &&
    in_340h_recognised_too_little.rule_340h_1.established false &&
    in_340h_no_covered_income.rule_340h_1.established false &&
    in_340h_covered_exceeds_income.rule_340h_1.established false &&
    in_340h_other_version.rule_340h_1.established false) = true := by
  decide +kernel

theorem credit_institutions_prepare_group_accounts_regardless_of_size_with_the_ifrs_cases_the_holding_rule_and_the_group_statements :
    (in_340i_small_institution_still_prepares_group_accounts.rule_340i_1_1.established &&
    in_340i_small_institution_still_prepares_group_accounts.rule_340i_1_2.established &&
    in_340i_small_institution_still_prepares_group_accounts.rule_340i_2_1.established &&
    in_340i_small_institution_still_prepares_group_accounts.rule_340i_2_2.established &&
    in_340i_small_institution_still_prepares_group_accounts.rule_340i_2_3.established &&
    in_340i_small_institution_still_prepares_group_accounts.rule_340i_2_4.established &&
    in_340i_small_institution_still_prepares_group_accounts.rule_340i_2_5.established &&
    in_340i_small_institution_still_prepares_group_accounts.rule_340i_3_1.established &&
    in_340i_small_institution_still_prepares_group_accounts.rule_340i_5_1.established &&
    in_340i_small_institution_still_prepares_group_accounts.rule_340i_5_1_1.established &&
    in_340i_small_institution_still_prepares_group_accounts.rule_340i_5_1_2.established &&
    in_340i_small_institution_still_prepares_group_accounts.rule_340i_5_2.established &&
    in_340i_small_institution_still_prepares_group_accounts.rule_340i_5_3.established &&
    in_340i_small_institution_still_prepares_group_accounts.rule_340i_6_1.established &&
    in_340i_no_group_accounts.rule_340i_1_1.established false &&
    in_340i_no_group_report.rule_340i_1_1.established false &&
    in_340i_not_a_parent.rule_340i_1_1.established false &&
    in_340i_not_a_parent.rule_340i_5_1.established false &&
    in_340i_legal_form_requirements_ignored.rule_340i_1_2.established false &&
    in_340i_sections_by_peculiarity_not_applied.rule_340i_2_1.established &&
    in_340i_sections_neither_applied_nor_excused.rule_340i_2_1.established false &&
    in_340i_domestic_rules_missing.rule_340i_2_1.established false &&
    in_340i_excluded_provision_applied.rule_340i_2_2.established false &&
    in_340i_ifrs_group_with_340j.rule_340i_2_3.established false &&
    in_340i_ifrs_group_with_further_provisions.rule_340i_2_3.established false &&
    in_340i_not_an_ifrs_group.rule_340i_2_3.established false &&
    in_340i_not_an_ifrs_group.rule_340i_2_4.established false &&
    in_340i_not_an_ifrs_group.rule_340i_2_5.established false) = true := by
  decide +kernel

theorem credit_institutions_prepare_group_accounts_regardless_of_size_with_the_ifrs_cases_the_holding_rule_and_the_group_statements_part_2 :
    (in_340i_replacement_rule_not_applied.rule_340i_2_4.established false &&
    in_340i_no_reference_to_314_nr_6c.rule_340i_2_4.established false &&
    in_340i_ordinance_applied_in_ifrs_group.rule_340i_2_5.established false &&
    in_340i_holding_company_with_only_banks.rule_340i_3_1.established &&
    in_340i_holding_company_half_banks.rule_340i_3_1.established false &&
    in_340i_holding_company_mostly_banks.rule_340i_3_1.established &&
    in_340i_holding_company_with_other_purposes.rule_340i_3_1.established false &&
    in_340i_exactly_500_employees.rule_340i_5_1.established false &&
    in_340i_exactly_500_employees.rule_340i_5_1_2.established false &&
    in_340i_exactly_500_employees.rule_340i_6_1.established &&
    in_340i_size_relief_available.rule_340i_5_1.established false &&
    in_340i_size_relief_available.rule_340i_5_1_1.established false &&
    in_340i_size_relief_available.rule_340i_6_1.established false &&
    in_340i_group_statement_missing.rule_340i_5_1.established false &&
    in_340i_group_statement_missing.rule_340i_5_2.established false &&
    in_340i_group_statement_missing.rule_340i_5_3.established false &&
    in_340i_group_statement_rules_not_applied.rule_340i_5_2.established false &&
    in_340i_no_own_section_for_the_statement.rule_340i_5_3.established false &&
    in_340i_group_governance_item_missing.rule_340i_6_1.established false &&
    in_340i_other_version.rule_340i_1_1.established false) = true := by
  decide +kernel

theorem a_supported_credit_institution_subsidiary_left_out_is_attached_with_the_notes_on_the_support_action :
    (in_340j_full.rule_340j_1.established &&
    in_340j_parent_not_a_credit_institution.rule_340j_1.established false &&
    in_340j_subsidiary_not_a_credit_institution.rule_340j_1.established false &&
    in_340j_subsidiary_included.rule_340j_1.established false &&
    !(in_340j_support_action_unknown.rule_340j_1.established) &&
    in_340j_no_support_action.rule_340j_1.established false &&
    in_340j_statements_not_attached.rule_340j_1.established false &&
    in_340j_notes_missing.rule_340j_1.established false &&
    in_340j_other_version.rule_340j_1.established false) = true := by
  decide +kernel

end Examples

def package : Package :=
  ⟨"credit-institutions", "Ergänzende Vorschriften für Kreditinstitute und Finanzdienstleistungsinstitute: Anwendungsbereich, Jahresabschluss, Pensionsgeschäfte, Gewinn- und Verlustrechnung, Fristengliederung, Bewertung, Vorsorge für allgemeine Bankrisiken, Währungsumrechnung, Konzernabschluss und Stützungsaktionen nach §§ 340 bis 340j HGB", Examples.cases⟩

end GermanLegalLean.HGB.CreditInstitutions
