import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.HGB.NotesDisclosures

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)

/-! ### Quellen -/

abbrev src_284_1_1 := "hgb.284.1.1.items-explained-in-order-of-the-balance-sheet"
abbrev src_284_1_2 := "hgb.284.1.2.optional-items-explained-in-annex"
abbrev src_284_2_1_1 := "hgb.284.2.1.1.methods-applied-stated"
abbrev src_284_2_1_2 := "hgb.284.2.1.2.deviations-stated-justified-and-quantified"
abbrev src_284_2_1_3 := "hgb.284.2.1.3.valuation-differences-lump-sum"
abbrev src_284_2_1_4 := "hgb.284.2.1.4.interest-in-production-cost-stated"
abbrev src_284_3_1 := "hgb.284.3.1.fixed-asset-development-shown-separately"
abbrev src_284_3_2 := "hgb.284.3.2.movements-listed-from-total-cost"
abbrev src_284_3_3_1 := "hgb.284.3.3.1.depreciation-at-start-and-end"
abbrev src_284_3_3_2 := "hgb.284.3.3.2.depreciation-of-the-year"
abbrev src_284_3_3_3 := "hgb.284.3.3.3.depreciation-changes-from-movements"
abbrev src_284_3_4 := "hgb.284.3.4.capitalised-interest-per-item"
abbrev src_285_x_1_1 := "hgb.285.1.1.liabilities-by-term-and-security"
abbrev src_285_x_1_2 := "hgb.285.1.2.liabilities-per-balance-sheet-item"
abbrev src_285_x_1_3 := "hgb.285.1.3.off-balance-sheet-transactions"
abbrev src_285_x_1_3a := "hgb.285.1.3a.other-financial-commitments"
abbrev src_285_x_1_4 := "hgb.285.1.4.revenue-breakdown"
abbrev src_285_x_1_7 := "hgb.285.1.7.average-number-of-employees"
abbrev src_285_x_1_8 := "hgb.285.1.8.cost-of-sales-method-material-and-personnel"
abbrev src_285_x_1_9 := "hgb.285.1.9.organ-members-remuneration-and-loans"
abbrev src_285_x_1_10 := "hgb.285.1.10.organ-members-named"
abbrev src_285_x_1_11 := "hgb.285.1.11.shareholdings"
abbrev src_285_x_1_11a := "hgb.285.1.11a.unlimited-liability-partner"
abbrev src_285_x_1_11b := "hgb.285.1.11b.listed-holdings-in-large-companies"
abbrev src_285_x_1_12 := "hgb.285.1.12.other-provisions-explained"
abbrev src_285_x_1_13 := "hgb.285.1.13.goodwill-amortisation-period"
abbrev src_285_x_1_14 := "hgb.285.1.14.parent-of-largest-group"
abbrev src_285_x_1_14a := "hgb.285.1.14a.parent-of-smallest-group"
abbrev src_285_x_1_15 := "hgb.285.1.15.general-partners-of-a-partnership"
abbrev src_285_x_1_15a := "hgb.285.1.15a.participation-rights-and-options"
abbrev src_285_x_1_16 := "hgb.285.1.16.corporate-governance-declaration"
abbrev src_285_x_1_17 := "hgb.285.1.17.auditor-fees"
abbrev src_285_x_1_18 := "hgb.285.1.18.financial-assets-above-fair-value"
abbrev src_285_x_1_19 := "hgb.285.1.19.derivatives-not-at-fair-value"
abbrev src_285_x_1_20 := "hgb.285.1.20.financial-instruments-at-fair-value"
abbrev src_285_x_1_21 := "hgb.285.1.21.related-party-transactions"
abbrev src_285_x_1_22 := "hgb.285.1.22.research-and-development-costs"
abbrev src_285_x_1_23 := "hgb.285.1.23.hedging-units"
abbrev src_285_x_1_24 := "hgb.285.1.24.pension-provisions-method-and-assumptions"
abbrev src_285_x_1_25 := "hgb.285.1.25.offset-of-assets-and-liabilities"
abbrev src_285_x_1_26 := "hgb.285.1.26.investment-fund-holdings"
abbrev src_285_x_1_27 := "hgb.285.1.27.reasons-for-risk-assessment"
abbrev src_285_x_1_28 := "hgb.285.1.28.amounts-blocked-for-distribution"
abbrev src_285_x_1_29 := "hgb.285.1.29.deferred-tax-basis-and-rates"
abbrev src_285_x_1_30 := "hgb.285.1.30.deferred-tax-balances"
abbrev src_285_x_1_30a := "hgb.285.1.30a.minimum-tax-expense"
abbrev src_285_x_1_31 := "hgb.285.1.31.exceptional-income-and-expenses"
abbrev src_285_x_1_32 := "hgb.285.1.32.income-and-expenses-of-other-years"
abbrev src_285_x_1_33 := "hgb.285.1.33.events-after-the-balance-sheet-date"
abbrev src_285_x_1_34 := "hgb.285.1.34.appropriation-of-result"
abbrev src_286_1_1 := "hgb.286.1.1.reporting-omitted-for-state-welfare"
abbrev src_286_2_1 := "hgb.286.2.1.revenue-breakdown-may-be-omitted-for-serious-disadvantage"
abbrev src_286_2_1b := "hgb.286.2.1.use-of-the-exception-stated-in-annex"
abbrev src_286_3_1_1 := "hgb.286.3.1.1.holdings-omitted-as-minor"
abbrev src_286_3_1_2 := "hgb.286.3.1.2.holdings-omitted-for-serious-disadvantage"
abbrev src_286_4_1 := "hgb.286.4.1.total-remuneration-omitted-if-individual-pay-identifiable"
abbrev src_288_1_1_1 := "hgb.288.1.1.1.small-companies-need-not-give-listed-items"
abbrev src_288_1_1_2 := "hgb.288.1.1.2.small-companies-need-no-split-by-groups"
abbrev src_288_1_1_3 := "hgb.288.1.1.3.small-companies-need-not-name-place-of-group-accounts"
abbrev src_288_2_1 := "hgb.288.2.1.medium-companies-need-not-give-items-4-29-32"
abbrev src_288_2_2 := "hgb.288.2.2.medium-companies-transmit-auditor-fees-on-request"
abbrev src_288_2_3 := "hgb.288.2.3.medium-companies-give-related-party-items-only-for-insiders"
abbrev src_289_1_1 := "hgb.289.1.1.business-course-and-position-true-and-fair"
abbrev src_289_1_2 := "hgb.289.1.2.balanced-and-comprehensive-analysis"
abbrev src_289_1_3 := "hgb.289.1.3.financial-performance-indicators-explained"
abbrev src_289_1_4 := "hgb.289.1.4.expected-development-with-opportunities-and-risks"
abbrev src_289_1_5 := "hgb.289.1.5.issuers-organ-members-affirm-the-report"
abbrev src_289_2_1_1 := "hgb.289.2.1.1.financial-instrument-risk-management"
abbrev src_289_2_1_2 := "hgb.289.2.1.2.research-and-development"
abbrev src_289_2_1_3 := "hgb.289.2.1.3.branch-offices"
abbrev src_289_3_1 := "hgb.289.3.1.large-companies-report-non-financial-indicators"
abbrev src_289_4_1 := "hgb.289.4.1.capital-market-companies-describe-internal-control-system"
abbrev src_289a_x_1_1 := "hgb.289a.1.1.composition-of-subscribed-capital"
abbrev src_289a_x_1_2 := "hgb.289a.1.2.restrictions-on-voting-rights-and-transfer"
abbrev src_289a_x_1_3 := "hgb.289a.1.3.holdings-above-ten-percent"
abbrev src_289a_x_1_4 := "hgb.289a.1.4.shares-with-special-control-rights"
abbrev src_289a_x_1_5 := "hgb.289a.1.5.control-of-employee-voting-rights"
abbrev src_289a_x_1_6 := "hgb.289a.1.6.appointment-and-amendment-rules"
abbrev src_289a_x_1_7 := "hgb.289a.1.7.powers-of-the-board-to-issue-or-buy-back-shares"
abbrev src_289a_x_1_8 := "hgb.289a.1.8.change-of-control-agreements"
abbrev src_289a_x_1_9 := "hgb.289a.1.9.compensation-agreements-on-takeover"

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

/-- Rangzahlen der Posten, in der Reihenfolge, in der der Anhang sie behandelt, sind nicht fallend. -/
def ascending : List Nat → Bool
  | a :: b :: t => decide (a ≤ b) && ascending (b :: t)
  | _ => true

/-- Angaben, die kleine Gesellschaften nicht zu machen brauchen (§ 288 Absatz 1 Nummer 1 und 3). Nummern wie „10 bis 12“ umfassen 11a und 11b (Annahme). -/
def smallKeys : List String :=
  ["264c.2.9", "265.4.2", "284.2.3", "2", "3", "4", "8", "9a", "9b", "10", "11", "11a", "11b", "12", "14", "14a.ort", "15", "15a",
   "17", "18", "19", "21", "22", "24", "26", "27", "28", "29", "30", "30a", "32", "33", "34"]

/-- Die Angaben zur Entwicklung des Anlagevermögens (§ 284 Absatz 3) sind als Schlüssel „284.3.…“ geführt. -/
def smallRelieved (k : String) : Bool := smallKeys.contains k || k.toList.take 6 == ['2', '8', '4', '.', '3', '.']

/-- Angaben, die mittelgroße Gesellschaften nicht zu machen brauchen (§ 288 Absatz 2 Satz 1). -/
def mediumKeys : List String := ["4", "29", "32"]

/-- Eingaben des Anhangs und des Lageberichts. Schlüssel benennen je eine Angabe (Nummer des § 285, Teile davon oder Pflichten
    der §§ 284, 289, 289a). -/
structure Annex extends Ctx where
  /-- Die Gesellschaft ist klein (§ 267 Absatz 1). -/
  small : Evidence := .unknown
  /-- Die Gesellschaft ist mittelgroß (§ 267 Absatz 2). -/
  medium : Evidence := .unknown
  /-- Die Gesellschaft ist eine börsennotierte Aktiengesellschaft. -/
  listedAg : Evidence := .unknown
  /-- Die Gesellschaft hat einen Lagebericht aufzustellen. -/
  reportDue : Evidence := .unknown
  /-- Aktiengesellschaft oder Kommanditgesellschaft auf Aktien, die einen organisierten Markt in Anspruch nimmt (§ 289a). -/
  market : Evidence := .unknown
  /-- Ob die Angabe veranlasst ist, je Schlüssel; fehlt ein Schlüssel, ist es unbekannt. -/
  trig : List (String × Evidence) := []
  /-- Schlüssel der Angaben, die im Anhang oder Lagebericht stehen. -/
  given : List String := []
  /-- Rangzahlen der Posten in der Reihenfolge der Darstellung im Anhang. -/
  shownRanks : List Nat := []
  /-- Die durchschnittliche Zahl der Arbeitnehmer ist nach Gruppen getrennt angegeben. -/
  byGroup : Bool := false
  /-- Das Wohl des Bundes oder eines Landes erfordert, dass die Berichterstattung unterbleibt. -/
  welfare : Evidence := .unknown
  /-- Schlüssel der Angaben, die davon betroffen sind. -/
  welfareKeys : List String := []
  /-- Die Angabe ist nach vernünftiger kaufmännischer Beurteilung geeignet, einen erheblichen Nachteil zuzufügen. -/
  disadvantage : Evidence := .unknown
  /-- Die Angaben sind von untergeordneter Bedeutung. -/
  minor : Evidence := .unknown
  /-- Anhand der Gesamtbezüge lassen sich die Bezüge eines Organmitglieds feststellen. -/
  identifiable : Evidence := .unknown
  /-- Die Anwendung der Ausnahmeregelung nach § 286 Absatz 2 ist im Anhang angegeben. -/
  exceptionStated : Bool := false
  /-- Geschäfte sind mit Gesellschaftern, Beteiligungsunternehmen oder Organmitgliedern abgeschlossen worden. -/
  related : Evidence := .unknown
  /-- Die Wirtschaftsprüferkammer hat die Honorarangabe schriftlich angefordert. -/
  wpkRequest : Evidence := .unknown
  /-- Die Honorarangabe ist der Wirtschaftsprüferkammer übermittelt worden. -/
  wpkSent : Bool := false

def Annex.tr (a : Annex) (k : String) : Evidence :=
  match a.trig.find? (fun p => p.1 == k) with
  | some p => p.2
  | none => .unknown

/-- Veranlasste, aber nicht gemachte Angaben. -/
def Annex.omitted (a : Annex) : List String :=
  let due := (a.trig.filter fun p => p.2 == Evidence.yes).map fun p => p.1
  due.filter fun k => !a.given.contains k

def Annex.without (a : Annex) (k : String) : Annex := { a with given := a.given.filter fun g => g != k }

def Annex.withoutAll (a : Annex) (ks : List String) : Annex := { a with given := a.given.filter fun g => !ks.contains g }

def Annex.withTrig (a : Annex) (k : String) (e : Evidence) : Annex :=
  { a with trig := a.trig.map fun p => if p.1 == k then (k, e) else p }

/-- Die Angabe steht im Anhang oder ist nicht veranlasst. -/
def Annex.noOmission (a : Annex) (k : String) : Guard := .any [
  .check s!"Die Angabe {k} steht im Anhang" (a.given.contains k),
  .neg (.fact s!"Die Angabe {k} ist veranlasst" (a.tr k) [])]

/-- Befreiungen von der Angabe: Wohl des Bundes (§ 286 Absatz 1), Schutzklauseln (§ 286 Absatz 2 bis 4), größenabhängige
    Erleichterungen (§ 288). -/
def Annex.exempt (a : Annex) (k : String) : Guard := .any [
  .all [.fact "Das Wohl des Bundes oder eines Landes erfordert, dass die Berichterstattung unterbleibt" a.welfare [src_286_1_1],
        .check s!"Die Angabe {k} ist davon betroffen" (a.welfareKeys.contains k)],
  .all [.fact "Die Aufgliederung ist geeignet, der Gesellschaft einen erheblichen Nachteil zuzufügen" a.disadvantage [src_286_2_1],
        .check "Es geht um die Aufgliederung der Umsatzerlöse (Nummer 4)" (k == "4")],
  .all [.any [.fact "Die Angaben sind von untergeordneter Bedeutung" a.minor [src_286_3_1_1],
              .fact "Die Angaben sind geeignet, einen erheblichen Nachteil zuzufügen" a.disadvantage [src_286_3_1_2]],
        .check "Es geht um die Nummern 11 und 11b" (k == "11" || k == "11b")],
  .all [.neg (.fact "Die Gesellschaft ist eine börsennotierte Aktiengesellschaft" a.listedAg [src_286_4_1]),
        .fact "Anhand der Gesamtbezüge lassen sich die Bezüge eines Mitglieds feststellen" a.identifiable [src_286_4_1],
        .check "Es geht um die Gesamtbezüge nach Nummer 9 Buchstabe a und b" (k == "9a" || k == "9b")],
  .all [.fact "Die Gesellschaft ist klein (§ 267 Absatz 1)" a.small [src_288_1_1_1],
        .check s!"Die Angabe {k} brauchen kleine Gesellschaften nicht zu machen" (smallRelieved k)],
  .all [.fact "Die Gesellschaft ist mittelgroß (§ 267 Absatz 2)" a.medium [src_288_2_1],
        .check s!"Die Angabe {k} brauchen mittelgroße Gesellschaften nicht zu machen" (mediumKeys.contains k)],
  .all [.fact "Die Gesellschaft ist mittelgroß (§ 267 Absatz 2)" a.medium [src_288_2_2],
        .check "Es geht um das Honorar des Abschlussprüfers (Nummer 17)" (k == "17"),
        .any [.neg (.fact "Die Wirtschaftsprüferkammer hat die Angabe schriftlich angefordert" a.wpkRequest [src_288_2_2]),
              .check "Die Angabe ist der Wirtschaftsprüferkammer übermittelt worden" a.wpkSent]],
  .all [.fact "Die Gesellschaft ist mittelgroß (§ 267 Absatz 2)" a.medium [src_288_2_3],
        .check "Es geht um die Geschäfte mit nahe stehenden Personen (Nummer 21)" (k == "21"),
        .neg (.fact "Die Geschäfte sind mit Gesellschaftern, Beteiligungsunternehmen oder Organmitgliedern abgeschlossen worden" a.related [src_288_2_3])]]

/-- Eine Pflichtangabe: Sie ist nicht veranlasst, oder alle Teile stehen im Anhang oder sind befreit, und die weiteren Bedingungen gelten. -/
def Annex.duty (a : Annex) (src : String) (trigs : List (Evidence × String)) (parts : List String) (extra : List Guard) : Guard := .all [
  a.scope src,
  .any [.any (trigs.map fun t => .neg (.fact t.2 t.1 [src])),
        .all ((parts.map fun k => .any [.check s!"Die Angabe {k} steht im Anhang" (a.given.contains k), a.exempt k]) ++ extra)]]

/-! ### Regeln je Aussage -/


/-! #### § 284 -/

def Annex.rule_284_1_1 (a : Annex) : Guard :=
  a.duty src_284_1_1 [(a.tr "284.1", "Zu Posten der Bilanz oder der Gewinn- und Verlustrechnung sind Angaben vorgeschrieben")] ["284.1"] [.check "Die Angaben stehen in der Reihenfolge der Posten von Bilanz und Gewinn- und Verlustrechnung" (ascending a.shownRanks)]

def Annex.rule_284_1_2 (a : Annex) : Guard :=
  a.duty src_284_1_2 [(a.tr "284.1w", "Ein Wahlrecht, Angaben nicht in Bilanz oder Gewinn- und Verlustrechnung aufzunehmen, ist ausgeübt worden")] ["284.1w"] []

def Annex.rule_284_2_1_1 (a : Annex) : Guard :=
  a.duty src_284_2_1_1 [] ["284.2.1"] []

def Annex.rule_284_2_1_2 (a : Annex) : Guard :=
  a.duty src_284_2_1_2 [(a.tr "284.2.2", "Von Bilanzierungs- und Bewertungsmethoden ist abgewichen worden")] ["284.2.2", "284.2.2.begruendung", "284.2.2.einfluss"] []

def Annex.rule_284_2_1_3 (a : Annex) : Guard :=
  a.duty src_284_2_1_3 [(a.tr "284.2.3", "Eine Bewertungsmethode nach § 240 Absatz 4 oder § 256 Satz 1 weicht erheblich vom letzten bekannten Börsenkurs oder Marktpreis ab")] ["284.2.3"] []

def Annex.rule_284_2_1_4 (a : Annex) : Guard :=
  a.duty src_284_2_1_4 [(a.tr "284.2.4", "Die Gesellschaft hat Herstellungskosten angesetzt")] ["284.2.4"] []

def Annex.rule_284_3_1 (a : Annex) : Guard :=
  a.duty src_284_3_1 [(a.tr "284.3.1", "Die Bilanz weist Posten des Anlagevermögens aus")] ["284.3.1"] []

def Annex.rule_284_3_2 (a : Annex) : Guard :=
  a.duty src_284_3_2 [(a.tr "284.3.2", "Die Bilanz weist Posten des Anlagevermögens aus")] ["284.3.2"] []

def Annex.rule_284_3_3_1 (a : Annex) : Guard :=
  a.duty src_284_3_3_1 [(a.tr "284.3.3.1", "Die Bilanz weist abzuschreibende Posten des Anlagevermögens aus")] ["284.3.3.1"] []

def Annex.rule_284_3_3_2 (a : Annex) : Guard :=
  a.duty src_284_3_3_2 [(a.tr "284.3.3.2", "Die Bilanz weist abzuschreibende Posten des Anlagevermögens aus")] ["284.3.3.2"] []

def Annex.rule_284_3_3_3 (a : Annex) : Guard :=
  a.duty src_284_3_3_3 [(a.tr "284.3.3.3", "Die Bilanz weist abzuschreibende Posten des Anlagevermögens aus")] ["284.3.3.3"] []

def Annex.rule_284_3_4 (a : Annex) : Guard :=
  a.duty src_284_3_4 [(a.tr "284.3.4", "Zinsen für Fremdkapital sind in die Herstellungskosten einbezogen worden")] ["284.3.4"] []


/-! #### § 285 -/

def Annex.rule_285_x_1_1 (a : Annex) : Guard :=
  a.duty src_285_x_1_1 [(a.tr "1", "Die Bilanz weist Verbindlichkeiten aus")] ["1"] []

def Annex.rule_285_x_1_2 (a : Annex) : Guard :=
  a.duty src_285_x_1_2 [(a.tr "2", "Die Bilanz weist Verbindlichkeiten aus")] ["2"] []

def Annex.rule_285_x_1_3 (a : Annex) : Guard :=
  a.duty src_285_x_1_3 [(a.tr "3", "Es bestehen nicht in der Bilanz enthaltene Geschäfte mit wesentlichen Risiken und Vorteilen, deren Offenlegung für die Beurteilung der Finanzlage erforderlich ist")] ["3"] []

def Annex.rule_285_x_1_3a (a : Annex) : Guard :=
  a.duty src_285_x_1_3a [(a.tr "3a", "Es bestehen sonstige finanzielle Verpflichtungen außerhalb der Bilanz, die für die Beurteilung der Finanzlage von Bedeutung sind")] ["3a"] []

def Annex.rule_285_x_1_4 (a : Annex) : Guard :=
  a.duty src_285_x_1_4 [(a.tr "4", "Die Tätigkeitsbereiche oder die geografisch bestimmten Märkte unterscheiden sich erheblich")] ["4"] []

def Annex.rule_285_x_1_7 (a : Annex) : Guard :=
  a.duty src_285_x_1_7 [] ["7"] [.any [.check "Die durchschnittliche Zahl der Arbeitnehmer ist nach Gruppen getrennt angegeben" a.byGroup, .fact "Die Gesellschaft ist klein (§ 267 Absatz 1)" a.small [src_288_1_1_2]]]

def Annex.rule_285_x_1_8 (a : Annex) : Guard :=
  a.duty src_285_x_1_8 [(a.tr "8", "Die Gewinn- und Verlustrechnung ist nach dem Umsatzkostenverfahren aufgestellt")] ["8"] []

def Annex.rule_285_x_1_9 (a : Annex) : Guard :=
  .all [
    a.duty src_285_x_1_9 [(a.tr "9a", "Es gibt Mitglieder des Geschäftsführungsorgans, eines Aufsichtsrats, eines Beirats oder einer ähnlichen Einrichtung")] ["9a"] [],
    a.duty src_285_x_1_9 [(a.tr "9b", "Es gibt frühere Mitglieder dieser Organe oder ihre Hinterbliebenen")] ["9b"] [],
    a.duty src_285_x_1_9 [(a.tr "9c", "Es sind Vorschüsse oder Kredite gewährt oder Haftungsverhältnisse zugunsten dieser Personen eingegangen worden")] ["9c"] []]

def Annex.rule_285_x_1_10 (a : Annex) : Guard :=
  a.duty src_285_x_1_10 [] ["10"] []

def Annex.rule_285_x_1_11 (a : Annex) : Guard :=
  a.duty src_285_x_1_11 [(a.tr "11", "Die Gesellschaft hält Beteiligungen im Sinne des § 271 Absatz 1 oder Anteile für ihre Rechnung")] ["11"] []

def Annex.rule_285_x_1_11a (a : Annex) : Guard :=
  a.duty src_285_x_1_11a [(a.tr "11a", "Die Gesellschaft ist unbeschränkt haftende Gesellschafterin anderer Unternehmen")] ["11a"] []

def Annex.rule_285_x_1_11b (a : Annex) : Guard :=
  a.duty src_285_x_1_11b [(a.tr "11b", "Die Gesellschaft ist börsennotiert und hält Beteiligungen an großen Kapitalgesellschaften über 5 Prozent der Stimmrechte")] ["11b"] []

def Annex.rule_285_x_1_12 (a : Annex) : Guard :=
  a.duty src_285_x_1_12 [(a.tr "12", "Sonstige Rückstellungen von nicht unerheblichem Umfang sind in der Bilanz nicht gesondert ausgewiesen")] ["12"] []

def Annex.rule_285_x_1_13 (a : Annex) : Guard :=
  a.duty src_285_x_1_13 [(a.tr "13", "Ein entgeltlich erworbener Geschäfts- oder Firmenwert wird abgeschrieben")] ["13"] []

def Annex.rule_285_x_1_14 (a : Annex) : Guard :=
  a.duty src_285_x_1_14 [(a.tr "14", "Ein Mutterunternehmen stellt den Konzernabschluss für den größten Kreis von Unternehmen auf")] ["14"] []

def Annex.rule_285_x_1_14a (a : Annex) : Guard :=
  .all [
    a.duty src_285_x_1_14a [(a.tr "14a", "Ein Mutterunternehmen stellt den Konzernabschluss für den kleinsten Kreis von Unternehmen auf")] ["14a"] [],
    a.duty src_285_x_1_14a [(a.tr "14a.ort", "Ein Mutterunternehmen stellt den Konzernabschluss für den kleinsten Kreis von Unternehmen auf")] ["14a.ort"] []]

def Annex.rule_285_x_1_15 (a : Annex) : Guard :=
  a.duty src_285_x_1_15 [(a.tr "15", "Die Gesellschaft ist eine Personenhandelsgesellschaft im Sinne des § 264a Absatz 1")] ["15"] []

def Annex.rule_285_x_1_15a (a : Annex) : Guard :=
  a.duty src_285_x_1_15a [(a.tr "15a", "Es bestehen Genussscheine, Genussrechte, Wandelschuldverschreibungen, Optionsscheine, Optionen, Besserungsscheine oder vergleichbare Wertpapiere oder Rechte")] ["15a"] []

def Annex.rule_285_x_1_16 (a : Annex) : Guard :=
  a.duty src_285_x_1_16 [(a.tr "16", "Die Gesellschaft ist zur Erklärung nach § 161 des Aktiengesetzes verpflichtet")] ["16"] []

def Annex.rule_285_x_1_17 (a : Annex) : Guard :=
  a.duty src_285_x_1_17 [(a.tr "17", "Die Angaben sind nicht in einem die Gesellschaft einbeziehenden Konzernabschluss enthalten")] ["17"] []

def Annex.rule_285_x_1_18 (a : Annex) : Guard :=
  a.duty src_285_x_1_18 [(a.tr "18", "Finanzinstrumente der Finanzanlagen sind über ihrem beizulegenden Zeitwert ausgewiesen, weil eine außerplanmäßige Abschreibung nach § 253 Absatz 3 Satz 6 unterblieben ist")] ["18"] []

def Annex.rule_285_x_1_19 (a : Annex) : Guard :=
  a.duty src_285_x_1_19 [(a.tr "19", "Es bestehen nicht zum beizulegenden Zeitwert bilanzierte derivative Finanzinstrumente")] ["19"] []

def Annex.rule_285_x_1_20 (a : Annex) : Guard :=
  a.duty src_285_x_1_20 [(a.tr "20", "Es bestehen mit dem beizulegenden Zeitwert bewertete Finanzinstrumente")] ["20"] []

def Annex.rule_285_x_1_21 (a : Annex) : Guard :=
  a.duty src_285_x_1_21 [(a.tr "21", "Es bestehen wesentliche, nicht zu marktüblichen Bedingungen zustande gekommene Geschäfte mit nahe stehenden Unternehmen und Personen")] ["21"] []

def Annex.rule_285_x_1_22 (a : Annex) : Guard :=
  a.duty src_285_x_1_22 [(a.tr "22", "Selbst geschaffene immaterielle Vermögensgegenstände sind nach § 248 Absatz 2 aktiviert")] ["22"] []

def Annex.rule_285_x_1_23 (a : Annex) : Guard :=
  a.duty src_285_x_1_23 [(a.tr "23", "Bewertungseinheiten nach § 254 sind gebildet worden")] ["23"] []

def Annex.rule_285_x_1_24 (a : Annex) : Guard :=
  a.duty src_285_x_1_24 [(a.tr "24", "Die Bilanz weist Rückstellungen für Pensionen und ähnliche Verpflichtungen aus")] ["24"] []

def Annex.rule_285_x_1_25 (a : Annex) : Guard :=
  a.duty src_285_x_1_25 [(a.tr "25", "Vermögensgegenstände und Schulden sind nach § 246 Absatz 2 Satz 2 verrechnet worden")] ["25"] []

def Annex.rule_285_x_1_26 (a : Annex) : Guard :=
  a.duty src_285_x_1_26 [(a.tr "26", "Die Gesellschaft hält mehr als den zehnten Teil der Anteile an Sondervermögen oder vergleichbaren Investmentvermögen")] ["26"] []

def Annex.rule_285_x_1_27 (a : Annex) : Guard :=
  a.duty src_285_x_1_27 [(a.tr "27", "Im Anhang sind Verbindlichkeiten und Haftungsverhältnisse nach § 268 Absatz 7 ausgewiesen")] ["27"] []

def Annex.rule_285_x_1_28 (a : Annex) : Guard :=
  a.duty src_285_x_1_28 [(a.tr "28", "Es bestehen Beträge im Sinn des § 268 Absatz 8")] ["28"] []

def Annex.rule_285_x_1_29 (a : Annex) : Guard :=
  a.duty src_285_x_1_29 [(a.tr "29", "Die Gesellschaft hat latente Steuern ermittelt")] ["29"] []

def Annex.rule_285_x_1_30 (a : Annex) : Guard :=
  a.duty src_285_x_1_30 [(a.tr "30", "Latente Steuerschulden sind in der Bilanz angesetzt")] ["30"] []

def Annex.rule_285_x_1_30a (a : Annex) : Guard :=
  a.duty src_285_x_1_30a [(a.tr "30a", "Die Gesellschaft unterliegt dem Mindeststeuergesetz oder ausländischen Mindeststeuergesetzen im Sinne des § 274 Absatz 3 Nummer 2")] ["30a"] []

def Annex.rule_285_x_1_31 (a : Annex) : Guard :=
  a.duty src_285_x_1_31 [(a.tr "31", "Es gibt Erträge oder Aufwendungen von außergewöhnlicher Größenordnung oder Bedeutung, die nicht von untergeordneter Bedeutung sind")] ["31"] []

def Annex.rule_285_x_1_32 (a : Annex) : Guard :=
  a.duty src_285_x_1_32 [(a.tr "32", "Es gibt Erträge oder Aufwendungen, die einem anderen Geschäftsjahr zuzurechnen und nicht von untergeordneter Bedeutung sind")] ["32"] []

def Annex.rule_285_x_1_33 (a : Annex) : Guard :=
  a.duty src_285_x_1_33 [(a.tr "33", "Nach dem Schluss des Geschäftsjahrs sind Vorgänge von besonderer Bedeutung eingetreten, die nicht berücksichtigt sind")] ["33"] []

def Annex.rule_285_x_1_34 (a : Annex) : Guard :=
  a.duty src_285_x_1_34 [] ["34"] []


/-! #### § 286 -/

def Annex.rule_286_1_1 (a : Annex) : Guard :=
  .all [a.scope src_286_1_1,
    .any [.neg (.fact "Das Wohl des Bundes oder eines Landes erfordert, dass die Berichterstattung unterbleibt" a.welfare [src_286_1_1]),
          .check "Keine der von der Geheimhaltung betroffenen Angaben steht im Anhang" (a.welfareKeys.all fun k => !a.given.contains k)]]

def Annex.rule_286_2_1 (a : Annex) : Guard :=
  .all [a.scope src_286_2_1,
    .any [a.noOmission "4",
          .fact "Die Aufgliederung ist nach vernünftiger kaufmännischer Beurteilung geeignet, der Gesellschaft einen erheblichen Nachteil zuzufügen" a.disadvantage [src_286_2_1]]]

def Annex.rule_286_2_1b (a : Annex) : Guard :=
  .all [a.scope src_286_2_1b,
    .any [a.noOmission "4",
          .neg (.fact "Die Aufgliederung ist geeignet, der Gesellschaft einen erheblichen Nachteil zuzufügen" a.disadvantage [src_286_2_1b]),
          .check "Die Anwendung der Ausnahmeregelung ist im Anhang angegeben" a.exceptionStated]]

def Annex.rule_286_3_1_1 (a : Annex) : Guard :=
  .all [a.scope src_286_3_1_1,
    .any [.all [a.noOmission "11", a.noOmission "11b"],
          .fact "Die Angaben sind für die Darstellung der Vermögens-, Finanz- und Ertragslage von untergeordneter Bedeutung" a.minor [src_286_3_1_1]]]

def Annex.rule_286_3_1_2 (a : Annex) : Guard :=
  .all [a.scope src_286_3_1_2,
    .any [.all [a.noOmission "11", a.noOmission "11b"],
          .fact "Die Angaben sind geeignet, der Gesellschaft oder dem anderen Unternehmen einen erheblichen Nachteil zuzufügen" a.disadvantage [src_286_3_1_2]]]

def Annex.rule_286_4_1 (a : Annex) : Guard :=
  .all [a.scope src_286_4_1,
    .any [.all [a.noOmission "9a", a.noOmission "9b"],
          .all [.neg (.fact "Die Gesellschaft ist eine börsennotierte Aktiengesellschaft" a.listedAg [src_286_4_1]),
                .fact "Anhand der Angaben lassen sich die Bezüge eines Mitglieds dieser Organe feststellen" a.identifiable [src_286_4_1]]]]


/-! #### § 288 -/

def Annex.rule_288_1_1_1 (a : Annex) : Guard :=
  .all [a.scope src_288_1_1_1,
    .any [.check "Es ist keine veranlasste Angabe unterblieben" a.omitted.isEmpty,
          .all [.fact "Die Gesellschaft ist klein (§ 267 Absatz 1)" a.small [src_288_1_1_1],
                .check "Alle unterbliebenen Angaben gehören zu denen, die kleine Gesellschaften nicht zu machen brauchen" (a.omitted.all smallRelieved)]]]

def Annex.rule_288_1_1_2 (a : Annex) : Guard :=
  .all [a.scope src_288_1_1_2,
    .any [.check "Die durchschnittliche Zahl der Arbeitnehmer ist nach Gruppen getrennt angegeben" a.byGroup,
          .fact "Die Gesellschaft ist klein (§ 267 Absatz 1)" a.small [src_288_1_1_2]]]

def Annex.rule_288_1_1_3 (a : Annex) : Guard :=
  .all [a.scope src_288_1_1_3,
    .any [a.noOmission "14a.ort",
          .fact "Die Gesellschaft ist klein (§ 267 Absatz 1)" a.small [src_288_1_1_3]]]

def Annex.rule_288_2_1 (a : Annex) : Guard :=
  .all [a.scope src_288_2_1,
    .any [.check "Keine der Angaben nach den Nummern 4, 29 und 32 ist unterblieben" (a.omitted.all fun k => !mediumKeys.contains k),
          .fact "Die Gesellschaft ist mittelgroß (§ 267 Absatz 2)" a.medium [src_288_2_1],
          .fact "Die Gesellschaft ist klein (§ 267 Absatz 1)" a.small [src_288_2_1]]]

def Annex.rule_288_2_2 (a : Annex) : Guard :=
  .all [a.scope src_288_2_2,
    .any [a.noOmission "17",
          .neg (.fact "Die Gesellschaft ist mittelgroß (§ 267 Absatz 2)" a.medium [src_288_2_2]),
          .neg (.fact "Die Wirtschaftsprüferkammer hat die Angabe schriftlich angefordert" a.wpkRequest [src_288_2_2]),
          .check "Die Angabe ist der Wirtschaftsprüferkammer übermittelt worden" a.wpkSent]]

def Annex.rule_288_2_3 (a : Annex) : Guard :=
  .all [a.scope src_288_2_3,
    .any [a.noOmission "21",
          .all [.fact "Die Gesellschaft ist mittelgroß (§ 267 Absatz 2)" a.medium [src_288_2_3],
                .neg (.fact "Die Geschäfte sind direkt oder indirekt mit einem Gesellschafter, einem Beteiligungsunternehmen oder Organmitgliedern abgeschlossen worden" a.related [src_288_2_3])]]]


/-! #### § 289 -/

def Annex.rule_289_1_1 (a : Annex) : Guard :=
  a.duty src_289_1_1 [(a.reportDue, "Die Gesellschaft hat einen Lagebericht aufzustellen")] ["289.1.1"] []

def Annex.rule_289_1_2 (a : Annex) : Guard :=
  a.duty src_289_1_2 [(a.reportDue, "Die Gesellschaft hat einen Lagebericht aufzustellen")] ["289.1.2"] []

def Annex.rule_289_1_3 (a : Annex) : Guard :=
  a.duty src_289_1_3 [(a.reportDue, "Die Gesellschaft hat einen Lagebericht aufzustellen")] ["289.1.3"] []

def Annex.rule_289_1_4 (a : Annex) : Guard :=
  a.duty src_289_1_4 [(a.reportDue, "Die Gesellschaft hat einen Lagebericht aufzustellen")] ["289.1.4"] []

def Annex.rule_289_1_5 (a : Annex) : Guard :=
  a.duty src_289_1_5 [(a.reportDue, "Die Gesellschaft hat einen Lagebericht aufzustellen"), (a.tr "289.1.5", "Die Gesellschaft begibt als Inlandsemittent Wertpapiere und ist keine Kapitalgesellschaft im Sinne des § 327a")] ["289.1.5"] []

def Annex.rule_289_2_1_1 (a : Annex) : Guard :=
  a.duty src_289_2_1_1 [(a.reportDue, "Die Gesellschaft hat einen Lagebericht aufzustellen"), (a.tr "289.2.1", "Die Gesellschaft verwendet Finanzinstrumente und die Angaben sind für die Beurteilung der Lage oder der voraussichtlichen Entwicklung von Belang")] ["289.2.1"] []

def Annex.rule_289_2_1_2 (a : Annex) : Guard :=
  a.duty src_289_2_1_2 [(a.reportDue, "Die Gesellschaft hat einen Lagebericht aufzustellen")] ["289.2.2"] []

def Annex.rule_289_2_1_3 (a : Annex) : Guard :=
  a.duty src_289_2_1_3 [(a.reportDue, "Die Gesellschaft hat einen Lagebericht aufzustellen"), (a.tr "289.2.3", "Es bestehen Zweigniederlassungen der Gesellschaft")] ["289.2.3"] []

def Annex.rule_289_3_1 (a : Annex) : Guard :=
  a.duty src_289_3_1 [(a.reportDue, "Die Gesellschaft hat einen Lagebericht aufzustellen"), (a.tr "289.3.1", "Die Gesellschaft ist groß (§ 267 Absatz 3) und nichtfinanzielle Leistungsindikatoren sind für das Verständnis des Geschäftsverlaufs oder der Lage von Bedeutung")] ["289.3.1"] []

def Annex.rule_289_4_1 (a : Annex) : Guard :=
  a.duty src_289_4_1 [(a.reportDue, "Die Gesellschaft hat einen Lagebericht aufzustellen"), (a.tr "289.4.1", "Die Gesellschaft ist kapitalmarktorientiert im Sinne des § 264d")] ["289.4.1"] []


/-! #### § 289a -/

def Annex.rule_289a_x_1_1 (a : Annex) : Guard :=
  a.duty src_289a_x_1_1 [(a.market, "Die Gesellschaft ist eine Aktiengesellschaft oder Kommanditgesellschaft auf Aktien, die einen organisierten Markt durch stimmberechtigte Aktien in Anspruch nimmt"), (a.reportDue, "Die Gesellschaft hat einen Lagebericht aufzustellen")] ["289a.1"] []

def Annex.rule_289a_x_1_2 (a : Annex) : Guard :=
  a.duty src_289a_x_1_2 [(a.market, "Die Gesellschaft ist eine Aktiengesellschaft oder Kommanditgesellschaft auf Aktien, die einen organisierten Markt durch stimmberechtigte Aktien in Anspruch nimmt"), (a.reportDue, "Die Gesellschaft hat einen Lagebericht aufzustellen"), (a.tr "289a.2", "Es bestehen Beschränkungen, die Stimmrechte oder die Übertragung von Aktien betreffen und dem Vorstand bekannt sind")] ["289a.2"] []

def Annex.rule_289a_x_1_3 (a : Annex) : Guard :=
  a.duty src_289a_x_1_3 [(a.market, "Die Gesellschaft ist eine Aktiengesellschaft oder Kommanditgesellschaft auf Aktien, die einen organisierten Markt durch stimmberechtigte Aktien in Anspruch nimmt"), (a.reportDue, "Die Gesellschaft hat einen Lagebericht aufzustellen"), (a.tr "289a.3", "Es bestehen direkte oder indirekte Beteiligungen, die 10 Prozent der Stimmrechte überschreiten")] ["289a.3"] []

def Annex.rule_289a_x_1_4 (a : Annex) : Guard :=
  a.duty src_289a_x_1_4 [(a.market, "Die Gesellschaft ist eine Aktiengesellschaft oder Kommanditgesellschaft auf Aktien, die einen organisierten Markt durch stimmberechtigte Aktien in Anspruch nimmt"), (a.reportDue, "Die Gesellschaft hat einen Lagebericht aufzustellen"), (a.tr "289a.4", "Es bestehen Aktien mit Sonderrechten, die Kontrollbefugnisse verleihen")] ["289a.4"] []

def Annex.rule_289a_x_1_5 (a : Annex) : Guard :=
  a.duty src_289a_x_1_5 [(a.market, "Die Gesellschaft ist eine Aktiengesellschaft oder Kommanditgesellschaft auf Aktien, die einen organisierten Markt durch stimmberechtigte Aktien in Anspruch nimmt"), (a.reportDue, "Die Gesellschaft hat einen Lagebericht aufzustellen"), (a.tr "289a.5", "Arbeitnehmer sind am Kapital beteiligt und üben ihre Kontrollrechte nicht unmittelbar aus")] ["289a.5"] []

def Annex.rule_289a_x_1_6 (a : Annex) : Guard :=
  a.duty src_289a_x_1_6 [(a.market, "Die Gesellschaft ist eine Aktiengesellschaft oder Kommanditgesellschaft auf Aktien, die einen organisierten Markt durch stimmberechtigte Aktien in Anspruch nimmt"), (a.reportDue, "Die Gesellschaft hat einen Lagebericht aufzustellen")] ["289a.6"] []

def Annex.rule_289a_x_1_7 (a : Annex) : Guard :=
  a.duty src_289a_x_1_7 [(a.market, "Die Gesellschaft ist eine Aktiengesellschaft oder Kommanditgesellschaft auf Aktien, die einen organisierten Markt durch stimmberechtigte Aktien in Anspruch nimmt"), (a.reportDue, "Die Gesellschaft hat einen Lagebericht aufzustellen")] ["289a.7"] []

def Annex.rule_289a_x_1_8 (a : Annex) : Guard :=
  a.duty src_289a_x_1_8 [(a.market, "Die Gesellschaft ist eine Aktiengesellschaft oder Kommanditgesellschaft auf Aktien, die einen organisierten Markt durch stimmberechtigte Aktien in Anspruch nimmt"), (a.reportDue, "Die Gesellschaft hat einen Lagebericht aufzustellen"), (a.tr "289a.8", "Es bestehen wesentliche Vereinbarungen unter der Bedingung eines Kontrollwechsels infolge eines Übernahmeangebots")] ["289a.8"] []

def Annex.rule_289a_x_1_9 (a : Annex) : Guard :=
  a.duty src_289a_x_1_9 [(a.market, "Die Gesellschaft ist eine Aktiengesellschaft oder Kommanditgesellschaft auf Aktien, die einen organisierten Markt durch stimmberechtigte Aktien in Anspruch nimmt"), (a.reportDue, "Die Gesellschaft hat einen Lagebericht aufzustellen"), (a.tr "289a.9", "Es bestehen Entschädigungsvereinbarungen für den Fall eines Übernahmeangebots mit Vorstandsmitgliedern oder Arbeitnehmern")] ["289a.9"] []

def Annex.findings284 (a : Annex) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "items-explained-in-order-of-the-balance-sheet" [src_284_1_1] "Die vorgeschriebenen Angaben zu den Posten stehen im Anhang in der Reihenfolge der Posten" a.rule_284_1_1,
   b "optional-items-explained-in-annex" [src_284_1_2] "Die in Ausübung eines Wahlrechts nicht in Bilanz oder Gewinn- und Verlustrechnung aufgenommenen Angaben stehen im Anhang" a.rule_284_1_2,
   b "methods-applied-stated" [src_284_2_1_1] "Die angewandten Bilanzierungs- und Bewertungsmethoden sind angegeben" a.rule_284_2_1_1,
   b "deviations-stated-justified-and-quantified" [src_284_2_1_2] "Abweichungen sind angegeben, begründet und in ihrem Einfluss auf die Lage gesondert dargestellt" a.rule_284_2_1_2,
   b "valuation-differences-lump-sum" [src_284_2_1_3] "Die Unterschiedsbeträge bei vereinfachter Bewertung sind pauschal je Gruppe ausgewiesen" a.rule_284_2_1_3,
   b "interest-in-production-cost-stated" [src_284_2_1_4] "Die Angaben über die Einbeziehung von Fremdkapitalzinsen in die Herstellungskosten sind gemacht" a.rule_284_2_1_4,
   b "fixed-asset-development-shown-separately" [src_284_3_1] "Die Entwicklung der Posten des Anlagevermögens ist gesondert aufgegliedert" a.rule_284_3_1,
   b "movements-listed-from-total-cost" [src_284_3_2] "Zugänge, Abgänge, Umbuchungen, Zuschreibungen und Abschreibungen sind ausgehend von den gesamten Kosten aufgeführt" a.rule_284_3_2,
   b "depreciation-at-start-and-end" [src_284_3_3_1] "Die Abschreibungen sind in gesamter Höhe zu Beginn und Ende des Geschäftsjahrs angegeben" a.rule_284_3_3_1,
   b "depreciation-of-the-year" [src_284_3_3_2] "Die im Geschäftsjahr vorgenommenen Abschreibungen sind angegeben" a.rule_284_3_3_2,
   b "depreciation-changes-from-movements" [src_284_3_3_3] "Änderungen der Abschreibungen im Zusammenhang mit Zu- und Abgängen und Umbuchungen sind angegeben" a.rule_284_3_3_3,
   b "capitalised-interest-per-item" [src_284_3_4] "Der aktivierte Zinsbetrag ist für jeden Posten des Anlagevermögens angegeben" a.rule_284_3_4]

def Annex.findings285 (a : Annex) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "liabilities-by-term-and-security" [src_285_x_1_1] "Die Angabe nach § 285 Nummer 1 (Verbindlichkeiten nach Restlaufzeit und Sicherheiten) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_1,
   b "liabilities-per-balance-sheet-item" [src_285_x_1_2] "Die Angabe nach § 285 Nummer 2 (Aufgliederung der Verbindlichkeitenangaben nach Posten) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_2,
   b "off-balance-sheet-transactions" [src_285_x_1_3] "Die Angabe nach § 285 Nummer 3 (nicht in der Bilanz enthaltene Geschäfte) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_3,
   b "other-financial-commitments" [src_285_x_1_3a] "Die Angabe nach § 285 Nummer 3a (sonstige finanzielle Verpflichtungen) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_3a,
   b "revenue-breakdown" [src_285_x_1_4] "Die Angabe nach § 285 Nummer 4 (Aufgliederung der Umsatzerlöse) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_4,
   b "average-number-of-employees" [src_285_x_1_7] "Die Angabe nach § 285 Nummer 7 (durchschnittliche Zahl der Arbeitnehmer) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_7,
   b "cost-of-sales-method-material-and-personnel" [src_285_x_1_8] "Die Angabe nach § 285 Nummer 8 (Material- und Personalaufwand beim Umsatzkostenverfahren) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_8,
   b "organ-members-remuneration-and-loans" [src_285_x_1_9] "Die Angabe nach § 285 Nummer 9 (Bezüge, Kredite und Haftungsverhältnisse der Organmitglieder) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_9,
   b "organ-members-named" [src_285_x_1_10] "Die Angabe nach § 285 Nummer 10 (Mitglieder des Geschäftsführungsorgans und des Aufsichtsrats) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_10,
   b "shareholdings" [src_285_x_1_11] "Die Angabe nach § 285 Nummer 11 (Beteiligungen) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_11,
   b "unlimited-liability-partner" [src_285_x_1_11a] "Die Angabe nach § 285 Nummer 11a (Unternehmen, für die die Gesellschaft unbeschränkt haftet) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_11a,
   b "listed-holdings-in-large-companies" [src_285_x_1_11b] "Die Angabe nach § 285 Nummer 11b (Beteiligungen börsennotierter Gesellschaften an großen Kapitalgesellschaften) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_11b,
   b "other-provisions-explained" [src_285_x_1_12] "Die Angabe nach § 285 Nummer 12 (Erläuterung sonstiger Rückstellungen) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_12,
   b "goodwill-amortisation-period" [src_285_x_1_13] "Die Angabe nach § 285 Nummer 13 (Abschreibungszeitraum des Geschäfts- oder Firmenwerts) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_13,
   b "parent-of-largest-group" [src_285_x_1_14] "Die Angabe nach § 285 Nummer 14 (Mutterunternehmen des größten Konzernkreises) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_14,
   b "parent-of-smallest-group" [src_285_x_1_14a] "Die Angabe nach § 285 Nummer 14a (Mutterunternehmen des kleinsten Konzernkreises) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_14a,
   b "general-partners-of-a-partnership" [src_285_x_1_15] "Die Angabe nach § 285 Nummer 15 (persönlich haftende Gesellschafter der Personenhandelsgesellschaft) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_15,
   b "participation-rights-and-options" [src_285_x_1_15a] "Die Angabe nach § 285 Nummer 15a (Genussrechte, Optionen und vergleichbare Rechte) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_15a,
   b "corporate-governance-declaration" [src_285_x_1_16] "Die Angabe nach § 285 Nummer 16 (Erklärung nach § 161 des Aktiengesetzes) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_16,
   b "auditor-fees" [src_285_x_1_17] "Die Angabe nach § 285 Nummer 17 (Gesamthonorar des Abschlussprüfers) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_17,
   b "financial-assets-above-fair-value" [src_285_x_1_18] "Die Angabe nach § 285 Nummer 18 (Finanzanlagen über dem beizulegenden Zeitwert) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_18,
   b "derivatives-not-at-fair-value" [src_285_x_1_19] "Die Angabe nach § 285 Nummer 19 (derivative Finanzinstrumente ohne Zeitwertbilanzierung) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_19,
   b "financial-instruments-at-fair-value" [src_285_x_1_20] "Die Angabe nach § 285 Nummer 20 (zum beizulegenden Zeitwert bewertete Finanzinstrumente) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_20,
   b "related-party-transactions" [src_285_x_1_21] "Die Angabe nach § 285 Nummer 21 (Geschäfte mit nahe stehenden Unternehmen und Personen) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_21,
   b "research-and-development-costs" [src_285_x_1_22] "Die Angabe nach § 285 Nummer 22 (Forschungs- und Entwicklungskosten) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_22,
   b "hedging-units" [src_285_x_1_23] "Die Angabe nach § 285 Nummer 23 (Bewertungseinheiten) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_23,
   b "pension-provisions-method-and-assumptions" [src_285_x_1_24] "Die Angabe nach § 285 Nummer 24 (Berechnungsverfahren und Annahmen der Pensionsrückstellungen) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_24,
   b "offset-of-assets-and-liabilities" [src_285_x_1_25] "Die Angabe nach § 285 Nummer 25 (Verrechnung von Vermögensgegenständen und Schulden) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_25,
   b "investment-fund-holdings" [src_285_x_1_26] "Die Angabe nach § 285 Nummer 26 (Anteile an Investmentvermögen) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_26,
   b "reasons-for-risk-assessment" [src_285_x_1_27] "Die Angabe nach § 285 Nummer 27 (Gründe der Risikoeinschätzung bei Haftungsverhältnissen) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_27,
   b "amounts-blocked-for-distribution" [src_285_x_1_28] "Die Angabe nach § 285 Nummer 28 (ausschüttungsgesperrte Beträge) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_28,
   b "deferred-tax-basis-and-rates" [src_285_x_1_29] "Die Angabe nach § 285 Nummer 29 (Grundlagen und Steuersätze latenter Steuern) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_29,
   b "deferred-tax-balances" [src_285_x_1_30] "Die Angabe nach § 285 Nummer 30 (latente Steuersalden und ihre Änderungen) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_30,
   b "minimum-tax-expense" [src_285_x_1_30a] "Die Angabe nach § 285 Nummer 30a (Steueraufwand nach dem Mindeststeuergesetz) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_30a,
   b "exceptional-income-and-expenses" [src_285_x_1_31] "Die Angabe nach § 285 Nummer 31 (außergewöhnliche Erträge und Aufwendungen) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_31,
   b "income-and-expenses-of-other-years" [src_285_x_1_32] "Die Angabe nach § 285 Nummer 32 (periodenfremde Erträge und Aufwendungen) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_32,
   b "events-after-the-balance-sheet-date" [src_285_x_1_33] "Die Angabe nach § 285 Nummer 33 (Vorgänge nach dem Schluss des Geschäftsjahrs) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_33,
   b "appropriation-of-result" [src_285_x_1_34] "Die Angabe nach § 285 Nummer 34 (Ergebnisverwendung) ist gemacht, nicht veranlasst oder befreit" a.rule_285_x_1_34]

def Annex.findings286 (a : Annex) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "reporting-omitted-for-state-welfare" [src_286_1_1] "Die Berichterstattung unterbleibt, soweit das Wohl des Bundes oder eines Landes es erfordert" a.rule_286_1_1,
   b "revenue-breakdown-may-be-omitted-for-serious-disadvantage" [src_286_2_1] "Die Aufgliederung der Umsatzerlöse unterbleibt nur bei erheblichem Nachteil" a.rule_286_2_1,
   b "use-of-the-exception-stated-in-annex" [src_286_2_1b] "Die Anwendung der Ausnahmeregelung ist im Anhang angegeben" a.rule_286_2_1b,
   b "holdings-omitted-as-minor" [src_286_3_1_1] "Die Angaben zu Beteiligungen unterbleiben nur wegen untergeordneter Bedeutung" a.rule_286_3_1_1,
   b "holdings-omitted-for-serious-disadvantage" [src_286_3_1_2] "Die Angaben zu Beteiligungen unterbleiben nur bei erheblichem Nachteil" a.rule_286_3_1_2,
   b "total-remuneration-omitted-if-individual-pay-identifiable" [src_286_4_1] "Die Gesamtbezüge der Organmitglieder unterbleiben nur bei nicht börsennotierten Gesellschaften und feststellbaren Einzelbezügen" a.rule_286_4_1]

def Annex.findings288 (a : Annex) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "small-companies-need-not-give-listed-items" [src_288_1_1_1] "Kleine Gesellschaften unterlassen nur Angaben, die sie nicht zu machen brauchen" a.rule_288_1_1_1,
   b "small-companies-need-no-split-by-groups" [src_288_1_1_2] "Kleine Gesellschaften brauchen die Zahl der Arbeitnehmer nicht nach Gruppen zu trennen" a.rule_288_1_1_2,
   b "small-companies-need-not-name-place-of-group-accounts" [src_288_1_1_3] "Kleine Gesellschaften brauchen den Ort des Konzernabschlusses nicht anzugeben" a.rule_288_1_1_3,
   b "medium-companies-need-not-give-items-4-29-32" [src_288_2_1] "Mittelgroße Gesellschaften unterlassen nur die Angaben nach den Nummern 4, 29 und 32" a.rule_288_2_1,
   b "medium-companies-transmit-auditor-fees-on-request" [src_288_2_2] "Die mittelgroße Gesellschaft übermittelt das Prüferhonorar der Wirtschaftsprüferkammer auf Anforderung" a.rule_288_2_2,
   b "medium-companies-give-related-party-items-only-for-insiders" [src_288_2_3] "Mittelgroße Gesellschaften unterlassen die Angaben zu nahe stehenden Personen nur, wenn die Geschäfte nicht mit Insidern geschlossen wurden" a.rule_288_2_3]

def Annex.findings289 (a : Annex) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "business-course-and-position-true-and-fair" [src_289_1_1] "Geschäftsverlauf und Lage sind so dargestellt, dass ein den tatsächlichen Verhältnissen entsprechendes Bild vermittelt wird" a.rule_289_1_1,
   b "balanced-and-comprehensive-analysis" [src_289_1_2] "Der Lagebericht enthält eine ausgewogene und umfassende Analyse des Geschäftsverlaufs und der Lage" a.rule_289_1_2,
   b "financial-performance-indicators-explained" [src_289_1_3] "Die bedeutsamsten finanziellen Leistungsindikatoren sind einbezogen und erläutert" a.rule_289_1_3,
   b "expected-development-with-opportunities-and-risks" [src_289_1_4] "Die voraussichtliche Entwicklung ist mit ihren Chancen und Risiken beurteilt und erläutert" a.rule_289_1_4,
   b "issuers-organ-members-affirm-the-report" [src_289_1_5] "Die Organmitglieder haben die Richtigkeit des Lageberichts schriftlich versichert" a.rule_289_1_5,
   b "financial-instrument-risk-management" [src_289_2_1_1] "Risikomanagement und Risiken beim Einsatz von Finanzinstrumenten sind dargestellt" a.rule_289_2_1_1,
   b "research-and-development" [src_289_2_1_2] "Der Bereich Forschung und Entwicklung ist behandelt" a.rule_289_2_1_2,
   b "branch-offices" [src_289_2_1_3] "Die bestehenden Zweigniederlassungen sind behandelt" a.rule_289_2_1_3,
   b "large-companies-report-non-financial-indicators" [src_289_3_1] "Die große Gesellschaft erläutert die nichtfinanziellen Leistungsindikatoren" a.rule_289_3_1,
   b "capital-market-companies-describe-internal-control-system" [src_289_4_1] "Das interne Kontroll- und Risikomanagementsystem im Rechnungslegungsprozess ist beschrieben" a.rule_289_4_1]

def Annex.findings289a (a : Annex) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "composition-of-subscribed-capital" [src_289a_x_1_1] "Die Angabe nach § 289a Nummer 1 (Zusammensetzung des gezeichneten Kapitals) ist gemacht, nicht veranlasst oder befreit" a.rule_289a_x_1_1,
   b "restrictions-on-voting-rights-and-transfer" [src_289a_x_1_2] "Die Angabe nach § 289a Nummer 2 (Beschränkungen von Stimmrechten und Übertragung) ist gemacht, nicht veranlasst oder befreit" a.rule_289a_x_1_2,
   b "holdings-above-ten-percent" [src_289a_x_1_3] "Die Angabe nach § 289a Nummer 3 (Beteiligungen über 10 Prozent der Stimmrechte) ist gemacht, nicht veranlasst oder befreit" a.rule_289a_x_1_3,
   b "shares-with-special-control-rights" [src_289a_x_1_4] "Die Angabe nach § 289a Nummer 4 (Aktien mit Sonderrechten) ist gemacht, nicht veranlasst oder befreit" a.rule_289a_x_1_4,
   b "control-of-employee-voting-rights" [src_289a_x_1_5] "Die Angabe nach § 289a Nummer 5 (Stimmrechtskontrolle bei Arbeitnehmerbeteiligung) ist gemacht, nicht veranlasst oder befreit" a.rule_289a_x_1_5,
   b "appointment-and-amendment-rules" [src_289a_x_1_6] "Die Angabe nach § 289a Nummer 6 (Vorschriften über Ernennung und Satzungsänderung) ist gemacht, nicht veranlasst oder befreit" a.rule_289a_x_1_6,
   b "powers-of-the-board-to-issue-or-buy-back-shares" [src_289a_x_1_7] "Die Angabe nach § 289a Nummer 7 (Befugnisse des Vorstands zur Ausgabe und zum Rückkauf von Aktien) ist gemacht, nicht veranlasst oder befreit" a.rule_289a_x_1_7,
   b "change-of-control-agreements" [src_289a_x_1_8] "Die Angabe nach § 289a Nummer 8 (Vereinbarungen unter der Bedingung eines Kontrollwechsels) ist gemacht, nicht veranlasst oder befreit" a.rule_289a_x_1_8,
   b "compensation-agreements-on-takeover" [src_289a_x_1_9] "Die Angabe nach § 289a Nummer 9 (Entschädigungsvereinbarungen für den Fall eines Übernahmeangebots) ist gemacht, nicht veranlasst oder befreit" a.rule_289a_x_1_9]


namespace Examples

def evaluation : Moment := ⟨date("2026-12-12"), 0⟩
def ctx : Ctx :=
  { name := "Anhang und Lagebericht 2025", atTime := evaluation, pinnedVersionApplies := .yes, capitalCompany := .yes }

/-- Alle geführten Schlüssel. -/
def allKeys : List String :=
  ["284.1", "284.1w", "284.2.1", "284.2.2", "284.2.2.begruendung", "284.2.2.einfluss", "284.2.3", "284.2.4", "284.3.1", "284.3.2", "284.3.3.1", "284.3.3.2", "284.3.3.3", "284.3.4", "1", "2", "3", "3a", "4", "7", "8", "9a", "9b", "9c", "10", "11", "11a", "11b", "12", "13", "14", "14a", "15", "15a", "16", "17", "18", "19", "20", "21", "22", "23", "24", "25", "26", "27", "28", "29", "30", "30a", "31", "32", "33", "34", "289.1.1", "289.1.2", "289.1.3", "289.1.4", "289.1.5", "289.2.1", "289.2.2", "289.2.3", "289.3.1", "289.4.1", "289a.1", "289a.2", "289a.3", "289a.4", "289a.5", "289a.6", "289a.7", "289a.8", "289a.9", "14a.ort"]

/-- Große, börsennotierte Gesellschaft: Jede Angabe ist veranlasst und gemacht, keine Befreiung greift. -/
def full : Annex :=
  { ctx with
    small := .no, medium := .no, listedAg := .yes, reportDue := .yes, market := .yes,
    trig := allKeys.map fun k => (k, Evidence.yes), given := allKeys, shownRanks := [1, 2, 3], byGroup := true,
    welfare := .no, disadvantage := .no, minor := .no, identifiable := .no, related := .yes, wpkRequest := .no }

/-! #### § 284 -/

theorem annex_explains_items_methods_deviations_and_development_of_fixed_assets :
    (full.rule_284_1_1.established &&
    (full.without "284.1").rule_284_1_1.established false &&
    ((full.without "284.1").withTrig "284.1" .no).rule_284_1_1.established &&
    !(((full.without "284.1").withTrig "284.1" .unknown).rule_284_1_1.established) &&
    ({ full with pinnedVersionApplies := .no } : Annex).rule_284_1_1.established false &&
    full.rule_284_1_2.established &&
    (full.without "284.1w").rule_284_1_2.established false &&
    ((full.without "284.1w").withTrig "284.1w" .no).rule_284_1_2.established &&
    !(((full.without "284.1w").withTrig "284.1w" .unknown).rule_284_1_2.established) &&
    ({ full with capitalCompany := .no } : Annex).rule_284_1_2.established false &&
    full.rule_284_2_1_1.established &&
    (full.without "284.2.1").rule_284_2_1_1.established false &&
    full.rule_284_2_1_2.established &&
    (full.without "284.2.2").rule_284_2_1_2.established false &&
    (full.without "284.2.2.begruendung").rule_284_2_1_2.established false &&
    (full.without "284.2.2.einfluss").rule_284_2_1_2.established false &&
    ((full.without "284.2.2").withTrig "284.2.2" .no).rule_284_2_1_2.established &&
    !(((full.without "284.2.2").withTrig "284.2.2" .unknown).rule_284_2_1_2.established) &&
    full.rule_284_2_1_3.established &&
    (full.without "284.2.3").rule_284_2_1_3.established false &&
    ((full.without "284.2.3").withTrig "284.2.3" .no).rule_284_2_1_3.established &&
    !(((full.without "284.2.3").withTrig "284.2.3" .unknown).rule_284_2_1_3.established) &&
    full.rule_284_2_1_4.established &&
    (full.without "284.2.4").rule_284_2_1_4.established false &&
    ((full.without "284.2.4").withTrig "284.2.4" .no).rule_284_2_1_4.established &&
    !(((full.without "284.2.4").withTrig "284.2.4" .unknown).rule_284_2_1_4.established) &&
    full.rule_284_3_1.established &&
    (full.without "284.3.1").rule_284_3_1.established false &&
    ((full.without "284.3.1").withTrig "284.3.1" .no).rule_284_3_1.established &&
    !(((full.without "284.3.1").withTrig "284.3.1" .unknown).rule_284_3_1.established) &&
    full.rule_284_3_2.established &&
    (full.without "284.3.2").rule_284_3_2.established false &&
    ((full.without "284.3.2").withTrig "284.3.2" .no).rule_284_3_2.established &&
    !(((full.without "284.3.2").withTrig "284.3.2" .unknown).rule_284_3_2.established) &&
    full.rule_284_3_3_1.established &&
    (full.without "284.3.3.1").rule_284_3_3_1.established false &&
    ((full.without "284.3.3.1").withTrig "284.3.3.1" .no).rule_284_3_3_1.established &&
    !(((full.without "284.3.3.1").withTrig "284.3.3.1" .unknown).rule_284_3_3_1.established) &&
    full.rule_284_3_3_2.established &&
    (full.without "284.3.3.2").rule_284_3_3_2.established false &&
    ((full.without "284.3.3.2").withTrig "284.3.3.2" .no).rule_284_3_3_2.established &&
    !(((full.without "284.3.3.2").withTrig "284.3.3.2" .unknown).rule_284_3_3_2.established) &&
    full.rule_284_3_3_3.established &&
    (full.without "284.3.3.3").rule_284_3_3_3.established false &&
    ((full.without "284.3.3.3").withTrig "284.3.3.3" .no).rule_284_3_3_3.established &&
    !(((full.without "284.3.3.3").withTrig "284.3.3.3" .unknown).rule_284_3_3_3.established) &&
    full.rule_284_3_4.established &&
    (full.without "284.3.4").rule_284_3_4.established false &&
    ((full.without "284.3.4").withTrig "284.3.4" .no).rule_284_3_4.established &&
    !(((full.without "284.3.4").withTrig "284.3.4" .unknown).rule_284_3_4.established) &&
    ({ full with shownRanks := [2, 1, 3] } : Annex).rule_284_1_1.established false &&
    ({ full with shownRanks := [] } : Annex).rule_284_1_1.established &&
    (({ full with small := .yes } : Annex).withoutAll ["284.2.3", "284.3.1", "284.3.2", "284.3.3.1", "284.3.3.2", "284.3.3.3", "284.3.4"]).rule_284_3_1.established &&
    (({ full with small := .yes } : Annex).without "284.2.1").rule_284_2_1_1.established false &&
    (({ full with medium := .yes } : Annex).without "284.3.1").rule_284_3_1.established false &&
    (({ full with small := .yes } : Annex).without "284.2.3").rule_284_2_1_3.established &&
    !((({ full with small := .unknown } : Annex).without "284.2.3").rule_284_2_1_3.established)) = true := by
  decide +kernel

/-! #### § 285 -/

theorem additional_disclosures_follow_their_triggers_first_half :
    (full.rule_285_x_1_1.established &&
    (full.without "1").rule_285_x_1_1.established false &&
    ((full.without "1").withTrig "1" .no).rule_285_x_1_1.established &&
    !(((full.without "1").withTrig "1" .unknown).rule_285_x_1_1.established) &&
    ({ full with pinnedVersionApplies := .no } : Annex).rule_285_x_1_1.established false &&
    full.rule_285_x_1_2.established &&
    (full.without "2").rule_285_x_1_2.established false &&
    ((full.without "2").withTrig "2" .no).rule_285_x_1_2.established &&
    !(((full.without "2").withTrig "2" .unknown).rule_285_x_1_2.established) &&
    ({ full with capitalCompany := .no } : Annex).rule_285_x_1_2.established false &&
    full.rule_285_x_1_3.established &&
    (full.without "3").rule_285_x_1_3.established false &&
    ((full.without "3").withTrig "3" .no).rule_285_x_1_3.established &&
    !(((full.without "3").withTrig "3" .unknown).rule_285_x_1_3.established) &&
    full.rule_285_x_1_3a.established &&
    (full.without "3a").rule_285_x_1_3a.established false &&
    ((full.without "3a").withTrig "3a" .no).rule_285_x_1_3a.established &&
    !(((full.without "3a").withTrig "3a" .unknown).rule_285_x_1_3a.established) &&
    full.rule_285_x_1_4.established &&
    (full.without "4").rule_285_x_1_4.established false &&
    ((full.without "4").withTrig "4" .no).rule_285_x_1_4.established &&
    !(((full.without "4").withTrig "4" .unknown).rule_285_x_1_4.established) &&
    full.rule_285_x_1_7.established &&
    (full.without "7").rule_285_x_1_7.established false &&
    full.rule_285_x_1_8.established &&
    (full.without "8").rule_285_x_1_8.established false &&
    ((full.without "8").withTrig "8" .no).rule_285_x_1_8.established &&
    !(((full.without "8").withTrig "8" .unknown).rule_285_x_1_8.established) &&
    full.rule_285_x_1_9.established &&
    (full.without "9a").rule_285_x_1_9.established false &&
    (full.without "9b").rule_285_x_1_9.established false &&
    (full.without "9c").rule_285_x_1_9.established false &&
    full.rule_285_x_1_10.established &&
    (full.without "10").rule_285_x_1_10.established false &&
    full.rule_285_x_1_11.established &&
    (full.without "11").rule_285_x_1_11.established false &&
    ((full.without "11").withTrig "11" .no).rule_285_x_1_11.established &&
    !(((full.without "11").withTrig "11" .unknown).rule_285_x_1_11.established) &&
    full.rule_285_x_1_11a.established &&
    (full.without "11a").rule_285_x_1_11a.established false &&
    ((full.without "11a").withTrig "11a" .no).rule_285_x_1_11a.established &&
    !(((full.without "11a").withTrig "11a" .unknown).rule_285_x_1_11a.established) &&
    full.rule_285_x_1_11b.established &&
    (full.without "11b").rule_285_x_1_11b.established false &&
    ((full.without "11b").withTrig "11b" .no).rule_285_x_1_11b.established &&
    !(((full.without "11b").withTrig "11b" .unknown).rule_285_x_1_11b.established) &&
    full.rule_285_x_1_12.established &&
    (full.without "12").rule_285_x_1_12.established false &&
    ((full.without "12").withTrig "12" .no).rule_285_x_1_12.established &&
    !(((full.without "12").withTrig "12" .unknown).rule_285_x_1_12.established) &&
    full.rule_285_x_1_13.established &&
    (full.without "13").rule_285_x_1_13.established false &&
    ((full.without "13").withTrig "13" .no).rule_285_x_1_13.established &&
    !(((full.without "13").withTrig "13" .unknown).rule_285_x_1_13.established) &&
    full.rule_285_x_1_14.established &&
    (full.without "14").rule_285_x_1_14.established false &&
    ((full.without "14").withTrig "14" .no).rule_285_x_1_14.established &&
    !(((full.without "14").withTrig "14" .unknown).rule_285_x_1_14.established) &&
    full.rule_285_x_1_14a.established &&
    (full.without "14a").rule_285_x_1_14a.established false &&
    ((full.without "14a").withTrig "14a" .no).rule_285_x_1_14a.established &&
    !(((full.without "14a").withTrig "14a" .unknown).rule_285_x_1_14a.established) &&
    full.rule_285_x_1_15.established &&
    (full.without "15").rule_285_x_1_15.established false &&
    ((full.without "15").withTrig "15" .no).rule_285_x_1_15.established &&
    !(((full.without "15").withTrig "15" .unknown).rule_285_x_1_15.established) &&
    full.rule_285_x_1_15a.established &&
    (full.without "15a").rule_285_x_1_15a.established false &&
    ((full.without "15a").withTrig "15a" .no).rule_285_x_1_15a.established &&
    !(((full.without "15a").withTrig "15a" .unknown).rule_285_x_1_15a.established) &&
    full.rule_285_x_1_16.established &&
    (full.without "16").rule_285_x_1_16.established false &&
    ((full.without "16").withTrig "16" .no).rule_285_x_1_16.established &&
    !(((full.without "16").withTrig "16" .unknown).rule_285_x_1_16.established)) = true := by
  decide +kernel

theorem additional_disclosures_follow_their_triggers_second_half :
    (full.rule_285_x_1_17.established &&
    (full.without "17").rule_285_x_1_17.established false &&
    ((full.without "17").withTrig "17" .no).rule_285_x_1_17.established &&
    !(((full.without "17").withTrig "17" .unknown).rule_285_x_1_17.established) &&
    ({ full with pinnedVersionApplies := .no } : Annex).rule_285_x_1_17.established false &&
    full.rule_285_x_1_18.established &&
    (full.without "18").rule_285_x_1_18.established false &&
    ((full.without "18").withTrig "18" .no).rule_285_x_1_18.established &&
    !(((full.without "18").withTrig "18" .unknown).rule_285_x_1_18.established) &&
    ({ full with capitalCompany := .no } : Annex).rule_285_x_1_18.established false &&
    full.rule_285_x_1_19.established &&
    (full.without "19").rule_285_x_1_19.established false &&
    ((full.without "19").withTrig "19" .no).rule_285_x_1_19.established &&
    !(((full.without "19").withTrig "19" .unknown).rule_285_x_1_19.established) &&
    full.rule_285_x_1_20.established &&
    (full.without "20").rule_285_x_1_20.established false &&
    ((full.without "20").withTrig "20" .no).rule_285_x_1_20.established &&
    !(((full.without "20").withTrig "20" .unknown).rule_285_x_1_20.established) &&
    full.rule_285_x_1_21.established &&
    (full.without "21").rule_285_x_1_21.established false &&
    ((full.without "21").withTrig "21" .no).rule_285_x_1_21.established &&
    !(((full.without "21").withTrig "21" .unknown).rule_285_x_1_21.established) &&
    full.rule_285_x_1_22.established &&
    (full.without "22").rule_285_x_1_22.established false &&
    ((full.without "22").withTrig "22" .no).rule_285_x_1_22.established &&
    !(((full.without "22").withTrig "22" .unknown).rule_285_x_1_22.established) &&
    full.rule_285_x_1_23.established &&
    (full.without "23").rule_285_x_1_23.established false &&
    ((full.without "23").withTrig "23" .no).rule_285_x_1_23.established &&
    !(((full.without "23").withTrig "23" .unknown).rule_285_x_1_23.established) &&
    full.rule_285_x_1_24.established &&
    (full.without "24").rule_285_x_1_24.established false &&
    ((full.without "24").withTrig "24" .no).rule_285_x_1_24.established &&
    !(((full.without "24").withTrig "24" .unknown).rule_285_x_1_24.established) &&
    full.rule_285_x_1_25.established &&
    (full.without "25").rule_285_x_1_25.established false &&
    ((full.without "25").withTrig "25" .no).rule_285_x_1_25.established &&
    !(((full.without "25").withTrig "25" .unknown).rule_285_x_1_25.established) &&
    full.rule_285_x_1_26.established &&
    (full.without "26").rule_285_x_1_26.established false &&
    ((full.without "26").withTrig "26" .no).rule_285_x_1_26.established &&
    !(((full.without "26").withTrig "26" .unknown).rule_285_x_1_26.established) &&
    full.rule_285_x_1_27.established &&
    (full.without "27").rule_285_x_1_27.established false &&
    ((full.without "27").withTrig "27" .no).rule_285_x_1_27.established &&
    !(((full.without "27").withTrig "27" .unknown).rule_285_x_1_27.established) &&
    full.rule_285_x_1_28.established &&
    (full.without "28").rule_285_x_1_28.established false &&
    ((full.without "28").withTrig "28" .no).rule_285_x_1_28.established &&
    !(((full.without "28").withTrig "28" .unknown).rule_285_x_1_28.established) &&
    full.rule_285_x_1_29.established &&
    (full.without "29").rule_285_x_1_29.established false &&
    ((full.without "29").withTrig "29" .no).rule_285_x_1_29.established &&
    !(((full.without "29").withTrig "29" .unknown).rule_285_x_1_29.established) &&
    full.rule_285_x_1_30.established &&
    (full.without "30").rule_285_x_1_30.established false &&
    ((full.without "30").withTrig "30" .no).rule_285_x_1_30.established &&
    !(((full.without "30").withTrig "30" .unknown).rule_285_x_1_30.established) &&
    full.rule_285_x_1_30a.established &&
    (full.without "30a").rule_285_x_1_30a.established false &&
    ((full.without "30a").withTrig "30a" .no).rule_285_x_1_30a.established &&
    !(((full.without "30a").withTrig "30a" .unknown).rule_285_x_1_30a.established) &&
    full.rule_285_x_1_31.established &&
    (full.without "31").rule_285_x_1_31.established false &&
    ((full.without "31").withTrig "31" .no).rule_285_x_1_31.established &&
    !(((full.without "31").withTrig "31" .unknown).rule_285_x_1_31.established) &&
    full.rule_285_x_1_32.established &&
    (full.without "32").rule_285_x_1_32.established false &&
    ((full.without "32").withTrig "32" .no).rule_285_x_1_32.established &&
    !(((full.without "32").withTrig "32" .unknown).rule_285_x_1_32.established) &&
    full.rule_285_x_1_33.established &&
    (full.without "33").rule_285_x_1_33.established false &&
    ((full.without "33").withTrig "33" .no).rule_285_x_1_33.established &&
    !(((full.without "33").withTrig "33" .unknown).rule_285_x_1_33.established) &&
    full.rule_285_x_1_34.established &&
    (full.without "34").rule_285_x_1_34.established false) = true := by
  decide +kernel

theorem numbered_disclosures_yield_to_exemptions_only_on_their_grounds :
    ((full.without "9a").rule_285_x_1_9.established false &&
    (full.without "9b").rule_285_x_1_9.established false &&
    (full.without "9c").rule_285_x_1_9.established false &&
    ((full.without "9c").withTrig "9c" .no).rule_285_x_1_9.established &&
    (full.without "14a.ort").rule_285_x_1_14a.established false &&
    (({ full with small := .yes } : Annex).without "14a.ort").rule_285_x_1_14a.established &&
    (({ full with small := .yes } : Annex).without "14a").rule_285_x_1_14a.established false &&
    ({ full with byGroup := false } : Annex).rule_285_x_1_7.established false &&
    ({ full with byGroup := false, small := .yes } : Annex).rule_285_x_1_7.established &&
    !(({ full with byGroup := false, small := .unknown } : Annex).rule_285_x_1_7.established) &&
    (({ full with small := .yes } : Annex).without "3").rule_285_x_1_3.established &&
    (({ full with small := .yes } : Annex).without "1").rule_285_x_1_1.established false &&
    (({ full with small := .yes } : Annex).without "11a").rule_285_x_1_11a.established &&
    (({ full with small := .yes } : Annex).without "16").rule_285_x_1_16.established false &&
    !((({ full with small := .unknown } : Annex).without "3").rule_285_x_1_3.established) &&
    (({ full with medium := .yes } : Annex).without "4").rule_285_x_1_4.established &&
    (({ full with medium := .yes } : Annex).without "29").rule_285_x_1_29.established &&
    (({ full with medium := .yes } : Annex).without "3").rule_285_x_1_3.established false &&
    (({ full with medium := .yes, related := .no } : Annex).without "21").rule_285_x_1_21.established &&
    (({ full with medium := .yes, related := .yes } : Annex).without "21").rule_285_x_1_21.established false &&
    !((({ full with medium := .yes, related := .unknown } : Annex).without "21").rule_285_x_1_21.established) &&
    (({ full with medium := .yes } : Annex).without "17").rule_285_x_1_17.established &&
    (({ full with medium := .yes, wpkRequest := .yes } : Annex).without "17").rule_285_x_1_17.established false &&
    (({ full with medium := .yes, wpkRequest := .yes, wpkSent := true } : Annex).without "17").rule_285_x_1_17.established &&
    (({ full with welfare := .yes, welfareKeys := ["3"] } : Annex).without "3").rule_285_x_1_3.established &&
    (({ full with welfare := .yes, welfareKeys := [] } : Annex).without "3").rule_285_x_1_3.established false &&
    (({ full with welfare := .no, welfareKeys := ["3"] } : Annex).without "3").rule_285_x_1_3.established false &&
    (({ full with disadvantage := .yes } : Annex).without "4").rule_285_x_1_4.established &&
    (({ full with disadvantage := .yes } : Annex).without "3").rule_285_x_1_3.established false &&
    (({ full with minor := .yes } : Annex).without "11").rule_285_x_1_11.established &&
    (({ full with minor := .yes } : Annex).without "11b").rule_285_x_1_11b.established &&
    (({ full with minor := .yes } : Annex).without "12").rule_285_x_1_12.established false &&
    (({ full with listedAg := .no, identifiable := .yes } : Annex).without "9a").rule_285_x_1_9.established &&
    (({ full with listedAg := .no, identifiable := .yes } : Annex).without "9c").rule_285_x_1_9.established false &&
    (({ full with listedAg := .yes, identifiable := .yes } : Annex).without "9a").rule_285_x_1_9.established false &&
    (({ full with listedAg := .no, identifiable := .no } : Annex).without "9b").rule_285_x_1_9.established false) = true := by
  decide +kernel

/-! #### § 286 -/

theorem protective_clauses_allow_omission_only_on_their_grounds :
    (full.rule_286_1_1.established &&
    full.rule_286_2_1.established &&
    full.rule_286_2_1b.established &&
    full.rule_286_3_1_1.established &&
    full.rule_286_3_1_2.established &&
    full.rule_286_4_1.established &&
    ({ full with welfare := .yes, welfareKeys := ["3"] } : Annex).rule_286_1_1.established false &&
    (({ full with welfare := .yes, welfareKeys := ["3"] } : Annex).without "3").rule_286_1_1.established &&
    !(({ full with welfare := .unknown, welfareKeys := ["3"] } : Annex).rule_286_1_1.established) &&
    ({ full with pinnedVersionApplies := .no } : Annex).rule_286_1_1.established false &&
    (full.without "4").rule_286_2_1.established false &&
    (({ full with disadvantage := .yes } : Annex).without "4").rule_286_2_1.established &&
    !((({ full with disadvantage := .unknown } : Annex).without "4").rule_286_2_1.established) &&
    (({ full with disadvantage := .yes } : Annex).without "4").rule_286_2_1b.established false &&
    (({ full with disadvantage := .yes, exceptionStated := true } : Annex).without "4").rule_286_2_1b.established &&
    (full.without "4").rule_286_2_1b.established &&
    !((({ full with disadvantage := .unknown } : Annex).without "4").rule_286_2_1b.established) &&
    (full.withoutAll ["11", "11b"]).rule_286_3_1_1.established false &&
    (({ full with minor := .yes } : Annex).withoutAll ["11", "11b"]).rule_286_3_1_1.established &&
    !((({ full with minor := .unknown } : Annex).withoutAll ["11", "11b"]).rule_286_3_1_1.established) &&
    (({ full with minor := .yes } : Annex).without "11").rule_286_3_1_2.established false &&
    (full.without "11b").rule_286_3_1_2.established false &&
    (({ full with disadvantage := .yes } : Annex).withoutAll ["11", "11b"]).rule_286_3_1_2.established &&
    (full.without "9a").rule_286_4_1.established false &&
    (({ full with listedAg := .no, identifiable := .yes } : Annex).withoutAll ["9a", "9b"]).rule_286_4_1.established &&
    (({ full with listedAg := .no, identifiable := .no } : Annex).withoutAll ["9a", "9b"]).rule_286_4_1.established false &&
    (({ full with listedAg := .yes, identifiable := .yes } : Annex).withoutAll ["9a", "9b"]).rule_286_4_1.established false &&
    !((({ full with listedAg := .unknown, identifiable := .yes } : Annex).withoutAll ["9a", "9b"]).rule_286_4_1.established)) = true := by
  decide +kernel

/-! #### § 288 -/

theorem size_class_relief_covers_only_the_listed_disclosures :
    (full.rule_288_1_1_1.established &&
    full.rule_288_1_1_2.established &&
    full.rule_288_1_1_3.established &&
    full.rule_288_2_1.established &&
    full.rule_288_2_2.established &&
    full.rule_288_2_3.established &&
    (({ full with small := .yes } : Annex).withoutAll ["2", "3", "4", "8", "9a", "9b", "10", "17", "21", "284.3.1"]).rule_288_1_1_1.established &&
    (({ full with small := .no } : Annex).without "3").rule_288_1_1_1.established false &&
    (({ full with small := .yes } : Annex).without "1").rule_288_1_1_1.established false &&
    (({ full with small := .yes } : Annex).without "9c").rule_288_1_1_1.established false &&
    (({ full with small := .yes } : Annex).without "16").rule_288_1_1_1.established false &&
    !((({ full with small := .unknown } : Annex).without "3").rule_288_1_1_1.established) &&
    (({ full with small := .no } : Annex).withoutAll []).rule_288_1_1_1.established &&
    ({ full with small := .yes, byGroup := false } : Annex).rule_288_1_1_2.established &&
    ({ full with small := .no, byGroup := false } : Annex).rule_288_1_1_2.established false &&
    ({ full with small := .no, byGroup := true } : Annex).rule_288_1_1_2.established &&
    (({ full with small := .yes } : Annex).without "14a.ort").rule_288_1_1_3.established &&
    (({ full with small := .no } : Annex).without "14a.ort").rule_288_1_1_3.established false &&
    (({ full with small := .no } : Annex).without "14a").rule_288_1_1_3.established &&
    (({ full with medium := .yes } : Annex).withoutAll ["4", "29", "32"]).rule_288_2_1.established &&
    (({ full with small := .no, medium := .no } : Annex).without "29").rule_288_2_1.established false &&
    (({ full with small := .yes, medium := .no } : Annex).without "29").rule_288_2_1.established &&
    !((({ full with small := .no, medium := .unknown } : Annex).without "4").rule_288_2_1.established) &&
    (({ full with medium := .yes, wpkRequest := .yes } : Annex).without "17").rule_288_2_2.established false &&
    (({ full with medium := .yes, wpkRequest := .yes, wpkSent := true } : Annex).without "17").rule_288_2_2.established &&
    (({ full with medium := .yes, wpkRequest := .no } : Annex).without "17").rule_288_2_2.established &&
    (({ full with medium := .no, wpkRequest := .yes } : Annex).without "17").rule_288_2_2.established &&
    !((({ full with medium := .yes, wpkRequest := .unknown } : Annex).without "17").rule_288_2_2.established) &&
    (({ full with medium := .yes, related := .no } : Annex).without "21").rule_288_2_3.established &&
    (({ full with medium := .yes, related := .yes } : Annex).without "21").rule_288_2_3.established false &&
    (({ full with medium := .no, related := .no } : Annex).without "21").rule_288_2_3.established false &&
    !((({ full with medium := .yes, related := .unknown } : Annex).without "21").rule_288_2_3.established) &&
    ({ full with pinnedVersionApplies := .no } : Annex).rule_288_2_1.established false) = true := by
  decide +kernel

/-! #### § 289 -/

theorem management_report_content_follows_its_triggers :
    (full.rule_289_1_1.established &&
    (full.without "289.1.1").rule_289_1_1.established false &&
    ({ full with pinnedVersionApplies := .no } : Annex).rule_289_1_1.established false &&
    (({ full with reportDue := .no } : Annex).without "289.1.1").rule_289_1_1.established &&
    !((({ full with reportDue := .unknown } : Annex).without "289.1.1").rule_289_1_1.established) &&
    full.rule_289_1_2.established &&
    (full.without "289.1.2").rule_289_1_2.established false &&
    ({ full with capitalCompany := .no } : Annex).rule_289_1_2.established false &&
    (({ full with reportDue := .no } : Annex).without "289.1.2").rule_289_1_2.established &&
    !((({ full with reportDue := .unknown } : Annex).without "289.1.2").rule_289_1_2.established) &&
    full.rule_289_1_3.established &&
    (full.without "289.1.3").rule_289_1_3.established false &&
    (({ full with reportDue := .no } : Annex).without "289.1.3").rule_289_1_3.established &&
    !((({ full with reportDue := .unknown } : Annex).without "289.1.3").rule_289_1_3.established) &&
    full.rule_289_1_4.established &&
    (full.without "289.1.4").rule_289_1_4.established false &&
    (({ full with reportDue := .no } : Annex).without "289.1.4").rule_289_1_4.established &&
    !((({ full with reportDue := .unknown } : Annex).without "289.1.4").rule_289_1_4.established) &&
    full.rule_289_1_5.established &&
    (full.without "289.1.5").rule_289_1_5.established false &&
    ((full.without "289.1.5").withTrig "289.1.5" .no).rule_289_1_5.established &&
    !(((full.without "289.1.5").withTrig "289.1.5" .unknown).rule_289_1_5.established) &&
    (({ full with reportDue := .no } : Annex).without "289.1.5").rule_289_1_5.established &&
    !((({ full with reportDue := .unknown } : Annex).without "289.1.5").rule_289_1_5.established) &&
    full.rule_289_2_1_1.established &&
    (full.without "289.2.1").rule_289_2_1_1.established false &&
    ((full.without "289.2.1").withTrig "289.2.1" .no).rule_289_2_1_1.established &&
    !(((full.without "289.2.1").withTrig "289.2.1" .unknown).rule_289_2_1_1.established) &&
    (({ full with reportDue := .no } : Annex).without "289.2.1").rule_289_2_1_1.established &&
    !((({ full with reportDue := .unknown } : Annex).without "289.2.1").rule_289_2_1_1.established) &&
    full.rule_289_2_1_2.established &&
    (full.without "289.2.2").rule_289_2_1_2.established false &&
    (({ full with reportDue := .no } : Annex).without "289.2.2").rule_289_2_1_2.established &&
    !((({ full with reportDue := .unknown } : Annex).without "289.2.2").rule_289_2_1_2.established) &&
    full.rule_289_2_1_3.established &&
    (full.without "289.2.3").rule_289_2_1_3.established false &&
    ((full.without "289.2.3").withTrig "289.2.3" .no).rule_289_2_1_3.established &&
    !(((full.without "289.2.3").withTrig "289.2.3" .unknown).rule_289_2_1_3.established) &&
    (({ full with reportDue := .no } : Annex).without "289.2.3").rule_289_2_1_3.established &&
    !((({ full with reportDue := .unknown } : Annex).without "289.2.3").rule_289_2_1_3.established) &&
    full.rule_289_3_1.established &&
    (full.without "289.3.1").rule_289_3_1.established false &&
    ((full.without "289.3.1").withTrig "289.3.1" .no).rule_289_3_1.established &&
    !(((full.without "289.3.1").withTrig "289.3.1" .unknown).rule_289_3_1.established) &&
    (({ full with reportDue := .no } : Annex).without "289.3.1").rule_289_3_1.established &&
    !((({ full with reportDue := .unknown } : Annex).without "289.3.1").rule_289_3_1.established) &&
    full.rule_289_4_1.established &&
    (full.without "289.4.1").rule_289_4_1.established false &&
    ((full.without "289.4.1").withTrig "289.4.1" .no).rule_289_4_1.established &&
    !(((full.without "289.4.1").withTrig "289.4.1" .unknown).rule_289_4_1.established) &&
    (({ full with reportDue := .no } : Annex).without "289.4.1").rule_289_4_1.established &&
    !((({ full with reportDue := .unknown } : Annex).without "289.4.1").rule_289_4_1.established)) = true := by
  decide +kernel

/-! #### § 289a -/

theorem takeover_disclosures_need_an_organised_market_listing :
    (full.rule_289a_x_1_1.established &&
    (full.without "289a.1").rule_289a_x_1_1.established false &&
    ({ full with pinnedVersionApplies := .no } : Annex).rule_289a_x_1_1.established false &&
    (({ full with market := .no } : Annex).without "289a.1").rule_289a_x_1_1.established &&
    full.rule_289a_x_1_2.established &&
    (full.without "289a.2").rule_289a_x_1_2.established false &&
    ((full.without "289a.2").withTrig "289a.2" .no).rule_289a_x_1_2.established &&
    !(((full.without "289a.2").withTrig "289a.2" .unknown).rule_289a_x_1_2.established) &&
    ({ full with capitalCompany := .no } : Annex).rule_289a_x_1_2.established false &&
    (({ full with market := .no } : Annex).without "289a.2").rule_289a_x_1_2.established &&
    full.rule_289a_x_1_3.established &&
    (full.without "289a.3").rule_289a_x_1_3.established false &&
    ((full.without "289a.3").withTrig "289a.3" .no).rule_289a_x_1_3.established &&
    !(((full.without "289a.3").withTrig "289a.3" .unknown).rule_289a_x_1_3.established) &&
    (({ full with market := .no } : Annex).without "289a.3").rule_289a_x_1_3.established &&
    full.rule_289a_x_1_4.established &&
    (full.without "289a.4").rule_289a_x_1_4.established false &&
    ((full.without "289a.4").withTrig "289a.4" .no).rule_289a_x_1_4.established &&
    !(((full.without "289a.4").withTrig "289a.4" .unknown).rule_289a_x_1_4.established) &&
    (({ full with market := .no } : Annex).without "289a.4").rule_289a_x_1_4.established &&
    full.rule_289a_x_1_5.established &&
    (full.without "289a.5").rule_289a_x_1_5.established false &&
    ((full.without "289a.5").withTrig "289a.5" .no).rule_289a_x_1_5.established &&
    !(((full.without "289a.5").withTrig "289a.5" .unknown).rule_289a_x_1_5.established) &&
    (({ full with market := .no } : Annex).without "289a.5").rule_289a_x_1_5.established &&
    full.rule_289a_x_1_6.established &&
    (full.without "289a.6").rule_289a_x_1_6.established false &&
    (({ full with market := .no } : Annex).without "289a.6").rule_289a_x_1_6.established &&
    full.rule_289a_x_1_7.established &&
    (full.without "289a.7").rule_289a_x_1_7.established false &&
    (({ full with market := .no } : Annex).without "289a.7").rule_289a_x_1_7.established &&
    full.rule_289a_x_1_8.established &&
    (full.without "289a.8").rule_289a_x_1_8.established false &&
    ((full.without "289a.8").withTrig "289a.8" .no).rule_289a_x_1_8.established &&
    !(((full.without "289a.8").withTrig "289a.8" .unknown).rule_289a_x_1_8.established) &&
    (({ full with market := .no } : Annex).without "289a.8").rule_289a_x_1_8.established &&
    full.rule_289a_x_1_9.established &&
    (full.without "289a.9").rule_289a_x_1_9.established false &&
    ((full.without "289a.9").withTrig "289a.9" .no).rule_289a_x_1_9.established &&
    !(((full.without "289a.9").withTrig "289a.9" .unknown).rule_289a_x_1_9.established) &&
    (({ full with market := .no } : Annex).without "289a.9").rule_289a_x_1_9.established) = true := by
  decide +kernel

/-! #### Fälle -/

private def mkCase (findings : Annex → List (Branch String)) (note : String) (id description : String) (a : Annex) : PackageCase :=
  ⟨"hgb-notes-disclosures-" ++ id, description, findings a, a.atTime.tick?, [], [note]⟩

private def case284 := mkCase Annex.findings284 "Geprüft sind die Angaben des Anhangs nach § 284; ob eine Angabe veranlasst ist und ob sie im Anhang steht, sind Belege und Eingaben je Angabe, die Reihenfolge wird über Rangzahlen der Posten geprüft, die Größenklasse ist ein Beleg."
private def case285 := mkCase Annex.findings285 "Geprüft sind die Pflichtangaben nach § 285; Veranlassung und Vorhandensein jeder Nummer sind Belege und Eingaben, Befreiungen nach den §§ 286 und 288 sind einbezogen, die Größenklasse und die Voraussetzungen der Schutzklauseln sind Belege."
private def case286 := mkCase Annex.findings286 "Geprüft sind die Schutzklauseln des § 286; Veranlassung und Vorhandensein der betroffenen Angaben sind Eingaben, die Voraussetzungen des Wohls des Bundes, des erheblichen Nachteils, der untergeordneten Bedeutung und der Feststellbarkeit der Einzelbezüge sind Belege."
private def case288 := mkCase Annex.findings288 "Geprüft sind die größenabhängigen Erleichterungen des § 288; die Größenklasse ist ein Beleg, die Liste der Angaben, die kleine und mittelgroße Gesellschaften unterlassen dürfen, ist hinterlegt."
private def case289 := mkCase Annex.findings289 "Geprüft ist der Inhalt des Lageberichts nach § 289; ob die Gesellschaft einen Lagebericht aufzustellen hat und ob die einzelnen Angaben veranlasst sind, sind Belege, das Vorhandensein ist Eingabe."
private def case289A := mkCase Annex.findings289a "Geprüft sind die ergänzenden Angaben nach § 289a; die Marktzulassung der Aktiengesellschaft und das Bestehen der jeweiligen Gegenstände sind Belege, das Vorhandensein der Angabe ist Eingabe."
def case_284_full : PackageCase := case284 "284-full" "Alle Angaben des Anhangs nach § 284 stehen in der Reihenfolge der Posten im Anhang." (full)
def case_284_order_wrong : PackageCase := case284 "284-order-wrong" "Die Angaben stehen nicht in der Reihenfolge der Posten." (({ full with shownRanks := [2, 1, 3] } : Annex))
def case_284_optional_items_missing : PackageCase := case284 "284-optional-items-missing" "Die in Ausübung eines Wahlrechts nicht in die Bilanz aufgenommenen Angaben fehlen im Anhang." ((full.withoutAll ["284.1w"]))
def case_284_methods_missing : PackageCase := case284 "284-methods-missing" "Die angewandten Bilanzierungs- und Bewertungsmethoden sind nicht angegeben." ((full.withoutAll ["284.2.1"]))
def case_284_deviation_unjustified : PackageCase := case284 "284-deviation-unjustified" "Eine Abweichung von den Methoden ist angegeben, aber nicht begründet." ((full.withoutAll ["284.2.2.begruendung"]))
def case_284_deviation_effect_missing : PackageCase := case284 "284-deviation-effect-missing" "Der Einfluss der Abweichung auf die Lage ist nicht gesondert dargestellt." ((full.withoutAll ["284.2.2.einfluss"]))
def case_284_no_deviation : PackageCase := case284 "284-no-deviation" "Es ist von keiner Methode abgewichen worden." (((full.withoutAll ["284.2.2", "284.2.2.begruendung", "284.2.2.einfluss"]).withTrig "284.2.2" .no))
def case_284_valuation_difference_missing : PackageCase := case284 "284-valuation-difference-missing" "Der erhebliche Unterschied zum Börsenkurs ist nicht pauschal ausgewiesen." ((full.withoutAll ["284.2.3"]))
def case_284_fixed_assets_missing : PackageCase := case284 "284-fixed-assets-missing" "Die Entwicklung des Anlagevermögens fehlt im Anhang." ((full.withoutAll ["284.3.1", "284.3.2"]))
def case_284_depreciation_missing : PackageCase := case284 "284-depreciation-missing" "Die Abschreibungen zu Beginn und Ende des Geschäftsjahrs fehlen." ((full.withoutAll ["284.3.3.1"]))
def case_284_depreciation_changes_missing : PackageCase := case284 "284-depreciation-changes-missing" "Änderungen der Abschreibungen im Zusammenhang mit Zu- und Abgängen fehlen." ((full.withoutAll ["284.3.3.3"]))
def case_284_interest_per_item_missing : PackageCase := case284 "284-interest-per-item-missing" "Der aktivierte Zinsbetrag je Posten fehlt." ((full.withoutAll ["284.3.4"]))
def case_284_small_company : PackageCase := case284 "284-small-company" "Eine kleine Gesellschaft lässt die Entwicklung des Anlagevermögens und die Unterschiedsbeträge weg." ((({ full with small := .yes } : Annex).withoutAll ["284.2.3", "284.3.1", "284.3.2", "284.3.3.1", "284.3.3.2", "284.3.3.3", "284.3.4"]))
def case_284_medium_company_fixed_assets : PackageCase := case284 "284-medium-company-fixed-assets" "Eine mittelgroße Gesellschaft lässt die Entwicklung des Anlagevermögens weg." ((({ full with medium := .yes } : Annex).withoutAll ["284.3.1"]))
def case_284_size_unknown : PackageCase := case284 "284-size-unknown" "Die Größenklasse ist nicht festgestellt, die Entwicklung des Anlagevermögens fehlt." ((({ full with small := .unknown } : Annex).withoutAll ["284.3.1"]))
def case_284_not_corporation : PackageCase := case284 "284-not-corporation" "Die Gesellschaft ist keine Kapitalgesellschaft." (({ full with capitalCompany := .no } : Annex))
def case_284_other_version : PackageCase := case284 "284-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (({ full with pinnedVersionApplies := .no } : Annex))

def case_285_full : PackageCase := case285 "285-full" "Alle Pflichtangaben nach § 285 stehen im Anhang." (full)
def case_285_nothing_given : PackageCase := case285 "285-nothing-given" "Alle Angaben sind veranlasst, keine steht im Anhang." ((full.withoutAll ["1", "2", "3", "3a", "4", "7", "8", "9a", "9b", "9c", "10", "11", "11a", "11b", "12", "13", "14", "14a", "15", "15a", "16", "17", "18", "19", "20", "21", "22", "23", "24", "25", "26", "27", "28", "29", "30", "30a", "31", "32", "33", "34"]))
def case_285_nothing_due : PackageCase := case285 "285-nothing-due" "Keine Angabe ist veranlasst, keine steht im Anhang." (({ full with trig := allKeys.map fun k => (k, Evidence.no), given := [] } : Annex))
def case_285_triggers_unknown : PackageCase := case285 "285-triggers-unknown" "Ob die Angaben veranlasst sind, ist nicht festgestellt." (({ full with trig := allKeys.map fun k => (k, Evidence.unknown), given := [] } : Annex))
def case_285_small_company : PackageCase := case285 "285-small-company" "Die kleine Gesellschaft lässt alle Angaben weg, die sie nicht zu machen braucht." ((({ full with small := .yes } : Annex).withoutAll ["2", "3", "4", "8", "9a", "9b", "10", "11", "11a", "11b", "12", "14", "15", "15a", "17", "18", "19", "21", "22", "24", "26", "27", "28", "29", "30", "30a", "32", "33", "34"]))
def case_285_small_company_omits_liabilities : PackageCase := case285 "285-small-company-omits-liabilities" "Die kleine Gesellschaft lässt auch die Angabe zu den Verbindlichkeiten weg." ((({ full with small := .yes } : Annex).withoutAll ["2", "3", "4", "8", "9a", "9b", "10", "11", "11a", "11b", "12", "14", "15", "15a", "17", "18", "19", "21", "22", "24", "26", "27", "28", "29", "30", "30a", "32", "33", "34", "1"]))
def case_285_medium_company : PackageCase := case285 "285-medium-company" "Die mittelgroße Gesellschaft lässt die Nummern 4, 29, 32 und, mangels Geschäften mit Insidern, 21 weg." ((({ full with medium := .yes, related := .no } : Annex).withoutAll ["4", "29", "32", "21"]))
def case_285_medium_company_omits_derivatives : PackageCase := case285 "285-medium-company-omits-derivatives" "Die mittelgroße Gesellschaft lässt die Angaben zu Derivaten weg." ((({ full with medium := .yes } : Annex).withoutAll ["19"]))
def case_285_medium_auditor_fees : PackageCase := case285 "285-medium-auditor-fees" "Die mittelgroße Gesellschaft lässt das Prüferhonorar weg, die Wirtschaftsprüferkammer hat es nicht angefordert." ((({ full with medium := .yes } : Annex).withoutAll ["17"]))
def case_285_state_welfare : PackageCase := case285 "285-state-welfare" "Die Berichterstattung zu den nicht in der Bilanz enthaltenen Geschäften unterbleibt zum Wohl des Bundes." ((({ full with welfare := .yes, welfareKeys := ["3"] } : Annex).withoutAll ["3"]))
def case_285_revenue_breakdown_harmful : PackageCase := case285 "285-revenue-breakdown-harmful" "Die Aufgliederung der Umsatzerlöse unterbleibt wegen eines erheblichen Nachteils." ((({ full with disadvantage := .yes } : Annex).withoutAll ["4"]))
def case_285_holdings_minor : PackageCase := case285 "285-holdings-minor" "Die Angaben zu Beteiligungen unterbleiben als von untergeordneter Bedeutung." ((({ full with minor := .yes } : Annex).withoutAll ["11", "11b"]))
def case_285_remuneration_identifiable : PackageCase := case285 "285-remuneration-identifiable" "Die Gesamtbezüge unterbleiben bei nicht börsennotierter Gesellschaft, weil sich Einzelbezüge feststellen lassen." ((({ full with listedAg := .no, identifiable := .yes } : Annex).withoutAll ["9a", "9b"]))
def case_285_remuneration_listed : PackageCase := case285 "285-remuneration-listed" "Die börsennotierte Gesellschaft lässt die Gesamtbezüge weg." ((full.withoutAll ["9a", "9b"]))
def case_285_loans_missing : PackageCase := case285 "285-loans-missing" "Die Vorschüsse und Kredite an Organmitglieder fehlen." ((full.withoutAll ["9c"]))
def case_285_employees_not_by_group : PackageCase := case285 "285-employees-not-by-group" "Die Zahl der Arbeitnehmer ist nicht nach Gruppen getrennt." (({ full with byGroup := false } : Annex))
def case_285_group_parent_place_missing : PackageCase := case285 "285-group-parent-place-missing" "Der Ort, wo der Konzernabschluss erhältlich ist, fehlt." ((full.withoutAll ["14a.ort"]))
def case_285_not_corporation : PackageCase := case285 "285-not-corporation" "Die Gesellschaft ist keine Kapitalgesellschaft." (({ full with capitalCompany := .no } : Annex))

def case_286_full : PackageCase := case286 "286-full" "Keine Schutzklausel wird in Anspruch genommen, alle Angaben stehen im Anhang." (full)
def case_286_state_welfare : PackageCase := case286 "286-state-welfare" "Die Angaben unterbleiben, soweit das Wohl des Bundes es erfordert." ((({ full with welfare := .yes, welfareKeys := ["3", "26"] } : Annex).withoutAll ["3", "26"]))
def case_286_state_welfare_disclosed : PackageCase := case286 "286-state-welfare-disclosed" "Die vom Wohl des Bundes betroffene Angabe steht dennoch im Anhang." (({ full with welfare := .yes, welfareKeys := ["3"] } : Annex))
def case_286_revenue_harmful_stated : PackageCase := case286 "286-revenue-harmful-stated" "Die Umsatzaufgliederung unterbleibt, die Ausnahme ist im Anhang angegeben." ((({ full with disadvantage := .yes, exceptionStated := true } : Annex).withoutAll ["4"]))
def case_286_revenue_harmful_silent : PackageCase := case286 "286-revenue-harmful-silent" "Die Umsatzaufgliederung unterbleibt, die Ausnahme ist nicht im Anhang angegeben." ((({ full with disadvantage := .yes } : Annex).withoutAll ["4"]))
def case_286_revenue_no_disadvantage : PackageCase := case286 "286-revenue-no-disadvantage" "Die Umsatzaufgliederung fehlt ohne erheblichen Nachteil." ((({ full with disadvantage := .no } : Annex).withoutAll ["4"]))
def case_286_disadvantage_unknown : PackageCase := case286 "286-disadvantage-unknown" "Ob ein erheblicher Nachteil droht, ist nicht festgestellt." ((({ full with disadvantage := .unknown } : Annex).withoutAll ["4"]))
def case_286_holdings_minor : PackageCase := case286 "286-holdings-minor" "Die Beteiligungsangaben unterbleiben als von untergeordneter Bedeutung." ((({ full with minor := .yes } : Annex).withoutAll ["11", "11b"]))
def case_286_holdings_harmful : PackageCase := case286 "286-holdings-harmful" "Die Beteiligungsangaben unterbleiben wegen eines erheblichen Nachteils." ((({ full with disadvantage := .yes } : Annex).withoutAll ["11", "11b"]))
def case_286_holdings_no_ground : PackageCase := case286 "286-holdings-no-ground" "Die Beteiligungsangaben fehlen ohne Grund." ((full.withoutAll ["11", "11b"]))
def case_286_pay_identifiable : PackageCase := case286 "286-pay-identifiable" "Die Gesamtbezüge unterbleiben, weil sich Einzelbezüge feststellen lassen." ((({ full with listedAg := .no, identifiable := .yes } : Annex).withoutAll ["9a", "9b"]))
def case_286_pay_not_identifiable : PackageCase := case286 "286-pay-not-identifiable" "Die Gesamtbezüge fehlen, obwohl sich Einzelbezüge nicht feststellen lassen." ((({ full with listedAg := .no, identifiable := .no } : Annex).withoutAll ["9a", "9b"]))
def case_286_pay_listed : PackageCase := case286 "286-pay-listed" "Die börsennotierte Gesellschaft lässt die Gesamtbezüge weg." ((({ full with listedAg := .yes, identifiable := .yes } : Annex).withoutAll ["9a", "9b"]))
def case_286_not_corporation : PackageCase := case286 "286-not-corporation" "Die Gesellschaft ist keine Kapitalgesellschaft." (({ full with capitalCompany := .no } : Annex))

def case_288_full : PackageCase := case288 "288-full" "Die große Gesellschaft macht alle Angaben." (full)
def case_288_small_relief : PackageCase := case288 "288-small-relief" "Die kleine Gesellschaft lässt die erleichterten Angaben weg." ((({ full with small := .yes } : Annex).withoutAll ["2", "3", "4", "8", "9a", "9b", "10", "11", "11a", "11b", "12", "14", "15", "15a", "17", "18", "19", "21", "22", "24", "26", "27", "28", "29", "30", "30a", "32", "33", "34", "284.3.1", "284.3.2"]))
def case_288_small_too_much : PackageCase := case288 "288-small-too-much" "Die kleine Gesellschaft lässt auch die Angabe zu den Verbindlichkeiten weg." ((({ full with small := .yes } : Annex).withoutAll ["1"]))
def case_288_large_omits_relieved_item : PackageCase := case288 "288-large-omits-relieved-item" "Die große Gesellschaft lässt eine nur für kleine Gesellschaften erleichterte Angabe weg." ((({ full with small := .no, medium := .no } : Annex).withoutAll ["3"]))
def case_288_small_no_groups : PackageCase := case288 "288-small-no-groups" "Die kleine Gesellschaft gibt die Arbeitnehmerzahl nicht nach Gruppen an." (({ full with small := .yes, byGroup := false } : Annex))
def case_288_large_no_groups : PackageCase := case288 "288-large-no-groups" "Die große Gesellschaft gibt die Arbeitnehmerzahl nicht nach Gruppen an." (({ full with byGroup := false } : Annex))
def case_288_small_no_place : PackageCase := case288 "288-small-no-place" "Die kleine Gesellschaft nennt nicht den Ort des Konzernabschlusses." ((({ full with small := .yes } : Annex).withoutAll ["14a.ort"]))
def case_288_large_no_place : PackageCase := case288 "288-large-no-place" "Die große Gesellschaft nennt nicht den Ort des Konzernabschlusses." ((full.withoutAll ["14a.ort"]))
def case_288_medium_relief : PackageCase := case288 "288-medium-relief" "Die mittelgroße Gesellschaft lässt die Nummern 4, 29 und 32 weg." ((({ full with medium := .yes } : Annex).withoutAll ["4", "29", "32"]))
def case_288_large_omits_revenue : PackageCase := case288 "288-large-omits-revenue" "Die große Gesellschaft lässt die Umsatzaufgliederung weg." ((({ full with small := .no, medium := .no } : Annex).withoutAll ["4"]))
def case_288_size_unknown : PackageCase := case288 "288-size-unknown" "Die Größenklasse ist nicht festgestellt, die Umsatzaufgliederung fehlt." ((({ full with small := .unknown, medium := .unknown } : Annex).withoutAll ["4"]))
def case_288_medium_auditor_fees_unanswered : PackageCase := case288 "288-medium-auditor-fees-unanswered" "Die mittelgroße Gesellschaft lässt das Honorar weg und beantwortet die Anforderung nicht." ((({ full with medium := .yes, wpkRequest := .yes } : Annex).withoutAll ["17"]))
def case_288_medium_auditor_fees_transmitted : PackageCase := case288 "288-medium-auditor-fees-transmitted" "Die mittelgroße Gesellschaft lässt das Honorar weg und übermittelt es auf Anforderung." ((({ full with medium := .yes, wpkRequest := .yes, wpkSent := true } : Annex).withoutAll ["17"]))
def case_288_medium_related_parties_outsiders : PackageCase := case288 "288-medium-related-parties-outsiders" "Die mittelgroße Gesellschaft lässt Geschäfte mit nahe stehenden Personen weg, die nicht mit Insidern geschlossen sind." ((({ full with medium := .yes, related := .no } : Annex).withoutAll ["21"]))
def case_288_medium_related_parties_insiders : PackageCase := case288 "288-medium-related-parties-insiders" "Die mittelgroße Gesellschaft lässt Geschäfte mit Gesellschaftern weg." ((({ full with medium := .yes, related := .yes } : Annex).withoutAll ["21"]))
def case_288_not_corporation : PackageCase := case288 "288-not-corporation" "Die Gesellschaft ist keine Kapitalgesellschaft." (({ full with capitalCompany := .no } : Annex))

def case_289_full : PackageCase := case289 "289-full" "Der Lagebericht enthält alle Angaben des § 289." (full)
def case_289_report_not_due : PackageCase := case289 "289-report-not-due" "Die kleine Gesellschaft hat keinen Lagebericht aufzustellen." ((({ full with reportDue := .no } : Annex).withoutAll ["289.1.1", "289.1.2", "289.1.3", "289.1.4", "289.1.5", "289.2.1", "289.2.2", "289.2.3", "289.3.1", "289.4.1"]))
def case_289_report_due_unknown : PackageCase := case289 "289-report-due-unknown" "Ob ein Lagebericht aufzustellen ist, ist nicht festgestellt." ((({ full with reportDue := .unknown } : Annex).withoutAll ["289.1.1", "289.1.2", "289.1.3", "289.1.4", "289.1.5", "289.2.1", "289.2.2", "289.2.3", "289.3.1", "289.4.1"]))
def case_289_nothing_given : PackageCase := case289 "289-nothing-given" "Der Lagebericht enthält keine der Angaben." ((full.withoutAll ["289.1.1", "289.1.2", "289.1.3", "289.1.4", "289.1.5", "289.2.1", "289.2.2", "289.2.3", "289.3.1", "289.4.1"]))
def case_289_analysis_missing : PackageCase := case289 "289-analysis-missing" "Die ausgewogene und umfassende Analyse fehlt." ((full.withoutAll ["289.1.2"]))
def case_289_indicators_missing : PackageCase := case289 "289-indicators-missing" "Die finanziellen Leistungsindikatoren sind nicht einbezogen." ((full.withoutAll ["289.1.3"]))
def case_289_forecast_missing : PackageCase := case289 "289-forecast-missing" "Die voraussichtliche Entwicklung mit Chancen und Risiken fehlt." ((full.withoutAll ["289.1.4"]))
def case_289_issuer_affirmation_missing : PackageCase := case289 "289-issuer-affirmation-missing" "Die schriftliche Versicherung der Organmitglieder des Inlandsemittenten fehlt." ((full.withoutAll ["289.1.5"]))
def case_289_no_issuer : PackageCase := case289 "289-no-issuer" "Die Gesellschaft ist kein Inlandsemittent, die Versicherung fehlt." (((full.withoutAll ["289.1.5"]).withTrig "289.1.5" .no))
def case_289_financial_instruments_missing : PackageCase := case289 "289-financial-instruments-missing" "Die Risiken beim Einsatz von Finanzinstrumenten fehlen." ((full.withoutAll ["289.2.1"]))
def case_289_no_financial_instruments : PackageCase := case289 "289-no-financial-instruments" "Die Gesellschaft verwendet keine Finanzinstrumente." (((full.withoutAll ["289.2.1"]).withTrig "289.2.1" .no))
def case_289_research_missing : PackageCase := case289 "289-research-missing" "Der Bereich Forschung und Entwicklung fehlt." ((full.withoutAll ["289.2.2"]))
def case_289_branches_missing : PackageCase := case289 "289-branches-missing" "Die bestehenden Zweigniederlassungen fehlen." ((full.withoutAll ["289.2.3"]))
def case_289_no_branches : PackageCase := case289 "289-no-branches" "Es bestehen keine Zweigniederlassungen." (((full.withoutAll ["289.2.3"]).withTrig "289.2.3" .no))
def case_289_non_financial_indicators_missing : PackageCase := case289 "289-non-financial-indicators-missing" "Die große Gesellschaft lässt die nichtfinanziellen Leistungsindikatoren weg." ((full.withoutAll ["289.3.1"]))
def case_289_internal_control_missing : PackageCase := case289 "289-internal-control-missing" "Die kapitalmarktorientierte Gesellschaft beschreibt das interne Kontrollsystem nicht." ((full.withoutAll ["289.4.1"]))
def case_289_not_capital_market : PackageCase := case289 "289-not-capital-market" "Die Gesellschaft ist nicht kapitalmarktorientiert." (((full.withoutAll ["289.4.1"]).withTrig "289.4.1" .no))
def case_289_other_version : PackageCase := case289 "289-other-version" "Der ausgewiesene HGB-Stand gilt nicht für den geprüften Zeitpunkt." (({ full with pinnedVersionApplies := .no } : Annex))

def case_289a_full : PackageCase := case289A "289a-full" "Die börsennotierte Aktiengesellschaft macht alle Angaben nach § 289a." (full)
def case_289a_no_organised_market : PackageCase := case289A "289a-no-organised-market" "Die Gesellschaft nimmt keinen organisierten Markt in Anspruch." ((({ full with market := .no } : Annex).withoutAll ["289a.1", "289a.2", "289a.3", "289a.4", "289a.5", "289a.6", "289a.7", "289a.8", "289a.9"]))
def case_289a_market_unknown : PackageCase := case289A "289a-market-unknown" "Ob ein organisierter Markt in Anspruch genommen wird, ist nicht festgestellt." ((({ full with market := .unknown } : Annex).withoutAll ["289a.1", "289a.2", "289a.3", "289a.4", "289a.5", "289a.6", "289a.7", "289a.8", "289a.9"]))
def case_289a_nothing_given : PackageCase := case289A "289a-nothing-given" "Keine der Angaben steht im Lagebericht." ((full.withoutAll ["289a.1", "289a.2", "289a.3", "289a.4", "289a.5", "289a.6", "289a.7", "289a.8", "289a.9"]))
def case_289a_capital_missing : PackageCase := case289A "289a-capital-missing" "Die Zusammensetzung des gezeichneten Kapitals fehlt." ((full.withoutAll ["289a.1"]))
def case_289a_holdings_missing : PackageCase := case289A "289a-holdings-missing" "Die Beteiligungen über 10 Prozent der Stimmrechte fehlen." ((full.withoutAll ["289a.3"]))
def case_289a_no_holdings : PackageCase := case289A "289a-no-holdings" "Es bestehen keine Beteiligungen über 10 Prozent." (((full.withoutAll ["289a.3"]).withTrig "289a.3" .no))
def case_289a_special_rights_missing : PackageCase := case289A "289a-special-rights-missing" "Die Inhaber von Aktien mit Sonderrechten fehlen." ((full.withoutAll ["289a.4"]))
def case_289a_appointment_rules_missing : PackageCase := case289A "289a-appointment-rules-missing" "Die Vorschriften über Ernennung und Satzungsänderung fehlen." ((full.withoutAll ["289a.6"]))
def case_289a_board_powers_missing : PackageCase := case289A "289a-board-powers-missing" "Die Befugnisse des Vorstands zur Ausgabe und zum Rückkauf von Aktien fehlen." ((full.withoutAll ["289a.7"]))
def case_289a_change_of_control_missing : PackageCase := case289A "289a-change-of-control-missing" "Die Vereinbarungen unter der Bedingung eines Kontrollwechsels fehlen." ((full.withoutAll ["289a.8"]))
def case_289a_no_change_of_control : PackageCase := case289A "289a-no-change-of-control" "Es bestehen keine Vereinbarungen für den Kontrollwechsel." (((full.withoutAll ["289a.8"]).withTrig "289a.8" .no))
def case_289a_compensation_missing : PackageCase := case289A "289a-compensation-missing" "Die Entschädigungsvereinbarungen für den Übernahmefall fehlen." ((full.withoutAll ["289a.9"]))
def case_289a_report_not_due : PackageCase := case289A "289a-report-not-due" "Die Gesellschaft hat keinen Lagebericht aufzustellen." ((({ full with reportDue := .no } : Annex).withoutAll ["289a.1", "289a.2", "289a.3", "289a.4", "289a.5", "289a.6", "289a.7", "289a.8", "289a.9"]))

def cases : List PackageCase := [
  case_284_full,
  case_284_order_wrong,
  case_284_optional_items_missing,
  case_284_methods_missing,
  case_284_deviation_unjustified,
  case_284_deviation_effect_missing,
  case_284_no_deviation,
  case_284_valuation_difference_missing,
  case_284_fixed_assets_missing,
  case_284_depreciation_missing,
  case_284_depreciation_changes_missing,
  case_284_interest_per_item_missing,
  case_284_small_company,
  case_284_medium_company_fixed_assets,
  case_284_size_unknown,
  case_284_not_corporation,
  case_284_other_version,
  case_285_full,
  case_285_nothing_given,
  case_285_nothing_due,
  case_285_triggers_unknown,
  case_285_small_company,
  case_285_small_company_omits_liabilities,
  case_285_medium_company,
  case_285_medium_company_omits_derivatives,
  case_285_medium_auditor_fees,
  case_285_state_welfare,
  case_285_revenue_breakdown_harmful,
  case_285_holdings_minor,
  case_285_remuneration_identifiable,
  case_285_remuneration_listed,
  case_285_loans_missing,
  case_285_employees_not_by_group,
  case_285_group_parent_place_missing,
  case_285_not_corporation,
  case_286_full,
  case_286_state_welfare,
  case_286_state_welfare_disclosed,
  case_286_revenue_harmful_stated,
  case_286_revenue_harmful_silent,
  case_286_revenue_no_disadvantage,
  case_286_disadvantage_unknown,
  case_286_holdings_minor,
  case_286_holdings_harmful,
  case_286_holdings_no_ground,
  case_286_pay_identifiable,
  case_286_pay_not_identifiable,
  case_286_pay_listed,
  case_286_not_corporation,
  case_288_full,
  case_288_small_relief,
  case_288_small_too_much,
  case_288_large_omits_relieved_item,
  case_288_small_no_groups,
  case_288_large_no_groups,
  case_288_small_no_place,
  case_288_large_no_place,
  case_288_medium_relief,
  case_288_large_omits_revenue,
  case_288_size_unknown,
  case_288_medium_auditor_fees_unanswered,
  case_288_medium_auditor_fees_transmitted,
  case_288_medium_related_parties_outsiders,
  case_288_medium_related_parties_insiders,
  case_288_not_corporation,
  case_289_full,
  case_289_report_not_due,
  case_289_report_due_unknown,
  case_289_nothing_given,
  case_289_analysis_missing,
  case_289_indicators_missing,
  case_289_forecast_missing,
  case_289_issuer_affirmation_missing,
  case_289_no_issuer,
  case_289_financial_instruments_missing,
  case_289_no_financial_instruments,
  case_289_research_missing,
  case_289_branches_missing,
  case_289_no_branches,
  case_289_non_financial_indicators_missing,
  case_289_internal_control_missing,
  case_289_not_capital_market,
  case_289_other_version,
  case_289a_full,
  case_289a_no_organised_market,
  case_289a_market_unknown,
  case_289a_nothing_given,
  case_289a_capital_missing,
  case_289a_holdings_missing,
  case_289a_no_holdings,
  case_289a_special_rights_missing,
  case_289a_appointment_rules_missing,
  case_289a_board_powers_missing,
  case_289a_change_of_control_missing,
  case_289a_no_change_of_control,
  case_289a_compensation_missing,
  case_289a_report_not_due]

end Examples

def package : Package :=
  ⟨"notes-disclosures", "Anhang und Lagebericht der Kapitalgesellschaft nach §§ 284–286, 288, 289 und 289a HGB", Examples.cases⟩

end GermanLegalLean.HGB.NotesDisclosures
