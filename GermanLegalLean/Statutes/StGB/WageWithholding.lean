import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.WageWithholding

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev employeeSource := "stgb.266a.1.1.employee-contributions"
abbrev falseInfoSource := "stgb.266a.2.1.1.false-statements"
abbrev silenceSource := "stgb.266a.2.1.2.culpable-silence"
abbrev withheldPartsSource := "stgb.266a.3.1.withheld-wage-parts"
abbrev incomeTaxSource := "stgb.266a.3.2.income-tax-excluded"
abbrev seriousSource := "stgb.266a.4.1.serious-case"
abbrev grossSource := "stgb.266a.4.2.1.gross-selfishness-large-scale"
abbrev equivalentSource := "stgb.266a.5.1.employer-equivalents"
abbrev waiverSource := "stgb.266a.6.1.court-may-waive"
abbrev waiverAmountSource := "stgb.266a.6.1.1.amount-notified"
abbrev waiverReasonSource := "stgb.266a.6.1.2.reason-explained"
abbrev paidLaterSource := "stgb.266a.6.2.paid-later-no-punishment"

/-- Abs. 1 bis 3: Freiheitsstrafe bis zu fünf Jahren oder Geldstrafe. -/
def basicRange : Range := { maxMonths := 60, fineMaxRates := some 360 }
/-- Abs. 4 Satz 1: Freiheitsstrafe von sechs Monaten bis zu zehn Jahren. -/
def seriousRange : Range := { minMonths := 6, maxMonths := 120 }

structure Employer where
  actor : String
  intent : Evidence := .yes
  /-- Der Täter ist Arbeitgeber. -/
  employer : Evidence := .yes
  /-- Abs. 5: Auftraggeber eines Heimarbeiters oder Zwischenmeister. -/
  homeworkClient : Evidence := .no
  /-- Arbeitsentgelt wurde gezahlt; für Abs. 1 und 2 ohne Bedeutung. -/
  wagePaid : Evidence := .yes
  employeeContribDue : Evidence := .yes
  employeeContribUnpaid : Evidence := .yes
  /-- Dem Arbeitgeber ist die Zahlung zur Fälligkeit möglich und zumutbar. -/
  canPay : Evidence := .yes
  employerContribUnpaid : Evidence := .no
  falseInfo : Evidence := .no
  omittedInfo : Evidence := .no
  dutyToInform : Evidence := .yes
  wageWithheldForThird : Evidence := .no
  paidToThird : Evidence := .no
  employeeInformed : Evidence := .no
  incomeTax : Evidence := .no
  grossSelfish : Evidence := .no
  largeScale : Evidence := .no
  /-- Regelbeispiele nach Abs. 4 Satz 2 Nr. 2 bis 5, nicht einzeln modelliert. -/
  otherExamples : List Nat := []
  regularEffectRebutted : Evidence := .no
  notifiedAmount : Evidence := .no
  explained : Evidence := .no
  seriousEffort : Evidence := .no
  paidInTime : Evidence := .no
  deriving Repr

/-- Abs. 5: Arbeitgeber oder ihm Gleichgestellter. -/
def Employer.status (e : Employer) (src : String) : Guard := .any [
  .fact "Der Täter ist Arbeitgeber" e.employer [src],
  .fact "Der Täter ist Auftraggeber eines Heimarbeiters oder Zwischenmeister (Abs. 5)" e.homeworkClient [equivalentSource]]

def Employer.abs1 (e : Employer) : Guard := .all [
  .fact "Vorsatz" e.intent [employeeSource],
  e.status employeeSource,
  .fact "Beiträge des Arbeitnehmers zur Sozialversicherung sind fällig" e.employeeContribDue [employeeSource],
  .fact "Die Beiträge werden der Einzugsstelle vorenthalten (nicht gezahlt)" e.employeeContribUnpaid [employeeSource],
  .fact "Die Zahlung ist dem Arbeitgeber zur Fälligkeit möglich" e.canPay [employeeSource]]

def Employer.abs2Common (e : Employer) (src : String) : Guard := .all [
  .fact "Vorsatz" e.intent [src],
  e.status src,
  .fact "Vom Arbeitgeber zu tragende Beiträge werden der Einzugsstelle vorenthalten" e.employerContribUnpaid [src]]

def Employer.abs2Info (e : Employer) : Guard := .all [
  e.abs2Common falseInfoSource,
  .fact "Unrichtige oder unvollständige Angaben über sozialversicherungsrechtlich erhebliche Tatsachen" e.falseInfo [falseInfoSource]]

def Employer.abs2Silence (e : Employer) : Guard := .all [
  e.abs2Common silenceSource,
  .fact "Die Einzugsstelle wird über erhebliche Tatsachen in Unkenntnis gelassen" e.omittedInfo [silenceSource],
  .fact "Eine Pflicht zur Mitteilung besteht" e.dutyToInform [silenceSource]]

def Employer.abs3 (e : Employer) : Guard := .all [
  .fact "Vorsatz" e.intent [withheldPartsSource],
  e.status withheldPartsSource,
  .fact "Teile des Arbeitsentgelts, die an einen anderen zu zahlen sind, werden einbehalten" e.wageWithheldForThird [withheldPartsSource],
  .deny (.fact "Der Betrag wird an den anderen gezahlt" e.paidToThird [withheldPartsSource]),
  .deny (.fact "Der Arbeitnehmer wird rechtzeitig über die Nichtzahlung unterrichtet" e.employeeInformed [withheldPartsSource]),
  .deny (.fact "Es handelt sich um einbehaltene Lohnsteuer" e.incomeTax [incomeTaxSource])]

/-- Abs. 3 Satz 2: Lohnsteuer fällt nicht unter Satz 1. -/
def Employer.taxExcluded (e : Employer) : Guard := .all [
  .fact "Teile des Arbeitsentgelts werden einbehalten" e.wageWithheldForThird [incomeTaxSource],
  .fact "Es handelt sich um einbehaltene Lohnsteuer" e.incomeTax [incomeTaxSource]]

def Employer.equivalent (e : Employer) : Guard := .all [
  .fact "Auftraggeber eines Heimarbeiters oder Zwischenmeister" e.homeworkClient [equivalentSource],
  .deny (.fact "Der Täter ist selbst Arbeitgeber" e.employer [equivalentSource])]

def Employer.basic (e : Employer) : Guard := .any [e.abs1, e.abs2Info, e.abs2Silence]

def Employer.grossExample (e : Employer) : Guard := .all [
  .fact "Aus grobem Eigennutz" e.grossSelfish [grossSource],
  .fact "In großem Ausmaß" e.largeScale [grossSource]]

def Employer.serious (e : Employer) : Guard := .all [
  e.basic,
  .any [e.grossExample,
        .check "Ein Regelbeispiel des Abs. 4 Satz 2 Nr. 2 bis 5 ist verwirklicht" (e.otherExamples.any (fun n => 2 ≤ n && n ≤ 5))],
  .deny (.fact "Die Regelwirkung ist widerlegt" e.regularEffectRebutted [seriousSource])]

def Employer.waiver (e : Employer) : Guard := .all [
  .any [e.abs1, e.abs2Info, e.abs2Silence],
  .fact "Die Höhe der Beiträge wird der Einzugsstelle rechtzeitig schriftlich mitgeteilt" e.notifiedAmount [waiverAmountSource],
  .fact "Es wird dargelegt, warum die fristgemäße Zahlung nicht möglich ist" e.explained [waiverReasonSource],
  .fact "Der Arbeitgeber hat sich ernsthaft um die Zahlung bemüht" e.seriousEffort [waiverReasonSource]]

def Employer.paidLater (e : Employer) : Guard := .all [
  e.waiver,
  .fact "Die Beiträge werden innerhalb der bestimmten angemessenen Frist nachentrichtet" e.paidInTime [paidLaterSource]]

def Employer.findings (e : Employer) : List (Branch String) :=
  [⟨"stgb-266a-1-employee", [employeeSource, equivalentSource], e.actor,
     s!"Vorenthalten von Arbeitnehmerbeiträgen: {basicRange.text}", e.abs1, none⟩,
   ⟨"stgb-266a-2-false-info", [falseInfoSource], e.actor,
     s!"Vorenthalten von Arbeitgeberbeiträgen durch unrichtige Angaben: {basicRange.text}", e.abs2Info, none⟩,
   ⟨"stgb-266a-2-silence", [silenceSource], e.actor,
     s!"Vorenthalten von Arbeitgeberbeiträgen durch pflichtwidriges Unterlassen der Mitteilung: {basicRange.text}", e.abs2Silence, none⟩,
   ⟨"stgb-266a-3-withheld-parts", [withheldPartsSource, incomeTaxSource], e.actor,
     s!"Veruntreuen einbehaltener Lohnteile: {basicRange.text}", e.abs3, none⟩,
   ⟨"stgb-266a-3-income-tax", [incomeTaxSource], e.actor,
     "Einbehaltene Lohnsteuer fällt nicht unter Abs. 3", e.taxExcluded, none⟩,
   ⟨"stgb-266a-4-serious", [seriousSource, grossSource], e.actor,
     s!"Besonders schwerer Fall: {seriousRange.text}", e.serious, none⟩,
   ⟨"stgb-266a-5-equivalent", [equivalentSource], e.actor,
     "Der Täter steht dem Arbeitgeber gleich", e.equivalent, none⟩,
   ⟨"stgb-266a-6-waiver", [waiverSource, waiverAmountSource, waiverReasonSource], e.actor,
     "Das Gericht kann von Strafe absehen", e.waiver, none⟩,
   ⟨"stgb-266a-6-paid-later", [paidLaterSource], e.actor,
     "Der Täter wird insoweit nicht bestraft", e.paidLater, none⟩]

namespace Examples

def boss : Employer := { actor := "Gerd Lorenz" }

theorem contributions_are_due_whether_or_not_wages_are_paid :
    ({ boss with wagePaid := .no } : Employer).abs1.established ∧
    boss.abs1.established ∧
    ({ boss with canPay := .no } : Employer).abs1.established false ∧
    ({ boss with employeeContribDue := .no } : Employer).abs1.established false := by decide

theorem homework_clients_count_as_employers :
    ({ boss with employer := .no, homeworkClient := .yes } : Employer).abs1.established ∧
    ({ boss with employer := .no, homeworkClient := .yes } : Employer).equivalent.established ∧
    ({ boss with employer := .no } : Employer).abs1.established false ∧
    boss.equivalent.established false := by decide

theorem employer_shares_need_false_info_or_culpable_silence :
    ({ boss with employeeContribUnpaid := .no, employerContribUnpaid := .yes, falseInfo := .yes } : Employer).abs2Info.established ∧
    ({ boss with employeeContribUnpaid := .no, employerContribUnpaid := .yes, omittedInfo := .yes } : Employer).abs2Silence.established ∧
    ({ boss with employerContribUnpaid := .yes, omittedInfo := .yes, dutyToInform := .no } : Employer).abs2Silence.established false ∧
    ({ boss with employerContribUnpaid := .yes } : Employer).abs2Info.established false ∧
    ({ boss with employerContribUnpaid := .yes } : Employer).abs2Silence.established false := by decide

theorem withheld_parts_need_silence_and_exclude_income_tax :
    ({ boss with wageWithheldForThird := .yes } : Employer).abs3.established ∧
    ({ boss with wageWithheldForThird := .yes, employeeInformed := .yes } : Employer).abs3.established false ∧
    ({ boss with wageWithheldForThird := .yes, paidToThird := .yes } : Employer).abs3.established false ∧
    ({ boss with wageWithheldForThird := .yes, incomeTax := .yes } : Employer).abs3.established false ∧
    ({ boss with wageWithheldForThird := .yes, incomeTax := .yes } : Employer).taxExcluded.established := by decide

theorem serious_case_needs_gross_selfishness_and_large_scale :
    ({ boss with grossSelfish := .yes, largeScale := .yes } : Employer).serious.established ∧
    ({ boss with grossSelfish := .yes } : Employer).serious.established false ∧
    ({ boss with largeScale := .yes } : Employer).serious.established false ∧
    ({ boss with grossSelfish := .yes, largeScale := .yes, regularEffectRebutted := .yes } : Employer).serious.established false ∧
    seriousRange.minMonths = 6 ∧ seriousRange.maxMonths = 120 := by decide

theorem waiver_needs_notice_and_reason_and_impunity_needs_payment :
    ({ boss with notifiedAmount := .yes, explained := .yes, seriousEffort := .yes } : Employer).waiver.established ∧
    ({ boss with notifiedAmount := .yes, explained := .yes, seriousEffort := .yes } : Employer).paidLater.established false ∧
    ({ boss with notifiedAmount := .yes, explained := .yes, seriousEffort := .yes, paidInTime := .yes } : Employer).paidLater.established ∧
    ({ boss with notifiedAmount := .yes } : Employer).waiver.established false ∧
    ({ boss with explained := .yes, seriousEffort := .yes } : Employer).waiver.established false := by decide

private def demo (id description : String) (e : Employer) : PackageCase :=
  ⟨"stgb-" ++ id, description, e.findings, none, [],
    ["Arbeitgebereigenschaft, Fälligkeit, Zahlungsmöglichkeit, Angaben gegenüber der Einzugsstelle, Einbehalt, Ausmaß sowie Mitteilung und Nachentrichtung sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "266a-unpaid-wages" "Der Arbeitgeber zahlt keinen Lohn und führt die Arbeitnehmerbeiträge trotzdem nicht ab; die Beiträge sind fällig."
    { boss with wagePaid := .no },
  demo "266a-wages-paid" "Der Arbeitgeber zahlt den vollen Lohn, behält die Arbeitnehmeranteile ein und führt sie nicht ab." boss,
  demo "266a-cannot-pay" "Der Arbeitgeber ist zur Fälligkeit zahlungsunfähig und hat keine Mittel mehr, die Beiträge zu zahlen."
    { boss with canPay := .no },
  demo "266a-false-statements" "Der Arbeitgeber meldet Beschäftigte unvollständig an; die Arbeitgeberanteile werden nicht gezahlt."
    { boss with employeeContribUnpaid := .no, employerContribUnpaid := .yes, falseInfo := .yes },
  demo "266a-silence" "Der Arbeitgeber verschweigt der Einzugsstelle pflichtwidrig die Beschäftigung eines Minijobbers; Arbeitgeberanteile fehlen."
    { boss with employeeContribUnpaid := .no, employerContribUnpaid := .yes, omittedInfo := .yes },
  demo "266a-no-deception" "Die Arbeitgeberanteile werden nicht gezahlt, die Beschäftigten sind aber ordnungsgemäß gemeldet; es fehlt Täuschung oder Schweigen."
    { boss with employeeContribUnpaid := .no, employerContribUnpaid := .yes },
  demo "266a-withheld-third" "Der Arbeitgeber behält Beiträge zur betrieblichen Altersversorgung ein, zahlt sie nicht aus und sagt den Beschäftigten nichts."
    { boss with employeeContribUnpaid := .no, wageWithheldForThird := .yes },
  demo "266a-employee-informed" "Der Arbeitgeber behält Teile ein, zahlt sie nicht weiter, unterrichtet die Beschäftigten aber rechtzeitig."
    { boss with employeeContribUnpaid := .no, wageWithheldForThird := .yes, employeeInformed := .yes },
  demo "266a-income-tax" "Der Arbeitgeber behält Lohnsteuer ein und zahlt sie nicht ab; § 266a Abs. 3 erfasst sie nicht."
    { boss with employeeContribUnpaid := .no, wageWithheldForThird := .yes, incomeTax := .yes },
  demo "266a-homework-client" "Der Auftraggeber eines Heimarbeiters führt die Beiträge nicht ab; er ist kein Arbeitgeber, steht ihm aber gleich."
    { boss with employer := .no, homeworkClient := .yes },
  demo "266a-large-scale" "Der Arbeitgeber enthält aus grobem Eigennutz Beiträge in großem Ausmaß vor."
    { boss with grossSelfish := .yes, largeScale := .yes },
  demo "266a-small-scale" "Der Arbeitgeber handelt aus Eigennutz, das Ausmaß ist aber nicht groß; kein Regelbeispiel."
    { boss with grossSelfish := .yes },
  demo "266a-notified-in-time" "Der Arbeitgeber teilt rechtzeitig schriftlich die Höhe mit und legt seine ernsthaften Bemühungen dar, zahlt aber nicht nach."
    { boss with notifiedAmount := .yes, explained := .yes, seriousEffort := .yes },
  demo "266a-notified-and-paid" "Wie zuvor; die Beiträge werden innerhalb der von der Einzugsstelle gesetzten Frist nachentrichtet."
    { boss with notifiedAmount := .yes, explained := .yes, seriousEffort := .yes, paidInTime := .yes },
  demo "266a-no-reason" "Der Arbeitgeber teilt die Höhe mit, legt aber nicht dar, warum er nicht zahlen kann."
    { boss with notifiedAmount := .yes }
]

end Examples

def package : Package := ⟨"wage-withholding","Vorenthalten und Veruntreuen von Arbeitsentgelt nach § 266a StGB",Examples.cases⟩

end GermanLegalLean.StGB.WageWithholding
