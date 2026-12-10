import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.StGB.SentencingThresholds

open BGB (Branch Package PackageCase)

abbrev reconciliationSource := "stgb.46a.1.offender-victim-reconciliation"
abbrev shortPrisonSource := "stgb.47.1.short-prison-only-if-indispensable"
abbrev fineInsteadSource := "stgb.47.2.1.fine-instead-of-short-prison"
abbrev fineMinimumSource := "stgb.47.2.2.thirty-rates-per-month-of-raised-minimum"
abbrev warningSource := "stgb.59.1.1.warning-with-reserved-fine"
abbrev measureSource := "stgb.59.2.2.no-warning-beside-measures"
abbrev dispenseSource := "stgb.60.1.dispense-with-penalty"
abbrev dispenseLimitSource := "stgb.60.2.not-above-one-year"

/-- Die verwirkte, also nach Strafzumessung angemessene Strafe. -/
inductive Deserved where
  | prison (months : Nat)
  | fine (rates : Nat)
  deriving BEq, DecidableEq, Repr

structure Sentencing where
  person : String
  deserved : Deserved
  fineThreatened : Bool := true
  minimumMonths : Nat := 1
  prisonIndispensable : Evidence := .no
  reconciliation : Evidence := .no
  personalCompensation : Evidence := .no
  goodPrognosis : Evidence := .unknown
  specialCircumstances : Evidence := .unknown
  defenceOfLegalOrder : Evidence := .no
  measureOrdered : Bool := false
  severeConsequences : Evidence := .no
  deriving Repr

def Sentencing.atMostOneYearOrFine (s : Sentencing) : Bool :=
  match s.deserved with
  | .prison m => m ≤ 12
  | .fine n => n ≤ 360

def Sentencing.prisonOverOneYear (s : Sentencing) : Bool :=
  match s.deserved with
  | .prison m => m > 12
  | .fine _ => false

def Sentencing.shortPrison (s : Sentencing) : Bool :=
  match s.deserved with
  | .prison m => m < 6
  | .fine _ => false

/-- Mindestzahl der Tagessätze bei Geldstrafe nach § 47 Abs. 2: dreißig je Monat erhöhter Mindeststrafe. -/
def Sentencing.fineMinimumRates (s : Sentencing) : Nat :=
  if s.minimumMonths > 1 then 30 * s.minimumMonths else 5

def Sentencing.prisonAllowed (s : Sentencing) : Guard := .all [
  .check "Eine Freiheitsstrafe ist verwirkt" (match s.deserved with | .prison _ => true | .fine _ => false),
  .any [.check "Die Freiheitsstrafe beträgt mindestens sechs Monate" !s.shortPrison,
        .fact "Besondere Umstände machen die kurze Freiheitsstrafe unerlässlich" s.prisonIndispensable [shortPrisonSource]]]

def Sentencing.fineInstead (s : Sentencing) : Guard := .all [
  .check "Das Gesetz droht keine Geldstrafe an" !s.fineThreatened,
  .check "Eine Freiheitsstrafe von sechs Monaten oder darüber kommt nicht in Betracht" s.shortPrison,
  .deny (.fact "Die kurze Freiheitsstrafe ist unerlässlich" s.prisonIndispensable [shortPrisonSource])]

def Sentencing.reconciled (s : Sentencing) : Guard := .any [
  .fact "Täter-Opfer-Ausgleich: die Tat ist ganz oder überwiegend wiedergutgemacht oder ernsthaft erstrebt" s.reconciliation [reconciliationSource],
  .fact "Entschädigung des Opfers unter erheblichen persönlichen Leistungen" s.personalCompensation [reconciliationSource]]

def Sentencing.reconciliationDispense (s : Sentencing) : Guard := .all [
  s.reconciled,
  .check "Keine höhere Strafe als Freiheitsstrafe bis zu einem Jahr oder Geldstrafe bis zu 360 Tagessätzen" s.atMostOneYearOrFine]

def Sentencing.warning (s : Sentencing) : Guard := .all [
  .check "Geldstrafe bis zu 180 Tagessätzen ist verwirkt" (match s.deserved with | .fine n => n ≤ 180 | .prison _ => false),
  .fact "Künftig sind auch ohne Verurteilung keine Straftaten zu erwarten" s.goodPrognosis [warningSource],
  .fact "Besondere Umstände machen die Verhängung von Strafe entbehrlich" s.specialCircumstances [warningSource],
  .deny (.fact "Die Verteidigung der Rechtsordnung gebietet die Verurteilung" s.defenceOfLegalOrder [warningSource]),
  .check "Keine Maßregel der Besserung und Sicherung ist angeordnet" !s.measureOrdered]

def Sentencing.dispense (s : Sentencing) : Guard := .all [
  .fact "Die Folgen der Tat haben den Täter so schwer getroffen, dass Strafe offensichtlich verfehlt wäre" s.severeConsequences [dispenseSource],
  .check "Keine Freiheitsstrafe von mehr als einem Jahr ist verwirkt" !s.prisonOverOneYear]

def Sentencing.findings (s : Sentencing) : List (Branch String) :=
  [⟨"stgb-47-1-prison", [shortPrisonSource], s.person, "Die Freiheitsstrafe darf verhängt werden", s.prisonAllowed, none⟩,
   ⟨"stgb-47-2-fine", [fineInsteadSource, fineMinimumSource, shortPrisonSource], s.person,
     s!"Das Gericht verhängt Geldstrafe von mindestens {s.fineMinimumRates} Tagessätzen", s.fineInstead, none⟩,
   ⟨"stgb-46a-mitigation", [reconciliationSource], s.person, "Die Strafe kann nach § 49 Abs. 1 gemildert werden", s.reconciled, none⟩,
   ⟨"stgb-46a-dispense", [reconciliationSource], s.person, "Das Gericht kann nach § 46a von Strafe absehen", s.reconciliationDispense, none⟩,
   ⟨"stgb-59-warning", [warningSource, measureSource], s.person, "Das Gericht kann verwarnen und die Verurteilung vorbehalten", s.warning, none⟩,
   ⟨"stgb-60-dispense", [dispenseSource, dispenseLimitSource], s.person, "Das Gericht sieht von Strafe ab", s.dispense, none⟩]

namespace Examples

def pickpocket : Sentencing := { person := "Gina Wahl", deserved := .prison 3 }

theorem short_prison_needs_indispensability :
    pickpocket.prisonAllowed.established false ∧
    ({ pickpocket with prisonIndispensable := .yes } : Sentencing).prisonAllowed.established ∧
    ({ pickpocket with deserved := .prison 6 } : Sentencing).prisonAllowed.established := by decide

theorem fine_instead_of_short_prison_with_thirty_rates_per_month :
    let s : Sentencing := { pickpocket with fineThreatened := false, minimumMonths := 3 }
    s.fineInstead.established ∧ s.fineMinimumRates = 90 ∧
    ({ pickpocket with fineThreatened := false } : Sentencing).fineMinimumRates = 5 := by decide

theorem reconciliation_dispense_only_up_to_one_year :
    ({ pickpocket with deserved := .prison 12, reconciliation := .yes } : Sentencing).reconciliationDispense.established ∧
    ({ pickpocket with deserved := .prison 13, reconciliation := .yes } : Sentencing).reconciliationDispense.established false ∧
    ({ pickpocket with deserved := .prison 13, reconciliation := .yes } : Sentencing).reconciled.established := by decide

def firstOffender : Sentencing :=
  { person := "Jan Ost", deserved := .fine 90, goodPrognosis := .yes, specialCircumstances := .yes }

theorem warning_needs_fine_up_to_180_rates_and_no_measure :
    firstOffender.warning.established ∧
    ({ firstOffender with deserved := .fine 181 } : Sentencing).warning.established false ∧
    ({ firstOffender with measureOrdered := true } : Sentencing).warning.established false ∧
    ({ firstOffender with deserved := .prison 3 } : Sentencing).warning.established false := by decide

def driver : Sentencing := { person := "Karl Mohr", deserved := .prison 12, severeConsequences := .yes }

theorem dispense_for_severe_consequences_up_to_one_year :
    driver.dispense.established ∧
    ({ driver with deserved := .prison 13 } : Sentencing).dispense.established false ∧
    ({ driver with deserved := .fine 360 } : Sentencing).dispense.established := by decide

private def demo (id description : String) (s : Sentencing) : PackageCase :=
  ⟨"stgb-" ++ id, description, s.findings, none, [],
    ["Die verwirkte Strafe und die Wertungen (Unerlässlichkeit, Prognose, besondere Umstände, Folgen der Tat) sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "47-1-short" "Drei Monate verwirkt, keine besonderen Umstände." pickpocket,
  demo "47-1-indispensable" "Drei Monate, die Freiheitsstrafe ist unerlässlich." { pickpocket with prisonIndispensable := .yes },
  demo "47-2-fine" "Das Gesetz droht nur Freiheitsstrafe ab drei Monaten an; drei Monate sind verwirkt."
    { pickpocket with fineThreatened := false, minimumMonths := 3 },
  demo "46a-dispense" "Ein Jahr verwirkt, Täter-Opfer-Ausgleich gelungen." { pickpocket with deserved := .prison 12, reconciliation := .yes },
  demo "46a-too-high" "Dreizehn Monate verwirkt, Täter-Opfer-Ausgleich gelungen." { pickpocket with deserved := .prison 13, reconciliation := .yes },
  demo "59-warning" "90 Tagessätze, günstige Prognose und besondere Umstände." firstOffender,
  demo "59-too-high" "181 Tagessätze verwirkt." { firstOffender with deserved := .fine 181 },
  demo "59-2-measure" "Neben der Verwarnung ist eine Maßregel angeordnet." { firstOffender with measureOrdered := true },
  demo "60-dispense" "Der Täter wurde bei dem von ihm verschuldeten Unfall schwer verletzt; ein Jahr verwirkt." driver,
  demo "60-too-high" "Dreizehn Monate verwirkt." { driver with deserved := .prison 13 }
]

end Examples

def package : Package := ⟨"sentencing-thresholds","Schwellen der Strafzumessung nach §§ 46a, 47, 59, 60 StGB",Examples.cases⟩

end GermanLegalLean.StGB.SentencingThresholds
