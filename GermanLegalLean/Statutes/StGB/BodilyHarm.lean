import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.BodilyHarm

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev harmSource := "stgb.223.1.1.bodily-harm"
abbrev harmAttemptSource := "stgb.223.2.1.attempt-punishable"
abbrev dangerousSource := "stgb.224.1.1.dangerous-bodily-harm"
abbrev seriousSource := "stgb.226.1.1.serious-consequences"
abbrev intendedSource := "stgb.226.2.1.consequence-intended-or-known"
abbrev seriousLessSource := "stgb.226.3.1.less-serious-cases"
abbrev negligentSource := "stgb.229.1.negligent-bodily-harm"
abbrev complaintSource := "stgb.230.1.1.complaint-unless-public-interest"
abbrev superiorSource := "stgb.230.2.1.complaint-by-superior"

def basicRange : Range := { maxMonths := 60, fineMaxRates := some 360 }
def dangerousRange : Range := { minMonths := 6, maxMonths := 120 }
def dangerousLessRange : Range := { minMonths := 3, maxMonths := 60 }
def consequenceRange : Range := { minMonths := 12, maxMonths := 120 }
def seriousLessRange : Range := { minMonths := 6, maxMonths := 60 }
def intendedRange : Range := { minMonths := 36, maxMonths := 180 }
def intendedLessRange : Range := { minMonths := 12, maxMonths := 120 }
def negligentRange : Range := { maxMonths := 36, fineMaxRates := some 360 }

structure Injury where
  actor : String
  harmed : Evidence := .yes
  intent : Evidence := .yes
  completed : Bool := true
  /-- Begehungsweisen nach § 224 Abs. 1 Nr. 1 bis 5. -/
  dangerousMeans : List Nat := []
  /-- Schwere Folgen nach § 226 Abs. 1 Nr. 1 bis 3. -/
  seriousConsequences : List Nat := []
  consequenceNegligent : Evidence := .yes
  consequenceIntended : Evidence := .no
  lessSevere : Evidence := .no
  negligence : Evidence := .no
  publicInterest : Evidence := .no
  victimOfficialOnDuty : Evidence := .no
  deriving Repr

def Injury.intentional (i : Injury) : Guard := .all [
  .fact "Vorsatz" i.intent [harmSource],
  .any [.fact "Die andere Person ist körperlich misshandelt oder an der Gesundheit geschädigt" i.harmed [harmSource],
        .check "Versuch (§ 223 Abs. 2)" !i.completed]]

def Injury.dangerous (i : Injury) : Guard := .all [
  i.intentional,
  .check "Eine Begehungsweise des § 224 Abs. 1 ist verwirklicht" (i.dangerousMeans.any (fun n => 1 ≤ n && n ≤ 5))]

def Injury.serious (i : Injury) : Guard := .all [
  i.intentional,
  .check "Die Körperverletzung ist vollendet" i.completed,
  .check "Eine schwere Folge des § 226 Abs. 1 ist eingetreten" (i.seriousConsequences.any (fun n => 1 ≤ n && n ≤ 3)),
  .any [.fact "Die schwere Folge ist wenigstens fahrlässig verursacht (§ 18)" i.consequenceNegligent [seriousSource],
        .fact "Die schwere Folge ist absichtlich oder wissentlich verursacht" i.consequenceIntended [intendedSource]]]

def Injury.seriousRange (i : Injury) : Range :=
  match i.consequenceIntended == .yes, i.lessSevere == .yes with
  | true, false => intendedRange
  | true, true => intendedLessRange
  | false, false => consequenceRange
  | false, true => seriousLessRange

def Injury.negligentHarm (i : Injury) : Guard := .all [
  .deny (.fact "Vorsatz" i.intent [negligentSource]),
  .fact "Die Körperverletzung ist fahrlässig verursacht" i.negligence [negligentSource],
  .fact "Die andere Person ist verletzt" i.harmed [negligentSource]]

def Injury.complaintRequired (i : Injury) : Guard := .all [
  .any [i.intentional, i.negligentHarm],
  .deny i.dangerous, .deny i.serious,
  .deny (.fact "Die Strafverfolgungsbehörde bejaht das besondere öffentliche Interesse" i.publicInterest [complaintSource])]

def Injury.findings (i : Injury) : List (Branch String) :=
  [⟨"stgb-223-harm", [harmSource, harmAttemptSource], i.actor, s!"Körperverletzung: {basicRange.text}", i.intentional, none⟩,
   ⟨"stgb-224-dangerous", [dangerousSource], i.actor,
     s!"Gefährliche Körperverletzung: {(if i.lessSevere == .yes then dangerousLessRange else dangerousRange).text}", i.dangerous, none⟩,
   ⟨"stgb-226-serious", [seriousSource, intendedSource, seriousLessSource], i.actor,
     s!"Schwere Körperverletzung: {i.seriousRange.text}", i.serious, none⟩,
   ⟨"stgb-229-negligent", [negligentSource], i.actor, s!"Fahrlässige Körperverletzung: {negligentRange.text}", i.negligentHarm, none⟩,
   ⟨"stgb-230-complaint", [complaintSource], i.actor, "Die Tat wird nur auf Antrag verfolgt", i.complaintRequired, none⟩,
   ⟨"stgb-230-superior", [superiorSource], i.actor, "Auch der Dienstvorgesetzte kann den Antrag stellen",
     .all [i.complaintRequired, .fact "Die Tat richtet sich gegen einen Amtsträger im Dienst" i.victimOfficialOnDuty [superiorSource]], none⟩]

namespace Examples

def slap : Injury := { actor := "Gina Wahl" }
def knife : Injury := { actor := "Rolf Hein", dangerousMeans := [2] }
def eye : Injury := { actor := "Rolf Hein", dangerousMeans := [2], seriousConsequences := [1] }
def cyclist : Injury := { actor := "Jan Ost", intent := .no, negligence := .yes }

theorem simple_and_negligent_harm_need_a_complaint :
    slap.complaintRequired.established ∧ cyclist.complaintRequired.established ∧
    ({ slap with publicInterest := .yes } : Injury).complaintRequired.established false := by decide

theorem dangerous_harm_needs_no_complaint :
    knife.dangerous.established ∧ knife.complaintRequired.established false := by decide

theorem serious_consequence_ranges :
    eye.serious.established ∧ eye.seriousRange = consequenceRange ∧
    ({ eye with consequenceIntended := .yes } : Injury).seriousRange = intendedRange ∧
    ({ eye with lessSevere := .yes } : Injury).seriousRange = seriousLessRange ∧
    ({ eye with consequenceIntended := .yes, lessSevere := .yes } : Injury).seriousRange = intendedLessRange := by decide

theorem unforeseeable_consequence_is_not_serious_harm :
    ({ eye with consequenceNegligent := .no } : Injury).serious.established false ∧
    ({ eye with completed := false } : Injury).serious.established false := by decide

theorem intent_excludes_negligent_harm :
    slap.negligentHarm.established false ∧ cyclist.intentional.established false := by decide

private def demo (id description : String) (i : Injury) : PackageCase :=
  ⟨"stgb-" ++ id, description, i.findings, none, [],
    ["Vorsatz, Fahrlässigkeit, Begehungsweise und Folgen sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "223-slap" "Ohrfeige mit Rötung." slap,
  demo "230-public-interest" "Ohrfeige, die Staatsanwaltschaft bejaht das öffentliche Interesse." { slap with publicInterest := .yes },
  demo "230-2-police" "Ohrfeige gegen einen Polizeibeamten im Dienst." { slap with victimOfficialOnDuty := .yes },
  demo "223-attempt" "Der Schlag verfehlt das Opfer." { slap with harmed := .no, completed := false },
  demo "224-knife" "Stich mit einem Messer in den Arm." knife,
  demo "224-less-severe" "Schlag mit einem Stock, minder schwerer Fall." { knife with lessSevere := .yes },
  demo "226-eye" "Messerstich, das Opfer verliert das Sehvermögen auf einem Auge." eye,
  demo "226-2-intended" "Der Täter sticht gezielt ins Auge, um es zu zerstören." { eye with consequenceIntended := .yes },
  demo "226-unforeseeable" "Die Erblindung war für den Täter nicht vorhersehbar." { eye with consequenceNegligent := .no },
  demo "229-cyclist" "Ein Radfahrer übersieht einen Fußgänger und verletzt ihn." cyclist
]

end Examples

def package : Package := ⟨"bodily-harm","Körperverletzung, gefährliche und schwere Körperverletzung, fahrlässige Körperverletzung und Strafantrag nach §§ 223, 224, 226, 229, 230 StGB",Examples.cases⟩

end GermanLegalLean.StGB.BodilyHarm
