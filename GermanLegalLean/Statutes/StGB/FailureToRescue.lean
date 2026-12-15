import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.FailureToRescue

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev omissionSource := "stgb.323c.1.1.failure-to-render-assistance"
abbrev obstructionSource := "stgb.323c.2.1.obstructing-a-helper"

def rescuePenalty : Range := { maxMonths := 12, fineMaxRates := some 360 }

structure Situation where
  actor : String
  /-- Unglücksfall, gemeine Gefahr oder Not. -/
  emergency : Evidence := .yes
  intent : Evidence := .yes
  helped : Evidence := .no
  /-- Hilfe ist erforderlich (nicht etwa schon ausreichend geleistet oder sinnlos). -/
  necessary : Evidence := .yes
  /-- Erhebliche eigene Gefahr bei der Hilfe. -/
  ownDanger : Evidence := .no
  /-- Verletzung anderer wichtiger Pflichten. -/
  otherDuties : Evidence := .no
  /-- Sonst den Umständen nach zuzumuten. -/
  reasonable : Evidence := .yes
  /-- Abs. 2: behindert eine Person, die einem Dritten Hilfe leistet oder leisten will. -/
  obstructsHelper : Evidence := .no
  deriving Repr

def Situation.omission (s : Situation) : Guard := .all [
  .fact "Unglücksfall, gemeine Gefahr oder Not" s.emergency [omissionSource],
  .fact "Vorsatz" s.intent [omissionSource],
  .deny (.fact "Der Täter leistet Hilfe" s.helped [omissionSource]),
  .fact "Hilfe ist erforderlich" s.necessary [omissionSource],
  .deny (.fact "Die Hilfe brächte erhebliche eigene Gefahr" s.ownDanger [omissionSource]),
  .deny (.fact "Die Hilfe verletzte andere wichtige Pflichten" s.otherDuties [omissionSource]),
  .fact "Die Hilfe ist den Umständen nach zuzumuten" s.reasonable [omissionSource]]

def Situation.obstruction (s : Situation) : Guard := .all [
  .fact "Unglücksfall, gemeine Gefahr oder Not" s.emergency [obstructionSource],
  .fact "Vorsatz" s.intent [obstructionSource],
  .fact "Der Täter behindert eine Person, die einem Dritten Hilfe leistet oder leisten will"
    s.obstructsHelper [obstructionSource]]

def Situation.findings (s : Situation) : List (Branch String) :=
  [⟨"stgb-323c-omission", [omissionSource], s.actor,
     s!"Unterlassene Hilfeleistung: {rescuePenalty.text}", s.omission, none⟩,
   ⟨"stgb-323c-obstruction", [obstructionSource], s.actor,
     s!"Behinderung von hilfeleistenden Personen: {rescuePenalty.text}", s.obstruction, none⟩]

namespace Examples

def passerby : Situation := { actor := "Uwe Hahn" }
def gawker : Situation := { actor := "Lea Kurz", helped := .yes, obstructsHelper := .yes }

theorem passing_by_an_accident_is_failure_to_rescue :
    passerby.omission.established ∧
    ({ passerby with helped := .yes } : Situation).omission.established false := by decide

theorem own_danger_or_other_duties_exclude_the_duty :
    ({ passerby with ownDanger := .yes } : Situation).omission.established false ∧
    ({ passerby with otherDuties := .yes } : Situation).omission.established false ∧
    ({ passerby with necessary := .no } : Situation).omission.established false := by decide

theorem obstructing_a_helper_is_punishable_even_without_own_omission :
    gawker.obstruction.established ∧ gawker.omission.established false := by decide

private def demo (id description : String) (s : Situation) : PackageCase :=
  ⟨"stgb-" ++ id, description, s.findings, none, [],
    ["Unglücksfall, Erforderlichkeit und Zumutbarkeit sind festgestellt; sie werden nicht ausgelegt."]⟩

def cases : List PackageCase := [
  demo "323c-passerby" "Uwe Hahn fährt an einem Verletzten am Straßenrand vorbei, ohne anzuhalten oder einen Notruf abzusetzen."
    passerby,
  demo "323c-calls-ambulance" "Uwe Hahn hält an und ruft den Rettungsdienst." { passerby with helped := .yes },
  demo "323c-own-danger" "Ein Nichtschwimmer springt nicht in den reißenden Fluss, um einen Ertrinkenden zu retten."
    { passerby with ownDanger := .yes },
  demo "323c-other-duty" "Die Notärztin fährt an einem Leichtverletzten vorbei, weil sie zu einem Herzstillstand gerufen ist."
    { passerby with otherDuties := .yes },
  demo "323c-help-already-given" "Mehrere Rettungskräfte versorgen den Verletzten bereits; weitere Hilfe ist nicht erforderlich."
    { passerby with necessary := .no },
  demo "323c-2-gawker" "Lea Kurz filmt den Unfall und versperrt den Sanitätern den Weg."
    gawker,
  demo "323c-2-no-obstruction" "Lea Kurz steht abseits und lässt die Sanitäter durch."
    { gawker with obstructsHelper := .no }
]

end Examples

def package : Package := ⟨"failure-to-rescue","Unterlassene Hilfeleistung und Behinderung von hilfeleistenden Personen nach § 323c StGB",Examples.cases⟩

end GermanLegalLean.StGB.FailureToRescue
