import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.ObtainingServices

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev obtainingSource := "stgb.265a.1.1.obtaining-services-by-deception"
abbrev attemptSource := "stgb.265a.2.1.attempt-punishable"
abbrev complaintSource := "stgb.265a.3.1.sections-247-and-248a-apply"

def servicesPenalty : Range := { maxMonths := 12, fineMaxRates := some 360 }

structure Conduct where
  actor : String
  /-- Automat, öffentliches Telekommunikationsnetz, Beförderung, Zutritt zu Veranstaltung oder Einrichtung. -/
  coveredService : Evidence := .yes
  obtainedSurreptitiously : Evidence := .no
  intentNotToPay : Evidence := .yes
  /-- Subsidiarität: in anderen Vorschriften mit schwererer Strafe bedroht. -/
  higherPenalty : Evidence := .no
  completed : Bool := true
  /-- § 247 entsprechend: Angehöriger, Vormund, Betreuer, häusliche Gemeinschaft. -/
  relative : Evidence := .no
  /-- § 248a entsprechend: geringwertige Leistung. -/
  petty : Evidence := .no
  publicInterest : Evidence := .no
  deriving Repr

def Conduct.base (c : Conduct) (source : String) : List Guard := [
  .fact "Eine erfasste Leistung (Automat, öffentliches Telekommunikationsnetz, Beförderung, Zutritt)"
    c.coveredService [source],
  .fact "Absicht, das Entgelt nicht zu entrichten" c.intentNotToPay [source],
  .deny (.fact "Die Tat ist in anderen Vorschriften mit schwererer Strafe bedroht" c.higherPenalty [source])]

def Conduct.obtaining (c : Conduct) : Guard := .all (c.base obtainingSource ++ [
  .check "Die Tat ist vollendet" c.completed,
  .fact "Die Leistung wird erschlichen" c.obtainedSurreptitiously [obtainingSource]])

def Conduct.attempt (c : Conduct) : Guard := .all (c.base attemptSource ++ [
  .check "Die Tat ist nicht vollendet" !c.completed])

def Conduct.complaintRequired (c : Conduct) : Guard := .all [
  .any [c.obtaining, c.attempt],
  .any [
    .fact "Angehöriger, Vormund, Betreuer oder häusliche Gemeinschaft (§ 247 entsprechend)" c.relative [complaintSource],
    .all [.fact "Die Leistung ist geringwertig (§ 248a entsprechend)" c.petty [complaintSource],
          .deny (.fact "Die Strafverfolgungsbehörde bejaht das besondere öffentliche Interesse"
            c.publicInterest [complaintSource])]]]

def Conduct.findings (c : Conduct) : List (Branch String) :=
  [⟨"stgb-265a-obtaining", [obtainingSource], c.actor,
     s!"Erschleichen von Leistungen: {servicesPenalty.text}", c.obtaining, none⟩,
   ⟨"stgb-265a-attempt", [attemptSource], c.actor,
     s!"Versuchtes Erschleichen von Leistungen: {servicesPenalty.text}", c.attempt, none⟩,
   ⟨"stgb-265a-complaint", [complaintSource], c.actor,
     "Die Tat wird nur auf Antrag verfolgt", c.complaintRequired, none⟩]

namespace Examples

def fareDodger : Conduct := { actor := "Tim Lang", obtainedSurreptitiously := .yes }

theorem riding_without_a_ticket_is_obtaining_services :
    fareDodger.obtaining.established ∧
    ({ fareDodger with intentNotToPay := .no } : Conduct).obtaining.established false ∧
    ({ fareDodger with higherPenalty := .yes } : Conduct).obtaining.established false := by decide

theorem attempt_needs_an_incomplete_act :
    ({ fareDodger with completed := false } : Conduct).attempt.established ∧
    ({ fareDodger with completed := false } : Conduct).obtaining.established false ∧
    fareDodger.attempt.established false := by decide

theorem petty_cases_need_a_complaint_unless_public_interest :
    ({ fareDodger with petty := .yes } : Conduct).complaintRequired.established ∧
    ({ fareDodger with petty := .yes, publicInterest := .yes } : Conduct).complaintRequired.established false ∧
    ({ fareDodger with relative := .yes, publicInterest := .yes } : Conduct).complaintRequired.established := by decide

private def demo (id description : String) (c : Conduct) : PackageCase :=
  ⟨"stgb-" ++ id, description, c.findings, none, [],
    ["Erschleichen, Entgeltabsicht, Geringwertigkeit und Angehörigenstellung sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "265a-fare-dodging" "Tim Lang fährt mit der U-Bahn, ohne einen Fahrschein zu lösen, und will nicht zahlen." fareDodger,
  demo "265a-forgot-ticket" "Tim Lang hat seine Monatskarte vergessen; er will das Entgelt nicht vorenthalten."
    { fareDodger with intentNotToPay := .no },
  demo "265a-attempt" "Tim Lang wird schon an der Sperre angehalten, bevor er den Bahnsteig betritt."
    { fareDodger with completed := false, obtainedSurreptitiously := .no },
  demo "265a-subsidiary" "Die Leistung wird durch einen gefälschten Fahrschein erlangt; die schwerer bedrohte Tat geht vor."
    { fareDodger with higherPenalty := .yes },
  demo "265a-petty" "Eine einzelne Kurzstreckenfahrt; die Staatsanwaltschaft verneint das öffentliche Interesse."
    { fareDodger with petty := .yes },
  demo "265a-petty-public-interest" "Wiederholtes Schwarzfahren auf der Kurzstrecke; die Staatsanwaltschaft bejaht das öffentliche Interesse."
    { fareDodger with petty := .yes, publicInterest := .yes },
  demo "265a-relative" "Tim Lang schleicht sich in das Kino seines Vaters." { fareDodger with relative := .yes },
  demo "265a-not-covered" "Tim Lang lässt sich von einem Privatfahrer mitnehmen, ohne dass eine erfasste Leistung vorliegt."
    { fareDodger with coveredService := .no }
]

end Examples

def package : Package := ⟨"obtaining-services","Erschleichen von Leistungen nach § 265a StGB",Examples.cases⟩

end GermanLegalLean.StGB.ObtainingServices
