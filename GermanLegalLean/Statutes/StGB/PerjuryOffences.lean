import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.PerjuryOffences

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev unsworn153Source := "stgb.153.1.false-unsworn-testimony"
abbrev perjuryJurySource := "stgb.154.1.1.perjury"
abbrev lessSevereSource := "stgb.154.2.1.less-severe-perjury"
abbrev affirmationSource := "stgb.156.1.false-affirmation-in-lieu-of-oath"
abbrev negligentSource := "stgb.161.1.1.negligent-false-oath"
abbrev correctionSource := "stgb.161.2.1.timely-correction-exempts"
abbrev latenessSource := "stgb.161.2.2.lateness-of-correction"

def unsworn153Penalty : Range := { minMonths := 3, maxMonths := 60 }
def perjuryPenalty : Range := { minMonths := 12, maxMonths := 180 }
def lessSeverePenalty : Range := { minMonths := 6, maxMonths := 60 }
def affirmationPenalty : Range := { maxMonths := 36, fineMaxRates := some 360 }
def negligentPenalty : Range := { maxMonths := 12, fineMaxRates := some 360 }

structure Testimony where
  actor : String
  /-- Gericht oder Stelle, die zur eidlichen Vernehmung bzw. zur Abnahme von Eiden zuständig ist. -/
  competentBody : Evidence := .yes
  /-- § 153: Aussage als Zeuge oder Sachverständiger. -/
  witnessOrExpert : Evidence := .yes
  falseStatement : Evidence := .yes
  sworn : Evidence := .no
  /-- Behörde, die zur Abnahme einer Versicherung an Eides Statt zuständig ist. -/
  affirmationBody : Evidence := .no
  /-- Versicherung an Eides Statt falsch abgegeben oder unter Berufung darauf falsch ausgesagt. -/
  affirmation : Evidence := .no
  intentional : Evidence := .yes
  negligent : Evidence := .no
  lessSevere : Evidence := .no
  corrected : Evidence := .no
  /-- § 158 Abs. 3: Berichtigung bei der Stelle, einem Gericht, Staatsanwalt oder einer Polizeibehörde. -/
  correctedAtProperBody : Evidence := .no
  /-- § 158 Abs. 2: Berichtigung kann bei der Entscheidung nicht mehr verwertet werden. -/
  unusableInDecision : Evidence := .no
  harmToOther : Evidence := .no
  reportedOrInvestigated : Evidence := .no
  deriving Repr

def Testimony.unsworn (t : Testimony) : Guard := .all [
  .fact "Vor Gericht oder einer zur eidlichen Vernehmung zuständigen Stelle" t.competentBody [unsworn153Source],
  .fact "Als Zeuge oder Sachverständiger" t.witnessOrExpert [unsworn153Source],
  .fact "Die Aussage ist falsch" t.falseStatement [unsworn153Source],
  .deny (.fact "Die Aussage ist beeidet (sonst § 154)" t.sworn [unsworn153Source]),
  .fact "Vorsatz" t.intentional [unsworn153Source]]

def Testimony.perjuryActs (t : Testimony) (source : String) : Guard := .all [
  .fact "Vor Gericht oder einer zur Abnahme von Eiden zuständigen Stelle" t.competentBody [source],
  .fact "Falsch geschworen" t.sworn [source],
  .fact "Die beschworene Angabe ist falsch" t.falseStatement [source]]

def Testimony.affirmationActs (t : Testimony) (source : String) : Guard := .all [
  .fact "Vor einer zur Abnahme einer Versicherung an Eides Statt zuständigen Behörde" t.affirmationBody [source],
  .fact "Versicherung an Eides Statt falsch abgegeben oder unter Berufung darauf falsch ausgesagt"
    t.affirmation [source],
  .fact "Die Angabe ist falsch" t.falseStatement [source]]

def Testimony.perjury (t : Testimony) : Guard :=
  .all [t.perjuryActs perjuryJurySource, .fact "Vorsatz" t.intentional [perjuryJurySource]]

def Testimony.lessSeverePerjury (t : Testimony) : Guard :=
  .all [t.perjuryActs lessSevereSource, .fact "Vorsatz" t.intentional [lessSevereSource],
    .fact "Minder schwerer Fall" t.lessSevere [lessSevereSource]]

def Testimony.falseAffirmation (t : Testimony) : Guard :=
  .all [t.affirmationActs affirmationSource, .fact "Vorsatz" t.intentional [affirmationSource]]

/-- § 161 Abs. 1: Tat nach §§ 154 bis 156 aus Fahrlässigkeit. -/
def Testimony.negligentActs (t : Testimony) (source : String) : Guard := .all [
  .any [t.perjuryActs source, t.affirmationActs source],
  .fact "Fahrlässigkeit" t.negligent [source],
  .deny (.fact "Vorsatz" t.intentional [source])]

def Testimony.lateness (t : Testimony) (source : String) : Guard := .any [
  .fact "Die Berichtigung kann bei der Entscheidung nicht mehr verwertet werden" t.unusableInDecision [source],
  .fact "Aus der Tat ist einem anderen ein Nachteil entstanden" t.harmToOther [source],
  .fact "Gegen den Täter ist Anzeige erstattet oder eine Untersuchung eingeleitet" t.reportedOrInvestigated [source]]

def Testimony.timelyCorrection (t : Testimony) (source : String) : Guard := .all [
  .fact "Die falsche Angabe wird berichtigt" t.corrected [source],
  .fact "Berichtigung bei einer zuständigen Stelle (§ 158 Abs. 3)" t.correctedAtProperBody [source],
  .deny (t.lateness source)]

def Testimony.negligentOffence (t : Testimony) : Guard :=
  .all [t.negligentActs negligentSource, .deny (t.timelyCorrection negligentSource)]

def Testimony.exempt (t : Testimony) : Guard :=
  .all [t.negligentActs correctionSource, t.timelyCorrection correctionSource]

def Testimony.late (t : Testimony) : Guard :=
  .all [.fact "Die falsche Angabe wird berichtigt" t.corrected [latenessSource], t.lateness latenessSource]

def Testimony.findings (t : Testimony) : List (Branch String) :=
  [⟨"stgb-153-unsworn", [unsworn153Source], t.actor,
     s!"Falsche uneidliche Aussage: {unsworn153Penalty.text}", t.unsworn, none⟩,
   ⟨"stgb-154-perjury", [perjuryJurySource], t.actor,
     s!"Meineid: {perjuryPenalty.text}", t.perjury, none⟩,
   ⟨"stgb-154-less-severe", [lessSevereSource], t.actor,
     s!"Meineid, minder schwerer Fall: {lessSeverePenalty.text}", t.lessSeverePerjury, none⟩,
   ⟨"stgb-156-affirmation", [affirmationSource], t.actor,
     s!"Falsche Versicherung an Eides Statt: {affirmationPenalty.text}", t.falseAffirmation, none⟩,
   ⟨"stgb-161-negligent", [negligentSource], t.actor,
     s!"Fahrlässiger Falscheid oder fahrlässige falsche Versicherung: {negligentPenalty.text}",
     t.negligentOffence, none⟩,
   ⟨"stgb-161-exempt", [correctionSource], t.actor,
     "Straflosigkeit wegen rechtzeitiger Berichtigung", t.exempt, none⟩,
   ⟨"stgb-161-late", [latenessSource], t.actor,
     "Die Berichtigung ist verspätet", t.late, none⟩]

namespace Examples

def witnessLie : Testimony := { actor := "Jan Moll" }
def oathLie : Testimony := { witnessLie with sworn := .yes }
def affirmationLie : Testimony :=
  { actor := "Eva Roth", competentBody := .no, affirmationBody := .yes, affirmation := .yes }
def carelessOath : Testimony := { oathLie with intentional := .no, negligent := .yes }

theorem unsworn_testimony_needs_competent_body_and_no_oath :
    witnessLie.unsworn.established ∧
    ({ witnessLie with competentBody := .no } : Testimony).unsworn.established false ∧
    ({ witnessLie with intentional := .no } : Testimony).unsworn.established false ∧
    oathLie.unsworn.established false := by decide

theorem perjury_needs_oath_and_intent_and_less_severe_lowers_range :
    oathLie.perjury.established ∧ witnessLie.perjury.established false ∧
    ({ oathLie with intentional := .no } : Testimony).perjury.established false ∧
    oathLie.lessSeverePerjury.established false ∧
    ({ oathLie with lessSevere := .yes } : Testimony).lessSeverePerjury.established ∧
    perjuryPenalty.minMonths = 12 ∧ lessSeverePenalty.minMonths = 6 := by decide

theorem affirmation_in_lieu_of_oath_needs_competent_authority :
    affirmationLie.falseAffirmation.established ∧
    ({ affirmationLie with affirmationBody := .no } : Testimony).falseAffirmation.established false ∧
    affirmationLie.perjury.established false := by decide

theorem negligence_is_punishable_unless_corrected_in_time :
    carelessOath.negligentOffence.established ∧ oathLie.negligentOffence.established false ∧
    ({ carelessOath with corrected := .yes, correctedAtProperBody := .yes } : Testimony).exempt.established ∧
    ({ carelessOath with corrected := .yes, correctedAtProperBody := .yes } : Testimony).negligentOffence.established false := by
  decide

theorem correction_is_late_after_report_harm_or_unusability :
    ({ carelessOath with corrected := .yes, correctedAtProperBody := .yes, reportedOrInvestigated := .yes } : Testimony).late.established ∧
    ({ carelessOath with corrected := .yes, correctedAtProperBody := .yes, harmToOther := .yes } : Testimony).negligentOffence.established ∧
    ({ carelessOath with corrected := .yes, correctedAtProperBody := .yes } : Testimony).late.established false := by
  decide

private def demo (id description : String) (t : Testimony) : PackageCase :=
  ⟨"stgb-" ++ id, description, t.findings, none, [],
    ["Zuständigkeit der Stelle, Falschheit, Eid, Vorsatz und Berichtigung sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "153-lie" "Jan Moll sagt als Zeuge vor Gericht vorsätzlich falsch aus, ohne vereidigt zu sein." witnessLie,
  demo "153-police" "Jan Moll lügt bei der Polizei; sie ist keine zur eidlichen Vernehmung zuständige Stelle."
    { witnessLie with competentBody := .no },
  demo "153-believed-true" "Jan Moll sagt objektiv Falsches aus, hält es aber für wahr; kein Vorsatz."
    { witnessLie with intentional := .no },
  demo "154-perjury" "Jan Moll schwört vor Gericht vorsätzlich falsch: Meineid statt uneidlicher Aussage." oathLie,
  demo "154-2-less-severe" "Jan Moll schwört falsch, aber nur zu einer Nebensache; minder schwerer Fall."
    { oathLie with lessSevere := .yes },
  demo "154-corrected" "Jan Moll berichtigt seinen Meineid rechtzeitig; die Strafbarkeit bleibt (nur § 158 Milderung)."
    { oathLie with corrected := .yes, correctedAtProperBody := .yes },
  demo "156-affirmation" "Eva Roth gibt gegenüber der zuständigen Behörde eine falsche Versicherung an Eides Statt ab."
    affirmationLie,
  demo "156-wrong-authority" "Eva Roth versichert falsch an Eides Statt gegenüber einer unzuständigen Stelle."
    { affirmationLie with affirmationBody := .no },
  demo "161-negligent-oath" "Jan Moll schwört fahrlässig falsch, weil er sich ungeprüft auf sein Gedächtnis verlässt."
    carelessOath,
  demo "161-negligent-affirmation" "Eva Roth versichert fahrlässig falsch an Eides Statt."
    { affirmationLie with intentional := .no, negligent := .yes },
  demo "161-2-corrected" "Jan Moll berichtigt seinen fahrlässig falschen Eid rechtzeitig bei Gericht; straflos."
    { carelessOath with corrected := .yes, correctedAtProperBody := .yes },
  demo "161-2-too-late" "Jan Moll berichtigt erst, nachdem Anzeige gegen ihn erstattet wurde; verspätet."
    { carelessOath with corrected := .yes, correctedAtProperBody := .yes, reportedOrInvestigated := .yes }
]

end Examples

def package : Package := ⟨"perjury-offences","Aussagedelikte nach §§ 153, 154, 156, 161 StGB",Examples.cases⟩

end GermanLegalLean.StGB.PerjuryOffences
