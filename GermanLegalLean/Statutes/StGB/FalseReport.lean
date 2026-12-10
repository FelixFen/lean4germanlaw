import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.FalseReport

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev feigningSource := "stgb.145d.1.1.feigning-an-offence"
abbrev deceptionSource := "stgb.145d.2.1.deception-about-participants"
abbrev leniencySource := "stgb.145d.3.1.feigning-to-obtain-leniency"
abbrev lessSevereSource := "stgb.145d.4.1.less-severe-cases"

def basicPenalty : Range := { maxMonths := 36, fineMaxRates := some 360 }
def leniencyPenalty : Range := { minMonths := 3, maxMonths := 60 }
def leniencyLessSeverePenalty : Range := { maxMonths := 36, fineMaxRates := some 360 }

structure Report where
  actor : String
  /-- Behörde oder zur Entgegennahme von Anzeigen zuständige Stelle. -/
  authority : Evidence := .yes
  againstBetterKnowledge : Evidence := .yes
  /-- Abs. 1 Nr. 1: vorgetäuscht, dass eine rechtswidrige Tat begangen worden sei. -/
  feignsCommittedOffence : Evidence := .no
  /-- Abs. 1 Nr. 2: vorgetäuscht, dass eine Tat nach § 126 Abs. 1 bevorstehe. -/
  feignsImminentOffence : Evidence := .no
  /-- Abs. 2: Täuschung über den Beteiligten einer begangenen oder bevorstehenden Tat. -/
  deceivesAboutParticipant : Evidence := .no
  participantOfCommittedOffence : Evidence := .no
  /-- Abs. 3: Absicht, eine Strafmilderung oder ein Absehen von Strafe (§ 46b u. a.) zu erlangen. -/
  leniencyIntent : Evidence := .no
  /-- Abs. 3 Nr. 2, 3: Vortäuschen oder Täuschen über eine bevorstehende Katalogtat. -/
  leniencyCatalogue : Evidence := .no
  lessSevere : Evidence := .no
  /-- Subsidiarität: die Tat ist in § 164, § 258 oder § 258a mit Strafe bedroht. -/
  coveredElsewhere : Evidence := .no
  deriving Repr

def Report.common (r : Report) (source : String) : List Guard := [
  .fact "Gegenüber einer Behörde oder zuständigen Stelle" r.authority [source],
  .fact "Wider besseres Wissen" r.againstBetterKnowledge [source],
  .deny (.fact "Die Tat ist in § 164, § 258 oder § 258a mit Strafe bedroht" r.coveredElsewhere [source])]

def Report.feigning (r : Report) : Guard := .all (r.common feigningSource ++ [
  .any [.fact "Vortäuschen einer begangenen rechtswidrigen Tat (Nr. 1)" r.feignsCommittedOffence [feigningSource],
        .fact "Vortäuschen einer bevorstehenden Tat nach § 126 Abs. 1 (Nr. 2)" r.feignsImminentOffence [feigningSource]]])

def Report.deception (r : Report) : Guard := .all (r.common deceptionSource ++ [
  .fact "Täuschung über den Beteiligten an einer begangenen oder bevorstehenden Tat"
    r.deceivesAboutParticipant [deceptionSource]])

def Report.leniency (r : Report) : Guard := .all [
  .fact "Absicht, eine Strafmilderung oder ein Absehen von Strafe zu erlangen" r.leniencyIntent [leniencySource],
  .any [
    .all [r.feigning, .fact "Vorgetäuscht ist eine begangene Tat" r.feignsCommittedOffence [leniencySource]],
    .all [r.deception, .fact "Die Täuschung betrifft eine begangene Tat" r.participantOfCommittedOffence [leniencySource]],
    .all (r.common leniencySource ++
      [.fact "Vortäuschen oder Täuschen über eine bevorstehende Katalogtat (Nr. 2, 3)" r.leniencyCatalogue [leniencySource]])]]

def Report.leniencyRange (r : Report) : Range :=
  if r.lessSevere == .yes then leniencyLessSeverePenalty else leniencyPenalty

def Report.findings (r : Report) : List (Branch String) :=
  [⟨"stgb-145d-feigning", [feigningSource], r.actor, s!"Vortäuschen einer Straftat: {basicPenalty.text}", r.feigning, none⟩,
   ⟨"stgb-145d-deception", [deceptionSource], r.actor, s!"Täuschung über Beteiligte: {basicPenalty.text}", r.deception, none⟩,
   ⟨"stgb-145d-leniency", [leniencySource, lessSevereSource], r.actor,
     s!"Vortäuschen, um eine Strafmilderung zu erlangen: {r.leniencyRange.text}", r.leniency, none⟩]

namespace Examples

def fakeTheft : Report := { actor := "Mia Brandt", feignsCommittedOffence := .yes }

theorem feigning_needs_knowledge_and_steps_back_behind_false_accusation :
    fakeTheft.feigning.established ∧
    ({ fakeTheft with againstBetterKnowledge := .no } : Report).feigning.established false ∧
    ({ fakeTheft with coveredElsewhere := .yes } : Report).feigning.established false := by decide

theorem leniency_intent_raises_the_range :
    ({ fakeTheft with leniencyIntent := .yes } : Report).leniency.established ∧
    fakeTheft.leniency.established false ∧
    ({ fakeTheft with leniencyIntent := .yes } : Report).leniencyRange = leniencyPenalty ∧
    ({ fakeTheft with leniencyIntent := .yes, lessSevere := .yes } : Report).leniencyRange = leniencyLessSeverePenalty := by
  decide

theorem deceiving_about_the_participant_is_punishable_alike :
    ({ actor := "Ole Wirth", deceivesAboutParticipant := .yes } : Report).deception.established := by decide

private def demo (id description : String) (r : Report) : PackageCase :=
  ⟨"stgb-" ++ id, description, r.findings, none, [],
    ["Wissen, Täuschungsinhalt und Absicht sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "145d-fake-theft" "Mia Brandt zeigt einen Diebstahl ihres Fahrrads an, das sie selbst verkauft hat." fakeTheft,
  demo "145d-honest-mistake" "Mia Brandt hält das Fahrrad irrtümlich für gestohlen." { fakeTheft with againstBetterKnowledge := .no },
  demo "145d-bomb-threat" "Ein Anrufer meldet der Polizei wahrheitswidrig einen bevorstehenden Anschlag."
    { actor := "Ben Kraus", feignsImminentOffence := .yes },
  demo "145d-false-accusation" "Mia Brandt bezichtigt einen bestimmten Nachbarn des Diebstahls; § 164 geht vor."
    { fakeTheft with coveredElsewhere := .yes },
  demo "145d-2-participant" "Ole Wirth beschreibt der Polizei einen erfundenen Täter für einen Einbruch, den ein Unbekannter beging."
    { actor := "Ole Wirth", deceivesAboutParticipant := .yes, participantOfCommittedOffence := .yes },
  demo "145d-3-leniency" "Ein Angeklagter erfindet einen Mittäter, um als Kronzeuge eine Strafmilderung zu erhalten."
    { actor := "Kai Stein", deceivesAboutParticipant := .yes, participantOfCommittedOffence := .yes, leniencyIntent := .yes },
  demo "145d-3-catalogue" "Ein Beschuldigter meldet wahrheitswidrig ein bevorstehendes Drogengeschäft, um nach § 31 BtMG milder bestraft zu werden."
    { actor := "Kai Stein", leniencyCatalogue := .yes, leniencyIntent := .yes },
  demo "145d-4-less-severe" "Wie zuvor, aber die Falschangabe wird sofort richtiggestellt; minder schwerer Fall."
    { actor := "Kai Stein", leniencyCatalogue := .yes, leniencyIntent := .yes, lessSevere := .yes }
]

end Examples

def package : Package := ⟨"false-report","Vortäuschen einer Straftat nach § 145d StGB",Examples.cases⟩

end GermanLegalLean.StGB.FalseReport
