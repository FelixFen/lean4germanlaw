import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.Homicide

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev murderRangeSource := "stgb.211.1.1.murder-life-imprisonment"
abbrev murderFeaturesSource := "stgb.211.2.1.murder-features"
abbrev manslaughterSource := "stgb.212.1.1.manslaughter-at-least-five-years"
abbrev especiallySeriousSource := "stgb.212.2.1.especially-serious-life"
abbrev lessSevereSource := "stgb.213.1.less-serious-manslaughter"
abbrev requestSource := "stgb.216.1.1.killing-on-request"
abbrev requestAttemptSource := "stgb.216.2.1.attempt-punishable"
abbrev negligentSource := "stgb.222.1.negligent-homicide"

inductive Feature where
  | lustForKilling | sexualGratification | greed | baseMotives
  | insidiously | cruelly | publicDanger | toEnableAnotherOffence | toCoverUpAnotherOffence
  deriving BEq, DecidableEq, Repr

def lifeRange : Range := { life := true }
def regularRange : Range := { minMonths := 60, maxMonths := 180 }
def lessSevereRange : Range := { minMonths := 12, maxMonths := 120 }
def requestRange : Range := { minMonths := 6, maxMonths := 60 }
def negligentRange : Range := { maxMonths := 60, fineMaxRates := some 360 }

structure Killing where
  actor : String
  killed : Evidence := .yes
  intent : Evidence := .yes
  features : List Feature := []
  request : Evidence := .no
  provocation : Evidence := .no
  otherLessSevere : Evidence := .no
  especiallySerious : Evidence := .no
  negligence : Evidence := .no
  deriving Repr

def Killing.intentional (k : Killing) : Guard := .all [
  .fact "Ein Mensch ist getötet" k.killed [manslaughterSource],
  .fact "Vorsatz" k.intent [manslaughterSource]]

def Killing.onRequest (k : Killing) : Guard := .all [
  k.intentional,
  .fact "Ausdrückliches und ernstliches Verlangen des Getöteten" k.request [requestSource]]

def Killing.murder (k : Killing) : Guard := .all [
  k.intentional,
  .check "Ein Mordmerkmal ist verwirklicht" !k.features.isEmpty,
  .deny (.fact "Ausdrückliches und ernstliches Verlangen des Getöteten" k.request [requestSource])]

def Killing.manslaughter (k : Killing) : Guard := .all [
  k.intentional,
  .check "Kein Mordmerkmal" k.features.isEmpty,
  .deny (.fact "Ausdrückliches und ernstliches Verlangen des Getöteten" k.request [requestSource])]

def Killing.manslaughterRange (k : Killing) : Range :=
  if k.especiallySerious == .yes then lifeRange
  else if k.provocation == .yes || k.otherLessSevere == .yes then lessSevereRange
  else regularRange

def Killing.negligentHomicide (k : Killing) : Guard := .all [
  .fact "Der Tod eines Menschen ist verursacht" k.killed [negligentSource],
  .deny (.fact "Vorsatz" k.intent [negligentSource]),
  .fact "Fahrlässigkeit" k.negligence [negligentSource]]

def Killing.findings (k : Killing) : List (Branch String) :=
  [⟨"stgb-211-murder", [murderRangeSource, murderFeaturesSource, requestSource], k.actor,
     s!"Mord: {lifeRange.text}", k.murder, none⟩,
   ⟨"stgb-212-manslaughter", [manslaughterSource, especiallySeriousSource, lessSevereSource, requestSource], k.actor,
     s!"Totschlag: {k.manslaughterRange.text}", k.manslaughter, none⟩,
   ⟨"stgb-216-request", [requestSource, requestAttemptSource], k.actor,
     s!"Tötung auf Verlangen: {requestRange.text}", k.onRequest, none⟩,
   ⟨"stgb-222-negligent", [negligentSource], k.actor,
     s!"Fahrlässige Tötung: {negligentRange.text}", k.negligentHomicide, none⟩]

namespace Examples

def poisoner : Killing := { actor := "Karl Mohr", features := [.greed, .insidiously] }
def brawl : Killing := { actor := "Rolf Hein" }
def mercy : Killing := { actor := "Jan Ost", features := [.insidiously], request := .yes }
def driver : Killing := { actor := "Gina Wahl", intent := .no, negligence := .yes }

theorem murder_requires_a_feature_and_excludes_manslaughter :
    poisoner.murder.established ∧ poisoner.manslaughter.established false ∧
    brawl.murder.established false ∧ brawl.manslaughter.established := by decide

theorem manslaughter_ranges :
    brawl.manslaughterRange = regularRange ∧
    ({ brawl with provocation := .yes } : Killing).manslaughterRange = lessSevereRange ∧
    ({ brawl with especiallySerious := .yes } : Killing).manslaughterRange = lifeRange := by decide

theorem request_privileges_even_with_a_murder_feature :
    mercy.onRequest.established ∧ mercy.murder.established false ∧ mercy.manslaughter.established false := by decide

theorem negligent_homicide_excludes_intent :
    driver.negligentHomicide.established ∧ driver.intentional.established false ∧
    brawl.negligentHomicide.established false := by decide

/-- Genau ein vorsätzliches Tötungsdelikt greift, wenn alle Eingaben geklärt sind. -/
theorem intentional_offences_are_exclusive (k : Killing) (hk : k.killed = .yes) (hi : k.intent = .yes)
    (hr : k.request = .yes ∨ k.request = .no) :
    [k.murder.established, k.manslaughter.established, k.onRequest.established].count true = 1 := by
  rcases hr with hr | hr <;> cases hf : k.features <;>
    simp_all [Killing.murder, Killing.manslaughter, Killing.onRequest, Killing.intentional, Guard.established, List.count]
    <;> decide

private def demo (id description : String) (k : Killing) : PackageCase :=
  ⟨"stgb-" ++ id, description, k.findings, none, [],
    ["Tötung, Vorsatz, Mordmerkmale, Verlangen und Strafzumessungstatsachen sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "211-poison" "Heimtückische Vergiftung aus Habgier." poisoner,
  demo "212-brawl" "Tödlicher Messerstich im Streit." brawl,
  demo "213-provocation" "Der Täter wurde durch eine schwere Beleidigung auf der Stelle zur Tat hingerissen." { brawl with provocation := .yes },
  demo "212-2-especially-serious" "Besonders schwerer Fall des Totschlags." { brawl with especiallySerious := .yes },
  demo "216-mercy" "Tötung auf ausdrückliches und ernstliches Verlangen eines Schwerkranken." mercy,
  demo "222-driver" "Eine Autofahrerin übersieht ein Kind; es stirbt." driver,
  demo "212-no-intent" "Der Vorsatz ist nicht nachweisbar und Fahrlässigkeit ist nicht festgestellt." { brawl with intent := .no }
]

end Examples

def package : Package := ⟨"homicide","Mord, Totschlag, minder schwerer Fall, Tötung auf Verlangen und fahrlässige Tötung nach §§ 211–213, 216, 222 StGB",Examples.cases⟩

end GermanLegalLean.StGB.Homicide
