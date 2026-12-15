import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.Arson

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev basicSource := "stgb.306.1.1.arson-of-foreign-objects"
abbrev basicLessSource := "stgb.306.2.1.less-serious-cases"
abbrev inhabitedSource := "stgb.306a.1.1.arson-of-inhabited-premises"
abbrev dangerSource := "stgb.306a.2.1.arson-with-danger-to-health"
abbrev inhabitedLessSource := "stgb.306a.3.1.less-serious-cases"
abbrev severeHarmSource := "stgb.306b.1.1.severe-harm"
abbrev severestSource := "stgb.306b.2.1.severest-arson"
abbrev deathSource := "stgb.306c.1.death-recklessly-caused"
abbrev negligentSource := "stgb.306d.1.1.negligent-arson"
abbrev negligentDangerSource := "stgb.306d.2.1.negligent-arson-and-danger"

def basicRange : Range := { minMonths := 12, maxMonths := 120 }
def lessSevereRange : Range := { minMonths := 6, maxMonths := 60 }
def inhabitedRange : Range := { minMonths := 12 }
def severeHarmRange : Range := { minMonths := 24 }
def severestRange : Range := { minMonths := 60 }
/-- § 306c: „lebenslang oder nicht unter zehn Jahren“; als Rahmen 10 bis 15 Jahre, die lebenslange Strafe steht daneben. -/
def deathRange : Range := { minMonths := 120 }
def negligentRange : Range := { maxMonths := 60, fineMaxRates := some 360 }
def negligentDangerRange : Range := { maxMonths := 36, fineMaxRates := some 360 }

structure Fire where
  actor : String
  /-- Fremde Sache (Abs. 1); für § 306a Abs. 1 und 2 nicht verlangt. -/
  foreign : Evidence := .yes
  /-- Sache nach § 306 Abs. 1 Nr. 1 bis 6. -/
  listedObject : Evidence := .yes
  burned : Evidence := .yes
  /-- Durch eine Brandlegung ganz oder teilweise zerstört. -/
  destroyed : Evidence := .no
  intent : Evidence := .yes
  /-- § 306a Abs. 1 Nr. 1: der Wohnung von Menschen dienende Räumlichkeit. -/
  dwelling : Evidence := .no
  /-- § 306a Abs. 1 Nr. 2: Kirche oder anderes der Religionsausübung dienendes Gebäude. -/
  church : Evidence := .no
  /-- § 306a Abs. 1 Nr. 3: Räumlichkeit, die zeitweise dem Aufenthalt von Menschen dient. -/
  temporaryStay : Evidence := .no
  /-- Zu einer Zeit, in der Menschen sich dort aufzuhalten pflegen. -/
  usualPresence : Evidence := .yes
  healthDanger : Evidence := .no
  dangerIntent : Evidence := .yes
  dangerNegligent : Evidence := .no
  negligence : Evidence := .no
  lessSevere : Evidence := .no
  severeHarm : Evidence := .no
  massHarm : Evidence := .no
  deathDanger : Evidence := .no
  concealing : Evidence := .no
  hinderedExtinguishing : Evidence := .no
  deathCaused : Evidence := .no
  grossNegligence : Evidence := .no
  deriving Repr

def Fire.act (f : Fire) (src : String) : Guard :=
  .any [.fact "Inbrandsetzen" f.burned [src], .fact "Zerstörung durch eine Brandlegung" f.destroyed [src]]

def Fire.basicObject (f : Fire) : Guard := .all [
  .fact "Fremde Sache" f.foreign [basicSource],
  .fact "Sache nach § 306 Abs. 1 Nr. 1 bis 6" f.listedObject [basicSource],
  f.act basicSource]

def Fire.basicCase (f : Fire) : Guard :=
  .all [f.basicObject, .fact "Vorsatz" f.intent [basicSource]]

def Fire.inhabitedObject (f : Fire) : Guard := .all [
  .any [.fact "Der Wohnung von Menschen dienende Räumlichkeit (Nr. 1)" f.dwelling [inhabitedSource],
        .fact "Kirche oder anderes der Religionsausübung dienendes Gebäude (Nr. 2)" f.church [inhabitedSource],
        .fact "Räumlichkeit, die zeitweise dem Aufenthalt von Menschen dient (Nr. 3)" f.temporaryStay [inhabitedSource]],
  .fact "Zu einer Zeit, in der Menschen sich dort aufzuhalten pflegen" f.usualPresence [inhabitedSource],
  f.act inhabitedSource]

def Fire.inhabitedCase (f : Fire) : Guard :=
  .all [f.inhabitedObject, .fact "Vorsatz" f.intent [inhabitedSource]]

def Fire.dangerObject (f : Fire) : Guard := .all [
  .fact "Sache nach § 306 Abs. 1 Nr. 1 bis 6" f.listedObject [dangerSource],
  f.act dangerSource]

def Fire.dangerCase (f : Fire) : Guard := .all [
  f.dangerObject,
  .fact "Vorsatz hinsichtlich der Brandstiftung" f.intent [dangerSource],
  .fact "Gefahr einer Gesundheitsschädigung eines anderen Menschen" f.healthDanger [dangerSource],
  .fact "Vorsatz hinsichtlich der Gefahr" f.dangerIntent [dangerSource]]

def Fire.baseCase (f : Fire) : Guard := .any [f.basicCase, f.inhabitedCase, f.dangerCase]

def Fire.severeHarmCase (f : Fire) : Guard := .all [
  f.baseCase,
  .any [.fact "Schwere Gesundheitsschädigung eines anderen Menschen" f.severeHarm [severeHarmSource],
        .fact "Gesundheitsschädigung einer großen Zahl von Menschen" f.massHarm [severeHarmSource]]]

def Fire.severestCase (f : Fire) : Guard := .all [
  .any [f.inhabitedCase, f.dangerCase],
  .any [.fact "Gefahr des Todes (Nr. 1)" f.deathDanger [severestSource],
        .fact "Absicht, eine andere Straftat zu ermöglichen oder zu verdecken (Nr. 2)" f.concealing [severestSource],
        .fact "Löschen des Brandes verhindert oder erschwert (Nr. 3)" f.hinderedExtinguishing [severestSource]]]

def Fire.deathCase (f : Fire) : Guard := .all [
  f.baseCase,
  .fact "Der Tod eines anderen Menschen wird durch die Brandstiftung verursacht" f.deathCaused [deathSource],
  .fact "Wenigstens leichtfertig" f.grossNegligence [deathSource]]

def Fire.negligentCase (f : Fire) : Guard := .any [
  .all [f.basicObject, .fact "Fahrlässigkeit" f.negligence [negligentSource]],
  .all [f.inhabitedObject, .fact "Fahrlässigkeit" f.negligence [negligentSource]],
  .all [f.dangerObject, .fact "Vorsatz hinsichtlich der Brandstiftung" f.intent [negligentSource],
        .fact "Gefahr einer Gesundheitsschädigung" f.healthDanger [negligentSource],
        .fact "Gefahr fahrlässig verursacht" f.dangerNegligent [negligentSource]]]

def Fire.negligentDangerCase (f : Fire) : Guard := .all [
  f.dangerObject,
  .fact "Fahrlässigkeit hinsichtlich der Brandstiftung" f.negligence [negligentDangerSource],
  .fact "Gefahr einer Gesundheitsschädigung" f.healthDanger [negligentDangerSource],
  .fact "Gefahr fahrlässig verursacht" f.dangerNegligent [negligentDangerSource]]

def Fire.rangeBasic (f : Fire) : Range := if f.lessSevere == .yes then lessSevereRange else basicRange
def Fire.rangeInhabited (f : Fire) : Range := if f.lessSevere == .yes then lessSevereRange else inhabitedRange

def Fire.findings (f : Fire) : List (Branch String) :=
  [⟨"stgb-306-arson", [basicSource, basicLessSource], f.actor,
     s!"Brandstiftung: {f.rangeBasic.text}", f.basicCase, none⟩,
   ⟨"stgb-306a-1-inhabited", [inhabitedSource, inhabitedLessSource], f.actor,
     s!"Schwere Brandstiftung nach Absatz 1: {f.rangeInhabited.text}", f.inhabitedCase, none⟩,
   ⟨"stgb-306a-2-danger", [dangerSource, inhabitedLessSource], f.actor,
     s!"Schwere Brandstiftung nach Absatz 2: {f.rangeInhabited.text}", f.dangerCase, none⟩,
   ⟨"stgb-306b-1-severe-harm", [severeHarmSource], f.actor,
     s!"Besonders schwere Brandstiftung nach Absatz 1: {severeHarmRange.text}", f.severeHarmCase, none⟩,
   ⟨"stgb-306b-2-severest", [severestSource], f.actor,
     s!"Besonders schwere Brandstiftung nach Absatz 2: {severestRange.text}", f.severestCase, none⟩,
   ⟨"stgb-306c-death", [deathSource], f.actor,
     s!"Brandstiftung mit Todesfolge: lebenslange Freiheitsstrafe oder {deathRange.text}", f.deathCase, none⟩,
   ⟨"stgb-306d-1-negligent", [negligentSource], f.actor,
     s!"Fahrlässige Brandstiftung: {negligentRange.text}", f.negligentCase, none⟩,
   ⟨"stgb-306d-2-negligent-danger", [negligentDangerSource], f.actor,
     s!"Fahrlässige Brandstiftung mit fahrlässiger Gefahr: {negligentDangerRange.text}", f.negligentDangerCase, none⟩]

namespace Examples

def barn : Fire := { actor := "Karl Brandt" }
def house : Fire := { actor := "Hanna Funke", dwelling := .yes }
def ownHouse : Fire := { house with foreign := .no }
def warehouse : Fire := { actor := "Jörg Asch", healthDanger := .yes }
def careless : Fire := { actor := "Tom Lenz", intent := .no, negligence := .yes }

theorem own_object_is_not_arson_but_an_inhabited_one_is_paragraph_306a :
    barn.basicCase.established ∧
    ({ barn with foreign := .no } : Fire).basicCase.established false ∧
    ownHouse.basicCase.established false ∧ ownHouse.inhabitedCase.established ∧
    ({ ownHouse with usualPresence := .no } : Fire).inhabitedCase.established false := by decide

theorem setting_on_fire_or_destruction_is_required :
    barn.basicCase.established ∧
    ({ barn with burned := .no, destroyed := .yes } : Fire).basicCase.established ∧
    ({ barn with burned := .no } : Fire).basicCase.established false := by decide

theorem danger_to_health_makes_a_commercial_fire_paragraph_306a_2 :
    barn.dangerCase.established false ∧ warehouse.dangerCase.established ∧
    warehouse.inhabitedCase.established false ∧
    ({ warehouse with dangerIntent := .no } : Fire).dangerCase.established false := by decide

theorem severe_harm_and_severest_cases_build_on_the_basic_offences :
    ({ house with severeHarm := .yes } : Fire).severeHarmCase.established ∧
    house.severeHarmCase.established false ∧
    ({ house with deathDanger := .yes } : Fire).severestCase.established ∧
    ({ barn with deathDanger := .yes } : Fire).severestCase.established false ∧
    ({ barn with severeHarm := .yes } : Fire).severeHarmCase.established := by decide

theorem death_needs_gross_negligence :
    ({ barn with deathCaused := .yes, grossNegligence := .yes } : Fire).deathCase.established ∧
    ({ barn with deathCaused := .yes, grossNegligence := .no } : Fire).deathCase.established false ∧
    ({ barn with grossNegligence := .yes } : Fire).deathCase.established false := by decide

theorem negligence_replaces_intent_in_paragraph_306d :
    careless.negligentCase.established ∧ careless.basicCase.established false ∧
    barn.negligentCase.established false ∧
    ({ warehouse with dangerNegligent := .yes } : Fire).negligentCase.established ∧
    ({ warehouse with intent := .no, negligence := .yes, dangerNegligent := .yes } : Fire).negligentDangerCase.established := by decide

theorem less_severe_ranges :
    barn.rangeBasic = basicRange ∧ ({ barn with lessSevere := .yes } : Fire).rangeBasic = lessSevereRange ∧
    house.rangeInhabited = inhabitedRange ∧ ({ house with lessSevere := .yes } : Fire).rangeInhabited = lessSevereRange := by decide

private def demo (id description : String) (f : Fire) : PackageCase :=
  ⟨"stgb-" ++ id, description, f.findings, none, [],
    ["Brandstiftung, Räumlichkeit, Gefahr, Folgen, Leichtfertigkeit und minder schwerer Fall sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "306-barn" "Der Täter zündet die fremde Scheune an." barn,
  demo "306-less-severe" "Ein Jugendlicher zündet einen fremden Gartenschuppen an, der am Rand des Dorfes steht, minder schwerer Fall."
    { barn with lessSevere := .yes },
  demo "306-own-car" "Der Täter zündet sein eigenes Auto an." { barn with foreign := .no },
  demo "306-no-fire" "Der Täter hält ein Feuerzeug an die fremde Scheune, doch nichts fängt Feuer." { barn with burned := .no },
  demo "306-destroyed" "Das Warenlager brennt durch die Brandlegung ganz nieder." { barn with burned := .no, destroyed := .yes },
  demo "306a-1-own-house" "Der Eigentümer zündet nachts sein bewohntes Haus an." ownHouse,
  demo "306a-1-church" "Der Täter legt vor dem Gottesdienst Feuer in der Kirche." { barn with church := .yes },
  demo "306a-1-holiday-home-empty" "Das fremde Ferienhaus brennt außerhalb der Saison, niemand pflegt sich dort aufzuhalten."
    { house with usualPresence := .no },
  demo "306a-2-danger" "Der Täter zündet die fremde Lagerhalle an, der Nachbar gerät in Gefahr einer Rauchvergiftung." warehouse,
  demo "306a-3-less-severe" "Der Täter zündet einen bewohnten Wohnwagen an, alle sind rechtzeitig draußen, minder schwerer Fall."
    { house with lessSevere := .yes },
  demo "306b-1-severe-harm" "Eine Bewohnerin erleidet im brennenden Haus schwere Brandverletzungen." { house with severeHarm := .yes },
  demo "306b-2-death-danger" "Der Bewohner kann sich nur durch einen Sprung aus dem Fenster retten, Lebensgefahr." { house with deathDanger := .yes },
  demo "306b-2-concealing" "Der Täter zündet das bewohnte Haus an, um einen Einbruch zu verdecken." { house with concealing := .yes },
  demo "306b-2-no-residence" "Lebensgefahr in einer leeren Scheune genügt für § 306b Abs. 2 nicht." { barn with deathDanger := .yes },
  demo "306c-death" "Der Bewohner erstickt im brennenden Haus, der Täter nahm den Tod leichtfertig in Kauf."
    { house with deathCaused := .yes, grossNegligence := .yes },
  demo "306c-not-negligent" "Die Bewohnerin stirbt aus eigenem, unvorhersehbarem Entschluss bei der Rettung eines Haustiers."
    { house with deathCaused := .yes, grossNegligence := .no },
  demo "306d-1-negligent" "Der Handwerker lässt beim Flämmen fahrlässig die fremde Scheune in Brand geraten." careless,
  demo "306d-2-negligent-danger" "Der Funke eines Schweißgeräts setzt die fremde Halle fahrlässig in Brand und gefährdet einen Arbeiter fahrlässig."
    { warehouse with intent := .no, negligence := .yes, dangerIntent := .no, dangerNegligent := .yes }
]

end Examples

def package : Package := ⟨"arson","Brandstiftung, schwere und besonders schwere Brandstiftung, Todesfolge und fahrlässige Brandstiftung nach §§ 306–306d StGB",Examples.cases⟩

end GermanLegalLean.StGB.Arson
