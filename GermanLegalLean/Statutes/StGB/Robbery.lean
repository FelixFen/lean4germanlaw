import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.Robbery

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev robberySource := "stgb.249.1.1.robbery"
abbrev robberyLessSevereSource := "stgb.249.2.1.less-serious-cases"
abbrev aggravatedSource := "stgb.250.1.1.aggravated-robbery"
abbrev severeSource := "stgb.250.2.1.severe-aggravated-robbery"
abbrev aggravatedLessSevereSource := "stgb.250.3.1.less-serious-cases"
abbrev deathSource := "stgb.251.1.recklessly-causing-death"
abbrev retentionSource := "stgb.252.1.robbery-like-theft"

/-- § 249 Abs. 1: Freiheitsstrafe nicht unter einem Jahr (Höchstmaß 15 Jahre nach § 38 Abs. 2). -/
def basicRange : Range := { minMonths := 12 }
def lessSevereRange : Range := { minMonths := 6, maxMonths := 60 }
def aggravatedRange : Range := { minMonths := 36 }
def severeRange : Range := { minMonths := 60 }
def aggravatedLessSevereRange : Range := { minMonths := 12, maxMonths := 120 }
/-- § 251: „lebenslang oder nicht unter zehn Jahren“; als Rahmen 10 bis 15 Jahre, die lebenslange Strafe steht daneben. -/
def deathRange : Range := { minMonths := 120 }

structure Robbery where
  actor : String
  foreignMovable : Evidence := .yes
  taken : Evidence := .yes
  intentToAppropriate : Evidence := .yes
  violence : Evidence := .no
  /-- Gewalt oder Drohung dient als Mittel der Wegnahme (nicht erst danach, vgl. § 252). -/
  meansOfTaking : Evidence := .yes
  threat : Evidence := .no
  /-- Nr. 1 a: Waffe oder gefährliches Werkzeug bei sich geführt (Täter oder anderer Beteiligter). -/
  weaponCarried : Evidence := .no
  /-- Nr. 1 b: sonstiges Werkzeug oder Mittel zur Überwindung von Widerstand. -/
  otherMeans : Evidence := .no
  /-- Nr. 1 c: Gefahr einer schweren Gesundheitsschädigung. -/
  healthDanger : Evidence := .no
  gang : Evidence := .no
  weaponUsed : Evidence := .no
  gangWeapon : Evidence := .no
  severeAbuse : Evidence := .no
  deathDanger : Evidence := .no
  lessSevere : Evidence := .no
  deathCaused : Evidence := .no
  grossNegligence : Evidence := .no
  /-- § 252: bei einem Diebstahl auf frischer Tat betroffen. -/
  caughtInTheAct : Evidence := .no
  keepingIntent : Evidence := .no
  deriving Repr

def Robbery.elements (r : Robbery) : Guard := .all [
  .fact "Eine fremde bewegliche Sache" r.foreignMovable [robberySource],
  .fact "Wegnahme" r.taken [robberySource],
  .fact "Absicht rechtswidriger Zueignung" r.intentToAppropriate [robberySource],
  .any [.fact "Gewalt gegen eine Person" r.violence [robberySource],
        .fact "Drohung mit gegenwärtiger Gefahr für Leib oder Leben" r.threat [robberySource]],
  .fact "Gewalt oder Drohung ist Mittel der Wegnahme" r.meansOfTaking [robberySource]]

def Robbery.aggravation (r : Robbery) : Guard := .any [
  .fact "Waffe oder gefährliches Werkzeug wird bei sich geführt (Abs. 1 Nr. 1 a)" r.weaponCarried [aggravatedSource],
  .fact "Werkzeug oder Mittel zur Überwindung von Widerstand wird bei sich geführt (Abs. 1 Nr. 1 b)" r.otherMeans [aggravatedSource],
  .fact "Gefahr einer schweren Gesundheitsschädigung (Abs. 1 Nr. 1 c)" r.healthDanger [aggravatedSource],
  .fact "Bandenraub (Abs. 1 Nr. 2)" r.gang [aggravatedSource]]

def Robbery.severeAggravation (r : Robbery) : Guard := .any [
  .fact "Waffe oder gefährliches Werkzeug wird verwendet (Abs. 2 Nr. 1)" r.weaponUsed [severeSource],
  .fact "Bandenraub mit Waffe bei sich (Abs. 2 Nr. 2)" r.gangWeapon [severeSource],
  .fact "Schwere körperliche Misshandlung (Abs. 2 Nr. 3 a)" r.severeAbuse [severeSource],
  .fact "Lebensgefahr (Abs. 2 Nr. 3 b)" r.deathDanger [severeSource]]

def Robbery.aggravatedCase (r : Robbery) : Guard := .all [r.elements, r.aggravation]
def Robbery.severeCase (r : Robbery) : Guard := .all [r.elements, r.severeAggravation]

def Robbery.baseRange (r : Robbery) : Range :=
  if r.lessSevere == .yes then lessSevereRange else basicRange

def Robbery.firstParagraphRange (r : Robbery) : Range :=
  if r.lessSevere == .yes then aggravatedLessSevereRange else aggravatedRange

def Robbery.secondParagraphRange (r : Robbery) : Range :=
  if r.lessSevere == .yes then aggravatedLessSevereRange else severeRange

/-- Rahmen nach § 250: Absatz 2 vor Absatz 1; minder schwere Fälle nach Absatz 3. -/
def Robbery.qualifiedRange (r : Robbery) : Range :=
  if r.lessSevere == .yes then aggravatedLessSevereRange
  else if r.weaponUsed == .yes || r.gangWeapon == .yes || r.severeAbuse == .yes || r.deathDanger == .yes then severeRange
  else aggravatedRange

def Robbery.deathCase (r : Robbery) : Guard := .all [
  r.elements,
  .fact "Der Tod eines anderen Menschen wird durch den Raub verursacht" r.deathCaused [deathSource],
  .fact "Wenigstens leichtfertig" r.grossNegligence [deathSource]]

def Robbery.retentionCase (r : Robbery) : Guard := .all [
  .fact "Bei einem Diebstahl auf frischer Tat betroffen" r.caughtInTheAct [retentionSource],
  .any [.fact "Gewalt gegen eine Person" r.violence [retentionSource],
        .fact "Drohung mit gegenwärtiger Gefahr für Leib oder Leben" r.threat [retentionSource]],
  .fact "Um sich im Besitz des gestohlenen Gutes zu erhalten" r.keepingIntent [retentionSource]]

def Robbery.findings (r : Robbery) : List (Branch String) :=
  [⟨"stgb-249-robbery", [robberySource, robberyLessSevereSource], r.actor,
     s!"Raub: {r.baseRange.text}", r.elements, none⟩,
   ⟨"stgb-250-1-aggravated", [aggravatedSource, aggravatedLessSevereSource], r.actor,
     s!"Schwerer Raub nach Absatz 1: {r.firstParagraphRange.text}", r.aggravatedCase, none⟩,
   ⟨"stgb-250-2-severe", [severeSource, aggravatedLessSevereSource], r.actor,
     s!"Schwerer Raub nach Absatz 2: {r.secondParagraphRange.text}", r.severeCase, none⟩,
   ⟨"stgb-251-death", [deathSource], r.actor,
     s!"Raub mit Todesfolge: lebenslange Freiheitsstrafe oder {deathRange.text}", r.deathCase, none⟩,
   ⟨"stgb-252-retention", [retentionSource], r.actor,
     s!"Räuberischer Diebstahl, gleich einem Räuber zu bestrafen: {basicRange.text}", r.retentionCase, none⟩]

namespace Examples

def basic : Robbery := { actor := "Ralf Dorn", violence := .yes }
def armed : Robbery := { basic with weaponCarried := .yes }
def deadly : Robbery := { basic with deathCaused := .yes, grossNegligence := .yes }
def retainer : Robbery := { actor := "Ina Voss", caughtInTheAct := .yes, violence := .yes, meansOfTaking := .no, keepingIntent := .yes }

theorem force_or_threat_is_required :
    basic.elements.established ∧
    ({ basic with violence := .no, threat := .yes } : Robbery).elements.established ∧
    ({ basic with violence := .no } : Robbery).elements.established false ∧
    ({ basic with intentToAppropriate := .no } : Robbery).elements.established false := by decide

theorem carrying_a_weapon_is_paragraph_1_using_it_is_paragraph_2 :
    armed.aggravatedCase.established ∧ armed.severeCase.established false ∧
    armed.qualifiedRange = aggravatedRange ∧
    ({ armed with weaponUsed := .yes } : Robbery).severeCase.established ∧
    ({ armed with weaponUsed := .yes } : Robbery).qualifiedRange = severeRange ∧
    basic.aggravatedCase.established false := by decide

theorem less_severe_ranges :
    basic.baseRange = basicRange ∧
    ({ basic with lessSevere := .yes } : Robbery).baseRange = lessSevereRange ∧
    ({ armed with lessSevere := .yes } : Robbery).qualifiedRange = aggravatedLessSevereRange ∧
    ({ armed with weaponUsed := .yes, lessSevere := .yes } : Robbery).qualifiedRange = aggravatedLessSevereRange := by decide

theorem death_needs_gross_negligence :
    deadly.deathCase.established ∧
    ({ deadly with grossNegligence := .no } : Robbery).deathCase.established false ∧
    ({ deadly with deathCaused := .no } : Robbery).deathCase.established false ∧
    ({ deadly with violence := .no } : Robbery).deathCase.established false := by decide

theorem retaining_theft_needs_intent_to_keep :
    retainer.retentionCase.established ∧
    ({ retainer with keepingIntent := .no } : Robbery).retentionCase.established false ∧
    ({ retainer with caughtInTheAct := .no } : Robbery).retentionCase.established false := by decide

theorem violence_after_the_theft_is_not_robbery :
    retainer.elements.established false ∧ retainer.retentionCase.established := by decide

private def demo (id description : String) (r : Robbery) : PackageCase :=
  ⟨"stgb-" ++ id, description, r.findings, none, [],
    ["Tatbestandsmerkmale, Qualifikationen, Leichtfertigkeit und minder schwerer Fall sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "249-violence" "Der Täter schlägt das Opfer nieder und nimmt die Handtasche." basic,
  demo "249-threat" "Der Täter droht mit dem Tod und lässt sich die Geldbörse geben." { basic with violence := .no, threat := .yes },
  demo "249-less-severe" "Ein Schüler nimmt einem Mitschüler unter leichter Gewalt das Handy ab, minder schwerer Fall." { basic with lessSevere := .yes },
  demo "249-no-force" "Der Taschendieb zieht die Börse heimlich aus der Tasche." { basic with violence := .no },
  demo "250-1-weapon-carried" "Der Täter führt bei dem Überfall ein Messer bei sich." armed,
  demo "250-1-no-weapon" "Der Täter überfällt das Opfer ohne Waffe oder Werkzeug." basic,
  demo "250-1-gang" "Zwei Bandenmitglieder rauben gemeinsam einen Geldtransport." { basic with gang := .yes },
  demo "250-2-weapon-used" "Der Täter sticht mit dem Messer zu." { armed with weaponUsed := .yes },
  demo "250-3-less-severe" "Der Täter führt eine Spielzeugpistole mit Metallgriff bei sich, minder schwerer Fall."
    { armed with lessSevere := .yes },
  demo "251-grossly-negligent" "Das Opfer stirbt nach dem Niederschlagen, der Täter nahm den Tod leichtfertig in Kauf." deadly,
  demo "251-not-negligent" "Das Opfer stirbt Tage später an einem nicht vorhersehbaren Herzfehler." { deadly with grossNegligence := .no },
  demo "252-retention" "Der Ladendieb schlägt den Detektiv nieder, um die Beute zu behalten." retainer,
  demo "252-no-retention-intent" "Der gestellte Dieb schlägt aus Wut zu, die Beute lässt er fallen." { retainer with keepingIntent := .no }
]

end Examples

def package : Package := ⟨"robbery","Raub, schwerer Raub, Raub mit Todesfolge und räuberischer Diebstahl nach §§ 249–252 StGB",Examples.cases⟩

end GermanLegalLean.StGB.Robbery
