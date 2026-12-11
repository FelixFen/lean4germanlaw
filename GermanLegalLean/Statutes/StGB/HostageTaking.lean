import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.HostageTaking

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev kidnapSource := "stgb.239a.1.1.kidnapping-for-extortion"
abbrev lessSource := "stgb.239a.2.1.less-serious-case"
abbrev deathSource := "stgb.239a.3.1.death-at-least-recklessly"
abbrev releaseSource := "stgb.239a.4.1.mitigation-on-release"
abbrev effortSource := "stgb.239a.4.2.serious-effort-suffices"
abbrev coerceSource := "stgb.239b.1.1.hostage-taking-for-coercion"
abbrev referenceSource := "stgb.239b.2.1.sections-239a-2-to-4-apply"

/-- Abs. 1: Freiheitsstrafe nicht unter fünf Jahren (Höchstmaß 15 Jahre nach § 38 Abs. 2). -/
def basicRange : Range := { minMonths := 60 }
/-- Abs. 2: minder schwerer Fall, nicht unter einem Jahr. -/
def lessRange : Range := { minMonths := 12 }
/-- Abs. 3: lebenslang oder nicht unter zehn Jahren; hier die zeitige Alternative. -/
def deathRange : Range := { minMonths := 120 }
/-- Abs. 3: die lebenslange Alternative, Ausgangspunkt der Milderung nach § 49 Abs. 1. -/
def deathLifeRange : Range := { life := true }

structure Hostage where
  actor : String
  intent : Evidence := .yes
  /-- Entführen. -/
  kidnapped : Evidence := .no
  /-- Sichbemächtigen: physische Gewalt über das Opfer. -/
  seized : Evidence := .no
  /-- Die Bemächtigungslage ist stabilisiert und geht über ein bloßes Nötigungsmittel hinaus. -/
  stabilised : Evidence := .no
  /-- § 239a: Absicht, die Sorge um das Opfer zu einer Erpressung auszunutzen. -/
  extortionIntent : Evidence := .no
  exploitedForExtortion : Evidence := .no
  /-- § 239b: Absicht, zu einer Handlung, Duldung oder Unterlassung zu nötigen. -/
  coercionIntent : Evidence := .no
  exploitedForCoercion : Evidence := .no
  threatDeath : Evidence := .no
  threatInjury : Evidence := .no
  threatDeprivation : Evidence := .no
  /-- Angedrohte Dauer der Freiheitsentziehung in Tagen. -/
  threatenedDays : Nat := 0
  lessSevere : Evidence := .no
  deathCaused : Evidence := .no
  deathReckless : Evidence := .no
  /-- Abs. 4 S. 1: Der Täter lässt das Opfer in dessen Lebenskreis zurückgelangen. -/
  returnedByActor : Evidence := .no
  returnedWithoutActor : Evidence := .no
  /-- Verzicht auf die erstrebte Leistung. -/
  waived : Evidence := .no
  seriousEffort : Evidence := .no
  deriving Repr

def Hostage.control (h : Hostage) (src : String) : Guard := .any [
  .fact "Der Täter entführt das Opfer" h.kidnapped [src],
  .all [.fact "Der Täter bemächtigt sich des Opfers" h.seized [src],
        .fact "Die Bemächtigungslage ist stabilisiert und mehr als ein bloßes Nötigungsmittel" h.stabilised [src]]]

def Hostage.extortion (h : Hostage) : Guard := .all [
  .fact "Vorsatz" h.intent [kidnapSource],
  h.control kidnapSource,
  .any [.fact "Absicht, die Sorge um das Opfer zu einer Erpressung (§ 253) auszunutzen" h.extortionIntent [kidnapSource],
        .fact "Ausnutzen der geschaffenen Lage zu einer Erpressung" h.exploitedForExtortion [kidnapSource]]]

def Hostage.threat (h : Hostage) : Guard := .any [
  .fact "Drohung mit dem Tod" h.threatDeath [coerceSource],
  .fact "Drohung mit einer schweren Körperverletzung (§ 226)" h.threatInjury [coerceSource],
  .all [.fact "Drohung mit Freiheitsentziehung" h.threatDeprivation [coerceSource],
        .check "Die Freiheitsentziehung soll über eine Woche dauern" (decide (h.threatenedDays > 7))]]

def Hostage.coercion (h : Hostage) : Guard := .all [
  .fact "Vorsatz" h.intent [coerceSource],
  h.control coerceSource,
  h.threat,
  .any [.fact "Absicht, zu einer Handlung, Duldung oder Unterlassung zu nötigen" h.coercionIntent [coerceSource],
        .fact "Ausnutzen der geschaffenen Lage zu einer solchen Nötigung" h.exploitedForCoercion [coerceSource]]]

def Hostage.lessOf (h : Hostage) (b : Guard) : Guard := .all [
  b, .fact "Minder schwerer Fall" h.lessSevere [lessSource]]

def Hostage.deathOf (h : Hostage) (b : Guard) : Guard := .all [
  b,
  .fact "Der Täter verursacht durch die Tat den Tod des Opfers" h.deathCaused [deathSource],
  .fact "Der Tod wird wenigstens leichtfertig verursacht" h.deathReckless [deathSource]]

def Hostage.releaseOf (h : Hostage) (b : Guard) : Guard := .all [
  b,
  .fact "Der Täter lässt das Opfer in dessen Lebenskreis zurückgelangen" h.returnedByActor [releaseSource],
  .fact "Unter Verzicht auf die erstrebte Leistung" h.waived [releaseSource]]

def Hostage.effortOf (h : Hostage) (b : Guard) : Guard := .all [
  b,
  .fact "Das Opfer gelangt ohne Zutun des Täters in seinen Lebenskreis zurück" h.returnedWithoutActor [effortSource],
  .fact "Unter Verzicht auf die erstrebte Leistung" h.waived [effortSource],
  .fact "Ernsthaftes Bemühen des Täters, den Erfolg zu erreichen" h.seriousEffort [effortSource]]

def Hostage.range (h : Hostage) : Range :=
  if h.deathCaused == .yes && h.deathReckless == .yes then deathRange
  else if h.lessSevere == .yes then lessRange else basicRange

/-- Ausgangsrahmen der Milderung nach § 49 Abs. 1; bei Todesfolge die lebenslange Alternative. -/
def Hostage.mitigated (h : Hostage) : Range :=
  if h.deathCaused == .yes && h.deathReckless == .yes then Mitigation.mandatory deathLifeRange
  else Mitigation.mandatory h.range

def Hostage.findings (h : Hostage) : List (Branch String) :=
  [⟨"stgb-239a-1-kidnapping", [kidnapSource], h.actor,
     s!"Erpresserischer Menschenraub: {basicRange.text}", h.extortion, none⟩,
   ⟨"stgb-239a-2-less", [lessSource], h.actor,
     s!"Erpresserischer Menschenraub, minder schwerer Fall: {lessRange.text}", h.lessOf h.extortion, none⟩,
   ⟨"stgb-239a-3-death", [deathSource], h.actor,
     "Erpresserischer Menschenraub mit Todesfolge: lebenslange Freiheitsstrafe oder Freiheitsstrafe nicht unter zehn Jahren",
     h.deathOf h.extortion, none⟩,
   ⟨"stgb-239a-4-1-release", [releaseSource], h.actor,
     s!"Milderung nach § 49 Abs. 1 möglich: {h.mitigated.text}", h.releaseOf h.extortion, none⟩,
   ⟨"stgb-239a-4-2-effort", [effortSource], h.actor,
     s!"Milderung nach § 49 Abs. 1 möglich: {h.mitigated.text}", h.effortOf h.extortion, none⟩,
   ⟨"stgb-239b-1-hostage-taking", [coerceSource], h.actor,
     s!"Geiselnahme: {basicRange.text}", h.coercion, none⟩,
   ⟨"stgb-239b-2-less", [referenceSource, lessSource], h.actor,
     s!"Geiselnahme, minder schwerer Fall: {lessRange.text}", h.lessOf h.coercion, none⟩,
   ⟨"stgb-239b-2-death", [referenceSource, deathSource], h.actor,
     "Geiselnahme mit Todesfolge: lebenslange Freiheitsstrafe oder Freiheitsstrafe nicht unter zehn Jahren",
     h.deathOf h.coercion, none⟩,
   ⟨"stgb-239b-2-release", [referenceSource, releaseSource], h.actor,
     s!"Milderung nach § 49 Abs. 1 möglich: {h.mitigated.text}", h.releaseOf h.coercion, none⟩,
   ⟨"stgb-239b-2-effort", [referenceSource, effortSource], h.actor,
     s!"Milderung nach § 49 Abs. 1 möglich: {h.mitigated.text}", h.effortOf h.coercion, none⟩]

namespace Examples

def abduct : Hostage := { actor := "Jan Weber", kidnapped := .yes, extortionIntent := .yes }
def seizure : Hostage := { actor := "Jan Weber", seized := .yes, stabilised := .yes, extortionIntent := .yes }
def forcedTestimony : Hostage :=
  { actor := "Ralf Senn", kidnapped := .yes, coercionIntent := .yes, threatDeath := .yes }

theorem two_person_seizure_needs_stable_control :
    seizure.extortion.established ∧
    ({ seizure with stabilised := .no } : Hostage).extortion.established false ∧
    ({ seizure with seized := .no } : Hostage).extortion.established false ∧
    ({ abduct with intent := .no } : Hostage).extortion.established false := by decide

theorem extortion_intent_separates_239a_from_239b :
    abduct.extortion.established ∧
    forcedTestimony.extortion.established false ∧ forcedTestimony.coercion.established ∧
    ({ abduct with extortionIntent := .no, exploitedForExtortion := .yes } : Hostage).extortion.established := by decide

theorem deprivation_threat_must_exceed_a_week :
    ({ forcedTestimony with threatDeath := .no, threatDeprivation := .yes, threatenedDays := 14 } : Hostage).coercion.established ∧
    ({ forcedTestimony with threatDeath := .no, threatDeprivation := .yes, threatenedDays := 7 } : Hostage).coercion.established false ∧
    ({ forcedTestimony with threatDeath := .no, threatInjury := .yes } : Hostage).coercion.established ∧
    ({ forcedTestimony with threatDeath := .no } : Hostage).coercion.established false := by decide

theorem death_needs_at_least_recklessness :
    (({ abduct with deathCaused := .yes, deathReckless := .yes } : Hostage).deathOf abduct.extortion).established ∧
    (({ abduct with deathCaused := .yes } : Hostage).deathOf abduct.extortion).established false ∧
    (({ abduct with deathReckless := .yes } : Hostage).deathOf abduct.extortion).established false := by decide

theorem release_needs_waiver_and_actor_or_serious_effort :
    (({ abduct with returnedByActor := .yes, waived := .yes } : Hostage).releaseOf abduct.extortion).established ∧
    (({ abduct with returnedByActor := .yes } : Hostage).releaseOf abduct.extortion).established false ∧
    (({ abduct with returnedWithoutActor := .yes, waived := .yes, seriousEffort := .yes } : Hostage).effortOf abduct.extortion).established ∧
    (({ abduct with returnedWithoutActor := .yes, waived := .yes } : Hostage).effortOf abduct.extortion).established false := by decide

theorem ranges_and_mitigation :
    abduct.range = basicRange ∧ ({ abduct with lessSevere := .yes } : Hostage).range = lessRange ∧
    ({ abduct with deathCaused := .yes, deathReckless := .yes } : Hostage).range = deathRange ∧
    abduct.mitigated = { minMonths := 24, maxMonths := 135 } ∧
    ({ abduct with deathCaused := .yes, deathReckless := .yes } : Hostage).mitigated = { minMonths := 36 } := by decide

private def demo (id description : String) (h : Hostage) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz, Entführen oder Bemächtigen, Absicht, Drohung, Todesfolge und tätige Reue sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "239a-kidnapping" "Der Täter entführt die Tochter eines Unternehmers, um vom Vater Lösegeld zu erpressen." abduct,
  demo "239a-two-person-stable" "Der Täter sperrt sein Opfer im Auto ein und fordert von dessen Familie Geld; die Lage ist stabilisiert." seizure,
  demo "239a-two-person-mere-means" "Der Täter hält der Kassiererin kurz ein Messer an den Hals, um die Kasse zu leeren; die Bemächtigung ist bloßes Nötigungsmittel."
    { seizure with stabilised := .no },
  demo "239a-exploit-situation" "Der Täter entführt eine Frau aus Rache und fordert erst danach von ihrer Familie Lösegeld."
    { abduct with extortionIntent := .no, exploitedForExtortion := .yes },
  demo "239a-less-severe" "Der Täter hält das Opfer kurz in einer Wohnung fest und gibt es nach einer halben Stunde frei, minder schwerer Fall."
    { abduct with lessSevere := .yes },
  demo "239a-death-reckless" "Das gefesselte Opfer erstickt, weil der Täter die Knebelung trotz erkennbarer Gefahr belässt."
    { abduct with deathCaused := .yes, deathReckless := .yes },
  demo "239a-death-not-reckless" "Das Opfer stirbt durch einen völlig unvorhersehbaren Blitzschlag auf dem Weg zum Versteck."
    { abduct with deathCaused := .yes },
  demo "239a-release-waiver" "Der Täter lässt das Opfer frei und verzichtet auf das Lösegeld."
    { abduct with returnedByActor := .yes, waived := .yes },
  demo "239a-release-no-waiver" "Der Täter lässt das Opfer erst nach Zahlung des Lösegelds frei."
    { abduct with returnedByActor := .yes },
  demo "239a-effort-without-actor" "Das Opfer befreit sich selbst; der Täter hatte zuvor ernsthaft versucht, es freizulassen, und auf das Geld verzichtet."
    { abduct with returnedWithoutActor := .yes, waived := .yes, seriousEffort := .yes },
  demo "239b-coercion" "Der Täter entführt einen Zeugen und droht, ihn zu töten, wenn er nicht seine Aussage ändert." forcedTestimony,
  demo "239b-deprivation-over-week" "Der Täter bemächtigt sich der Frau und droht, sie zwei Wochen einzusperren, damit der Mann das Haus verlässt."
    { forcedTestimony with threatDeath := .no, threatDeprivation := .yes, threatenedDays := 14 },
  demo "239b-deprivation-under-week" "Der Täter droht, den Entführten nur drei Tage einzusperren."
    { forcedTestimony with threatDeath := .no, threatDeprivation := .yes, threatenedDays := 3 },
  demo "239b-death" "Der entführte Zeuge erstickt, weil der Täter die Knebelung trotz erkennbarer Gefahr belässt."
    { forcedTestimony with deathCaused := .yes, deathReckless := .yes },
  demo "239b-release" "Der Täter lässt den entführten Zeugen frei und verzichtet auf die Forderung."
    { forcedTestimony with returnedByActor := .yes, waived := .yes },
  demo "239b-less-severe" "Der Täter bedroht einen entführten Mitarbeiter schwer, die Umstände sind außergewöhnlich entlastend."
    { forcedTestimony with lessSevere := .yes, threatDeath := .no, threatInjury := .yes },
  demo "239b-effort" "Der Geisel entkommt von selbst; der Täter hatte sich ernsthaft um die Freilassung bemüht und auf die Forderung verzichtet."
    { forcedTestimony with returnedWithoutActor := .yes, waived := .yes, seriousEffort := .yes }
]

end Examples

def package : Package := ⟨"hostage-taking","Erpresserischer Menschenraub und Geiselnahme nach §§ 239a, 239b StGB",Examples.cases⟩

end GermanLegalLean.StGB.HostageTaking
