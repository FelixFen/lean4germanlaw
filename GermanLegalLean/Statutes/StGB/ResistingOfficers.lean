import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.ResistingOfficers

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev resistSource := "stgb.113.1.1.resistance-to-enforcement"
abbrev severeSource := "stgb.113.2.1.especially-severe-cases"
abbrev ruleSource := "stgb.113.2.2.rule-examples"
abbrev weaponSource := "stgb.113.2.2.1.weapon-or-dangerous-tool"
abbrev dangerSource := "stgb.113.2.2.2.danger-of-death-or-serious-harm"
abbrev jointSource := "stgb.113.2.2.3.joint-commission"
abbrev unlawfulSource := "stgb.113.3.1.unlawful-official-act"
abbrev mistakeLawfulSource := "stgb.113.3.2.mistaken-belief-in-lawfulness"
abbrev avoidableSource := "stgb.113.4.1.avoidable-mistake-about-unlawfulness"
abbrev unavoidableSource := "stgb.113.4.2.unavoidable-mistake-about-unlawfulness"
abbrev attackSource := "stgb.114.1.1.assault-on-officer"
abbrev attackSevereSource := "stgb.114.2.1.especially-severe-cases"
abbrev attackMistakeSource := "stgb.114.3.1.lawfulness-and-mistake-rules"

def resistanceRange : Range := { maxMonths := 36, fineMaxRates := some 360 }
def severeRange : Range := { minMonths := 6, maxMonths := 60 }
def attackRange : Range := { minMonths := 3, maxMonths := 60 }

structure Officer where
  actor : String
  intent : Evidence := .yes
  /-- Amtsträger oder Soldat der Bundeswehr, zur Vollstreckung von Gesetzen, Urteilen, Verfügungen u. a. berufen. -/
  official : Evidence := .yes
  /-- Der Beamte handelt bei einer Diensthandlung. -/
  inDuty : Evidence := .yes
  /-- Die Diensthandlung ist eine Vollstreckungshandlung im Sinne des § 113 Abs. 1. -/
  enforcement : Evidence := .yes
  /-- § 113 Abs. 1: Gewalt oder Drohung mit Gewalt als Widerstand. -/
  forceOrThreat : Evidence := .no
  /-- § 114 Abs. 1: tätlicher Angriff. -/
  attack : Evidence := .no
  /-- Abs. 3: Die Diensthandlung ist rechtmäßig. -/
  lawful : Evidence := .yes
  /-- Abs. 3 Satz 2: Der Täter hält die Diensthandlung irrig für rechtmäßig. -/
  believesLawful : Evidence := .no
  /-- Abs. 4: Der Täter hält die rechtmäßige Diensthandlung irrig für rechtswidrig. -/
  believesUnlawful : Evidence := .no
  /-- Abs. 4: Der Irrtum war vermeidbar. -/
  avoidable : Evidence := .no
  /-- Abs. 4 Satz 2: Es war zumutbar, sich mit Rechtsbehelfen zu wehren. -/
  remedyReasonable : Evidence := .no
  /-- Abs. 2 Nr. 1 bis 3. -/
  weapon : Evidence := .no
  deadlyDanger : Evidence := .no
  jointly : Evidence := .no
  /-- Die Regelwirkung des besonders schweren Falls ist widerlegt. -/
  ruleRebutted : Evidence := .no
  deriving Repr

/-- Abs. 4 Satz 2 erster Halbsatz: unvermeidbarer Irrtum und Rechtsbehelfe unzumutbar. -/
def Officer.excusedMistake (o : Officer) : Guard := .all [
  .fact "Irrige Annahme, die Diensthandlung sei nicht rechtmäßig" o.believesUnlawful [unavoidableSource],
  .deny (.fact "Der Irrtum war vermeidbar" o.avoidable [unavoidableSource]),
  .deny (.fact "Es war zumutbar, sich mit Rechtsbehelfen zu wehren" o.remedyReasonable [unavoidableSource])]

/-- Rechtmäßigkeit der Vollstreckungshandlung samt Irrtumsregel (Abs. 3, 4). -/
def Officer.lawfulnessRules (o : Officer) : Guard := .all [
  .fact "Die Diensthandlung ist rechtmäßig (Abs. 3; auch bei irriger Annahme der Rechtmäßigkeit)" o.lawful [unlawfulSource, mistakeLawfulSource],
  .deny o.excusedMistake]

def Officer.resistance (o : Officer) : Guard := .all [
  .fact "Vorsatz" o.intent [resistSource],
  .fact "Amtsträger oder Soldat, zur Vollstreckung berufen" o.official [resistSource],
  .fact "Vornahme einer Diensthandlung zur Vollstreckung" o.enforcement [resistSource],
  .fact "Widerstand mit Gewalt oder durch Drohung mit Gewalt" o.forceOrThreat [resistSource],
  o.lawfulnessRules]

def Officer.attackElements (o : Officer) : Guard := .all [
  .fact "Vorsatz" o.intent [attackSource],
  .fact "Amtsträger oder Soldat, zur Vollstreckung berufen" o.official [attackSource],
  .fact "Bei einer Diensthandlung" o.inDuty [attackSource],
  .fact "Tätlicher Angriff" o.attack [attackSource]]

/-- § 114 Abs. 3: Rechtmäßigkeit und Irrtum nur, wenn die Diensthandlung eine Vollstreckungshandlung ist. -/
def Officer.assault (o : Officer) : Guard := .all [
  o.attackElements,
  .any [.deny (.fact "Die Diensthandlung ist eine Vollstreckungshandlung" o.enforcement [attackMistakeSource]),
        o.lawfulnessRules]]

def Officer.ruleExample (o : Officer) : Guard := .any [
  .fact "Mitführen einer Waffe oder eines gefährlichen Werkzeugs (Nr. 1)" o.weapon [weaponSource],
  .fact "Gefahr des Todes oder einer schweren Gesundheitsschädigung durch Gewalttätigkeit (Nr. 2)" o.deadlyDanger [dangerSource],
  .fact "Gemeinschaftliche Begehung (Nr. 3)" o.jointly [jointSource]]

def Officer.severeResistance (o : Officer) : Guard := .all [
  o.resistance, o.ruleExample,
  .deny (.fact "Die Regelwirkung ist widerlegt" o.ruleRebutted [ruleSource])]

def Officer.severeAssault (o : Officer) : Guard := .all [
  o.assault, o.ruleExample,
  .deny (.fact "Die Regelwirkung ist widerlegt" o.ruleRebutted [attackSevereSource])]

/-- Abs. 4: Der Irrtum über die Rechtswidrigkeit lässt die Strafbarkeit bestehen, eröffnet aber § 49 Abs. 2 oder das Absehen. -/
def Officer.mistakeMitigation (o : Officer) (core : Guard) (source : String) : Guard := .all [
  core,
  .fact "Irrige Annahme, die Diensthandlung sei nicht rechtmäßig" o.believesUnlawful [source],
  .any [.fact "Der Irrtum war vermeidbar" o.avoidable [avoidableSource],
        .fact "Rechtsbehelfe waren zumutbar" o.remedyReasonable [unavoidableSource]]]

def Officer.findings (o : Officer) : List (Branch String) :=
  [⟨"stgb-113-1-resistance", [resistSource, unlawfulSource, mistakeLawfulSource, unavoidableSource], o.actor,
     s!"Widerstand gegen Vollstreckungsbeamte: {resistanceRange.text}", o.resistance, none⟩,
   ⟨"stgb-113-2-severe", [severeSource, ruleSource, weaponSource, dangerSource, jointSource], o.actor,
     s!"Besonders schwerer Fall des Widerstands: {severeRange.text}", o.severeResistance, none⟩,
   ⟨"stgb-113-4-mitigation", [avoidableSource, unavoidableSource], o.actor,
     s!"Milderung oder Absehen bei Irrtum über die Rechtswidrigkeit: {(Mitigation.discretionary resistanceRange).text}",
     o.mistakeMitigation (.all [
       .fact "Vorsatz" o.intent [resistSource], .fact "Widerstand mit Gewalt oder durch Drohung mit Gewalt" o.forceOrThreat [resistSource],
       .fact "Amtsträger oder Soldat, zur Vollstreckung berufen" o.official [resistSource],
       .fact "Vornahme einer Diensthandlung zur Vollstreckung" o.enforcement [resistSource],
       .fact "Die Diensthandlung ist rechtmäßig" o.lawful [unlawfulSource]]) avoidableSource, none⟩,
   ⟨"stgb-114-1-assault", [attackSource, attackMistakeSource], o.actor,
     s!"Tätlicher Angriff auf Vollstreckungsbeamte: {attackRange.text}", o.assault, none⟩,
   ⟨"stgb-114-2-severe", [attackSevereSource, ruleSource, weaponSource, dangerSource, jointSource], o.actor,
     s!"Besonders schwerer Fall des tätlichen Angriffs: {severeRange.text}", o.severeAssault, none⟩]

namespace Examples

def seizure : Officer := { actor := "Jan Roth", forceOrThreat := .yes }
def punch : Officer := { actor := "Ida Fuchs", attack := .yes }

theorem unlawful_act_excludes_resistance_even_on_mistaken_belief_in_lawfulness :
    seizure.resistance.established ∧
    ({ seizure with lawful := .no } : Officer).resistance.established false ∧
    ({ seizure with lawful := .no, believesLawful := .yes } : Officer).resistance.established false ∧
    ({ seizure with lawful := .no, believesLawful := .yes } : Officer).assault.established false := by decide

theorem passive_resistance_needs_force_and_enforcement :
    ({ seizure with forceOrThreat := .no } : Officer).resistance.established false ∧
    ({ seizure with enforcement := .no } : Officer).resistance.established false ∧
    ({ seizure with official := .no } : Officer).resistance.established false := by decide

theorem mistake_about_unlawfulness_depends_on_avoidability_and_remedies :
    ({ seizure with believesUnlawful := .yes, avoidable := .yes } : Officer).resistance.established ∧
    ((({ seizure with believesUnlawful := .yes, avoidable := .yes } : Officer)).mistakeMitigation seizure.resistance avoidableSource).established ∧
    ({ seizure with believesUnlawful := .yes } : Officer).resistance.established false ∧
    ({ seizure with believesUnlawful := .yes, remedyReasonable := .yes } : Officer).resistance.established ∧
    (seizure.mistakeMitigation seizure.resistance avoidableSource).established false := by decide

theorem rule_examples_raise_the_range_unless_rebutted :
    ({ seizure with weapon := .yes } : Officer).severeResistance.established ∧
    ({ seizure with jointly := .yes } : Officer).severeResistance.established ∧
    ({ seizure with weapon := .yes, ruleRebutted := .yes } : Officer).severeResistance.established false ∧
    seizure.severeResistance.established false ∧
    ({ punch with deadlyDanger := .yes } : Officer).severeAssault.established ∧
    severeRange.minMonths = 6 ∧ severeRange.maxMonths = 60 ∧ attackRange.minMonths = 3 := by decide

theorem assault_outside_enforcement_needs_no_lawfulness_but_needs_duty :
    ({ punch with enforcement := .no, lawful := .no } : Officer).assault.established ∧
    ({ punch with lawful := .no } : Officer).assault.established false ∧
    ({ punch with enforcement := .no, inDuty := .no } : Officer).assault.established false := by decide

private def demo (id description : String) (o : Officer) : PackageCase :=
  ⟨"stgb-" ++ id, description, o.findings, none, [],
    ["Vorsatz, Gewalt, Rechtmäßigkeit, Irrtum und Regelwirkung sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "113-1-seizure" "Jan Roth stößt den Gerichtsvollzieher bei der Pfändung zur Seite und hindert ihn so an der Vollstreckung." seizure,
  demo "113-3-unlawful-act" "Die Vollstreckungshandlung ist rechtswidrig, weil ein Durchsuchungsbeschluss fehlt; Jan Roth wehrt sich mit Gewalt."
    { seizure with lawful := .no },
  demo "113-3-mistaken-lawful" "Wie zuvor, Jan Roth hält die Maßnahme zudem irrig für rechtmäßig; auch dann bleibt § 113 ausgeschlossen."
    { seizure with lawful := .no, believesLawful := .yes },
  demo "113-1-passive" "Jan Roth setzt sich vor der Tür auf den Boden und lässt sich wegtragen, ohne Gewalt oder Drohung."
    { seizure with forceOrThreat := .no },
  demo "113-4-avoidable" "Jan Roth hält die rechtmäßige Maßnahme für rechtswidrig, hätte sich aber leicht beim Amtsgericht erkundigen können."
    { seizure with believesUnlawful := .yes, avoidable := .yes },
  demo "113-4-excused" "Jan Roth hält die rechtmäßige Maßnahme unvermeidbar für rechtswidrig; ein Rechtsbehelf wäre ihm nicht zumutbar gewesen."
    { seizure with believesUnlawful := .yes },
  demo "113-4-remedy-reasonable" "Wie zuvor, aber Jan Roth hätte den Rechtsweg ohne Nachteil beschreiten können."
    { seizure with believesUnlawful := .yes, remedyReasonable := .yes },
  demo "113-2-weapon" "Jan Roth bedroht den Beamten bei der Vollstreckung mit einem Messer." { seizure with weapon := .yes },
  demo "113-2-rebutted" "Jan Roth führt ein Taschenmesser bei sich, das er nicht zeigt und nie einsetzt; die Regelwirkung entfällt."
    { seizure with weapon := .yes, ruleRebutted := .yes },
  demo "113-2-joint" "Zwei Täter blockieren gemeinsam gewaltsam die Zwangsräumung." { seizure with jointly := .yes },
  demo "114-1-punch" "Ida Fuchs schlägt einem Polizisten bei der Festnahme ins Gesicht." punch,
  demo "114-1-unlawful-enforcement" "Ida Fuchs schlägt einen Polizisten bei einer rechtswidrigen Festnahme."
    { punch with lawful := .no },
  demo "114-1-patrol" "Ida Fuchs schlägt einen Polizisten bei einer Streifenfahrt, die keine Vollstreckungshandlung ist; Rechtmäßigkeit bleibt unerheblich."
    { punch with enforcement := .no, lawful := .no },
  demo "114-1-off-duty" "Ida Fuchs schlägt einen Polizisten im Urlaub bei einem privaten Streit."
    { punch with inDuty := .no, enforcement := .no },
  demo "114-2-danger" "Ida Fuchs verletzt den Beamten bei der Festnahme lebensgefährlich." { punch with deadlyDanger := .yes }
]

end Examples

def package : Package := ⟨"resisting-officers","Widerstand gegen und tätlicher Angriff auf Vollstreckungsbeamte nach §§ 113, 114 StGB",Examples.cases⟩

end GermanLegalLean.StGB.ResistingOfficers
