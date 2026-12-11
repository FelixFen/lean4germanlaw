import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.PublicOrder

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev trespassSource := "stgb.124.1.aggravated-trespass"
abbrev riotSource := "stgb.125.1.1.breach-of-the-peace"
abbrev violenceSource := "stgb.125.1.1.1.violence"
abbrev threatOfViolenceSource := "stgb.125.1.1.2.threat-of-violence"
abbrev influenceSource := "stgb.125.1.1.influencing-crowd"
abbrev officialSource := "stgb.125.2.1.official-act-rules"
abbrev attackOfficerSource := "stgb.125.2.2.attack-on-officer"
abbrev severeSource := "stgb.125a.1.especially-severe-case"
abbrev ruleSource := "stgb.125a.2.regular-examples"
abbrev firearmSource := "stgb.125a.2.1.firearm"
abbrev otherWeaponSource := "stgb.125a.2.2.other-weapon"
abbrev dangerSource := "stgb.125a.2.3.danger-of-death"
abbrev plunderSource := "stgb.125a.2.4.plunder-or-damage"
abbrev threatSource := "stgb.126.1.1.threat-of-listed-offence"
abbrev riotThreatSource := "stgb.126.1.1.1.serious-riot"
abbrev homicideSource := "stgb.126.1.1.3.homicide"
abbrev bodilyHarmSource := "stgb.126.1.1.4.bodily-harm"
abbrev robberySource := "stgb.126.1.1.6.robbery-or-extortion"
abbrev dangerousCrimeSource := "stgb.126.1.1.7.dangerous-felony"
abbrev pretendSource := "stgb.126.2.1.pretending-offence"

def trespassRange : Range := { maxMonths := 24, fineMaxRates := some 360 }
def riotRange : Range := { maxMonths := 36, fineMaxRates := some 360 }
def severeRange : Range := { minMonths := 6, maxMonths := 120 }
def threatRange : Range := { maxMonths := 36, fineMaxRates := some 360 }

/-- Welche Nummer des § 126 Abs. 1 die angedrohte Tat erfüllt. -/
inductive Kind where
  | nr1 | nr2 | nr3 | nr4 | nr5 | nr6 | nr7 | nr8 | other
  deriving DecidableEq, BEq, Repr

structure Incident where
  actor : String
  /-- § 124: Menschenmenge, öffentlich zusammengerottet, in der Absicht von Gewalttätigkeiten mit vereinten Kräften. -/
  crowd : Evidence := .yes
  assembledPublicly : Evidence := .no
  violenceIntent : Evidence := .no
  protectedPremises : Evidence := .no
  unlawfulEntry : Evidence := .no
  /-- Der Täter nimmt an den Handlungen teil (§ 124) beziehungsweise ist als Täter oder Teilnehmer beteiligt (§ 125). -/
  participates : Evidence := .yes
  /-- § 125 Abs. 1 Nr. 1, 2: Gewalttätigkeit, Bedrohung mit Gewalttätigkeit; aus der Menge in gefährdender Weise mit vereinten Kräften. -/
  violence : Evidence := .no
  threat : Evidence := .no
  crowdAction : Evidence := .no
  influences : Evidence := .no
  /-- Abs. 2: Handlung ist auch nach § 113 oder § 114 strafbar; Vollstreckungshandlung; Rechtmäßigkeit und Irrtum. -/
  officerAct113 : Evidence := .no
  attack114 : Evidence := .no
  enforcement : Evidence := .yes
  lawful : Evidence := .yes
  believesUnlawful : Evidence := .no
  avoidable : Evidence := .no
  remedyReasonable : Evidence := .no
  /-- § 125a Satz 2 Nr. 1 bis 4. -/
  firearm : Evidence := .no
  otherWeapon : Evidence := .no
  deadlyDanger : Evidence := .no
  plunder : Evidence := .no
  significantDamage : Evidence := .no
  ruleRebutted : Evidence := .no
  /-- § 126: Eignung zur Störung des öffentlichen Friedens, Androhung, Art der Tat, Vortäuschen wider besseres Wissen. -/
  suitable : Evidence := .no
  threatens : Evidence := .no
  threatKind : Kind := .other
  pretends : Evidence := .no
  knowingly : Evidence := .no
  pretendedListed : Evidence := .no
  deriving Repr

-- § 124
def Incident.trespass (i : Incident) : Guard := .all [
  .fact "Eine Menschenmenge rottet sich zusammen" i.crowd [trespassSource],
  .fact "Die Zusammenrottung geschieht öffentlich" i.assembledPublicly [trespassSource],
  .fact "In der Absicht, Gewalttätigkeiten mit vereinten Kräften zu begehen" i.violenceIntent [trespassSource],
  .fact "In Wohnung, Geschäftsräume, befriedetes Besitztum oder Räume des öffentlichen Dienstes" i.protectedPremises [trespassSource],
  .fact "Widerrechtliches Eindringen" i.unlawfulEntry [trespassSource],
  .fact "Der Täter nimmt an diesen Handlungen teil" i.participates [trespassSource]]

-- § 125 Abs. 1
def Incident.conduct (i : Incident) : Guard := .any [
  .fact "Gewalttätigkeiten gegen Menschen oder Sachen" i.violence [violenceSource],
  .fact "Bedrohungen von Menschen mit einer Gewalttätigkeit" i.threat [threatOfViolenceSource]]

def Incident.fromCrowd (i : Incident) : Guard :=
  .fact "Aus einer Menschenmenge in einer die öffentliche Sicherheit gefährdenden Weise mit vereinten Kräften" i.crowdAction [riotSource]

def Incident.core (i : Incident) : Guard := .all [
  i.conduct, i.fromCrowd,
  .any [.fact "Als Täter oder Teilnehmer beteiligt" i.participates [riotSource],
        .fact "Einwirken auf die Menge, um ihre Bereitschaft zu fördern" i.influences [influenceSource]]]

def Incident.viaViolence (i : Incident) : Guard := .all [
  .fact "Gewalttätigkeiten gegen Menschen oder Sachen" i.violence [violenceSource], i.fromCrowd,
  .fact "Als Täter oder Teilnehmer beteiligt" i.participates [violenceSource]]

def Incident.viaThreat (i : Incident) : Guard := .all [
  .fact "Bedrohungen von Menschen mit einer Gewalttätigkeit" i.threat [threatOfViolenceSource], i.fromCrowd,
  .fact "Als Täter oder Teilnehmer beteiligt" i.participates [threatOfViolenceSource]]

def Incident.viaInfluence (i : Incident) : Guard := .all [
  i.conduct, i.fromCrowd,
  .fact "Einwirken auf die Menge, um ihre Bereitschaft zu fördern" i.influences [influenceSource]]

-- § 125 Abs. 2: § 113 Abs. 3, 4 sinngemäß
def Incident.excusedMistake (i : Incident) (s : String) : Guard := .all [
  .fact "Irrige Annahme, die Diensthandlung sei nicht rechtmäßig" i.believesUnlawful [s],
  .deny (.fact "Der Irrtum war vermeidbar" i.avoidable [s]),
  .deny (.fact "Es war zumutbar, sich mit Rechtsbehelfen zu wehren" i.remedyReasonable [s])]

def Incident.lawfulnessRules (i : Incident) (s : String) : Guard := .all [
  .fact "Die Diensthandlung ist rechtmäßig (§ 113 Abs. 3 sinngemäß)" i.lawful [s],
  .deny (i.excusedMistake s)]

def Incident.officerGate (i : Incident) : Guard :=
  .any [.deny (.fact "Die Handlung ist auch in § 113 mit Strafe bedroht" i.officerAct113 [officialSource]),
        i.lawfulnessRules officialSource]

def Incident.attackGate (i : Incident) : Guard :=
  .any [.deny (.fact "Die Handlung ist ein tätlicher Angriff nach § 114" i.attack114 [attackOfficerSource]),
        .deny (.fact "Die Diensthandlung ist eine Vollstreckungshandlung" i.enforcement [attackOfficerSource]),
        i.lawfulnessRules attackOfficerSource]

def Incident.riot (i : Incident) : Guard := .all [i.core, i.officerGate, i.attackGate]

def Incident.againstEnforcement (i : Incident) : Guard := .all [
  i.core, .fact "Die Handlung ist auch in § 113 mit Strafe bedroht" i.officerAct113 [officialSource],
  i.lawfulnessRules officialSource]

def Incident.againstEnforcementAttack (i : Incident) : Guard := .all [
  i.core, .fact "Die Handlung ist ein tätlicher Angriff nach § 114" i.attack114 [attackOfficerSource],
  .fact "Die Diensthandlung ist eine Vollstreckungshandlung" i.enforcement [attackOfficerSource],
  i.lawfulnessRules attackOfficerSource]

-- § 125a
def Incident.carriesFirearm (i : Incident) : Guard :=
  .fact "Führt eine Schußwaffe bei sich" i.firearm [firearmSource]
def Incident.carriesWeapon (i : Incident) : Guard :=
  .fact "Führt eine andere Waffe oder ein gefährliches Werkzeug bei sich" i.otherWeapon [otherWeaponSource]
def Incident.endangers (i : Incident) : Guard :=
  .fact "Bringt durch Gewalttätigkeit einen anderen in Todesgefahr oder die Gefahr einer schweren Gesundheitsschädigung" i.deadlyDanger [dangerSource]
def Incident.plunders (i : Incident) : Guard := .any [
  .fact "Plündert" i.plunder [plunderSource],
  .fact "Richtet bedeutenden Schaden an fremden Sachen an" i.significantDamage [plunderSource]]

def Incident.ruleExample (i : Incident) : Guard :=
  .any [i.carriesFirearm, i.carriesWeapon, i.endangers, i.plunders]

def Incident.severe (i : Incident) : Guard := .all [
  i.riot, i.ruleExample,
  .deny (.fact "Die Regelwirkung ist widerlegt" i.ruleRebutted [severeSource])]

-- § 126
def Incident.suitableThreat (i : Incident) : Guard := .all [
  .fact "In einer Weise, die geeignet ist, den öffentlichen Frieden zu stören" i.suitable [threatSource],
  .fact "Androhung" i.threatens [threatSource]]

def Incident.listed (i : Incident) : Guard :=
  .check "Angedroht ist eine in § 126 Abs. 1 Nr. 1 bis 8 genannte Tat" (i.threatKind != .other)

def Incident.threatened (i : Incident) : Guard := .all [i.suitableThreat, i.listed]

def Incident.viaKind (i : Incident) (k : Kind) (label : String) : Guard :=
  .all [i.suitableThreat, .check label (i.threatKind == k)]

def Incident.pretending (i : Incident) : Guard := .all [
  .fact "In einer Weise, die geeignet ist, den öffentlichen Frieden zu stören" i.suitable [pretendSource],
  .fact "Vortäuschen, die Verwirklichung stehe bevor" i.pretends [pretendSource],
  .fact "Wider besseres Wissen" i.knowingly [pretendSource],
  .fact "Die vorgetäuschte Tat ist eine in Absatz 1 genannte rechtswidrige Tat" i.pretendedListed [pretendSource]]

def Incident.findings (i : Incident) : List (Branch String) :=
  [⟨"stgb-124-trespass", [trespassSource], i.actor, s!"Schwerer Hausfriedensbruch: {trespassRange.text}", i.trespass, none⟩,
   ⟨"stgb-125-riot", [riotSource], i.actor, s!"Landfriedensbruch: {riotRange.text}", i.riot, none⟩,
   ⟨"stgb-125-violence", [violenceSource], i.actor, "Beteiligung an Gewalttätigkeiten aus einer Menschenmenge", i.viaViolence, none⟩,
   ⟨"stgb-125-threat", [threatOfViolenceSource], i.actor, "Beteiligung an Bedrohungen mit Gewalttätigkeit aus einer Menschenmenge", i.viaThreat, none⟩,
   ⟨"stgb-125-influence", [influenceSource], i.actor, "Einwirken auf die Menschenmenge, um ihre Gewaltbereitschaft zu fördern", i.viaInfluence, none⟩,
   ⟨"stgb-125-2-enforcement", [officialSource], i.actor, "Landfriedensbruch gegen eine rechtmäßige Vollstreckungshandlung (§ 113 Abs. 3, 4 sinngemäß)", i.againstEnforcement, none⟩,
   ⟨"stgb-125-2-attack", [attackOfficerSource], i.actor, "Landfriedensbruch durch tätlichen Angriff bei einer Vollstreckungshandlung (§ 114)", i.againstEnforcementAttack, none⟩,
   ⟨"stgb-125a-severe", [severeSource, ruleSource], i.actor, s!"Besonders schwerer Fall des Landfriedensbruchs: {severeRange.text}", i.severe, none⟩,
   ⟨"stgb-125a-firearm", [firearmSource], i.actor, "Regelbeispiel: Schußwaffe bei sich geführt", .all [i.riot, i.carriesFirearm], none⟩,
   ⟨"stgb-125a-weapon", [otherWeaponSource], i.actor, "Regelbeispiel: andere Waffe oder gefährliches Werkzeug bei sich geführt", .all [i.riot, i.carriesWeapon], none⟩,
   ⟨"stgb-125a-danger", [dangerSource], i.actor, "Regelbeispiel: Gefahr des Todes oder einer schweren Gesundheitsschädigung", .all [i.riot, i.endangers], none⟩,
   ⟨"stgb-125a-plunder", [plunderSource], i.actor, "Regelbeispiel: Plündern oder bedeutender Sachschaden", .all [i.riot, i.plunders], none⟩,
   ⟨"stgb-126-threat", [threatSource], i.actor, s!"Androhung von Straftaten: {threatRange.text}", i.threatened, none⟩,
   ⟨"stgb-126-nr1", [riotThreatSource], i.actor, "Androhung eines besonders schweren Falls des Landfriedensbruchs", i.viaKind .nr1 "Angedroht ist ein Fall des § 125a Satz 2 Nr. 1 bis 4", none⟩,
   ⟨"stgb-126-nr3", [homicideSource], i.actor, "Androhung von Mord, Totschlag, Völkermord, Verbrechen gegen die Menschlichkeit oder Kriegsverbrechen", i.viaKind .nr3 "Angedroht ist ein Tötungs- oder Völkerrechtsverbrechen (Nr. 3)", none⟩,
   ⟨"stgb-126-nr4", [bodilyHarmSource], i.actor, "Androhung einer gefährlichen oder schweren Körperverletzung", i.viaKind .nr4 "Angedroht ist eine gefährliche oder schwere Körperverletzung (Nr. 4)", none⟩,
   ⟨"stgb-126-nr6", [robberySource], i.actor, "Androhung von Raub oder räuberischer Erpressung", i.viaKind .nr6 "Angedroht ist Raub oder räuberische Erpressung (Nr. 6)", none⟩,
   ⟨"stgb-126-nr7", [dangerousCrimeSource], i.actor, "Androhung eines gemeingefährlichen Verbrechens", i.viaKind .nr7 "Angedroht ist ein gemeingefährliches Verbrechen (Nr. 7)", none⟩,
   ⟨"stgb-126-2-pretending", [pretendSource], i.actor, s!"Vortäuschen einer bevorstehenden Tat: {threatRange.text}", i.pretending, none⟩]

namespace Examples

def stormer : Incident :=
  { actor := "Kai Lorenz", assembledPublicly := .yes, violenceIntent := .yes, protectedPremises := .yes, unlawfulEntry := .yes }
def rioter : Incident := { actor := "Max Brandt", violence := .yes, crowdAction := .yes }
def officerRiot : Incident := { rioter with actor := "Nora Voss", officerAct113 := .yes }
def threatener : Incident :=
  { actor := "Tim Ernst", suitable := .yes, threatens := .yes, threatKind := .nr3 }
def liar : Incident :=
  { actor := "Lea Mohr", suitable := .yes, pretends := .yes, knowingly := .yes, pretendedListed := .yes }

theorem trespass_needs_crowd_violence_intent_and_participation :
    stormer.trespass.established ∧
    ({ stormer with violenceIntent := .no } : Incident).trespass.established false ∧
    ({ stormer with participates := .no } : Incident).trespass.established false ∧
    ({ stormer with unlawfulEntry := .no } : Incident).trespass.established false ∧
    ({ stormer with assembledPublicly := .no } : Incident).trespass.established false ∧
    trespassRange.maxMonths = 24 := by decide

theorem riot_needs_crowd_action_and_participation_or_influence :
    rioter.riot.established ∧ rioter.viaViolence.established ∧
    ({ rioter with violence := .no, threat := .yes } : Incident).viaThreat.established ∧
    ({ rioter with crowdAction := .no } : Incident).riot.established false ∧
    ({ rioter with participates := .no } : Incident).riot.established false ∧
    ({ rioter with participates := .no, influences := .yes } : Incident).viaInfluence.established ∧
    ({ rioter with violence := .no } : Incident).riot.established false ∧
    riotRange.maxMonths = 36 := by decide

theorem official_acts_follow_the_lawfulness_rules_of_section_113 :
    officerRiot.riot.established ∧ officerRiot.againstEnforcement.established ∧
    ({ officerRiot with lawful := .no } : Incident).riot.established false ∧
    ({ officerRiot with lawful := .no, believesUnlawful := .yes } : Incident).riot.established false ∧
    ({ officerRiot with believesUnlawful := .yes, avoidable := .yes } : Incident).riot.established ∧
    ({ officerRiot with officerAct113 := .no, attack114 := .yes } : Incident).againstEnforcementAttack.established ∧
    ({ officerRiot with officerAct113 := .no, attack114 := .yes, lawful := .no } : Incident).riot.established false ∧
    ({ officerRiot with officerAct113 := .no, attack114 := .yes, enforcement := .no, lawful := .no } : Incident).riot.established := by decide

theorem weapon_danger_or_plunder_make_a_severe_case_unless_rebutted :
    ({ rioter with firearm := .yes } : Incident).severe.established ∧
    ({ rioter with otherWeapon := .yes } : Incident).severe.established ∧
    ({ rioter with deadlyDanger := .yes } : Incident).severe.established ∧
    ({ rioter with significantDamage := .yes } : Incident).severe.established ∧
    rioter.severe.established false ∧
    ({ rioter with otherWeapon := .yes, ruleRebutted := .yes } : Incident).severe.established false ∧
    ({ rioter with crowdAction := .no, firearm := .yes } : Incident).severe.established false ∧
    severeRange.minMonths = 6 ∧ severeRange.maxMonths = 120 := by decide

theorem threat_must_be_suitable_and_name_a_listed_offence :
    threatener.threatened.established ∧ (threatener.viaKind .nr3 "x").established ∧
    ({ threatener with suitable := .no } : Incident).threatened.established false ∧
    ({ threatener with threatens := .no } : Incident).threatened.established false ∧
    ({ threatener with threatKind := .other } : Incident).threatened.established false ∧
    liar.pretending.established ∧
    ({ liar with knowingly := .no } : Incident).pretending.established false ∧
    ({ liar with suitable := .no } : Incident).pretending.established false ∧
    threatRange.maxMonths = 36 := by decide

private def demo (id description : String) (i : Incident) : PackageCase :=
  ⟨"stgb-" ++ id, description, i.findings, none, [],
    ["Zusammenrottung, Eignung zur Störung des öffentlichen Friedens, Beteiligung, Waffen, Rechtmäßigkeit der Diensthandlung und Wissen des Täters sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "124-storming" "Eine Menschenmenge rottet sich öffentlich zusammen und dringt in der Absicht, mit vereinten Kräften Gewalt auszuüben, in das Rathaus ein; Kai Lorenz ist dabei." stormer,
  demo "124-no-violence-intent" "Die Menge zieht öffentlich in die Geschäftsräume einer Bank, um zu protestieren; niemand hat die Absicht, Gewalt zu üben." { stormer with violenceIntent := .no },
  demo "124-bystander" "Kai Lorenz sieht dem Eindringen der Menge nur vom Gehweg aus zu und nimmt nicht teil." { stormer with participates := .no },
  demo "125-violence" "Max Brandt wirft aus einer Menge heraus Pflastersteine auf Polizisten und Schaufenster." rioter,
  demo "125-threat" "Aus einer Menschenmenge heraus bedroht Max Brandt Passanten mit Prügeln." { rioter with violence := .no, threat := .yes },
  demo "125-influence" "Eva Lenz hetzt die gewaltbereite Menge mit dem Megafon auf, wirft aber selbst nichts." { rioter with actor := "Eva Lenz", participates := .no, influences := .yes },
  demo "125-bystander" "Max Brandt steht neben der Menge, in der Gewalt ausbricht, ohne sich zu beteiligen oder einzuwirken." { rioter with participates := .no },
  demo "125-not-from-crowd" "Max Brandt schlägt allein ein Schaufenster ein; die Tat geht nicht von einer Menschenmenge aus." { rioter with crowdAction := .no },
  demo "125-2-enforcement" "Aus der Menge heraus wird Gewalt gegen Polizisten bei einer rechtmäßigen Räumung geübt." officerRiot,
  demo "125-2-unlawful-act" "Die Polizeimaßnahme war rechtswidrig; die Gewalt gegen die Polizisten ist deshalb kein Landfriedensbruch." { officerRiot with lawful := .no },
  demo "125-2-avoidable-mistake" "Nora Voss hält die rechtmäßige Räumung für rechtswidrig, der Irrtum war vermeidbar; die Strafbarkeit bleibt." { officerRiot with believesUnlawful := .yes, avoidable := .yes },
  demo "125-2-attack" "Aus der Menge heraus wird ein Polizist bei einer rechtmäßigen Festnahme tätlich angegriffen." { officerRiot with officerAct113 := .no, attack114 := .yes },
  demo "125a-firearm" "Max Brandt führt in der gewalttätigen Menge eine Pistole bei sich." { rioter with firearm := .yes },
  demo "125a-weapon" "Max Brandt führt in der gewalttätigen Menge ein Messer bei sich." { rioter with otherWeapon := .yes },
  demo "125a-weapon-rebutted" "Max Brandt trägt ein Taschenmesser unbemerkt in der Tasche; die Regelwirkung entfällt." { rioter with otherWeapon := .yes, ruleRebutted := .yes },
  demo "125a-danger" "Ein Steinwurf aus der Menge bringt einen Polizisten in Lebensgefahr." { rioter with deadlyDanger := .yes },
  demo "125a-plunder" "Die Menge plündert Läden und richtet bedeutenden Schaden an fremden Sachen an." { rioter with plunder := .yes, significantDamage := .yes },
  demo "125a-plain" "Max Brandt wirft einen Stein auf ein Schaufenster; es liegt keines der Regelbeispiele vor." rioter,
  demo "126-homicide" "Tim Ernst kündigt in einem öffentlichen Chat an, Politiker zu ermorden, und stört damit den öffentlichen Frieden." threatener,
  demo "126-bodily-harm" "Tim Ernst droht öffentlich damit, Fans des Gegners schwer zu verletzen." { threatener with threatKind := .nr4 },
  demo "126-robbery" "Tim Ernst droht öffentlich einen Raubüberfall auf eine Bank an." { threatener with threatKind := .nr6 },
  demo "126-arson" "Tim Ernst droht öffentlich damit, einen Bahnhof in Brand zu setzen." { threatener with threatKind := .nr7 },
  demo "126-riot-threat" "Tim Ernst droht öffentlich damit, bei der Demonstration mit Waffen in die Menge zu gehen." { threatener with threatKind := .nr1 },
  demo "126-unsuitable" "Tim Ernst droht seinem Mitbewohner im Streit mit Mord; die Äußerung ist nicht geeignet, den öffentlichen Frieden zu stören." { threatener with suitable := .no },
  demo "126-not-listed" "Tim Ernst droht öffentlich mit einer Ohrfeige; das ist keine in Absatz 1 genannte Tat." { threatener with threatKind := .other },
  demo "126-2-pretending" "Lea Mohr behauptet wider besseres Wissen öffentlich, ein Anschlag auf den Bahnhof stehe unmittelbar bevor." liar,
  demo "126-2-honest" "Lea Mohr warnt öffentlich vor einem Anschlag, den sie für wahr hält; sie handelt nicht wider besseres Wissen." { liar with knowingly := .no }
]

end Examples

def package : Package := ⟨"public-order","Straftaten gegen die öffentliche Ordnung nach §§ 124, 125, 125a, 126 StGB",Examples.cases⟩

end GermanLegalLean.StGB.PublicOrder
