import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.TrafficInterference

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev interferenceSource := "stgb.315b.1.1.impairing-road-safety"
abbrev nr1Source := "stgb.315b.1.1.1.destroying-installations-or-vehicles"
abbrev nr2Source := "stgb.315b.1.1.2.creating-obstacles"
abbrev nr3Source := "stgb.315b.1.1.3.similar-intervention"
abbrev dangerSource := "stgb.315b.1.1.concrete-danger"
abbrev penaltySource := "stgb.315b.1.1.penalty-up-to-five-years"
abbrev attemptSource := "stgb.315b.2.1.attempt-punishable"
abbrev qualifiedSource := "stgb.315b.3.1.qualified-by-315-3"
abbrev minorQualifiedSource := "stgb.315b.3.1.minor-case"
abbrev negligentDangerSource := "stgb.315b.4.1.danger-negligently-caused"
abbrev negligentBothSource := "stgb.315b.5.1.act-and-danger-negligent"
abbrev attackSource := "stgb.316a.1.1.attack-on-driver-or-passenger"
abbrev exploitSource := "stgb.316a.1.1.exploiting-traffic-conditions"
abbrev attackPenaltySource := "stgb.316a.1.1.penalty-not-below-five-years"
abbrev minorAttackSource := "stgb.316a.2.1.minor-case"
abbrev deathSource := "stgb.316a.3.1.death-at-least-recklessly"

def abs1Range : Range := { maxMonths := 60, fineMaxRates := some 360 }
def qualifiedRange : Range := { minMonths := 12, maxMonths := 120 }
def minorQualifiedRange : Range := { minMonths := 6, maxMonths := 60 }
def negligentDangerRange : Range := { maxMonths := 36, fineMaxRates := some 360 }
def negligentBothRange : Range := { maxMonths := 24, fineMaxRates := some 360 }
def attackRange : Range := { minMonths := 60, maxMonths := 180 }
def minorAttackRange : Range := { minMonths := 12, maxMonths := 120 }
def deathRange : Range := { life := true, minMonths := 120 }

/-- Gefährlicher Eingriff in den Straßenverkehr (§ 315b). Die Qualifikation über § 315 Abs. 3 ist ein Merkmal der Eingabe. -/
structure Interference where
  actor : String
  /-- Die Sicherheit des Straßenverkehrs ist beeinträchtigt. -/
  impaired : Evidence := .yes
  /-- Verkehrsfremder Eingriff: von außen oder als Inneneingriff in verkehrsfeindlicher Absicht (Schädigungsvorsatz); bloßes Fehlverhalten im Verkehr genügt nicht. -/
  foreign : Evidence := .yes
  destroys : Evidence := .no
  obstacle : Evidence := .no
  /-- Ein ähnlicher, ebenso gefährlicher Eingriff. -/
  similar : Evidence := .no
  dangerPerson : Evidence := .no
  dangerProperty : Evidence := .no
  actIntent : Evidence := .yes
  actNegligence : Evidence := .no
  dangerIntent : Evidence := .yes
  dangerNegligence : Evidence := .no
  /-- Tatentschluss zu einem Eingriff mit Gefährdung. -/
  resolved : Evidence := .no
  /-- Unmittelbares Ansetzen. -/
  begun : Evidence := .no
  /-- Die Voraussetzungen des § 315 Abs. 3 liegen vor. -/
  qualified : Evidence := .no
  minorCase : Evidence := .no
  deriving Repr

def Interference.core (i : Interference) : Guard := .all [
  .fact "Die Sicherheit des Straßenverkehrs ist beeinträchtigt" i.impaired [interferenceSource],
  .fact "Verkehrsfremder Eingriff, nicht bloßes Fehlverhalten im Verkehr" i.foreign [interferenceSource]]

def Interference.nr1 (i : Interference) : Guard := .all [i.core,
  .fact "Anlagen oder Fahrzeuge zerstört, beschädigt oder beseitigt" i.destroys [nr1Source]]
def Interference.nr2 (i : Interference) : Guard := .all [i.core,
  .fact "Hindernisse bereitet" i.obstacle [nr2Source]]
def Interference.nr3 (i : Interference) : Guard := .all [i.core,
  .fact "Ähnlicher, ebenso gefährlicher Eingriff" i.similar [nr3Source]]
def Interference.conduct (i : Interference) : Guard := .any [i.nr1, i.nr2, i.nr3]

def Interference.danger (i : Interference) : Guard := .any [
  .fact "Leib oder Leben eines anderen Menschen ist konkret gefährdet" i.dangerPerson [dangerSource],
  .fact "Fremde Sachen von bedeutendem Wert sind konkret gefährdet" i.dangerProperty [dangerSource]]

def Interference.deliberate (i : Interference) : Guard := .all [
  .fact "Vorsatz hinsichtlich der Tathandlung" i.actIntent [interferenceSource],
  .fact "Vorsatz hinsichtlich der Gefahr" i.dangerIntent [dangerSource]]

def Interference.abs1 (i : Interference) : Guard := .all [i.conduct, i.danger, i.deliberate]

def Interference.attempt (i : Interference) : Guard := .all [
  .fact "Tatentschluss zum Eingriff mit Gefährdung" i.resolved [attemptSource],
  .fact "Unmittelbares Ansetzen" i.begun [attemptSource],
  .deny i.abs1]

def Interference.qualifiedGuard (i : Interference) : Guard := .all [i.abs1,
  .fact "Voraussetzungen des § 315 Abs. 3" i.qualified [qualifiedSource]]

def Interference.minorQualified (i : Interference) : Guard := .all [i.qualifiedGuard,
  .fact "Minder schwerer Fall" i.minorCase [minorQualifiedSource]]

def Interference.negligentDanger (i : Interference) : Guard := .all [i.conduct, i.danger,
  .fact "Vorsatz hinsichtlich der Tathandlung" i.actIntent [negligentDangerSource],
  .deny (.fact "Vorsatz hinsichtlich der Gefahr" i.dangerIntent [negligentDangerSource]),
  .fact "Die Gefahr ist fahrlässig verursacht" i.dangerNegligence [negligentDangerSource]]

def Interference.negligentBoth (i : Interference) : Guard := .all [i.conduct, i.danger,
  .deny (.fact "Vorsatz hinsichtlich der Tathandlung" i.actIntent [negligentBothSource]),
  .fact "Die Handlung ist fahrlässig" i.actNegligence [negligentBothSource],
  .fact "Die Gefahr ist fahrlässig verursacht" i.dangerNegligence [negligentBothSource]]

def Interference.findings (i : Interference) : List (Branch String) :=
  [⟨"stgb-315b-1-nr1", [interferenceSource, nr1Source, dangerSource, penaltySource], i.actor,
     s!"Gefährlicher Eingriff durch Zerstören oder Beschädigen: {abs1Range.text}", .all [i.nr1, i.danger, i.deliberate], none⟩,
   ⟨"stgb-315b-1-nr2", [interferenceSource, nr2Source, dangerSource, penaltySource], i.actor,
     s!"Gefährlicher Eingriff durch Hindernisbereiten: {abs1Range.text}", .all [i.nr2, i.danger, i.deliberate], none⟩,
   ⟨"stgb-315b-1-nr3", [interferenceSource, nr3Source, dangerSource, penaltySource], i.actor,
     s!"Gefährlicher Eingriff durch ähnlichen Eingriff: {abs1Range.text}", .all [i.nr3, i.danger, i.deliberate], none⟩,
   ⟨"stgb-315b-2-attempt", [attemptSource, interferenceSource], i.actor,
     "Versuchter gefährlicher Eingriff in den Straßenverkehr", i.attempt, none⟩,
   ⟨"stgb-315b-3-qualified", [qualifiedSource], i.actor,
     s!"Qualifizierter gefährlicher Eingriff: {qualifiedRange.text}", i.qualifiedGuard, none⟩,
   ⟨"stgb-315b-3-minor", [minorQualifiedSource, qualifiedSource], i.actor,
     s!"Minder schwerer Fall der Qualifikation: {minorQualifiedRange.text}", i.minorQualified, none⟩,
   ⟨"stgb-315b-4-negligent-danger", [negligentDangerSource], i.actor,
     s!"Vorsätzlicher Eingriff, fahrlässig verursachte Gefahr: {negligentDangerRange.text}", i.negligentDanger, none⟩,
   ⟨"stgb-315b-5-negligent-both", [negligentBothSource], i.actor,
     s!"Fahrlässiger Eingriff und fahrlässig verursachte Gefahr: {negligentBothRange.text}", i.negligentBoth, none⟩]

/-- Räuberischer Angriff auf Kraftfahrer (§ 316a). Die Raubabsicht ist Eingabe; Raub, räuberischer Diebstahl und räuberische Erpressung werden nicht geprüft. -/
structure Attack where
  actor : String
  motorVehicle : Evidence := .yes
  /-- Opfer ist Führer des Kraftfahrzeugs oder Mitfahrer. -/
  driverOrPassenger : Evidence := .yes
  /-- Angriff auf Leib, Leben oder Entschlussfreiheit. -/
  attack : Evidence := .yes
  /-- Absicht, einen Raub, räuberischen Diebstahl oder eine räuberische Erpressung zu begehen. -/
  purpose : Evidence := .yes
  /-- Das Opfer ist als Fahrer oder Mitfahrer in Verkehrsvorgänge eingebunden (Fahrzeug in Fahrt oder Fahrer mit Verkehrsvorgängen befasst). -/
  inTraffic : Evidence := .yes
  /-- Der Täter nutzt gerade diese besonderen Verhältnisse aus (Wehrlosigkeit, Ablenkung, Bindung an das Fahrzeug). -/
  exploited : Evidence := .yes
  minorCase : Evidence := .no
  deathCaused : Evidence := .no
  /-- Der Tod ist wenigstens leichtfertig verursacht. -/
  deathAtLeastReckless : Evidence := .no
  deriving Repr

def Attack.attackGuard (a : Attack) : Guard := .all [
  .fact "Kraftfahrzeug" a.motorVehicle [attackSource],
  .fact "Opfer ist Führer des Kraftfahrzeugs oder Mitfahrer" a.driverOrPassenger [attackSource],
  .fact "Angriff auf Leib, Leben oder Entschlussfreiheit" a.attack [attackSource],
  .fact "Zur Begehung eines Raubes, räuberischen Diebstahls oder einer räuberischen Erpressung" a.purpose [attackSource]]

def Attack.exploit (a : Attack) : Guard := .all [
  .fact "Das Opfer ist in Verkehrsvorgänge eingebunden" a.inTraffic [exploitSource],
  .fact "Besondere Verhältnisse des Straßenverkehrs ausgenutzt" a.exploited [exploitSource]]

def Attack.abs1 (a : Attack) : Guard := .all [a.attackGuard, a.exploit]

def Attack.minor (a : Attack) : Guard := .all [a.abs1, .fact "Minder schwerer Fall" a.minorCase [minorAttackSource]]

def Attack.death (a : Attack) : Guard := .all [a.abs1,
  .fact "Tod eines anderen Menschen durch die Tat verursacht" a.deathCaused [deathSource],
  .fact "Wenigstens leichtfertig" a.deathAtLeastReckless [deathSource]]

def Attack.findings (a : Attack) : List (Branch String) :=
  [⟨"stgb-316a-1", [attackSource, exploitSource, attackPenaltySource], a.actor,
     s!"Räuberischer Angriff auf Kraftfahrer: {attackRange.text}", a.abs1, none⟩,
   ⟨"stgb-316a-2-minor", [minorAttackSource, attackSource, exploitSource], a.actor,
     s!"Minder schwerer Fall: {minorAttackRange.text}", a.minor, none⟩,
   ⟨"stgb-316a-3-death", [deathSource, attackSource, exploitSource], a.actor,
     s!"Räuberischer Angriff mit Todesfolge: {deathRange.text}", a.death, none⟩]

namespace Examples

def saboteur : Interference := { actor := "Karl", destroys := .yes, dangerPerson := .yes }
def blocker : Interference := { actor := "Karl", obstacle := .yes, dangerPerson := .yes }
def thrower : Interference := { actor := "Karl", similar := .yes, dangerProperty := .yes }
def robber : Attack := { actor := "Max" }

theorem interference_needs_foreign_conduct_and_concrete_danger :
    saboteur.abs1.established ∧
    ({ saboteur with foreign := .no } : Interference).abs1.established false ∧
    ({ saboteur with impaired := .no } : Interference).abs1.established false ∧
    ({ saboteur with dangerPerson := .no } : Interference).abs1.established false ∧
    ({ saboteur with destroys := .no } : Interference).abs1.established false := by decide

theorem each_conduct_alternative_suffices_alone :
    saboteur.nr1.established ∧ saboteur.nr2.established false ∧ saboteur.nr3.established false ∧
    blocker.nr2.established ∧ blocker.nr1.established false ∧
    thrower.nr3.established ∧ thrower.abs1.established ∧
    ({ thrower with dangerProperty := .no } : Interference).abs1.established false := by decide

theorem attempt_without_danger_and_qualification_by_flag :
    ({ blocker with dangerPerson := .no, resolved := .yes, begun := .yes } : Interference).attempt.established ∧
    (blocker : Interference).attempt.established false ∧
    ({ saboteur with qualified := .yes } : Interference).qualifiedGuard.established ∧
    saboteur.qualifiedGuard.established false ∧
    ({ saboteur with qualified := .yes, minorCase := .yes } : Interference).minorQualified.established ∧
    ({ saboteur with minorCase := .yes } : Interference).minorQualified.established false := by decide

theorem negligence_variants_of_paragraph_315b_4_and_5 :
    ({ saboteur with dangerIntent := .no, dangerNegligence := .yes } : Interference).negligentDanger.established ∧
    ({ saboteur with dangerIntent := .no, dangerNegligence := .yes } : Interference).abs1.established false ∧
    ({ saboteur with actIntent := .no, actNegligence := .yes, dangerIntent := .no, dangerNegligence := .yes } : Interference).negligentBoth.established ∧
    ({ saboteur with actIntent := .no, actNegligence := .yes, dangerIntent := .no, dangerNegligence := .yes } : Interference).negligentDanger.established false ∧
    saboteur.negligentBoth.established false := by decide

theorem robbery_attack_needs_purpose_and_exploitation_of_traffic_conditions :
    robber.abs1.established ∧
    ({ robber with purpose := .no } : Attack).abs1.established false ∧
    ({ robber with inTraffic := .no } : Attack).abs1.established false ∧
    ({ robber with exploited := .no } : Attack).abs1.established false ∧
    ({ robber with driverOrPassenger := .no } : Attack).abs1.established false := by decide

theorem minor_case_and_death_consequence_of_paragraph_316a :
    ({ robber with minorCase := .yes } : Attack).minor.established ∧ robber.minor.established false ∧
    ({ robber with deathCaused := .yes, deathAtLeastReckless := .yes } : Attack).death.established ∧
    ({ robber with deathCaused := .yes } : Attack).death.established false ∧
    ({ robber with deathCaused := .yes, deathAtLeastReckless := .yes, exploited := .no } : Attack).death.established false ∧
    deathRange.life = true ∧ attackRange.minMonths = 60 := by decide

private def interferenceDemo (id description : String) (i : Interference) : PackageCase :=
  ⟨"stgb-" ++ id, description, i.findings, none, [],
    ["Eingriff, Verkehrsfremdheit, konkrete Gefahr und Vorsatz oder Fahrlässigkeit sind festgestellt."]⟩

private def attackDemo (id description : String) (a : Attack) : PackageCase :=
  ⟨"stgb-" ++ id, description, a.findings, none, [],
    ["Angriff, Raubabsicht, Verkehrseinbindung des Opfers und Ausnutzung sind festgestellt."]⟩

def cases : List PackageCase := [
  interferenceDemo "315b-nr1" "Karl lockert nachts die Radmuttern an einem fremden Auto auf einem Parkplatz an der Straße; der später fahrende Halter verliert ein Rad und gerät in Lebensgefahr." saboteur,
  interferenceDemo "315b-nr2" "Karl legt einen Baumstamm quer auf eine Landstraße; ein Motorradfahrer kann nur knapp bremsen." blocker,
  interferenceDemo "315b-nr3" "Karl wirft von einer Brücke Steine auf die Autobahn und beschädigt ein Fahrzeug von bedeutendem Wert." thrower,
  interferenceDemo "315b-foreign-missing" "Karl überholt auf der Landstraße riskant und drängt einen Radfahrer ab; es liegt nur ein Verkehrsverstoß, kein verkehrsfeindlicher Eingriff vor."
    { blocker with foreign := .no },
  interferenceDemo "315b-no-danger" "Karl legt einen Baumstamm quer auf die Straße, doch ein Passant räumt ihn weg, bevor jemand gefährdet wird."
    { blocker with dangerPerson := .no },
  interferenceDemo "315b-attempt" "Karl will einen Pkw von der Brücke aus mit einem Stein treffen; der Stein verfehlt die Fahrbahn."
    { thrower with dangerProperty := .no, resolved := .yes, begun := .yes },
  interferenceDemo "315b-3-qualified" "Karl legt das Hindernis in der Absicht aus, einen Unfall herbeizuführen, um den Fahrer auszurauben."
    { blocker with qualified := .yes },
  interferenceDemo "315b-3-minor" "Der Täter legt das Hindernis in Unfallabsicht, der Eingriff ist aber ungewöhnlich harmlos."
    { blocker with qualified := .yes, minorCase := .yes },
  interferenceDemo "315b-4-negligent-danger" "Karl legt vorsätzlich ein Hindernis aus und rechnet fahrlässig nicht damit, dass jemand gefährdet wird."
    { blocker with dangerIntent := .no, dangerNegligence := .yes },
  interferenceDemo "315b-5-negligent-both" "Karl lässt beim Schneiden einer Hecke fahrlässig Äste auf die Fahrbahn fallen und gefährdet fahrlässig einen Radfahrer."
    { blocker with actIntent := .no, actNegligence := .yes, dangerIntent := .no, dangerNegligence := .yes },
  attackDemo "316a-1-robbery" "Max steigt an der Ampel in ein fremdes Auto, würgt die Fahrerin und nimmt ihr bei laufendem Verkehr die Handtasche ab." robber,
  attackDemo "316a-1-standing" "Max überfällt den Fahrer, der geparkt hat, ausgestiegen ist und Einkäufe verlädt; der Fahrer ist nicht mit Verkehrsvorgängen befasst."
    { robber with inTraffic := .no, exploited := .no },
  attackDemo "316a-1-no-purpose" "Max schlägt in der Fahrt auf den Fahrer ein, weil er sich über dessen Fahrweise ärgert; Raubabsicht fehlt."
    { robber with purpose := .no },
  attackDemo "316a-2-minor" "Max bedroht den Fahrer an der Ampel nur kurz mit der Faust und erbeutet fünf Euro."
    { robber with minorCase := .yes },
  attackDemo "316a-3-death" "Der Überfallene verliert bei dem Angriff die Kontrolle über das Auto und stirbt; Max hat dies wenigstens leichtfertig verursacht."
    { robber with deathCaused := .yes, deathAtLeastReckless := .yes },
  attackDemo "316a-3-no-reckless" "Der Fahrer stirbt durch einen vom Angriff unabhängigen Herzinfarkt."
    { robber with deathCaused := .yes }
]

end Examples

def package : Package := ⟨"traffic-interference", "Gefährliche Eingriffe in den Straßenverkehr und räuberischer Angriff auf Kraftfahrer nach §§ 315b, 316a StGB", Examples.cases⟩

end GermanLegalLean.StGB.TrafficInterference
