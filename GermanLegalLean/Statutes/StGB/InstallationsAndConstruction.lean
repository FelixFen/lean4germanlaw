import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.InstallationsAndConstruction

open BGB (Branch Package PackageCase)
open Mitigation (Range discretionary)

-- § 297
abbrev s297a1 := "stgb.297.1.1.contraband-aboard-intro"
abbrev s297n1 := "stgb.297.1.1.1.risk-of-seizure"
abbrev s297n2 := "stgb.297.1.1.2.risk-of-punishment"
abbrev s297t := "stgb.297.1.1.contraband-penalty"
abbrev s297a2 := "stgb.297.2.1.owner-without-captain-knowledge"
abbrev s297a3 := "stgb.297.3.1.foreign-ships-with-domestic-cargo"
abbrev s297a4s1 := "stgb.297.4.1.vehicles"
abbrev s297a4s2 := "stgb.297.4.2.holder-and-driver-replace-owner-and-captain"
-- § 318
abbrev s318a1 := "stgb.318.1.1.damage-to-important-facilities"
abbrev s318a2 := "stgb.318.2.1.attempt-punishable"
abbrev s318a3 := "stgb.318.3.1.severe-or-mass-harm"
abbrev s318a4 := "stgb.318.4.1.death-caused"
abbrev s318a5 := "stgb.318.5.1.less-serious-cases"
abbrev s318a6 := "stgb.318.6.1.negligent-conduct-intro"
abbrev s318a6n1 := "stgb.318.6.1.1.negligent-danger"
abbrev s318a6n2 := "stgb.318.6.1.2.fully-negligent"
abbrev s318a6t := "stgb.318.6.1.negligent-penalty"
-- § 319
abbrev s319a1 := "stgb.319.1.1.breach-of-technical-rules-in-construction"
abbrev s319a2 := "stgb.319.2.1.breach-in-installation-work"
abbrev s319a3 := "stgb.319.3.1.negligent-danger"
abbrev s319a4 := "stgb.319.4.1.fully-negligent"
-- § 320
abbrev r2n3 := "stgb.320.2.1.3.facility-damage-averting"
abbrev r2n4 := "stgb.320.2.1.4.construction-averting"
abbrev r3c := "stgb.320.3.1.1.c.no-punishment-negligent-facility-damage"
abbrev r3d := "stgb.320.3.1.1.d.no-punishment-negligent-construction"
abbrev r4 := "stgb.320.4.1.serious-effort"
-- §§ 321, 322
abbrev s321 := "stgb.321.1.supervision-may-be-ordered"
abbrev s322a := "stgb.322.1.confiscation-may-be-ordered"
abbrev s322n1 := "stgb.322.1.1.instruments-and-products"
abbrev s322n2 := "stgb.322.1.2.objects-of-the-offence"

/-- Mindeststrafe in Jahren. -/
def atLeast (years : Nat) : Range := { minMonths := years * 12 }
/-- Freiheitsstrafe von … bis … Monaten. -/
def span (lo hi : Nat) : Range := { minMonths := lo, maxMonths := hi }
/-- Freiheitsstrafe bis zu … Monaten oder Geldstrafe. -/
def upTo (months : Nat) : Range := { maxMonths := months, fineMaxRates := some 360 }

structure Act where
  actor : String
  intent : Evidence := .yes
  dangerIntent : Evidence := .yes
  dangerNegligent : Evidence := .no
  actNegligent : Evidence := .no
  attempted : Evidence := .no
  dangerLife : Evidence := .no
  severeHarm : Evidence := .no
  massHarm : Evidence := .no
  deathCaused : Evidence := .no
  lessSevere : Evidence := .no
  -- § 297
  bringsThing : Evidence := .no
  noKnowledge : Evidence := .no
  captainWithoutOwner : Evidence := .no
  ownerWithoutCaptain : Evidence := .no
  germanShip : Evidence := .no
  foreignShip : Evidence := .no
  cargoDomestic : Evidence := .no
  vehicle : Evidence := .no
  riskSeizure : Evidence := .no
  riskPunishment : Evidence := .no
  riskPunishmentCaptain : Evidence := .no
  -- § 318
  facility : Evidence := .no
  damaged : Evidence := .no
  -- § 319
  buildingWork : Evidence := .no
  installWork : Evidence := .no
  inTrade : Evidence := .no
  techBreach : Evidence := .no
  -- § 320
  voluntary : Evidence := .no
  dangerAverted : Evidence := .no
  beforeDamage : Evidence := .no
  avertedByOthers : Evidence := .no
  seriousEffort : Evidence := .no
  -- §§ 321, 322
  catalogue321 : Evidence := .no
  offence322 : Evidence := .no
  offence322Nr2 : Evidence := .no
  produced : Evidence := .no
  used : Evidence := .no
  destined : Evidence := .no
  relates : Evidence := .no
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

-- § 297
def Act.base (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s,
  f "Sache an Bord gebracht oder genommen" h.bringsThing s]
def Act.unknown (h : Act) (s : String) : Guard :=
  .any [f "Ohne Wissen des Reeders oder des Schiffsführers" h.noKnowledge s,
        f "Als Schiffsführer ohne Wissen des Reeders" h.captainWithoutOwner s]
def Act.risk (h : Act) (s : String) : Guard :=
  .any [f "Gefahr einer Beschlagnahme oder Einziehung" h.riskSeizure s,
        f "Gefahr einer Bestrafung des Reeders oder des Schiffsführers" h.riskPunishment s]
def Act.contrabandIntro (h : Act) : Guard := .all [h.base s297a1, h.unknown s297a1,
  f "Deutsches Schiff" h.germanShip s297a1]
def Act.contrabandSeizure (h : Act) : Guard := .all [h.base s297n1, h.unknown s297n1,
  f "Deutsches Schiff" h.germanShip s297n1,
  f "Gefahr einer Beschlagnahme oder Einziehung für Schiff oder Ladung" h.riskSeizure s297n1]
def Act.contrabandPunishment (h : Act) : Guard := .all [h.base s297n2, h.unknown s297n2,
  f "Deutsches Schiff" h.germanShip s297n2,
  f "Gefahr einer Bestrafung des Reeders oder des Schiffsführers" h.riskPunishment s297n2]
def Act.contraband (h : Act) : Guard := .all [h.base s297t, h.unknown s297t,
  f "Deutsches Schiff" h.germanShip s297t, h.risk s297t]
def Act.ownerCase (h : Act) (s : String) : Guard := .all [h.base s,
  f "Als Reeder ohne Wissen des Schiffsführers" h.ownerWithoutCaptain s,
  f "Deutsches Schiff" h.germanShip s,
  f "Gefahr einer Bestrafung des Schiffsführers" h.riskPunishmentCaptain s]
def Act.foreignCargo (h : Act) : Guard := .all [h.base s297a3, h.unknown s297a3,
  f "Ausländisches Schiff" h.foreignShip s297a3,
  f "Ladung ganz oder zum Teil im Inland genommen" h.cargoDomestic s297a3,
  f "Gefahr einer Beschlagnahme oder Einziehung für Schiff oder Ladung" h.riskSeizure s297a3]
def Act.vehicles (h : Act) (s : String) : Guard := .all [h.base s,
  f "Kraft- oder Luftfahrzeug" h.vehicle s,
  .any [.all [h.unknown s, h.risk s],
        .all [f "Als Halter ohne Wissen des Führers" h.ownerWithoutCaptain s,
              f "Gefahr einer Bestrafung des Führers" h.riskPunishmentCaptain s]]]

-- § 318
def Act.damageCore (h : Act) (s : String) : Guard := .all [
  f "Wasserbau, Brücke, Weg, Schutzwehr oder Bergwerksvorrichtung" h.facility s,
  f "Beschädigt oder zerstört" h.damaged s,
  f "Gefahr für Leib oder Leben eines anderen Menschen" h.dangerLife s]
def Act.damage (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s,
  f "Vorsätzliche Gefährdung" h.dangerIntent s, h.damageCore s]
def Act.damageAttempt (h : Act) : Guard := .all [f "Vorsatz" h.intent s318a2,
  f "Wasserbau, Brücke, Weg, Schutzwehr oder Bergwerksvorrichtung" h.facility s318a2,
  f "Unmittelbares Ansetzen" h.attempted s318a2]
def Act.damageHarm (h : Act) : Guard := .all [h.damage s318a3,
  .any [f "Schwere Gesundheitsschädigung eines anderen Menschen" h.severeHarm s318a3,
        f "Gesundheitsschädigung einer großen Zahl von Menschen" h.massHarm s318a3]]
def Act.damageDeath (h : Act) : Guard := .all [h.damage s318a4,
  f "Tod eines anderen Menschen verursacht" h.deathCaused s318a4]
def Act.damageLessHarm (h : Act) : Guard := .all [h.damageHarm, f "Minder schwerer Fall" h.lessSevere s318a5]
def Act.damageLessDeath (h : Act) : Guard := .all [h.damageDeath, f "Minder schwerer Fall" h.lessSevere s318a5]
def Act.damageIntro (h : Act) : Guard := .all [f "Vorsatz hinsichtlich der Handlung" h.intent s318a6,
  h.damageCore s318a6]
def Act.damageNegDanger (h : Act) (s : String) : Guard := .all [f "Vorsatz hinsichtlich der Handlung" h.intent s,
  h.damageCore s, f "Gefahr fahrlässig verursacht" h.dangerNegligent s]
def Act.damageNegligent (h : Act) (s : String) : Guard := .all [f "Fahrlässig gehandelt" h.actNegligent s,
  h.damageCore s, f "Gefahr fahrlässig verursacht" h.dangerNegligent s]
def Act.damageNegTail (h : Act) : Guard := .any [h.damageNegDanger s318a6t, h.damageNegligent s318a6t]

-- § 319
def Act.techCore (h : Act) (s : String) : Guard := .all [
  f "Verstoß gegen die allgemein anerkannten Regeln der Technik" h.techBreach s,
  f "Gefahr für Leib oder Leben eines anderen Menschen" h.dangerLife s]
def Act.building (h : Act) (s : String) : Guard := .all [
  f "Planung, Leitung oder Ausführung eines Baues oder Abbruchs" h.buildingWork s, h.techCore s]
def Act.installing (h : Act) (s : String) : Guard := .all [
  f "In Ausübung eines Berufs oder Gewerbes" h.inTrade s,
  f "Einbau oder Änderung technischer Einrichtungen in einem Bauwerk" h.installWork s, h.techCore s]
def Act.hazard1 (h : Act) : Guard := .all [f "Vorsatz" h.intent s319a1,
  f "Vorsätzliche Gefährdung" h.dangerIntent s319a1, h.building s319a1]
def Act.hazard2 (h : Act) : Guard := .all [f "Vorsatz" h.intent s319a2,
  f "Vorsätzliche Gefährdung" h.dangerIntent s319a2, h.installing s319a2]
def Act.hazardNegDanger (h : Act) : Guard := .all [f "Vorsatz hinsichtlich der Handlung" h.intent s319a3,
  .any [h.building s319a3, h.installing s319a3], f "Gefahr fahrlässig verursacht" h.dangerNegligent s319a3]
def Act.hazardNegligent (h : Act) : Guard := .all [f "Fahrlässig gehandelt" h.actNegligent s319a4,
  .any [h.building s319a4, h.installing s319a4], f "Gefahr fahrlässig verursacht" h.dangerNegligent s319a4]

-- § 320
def Act.averted (h : Act) (s : String) : Guard :=
  .any [f "Gefahr abgewendet" h.dangerAverted s,
        .all [Guard.fact "Gefahr ohne Zutun des Täters abgewendet" h.avertedByOthers [s, r4],
              Guard.fact "Freiwilliges und ernsthaftes Bemühen" h.seriousEffort [s, r4]]]
def Act.avertBefore (h : Act) (s : String) : Guard := .all [f "Freiwillig" h.voluntary s,
  h.averted s, f "Bevor ein erheblicher Schaden entsteht" h.beforeDamage s]
def Act.reueFacility (h : Act) : Guard := .all [
  .any [h.damage r2n3, h.damageNegDanger r2n3], h.avertBefore r2n3]
def Act.reueConstruction (h : Act) : Guard := .all [
  .any [h.hazard1, h.hazard2, h.hazardNegDanger], h.avertBefore r2n4]
def Act.noPunishFacility (h : Act) : Guard := .all [h.damageNegligent r3c, h.avertBefore r3c]
def Act.noPunishConstruction (h : Act) : Guard := .all [h.hazardNegligent, h.avertBefore r3d]
def Act.effort (h : Act) : Guard := .all [f "Freiwillig" h.voluntary r4,
  f "Gefahr ohne Zutun des Täters abgewendet" h.avertedByOthers r4, f "Freiwilliges und ernsthaftes Bemühen" h.seriousEffort r4]

-- §§ 321, 322
def Act.supervision (h : Act) : Guard := f "Straftat nach den in § 321 genannten Vorschriften" h.catalogue321 s321
def Act.confiscation (h : Act) : Guard := f "Straftat nach §§ 306 bis 306c, 307 bis 314 oder 316c begangen" h.offence322 s322a
def Act.confiscationNr1 (h : Act) : Guard := .all [f "Straftat nach §§ 306 bis 306c, 307 bis 314 oder 316c begangen" h.offence322 s322n1,
  .any [f "Durch die Tat hervorgebracht" h.produced s322n1,
        f "Zur Begehung oder Vorbereitung der Tat gebraucht" h.used s322n1,
        f "Zur Begehung oder Vorbereitung der Tat bestimmt" h.destined s322n1]]
def Act.confiscationNr2 (h : Act) : Guard := .all [f "Straftat nach §§ 306 bis 306c, 307 bis 314 oder 316c begangen" h.offence322 s322n2,
  f "Straftat nach §§ 310 bis 312, 314 oder 316c" h.offence322Nr2 s322n2,
  f "Gegenstand, auf den sich die Straftat bezieht" h.relates s322n2]

def Act.dmg (h : Act) : Guard := h.damage s318a1
def Act.ownerA2 (h : Act) : Guard := h.ownerCase s297a2
def Act.veh (h : Act) : Guard := h.vehicles s297a4s1
def Act.negD (h : Act) : Guard := h.damageNegDanger s318a6n1

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  let t := fun (name : String) (r : Range) => s!"{name}: {r.text}"
  let kann := fun (r : Range) => s!"Milderung nach § 49 Abs. 2 möglich: {(discretionary r).text}"
  [b "stgb-297-1" s297a1 "Sache ohne Wissen des Reeders oder Schiffsführers an Bord eines deutschen Schiffes gebracht oder genommen" h.contrabandIntro,
   b "stgb-297-1-1" s297n1 "Beförderung verursacht die Gefahr einer Beschlagnahme oder Einziehung für Schiff oder Ladung" h.contrabandSeizure,
   b "stgb-297-1-2" s297n2 "Beförderung verursacht die Gefahr einer Bestrafung des Reeders oder Schiffsführers" h.contrabandPunishment,
   b "stgb-297-1-tail" s297t (t "Gefährdung eines Schiffes durch Bannware" (upTo 24)) h.contraband,
   b "stgb-297-2" s297a2 (t "Reeder bringt ohne Wissen des Schiffsführers Bannware an Bord" (upTo 24)) (h.ownerCase s297a2),
   b "stgb-297-3" s297a3 (t "Bannware auf ausländischem Schiff mit inländischer Ladung (Absatz 1 Nr. 1)" (upTo 24)) h.foreignCargo,
   b "stgb-297-4-1" s297a4s1 (t "Bannware in Kraft- oder Luftfahrzeugen" (upTo 24)) (h.vehicles s297a4s1),
   b "stgb-297-4-2" s297a4s2 "Halter und Führer treten an die Stelle von Reeder und Schiffsführer" (h.vehicles s297a4s2),
   b "stgb-318-1" s318a1 (t "Beschädigung wichtiger Anlagen mit Gefährdung" (span 3 60)) (h.damage s318a1),
   b "stgb-318-2" s318a2 "Der Versuch ist strafbar" h.damageAttempt,
   b "stgb-318-3" s318a3 (t "Schwere oder massenhafte Gesundheitsschädigung" (span 12 120)) h.damageHarm,
   b "stgb-318-4" s318a4 (t "Tod eines Menschen verursacht" (atLeast 3)) h.damageDeath,
   b "stgb-318-5-1" s318a5 (t "Minder schwerer Fall des Absatzes 3" (span 6 60)) h.damageLessHarm,
   b "stgb-318-5-2" s318a5 (t "Minder schwerer Fall des Absatzes 4" (span 12 120)) h.damageLessDeath,
   b "stgb-318-6" s318a6 "Fahrlässige Gefahrverursachung in den Fällen des Absatzes 1" h.damageIntro,
   b "stgb-318-6-1" s318a6n1 "Gefahr fahrlässig verursacht" (h.damageNegDanger s318a6n1),
   b "stgb-318-6-2" s318a6n2 "Fahrlässig gehandelt und Gefahr fahrlässig verursacht" (h.damageNegligent s318a6n2),
   b "stgb-318-6-tail" s318a6t (t "Fahrlässige Gefährdung durch Beschädigung wichtiger Anlagen" (upTo 36)) h.damageNegTail,
   b "stgb-319-1" s319a1 (t "Baugefährdung bei Planung, Leitung oder Ausführung" (upTo 60)) h.hazard1,
   b "stgb-319-2" s319a2 (t "Gefährdung beim Einbau technischer Einrichtungen in Ausübung eines Berufs oder Gewerbes" (upTo 60)) h.hazard2,
   b "stgb-319-3" s319a3 (t "Baugefährdung, Gefahr fahrlässig verursacht" (upTo 36)) h.hazardNegDanger,
   b "stgb-319-4" s319a4 (t "Fahrlässige Baugefährdung, Gefahr fahrlässig verursacht" (upTo 24)) h.hazardNegligent,
   b "stgb-320-2-3" r2n3 (kann (span 3 60) ++ "; Absehen von Strafe möglich") h.reueFacility,
   b "stgb-320-2-4" r2n4 (kann (upTo 60) ++ "; Absehen von Strafe möglich") h.reueConstruction,
   b "stgb-320-3-c" r3c "Keine Strafe: Gefahr freiwillig abgewendet, bevor ein erheblicher Schaden entsteht" h.noPunishFacility,
   b "stgb-320-3-d" r3d "Keine Strafe: Gefahr freiwillig abgewendet, bevor ein erheblicher Schaden entsteht" h.noPunishConstruction,
   b "stgb-320-4" r4 "Wird die Gefahr ohne Zutun des Täters abgewendet, genügt sein freiwilliges und ernsthaftes Bemühen" h.effort,
   b "stgb-321" s321 "Das Gericht kann Führungsaufsicht anordnen (§ 68 Abs. 1)" h.supervision,
   b "stgb-322" s322a "Gegenstände können eingezogen werden" h.confiscation,
   b "stgb-322-1" s322n1 "Einziehung von Tatprodukten und Tatmitteln möglich" h.confiscationNr1,
   b "stgb-322-2" s322n2 "Einziehung von Beziehungsgegenständen möglich" h.confiscationNr2]

namespace Examples

def ship : Act := { actor := "Anna Meier", bringsThing := .yes, noKnowledge := .yes, germanShip := .yes, riskSeizure := .yes }
def owner : Act := { actor := "Bernd Kohl", bringsThing := .yes, ownerWithoutCaptain := .yes, germanShip := .yes, riskPunishmentCaptain := .yes }
def foreign : Act := { actor := "Carla Voss", bringsThing := .yes, noKnowledge := .yes, foreignShip := .yes, cargoDomestic := .yes, riskSeizure := .yes }
def truck : Act := { actor := "Dirk Wolf", bringsThing := .yes, noKnowledge := .yes, vehicle := .yes, riskPunishment := .yes }
def dam : Act := { actor := "Eva Lang", facility := .yes, damaged := .yes, dangerLife := .yes }
def damNeg : Act := { dam with actor := "Finn Ruf", dangerIntent := .no, dangerNegligent := .yes }
def build : Act := { actor := "Gisela Roth", buildingWork := .yes, techBreach := .yes, dangerLife := .yes }
def install : Act := { actor := "Hugo Berg", inTrade := .yes, installWork := .yes, techBreach := .yes, dangerLife := .yes }

theorem contraband_needs_knowledge_gap_vessel_and_risk :
    ship.contraband.established ∧ ship.contrabandSeizure.established ∧
    ({ ship with riskSeizure := .no, riskPunishment := .yes } : Act).contrabandPunishment.established ∧
    owner.ownerA2.established ∧ foreign.foreignCargo.established ∧ truck.veh.established ∧
    ({ ship with noKnowledge := .no } : Act).contraband.established false ∧
    ({ ship with germanShip := .no } : Act).contraband.established false ∧
    ({ ship with riskSeizure := .no } : Act).contraband.established false ∧
    ({ ship with bringsThing := .no } : Act).contraband.established false ∧
    ({ foreign with cargoDomestic := .no } : Act).foreignCargo.established false ∧
    ({ foreign with riskSeizure := .no, riskPunishment := .yes } : Act).foreignCargo.established false ∧
    ({ owner with riskPunishmentCaptain := .no } : Act).ownerA2.established false ∧
    ({ truck with vehicle := .no } : Act).veh.established false := by
  decide +kernel

theorem damage_needs_facility_act_and_danger :
    dam.dmg.established ∧ ({ dam with damaged := .no, attempted := .yes, dangerLife := .no } : Act).damageAttempt.established ∧
    ({ dam with severeHarm := .yes } : Act).damageHarm.established ∧
    ({ dam with deathCaused := .yes } : Act).damageDeath.established ∧
    ({ dam with deathCaused := .yes, lessSevere := .yes } : Act).damageLessDeath.established ∧
    damNeg.negD.established ∧
    ({ damNeg with intent := .no, actNegligent := .yes } : Act).damageNegTail.established ∧
    ({ dam with facility := .no } : Act).dmg.established false ∧
    ({ dam with damaged := .no } : Act).dmg.established false ∧
    ({ dam with dangerLife := .no } : Act).dmg.established false ∧
    ({ dam with dangerIntent := .no } : Act).dmg.established false ∧
    dam.damageDeath.established false ∧ dam.damageAttempt.established false := by
  decide +kernel

theorem construction_needs_rule_breach_work_and_danger :
    build.hazard1.established ∧ install.hazard2.established ∧
    ({ build with dangerIntent := .no, dangerNegligent := .yes } : Act).hazardNegDanger.established ∧
    ({ install with intent := .no, actNegligent := .yes, dangerIntent := .no, dangerNegligent := .yes } : Act).hazardNegligent.established ∧
    ({ build with techBreach := .no } : Act).hazard1.established false ∧
    ({ build with buildingWork := .no } : Act).hazard1.established false ∧
    ({ build with dangerLife := .no } : Act).hazard1.established false ∧
    ({ install with inTrade := .no } : Act).hazard2.established false ∧
    ({ build with actNegligent := .yes, intent := .no, dangerNegligent := .no } : Act).hazardNegligent.established false := by
  decide +kernel

theorem repentance_needs_voluntariness_averting_and_time :
    ({ dam with voluntary := .yes, dangerAverted := .yes, beforeDamage := .yes } : Act).reueFacility.established ∧
    ({ build with voluntary := .yes, dangerAverted := .yes, beforeDamage := .yes } : Act).reueConstruction.established ∧
    ({ damNeg with intent := .no, actNegligent := .yes, voluntary := .yes, dangerAverted := .yes, beforeDamage := .yes } : Act).noPunishFacility.established ∧
    ({ build with intent := .no, actNegligent := .yes, dangerIntent := .no, dangerNegligent := .yes, voluntary := .yes, avertedByOthers := .yes, seriousEffort := .yes, beforeDamage := .yes } : Act).noPunishConstruction.established ∧
    ({ dam with voluntary := .yes, dangerAverted := .yes } : Act).reueFacility.established false ∧
    ({ dam with dangerAverted := .yes, beforeDamage := .yes } : Act).reueFacility.established false ∧
    ({ dam with voluntary := .yes, beforeDamage := .yes } : Act).reueFacility.established false ∧
    ({ dam with voluntary := .yes, avertedByOthers := .yes, beforeDamage := .yes } : Act).reueFacility.established false ∧
    ({ build with voluntary := .yes, dangerAverted := .yes, beforeDamage := .yes, techBreach := .no } : Act).reueConstruction.established false := by
  decide +kernel

theorem catalogue_and_confiscation_exclude_unlisted_offences :
    ({ dam with catalogue321 := .yes } : Act).supervision.established ∧ dam.supervision.established false ∧
    ({ dam with offence322 := .yes, used := .yes } : Act).confiscationNr1.established ∧
    ({ dam with offence322 := .yes, offence322Nr2 := .yes, relates := .yes } : Act).confiscationNr2.established ∧
    dam.confiscation.established false ∧
    ({ dam with offence322 := .yes } : Act).confiscationNr1.established false ∧
    ({ dam with offence322 := .yes, relates := .yes } : Act).confiscationNr2.established false ∧
    ({ dam with offence322Nr2 := .yes, relates := .yes } : Act).confiscationNr2.established false := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz und Fahrlässigkeit, Wissen der Beteiligten, Gefahren, Verstoß gegen Regeln der Technik, Freiwilligkeit, Gefahrabwendung und die Zugehörigkeit der Tat zu den Katalogen der §§ 321 und 322 sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "297-seizure" "Ein Matrose bringt ohne Wissen von Reeder und Schiffsführer Waffen an Bord eines deutschen Schiffes; dem Schiff droht die Beschlagnahme." ship,
  demo "297-punishment" "Ein Passagier schmuggelt Betäubungsmittel an Bord; dem Schiffsführer droht Bestrafung." { ship with riskSeizure := .no, riskPunishment := .yes },
  demo "297-captain" "Der Schiffsführer lädt ohne Wissen des Reeders Bannware, der Reeder riskiert die Beschlagnahme." { ship with noKnowledge := .no, captainWithoutOwner := .yes },
  demo "297-owner" "Der Reeder lässt ohne Wissen des Schiffsführers Bannware laden; dem Schiffsführer droht Bestrafung." owner,
  demo "297-foreign" "Ein ausländisches Schiff, das im Inland Ladung genommen hat, wird mit Bannware beladen." foreign,
  demo "297-vehicle" "Der Fahrer lädt ohne Wissen des Halters Bannware in einen Lastwagen; dem Halter droht Bestrafung." truck,
  demo "297-knowledge" "Reeder und Schiffsführer wissen von der Ladung." { ship with noKnowledge := .no },
  demo "297-foreign-ship-no-cargo" "Ein ausländisches Schiff hat keine Ladung im Inland genommen." { foreign with cargoDomestic := .no },
  demo "297-no-risk" "Die Sache bringt weder Beschlagnahme noch Bestrafung." { ship with riskSeizure := .no },
  demo "318-dike" "Der Täter reißt einen Deich ein und gefährdet dadurch das Leben von Anwohnern." dam,
  demo "318-attempt" "Der Täter setzt zur Zerstörung einer Schleuse an, beschädigt sie aber noch nicht." { dam with damaged := .no, attempted := .yes, dangerLife := .no },
  demo "318-harm" "Der Dammbruch verursacht eine schwere Gesundheitsschädigung." { dam with severeHarm := .yes },
  demo "318-death" "Der Dammbruch verursacht den Tod eines Menschen." { dam with deathCaused := .yes },
  demo "318-less-harm" "Die Gesundheitsschädigung ist ein minder schwerer Fall." { dam with severeHarm := .yes, lessSevere := .yes },
  demo "318-less-death" "Der Todesfall ist ein minder schwerer Fall." { dam with deathCaused := .yes, lessSevere := .yes },
  demo "318-negligent-danger" "Der Täter beschädigt eine Brücke vorsätzlich, verursacht die Gefahr aber nur fahrlässig." damNeg,
  demo "318-fully-negligent" "Der Täter beschädigt fahrlässig eine Brücke und verursacht die Gefahr fahrlässig." { damNeg with intent := .no, actNegligent := .yes },
  demo "318-no-danger" "Niemand wird durch die Beschädigung gefährdet." { dam with dangerLife := .no },
  demo "318-no-facility" "Der beschädigte Gegenstand ist keine wichtige Anlage." { dam with facility := .no },
  demo "319-construction" "Ein Bauleiter missachtet beim Bau die anerkannten Regeln der Technik und gefährdet Arbeiter." build,
  demo "319-installation" "Ein Gewerbetreibender baut Gasleitungen entgegen den anerkannten Regeln der Technik ein und gefährdet Bewohner." install,
  demo "319-negligent-danger" "Der Bauleiter verstößt vorsätzlich gegen die Regeln, verursacht die Gefahr aber fahrlässig." { build with dangerIntent := .no, dangerNegligent := .yes },
  demo "319-fully-negligent" "Der Handwerker verstößt fahrlässig gegen die Regeln und verursacht die Gefahr fahrlässig." { install with intent := .no, actNegligent := .yes, dangerIntent := .no, dangerNegligent := .yes },
  demo "319-no-breach" "Der Bau folgt den anerkannten Regeln der Technik." { build with techBreach := .no },
  demo "319-not-trade" "Der Einbau erfolgt nicht in Ausübung eines Berufs oder Gewerbes." { install with inTrade := .no },
  demo "320-facility-averted" "Der Täter wendet die Gefahr eines Dammbruchs freiwillig ab, bevor ein erheblicher Schaden entsteht." { dam with voluntary := .yes, dangerAverted := .yes, beforeDamage := .yes },
  demo "320-construction-averted" "Der Bauleiter lässt den Bau freiwillig sichern, bevor ein erheblicher Schaden entsteht." { build with voluntary := .yes, dangerAverted := .yes, beforeDamage := .yes },
  demo "320-after-damage" "Die Gefahr wird erst nach einem erheblichen Schaden abgewendet." { dam with voluntary := .yes, dangerAverted := .yes },
  demo "320-negligent-facility" "Der Täter wendet die Gefahr nach fahrlässiger Beschädigung freiwillig und rechtzeitig ab." { damNeg with intent := .no, actNegligent := .yes, voluntary := .yes, dangerAverted := .yes, beforeDamage := .yes },
  demo "320-negligent-construction" "Der Handwerker bemüht sich ernsthaft; Dritte wenden die Gefahr rechtzeitig ab." { install with intent := .no, actNegligent := .yes, dangerIntent := .no, dangerNegligent := .yes, voluntary := .yes, avertedByOthers := .yes, seriousEffort := .yes, beforeDamage := .yes },
  demo "320-no-effort" "Dritte wenden die Gefahr ab; der Täter hat sich nicht bemüht." { dam with voluntary := .yes, avertedByOthers := .yes, beforeDamage := .yes },
  demo "321-listed" "Der Täter hat eine in § 321 genannte Tat begangen." { dam with catalogue321 := .yes },
  demo "321-unlisted" "Die Tat nach § 318 gehört nicht zu den Taten des § 321." dam,
  demo "322-instrument" "Der Täter hat ein Gerät zur Begehung einer Sprengstofftat gebraucht." { dam with offence322 := .yes, used := .yes },
  demo "322-object" "Der Gegenstand der Vergiftung (§ 314) wird eingezogen." { dam with offence322 := .yes, offence322Nr2 := .yes, relates := .yes },
  demo "322-not-listed" "Die Tat nach § 318 oder § 319 steht nicht im Katalog des § 322." { dam with used := .yes }
]

end Examples

def package : Package := ⟨"installations-and-construction",
  "Bannware, Beschädigung wichtiger Anlagen, Baugefährdung, tätige Reue, Führungsaufsicht und Einziehung nach §§ 297 und 318 bis 322 StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.InstallationsAndConstruction
