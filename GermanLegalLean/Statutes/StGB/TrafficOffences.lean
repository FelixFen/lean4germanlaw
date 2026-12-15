import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.TrafficOffences

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev leaveSource := "stgb.142.1.1.leaving-accident-scene"
abbrev presenceSource := "stgb.142.1.1.1.determinations-by-presence"
abbrev waitSource := "stgb.142.1.1.2.waited-reasonable-time"
abbrev leavePenaltySource := "stgb.142.1.1.penalty-up-to-three-years"
abbrev laterSource := "stgb.142.2.1.later-enabling-required"
abbrev afterWaitSource := "stgb.142.2.1.1.after-waiting-period"
abbrev justifiedSource := "stgb.142.2.1.2.justified-or-excused"
abbrev notPromptSource := "stgb.142.2.1.not-promptly-enabled"
abbrev notifySource := "stgb.142.3.1.notification-and-availability"
abbrev frustrationSource := "stgb.142.3.2.intentional-frustration"
abbrev reliefSource := "stgb.142.4.1.mitigation-or-dispensing"
abbrev participantSource := "stgb.142.5.1.accident-participant"
abbrev trafficSource := "stgb.315c.1.1.road-traffic"
abbrev unfitSource := "stgb.315c.1.1.1.unfit-to-drive"
abbrev grossSource := "stgb.315c.1.1.2.grossly-reckless"
abbrev dangerSource := "stgb.315c.1.1.concrete-danger"
abbrev dangerPenaltySource := "stgb.315c.1.1.penalty-up-to-five-years"
abbrev negligentDangerSource := "stgb.315c.3.1.1.danger-negligently-caused"
abbrev negligentBothSource := "stgb.315c.3.1.2.act-and-danger-negligent"
abbrev negligentPenaltySource := "stgb.315c.3.1.penalty-up-to-two-years"
abbrev drunkSource := "stgb.316.1.1.drunk-driving"
abbrev drunkPenaltySource := "stgb.316.1.1.penalty-up-to-one-year"
abbrev subsidiarySource := "stgb.316.1.1.subsidiary-to-315a-315c"
abbrev drunkNegligentSource := "stgb.316.2.1.negligent-drunk-driving"

def accidentRange : Range := { maxMonths := 36, fineMaxRates := some 360 }
def dangerRange : Range := { maxMonths := 60, fineMaxRates := some 360 }
def negligentDangerRange : Range := { maxMonths := 24, fineMaxRates := some 360 }
def drunkRange : Range := { maxMonths := 12, fineMaxRates := some 360 }

/-- Unfall im Straßenverkehr und das Verhalten danach (§ 142). -/
structure Accident where
  actor : String
  accident : Evidence := .yes
  participant : Evidence := .yes
  left : Evidence := .yes
  /-- Feststellungsinteresse: Es gab Feststellungen zugunsten anderer Beteiligter oder Geschädigter zu treffen. -/
  needForDeterminations : Evidence := .yes
  enabledBefore : Evidence := .no
  waited : Evidence := .no
  nobodyWilling : Evidence := .no
  justified : Evidence := .no
  notified : Evidence := .no
  detailsGiven : Evidence := .no
  vehicleAvailable : Evidence := .no
  frustrated : Evidence := .no
  prompt : Evidence := .no
  within24h : Evidence := .no
  outsideFlowingTraffic : Evidence := .no
  minorDamageOnly : Evidence := .no
  voluntary : Evidence := .no
  deriving Repr

def Accident.waitedOut (a : Accident) (src : String) : Guard := .all [
  .fact "Eine nach den Umständen angemessene Zeit ist gewartet worden" a.waited [src],
  .fact "Niemand war bereit, die Feststellungen zu treffen" a.nobodyWilling [src]]

def Accident.scene (a : Accident) : Guard := .all [
  .fact "Ein Unfall im Straßenverkehr liegt vor" a.accident [leaveSource],
  .fact "Der Täter ist Unfallbeteiligter (Abs. 5)" a.participant [participantSource],
  .fact "Er hat sich vom Unfallort entfernt" a.left [leaveSource],
  .fact "Es bestand ein Feststellungsinteresse" a.needForDeterminations [presenceSource]]

def Accident.leaving (a : Accident) : Guard := .all [
  a.scene,
  .deny (.fact "Die Feststellungen sind durch Anwesenheit und Angabe ermöglicht" a.enabledBefore [presenceSource]),
  .deny (a.waitedOut waitSource),
  .deny (.fact "Der Täter hat sich berechtigt oder entschuldigt entfernt" a.justified [justifiedSource])]

def Accident.enabling (a : Accident) : Guard := .all [
  .fact "Mitteilung an Berechtigten oder nahe Polizeidienststelle" a.notified [notifySource],
  .fact "Anschrift, Aufenthalt, Kennzeichen und Standort sind angegeben, das Fahrzeug steht bereit" a.detailsGiven [notifySource],
  .fact "Das Fahrzeug wird für eine zumutbare Zeit zur Verfügung gehalten" a.vehicleAvailable [notifySource],
  .deny (.fact "Der Täter vereitelt die Feststellungen absichtlich" a.frustrated [frustrationSource])]

def Accident.laterDuty (a : Accident) : Guard := .all [
  a.scene,
  .any [a.waitedOut afterWaitSource, .fact "Berechtigt oder entschuldigt entfernt" a.justified [justifiedSource]],
  .deny (.all [a.enabling, .fact "Unverzüglich nachträglich ermöglicht" a.prompt [notPromptSource]])]

def Accident.relief (a : Accident) : Guard := .all [
  .any [a.leaving, a.laterDuty],
  a.enabling,
  .fact "Innerhalb von 24 Stunden nach dem Unfall" a.within24h [reliefSource],
  .fact "Unfall außerhalb des fließenden Verkehrs" a.outsideFlowingTraffic [reliefSource],
  .fact "Ausschließlich nicht bedeutender Sachschaden" a.minorDamageOnly [reliefSource],
  .fact "Freiwillig" a.voluntary [reliefSource]]

def Accident.findings (a : Accident) : List (Branch String) :=
  [⟨"stgb-142-1-leaving", [leaveSource, presenceSource, waitSource, leavePenaltySource], a.actor,
     s!"Unerlaubtes Entfernen vom Unfallort: {accidentRange.text}", a.leaving, none⟩,
   ⟨"stgb-142-2-later", [laterSource, afterWaitSource, justifiedSource, notPromptSource], a.actor,
     s!"Unerlaubtes Entfernen durch unterlassene nachträgliche Feststellung: {accidentRange.text}", a.laterDuty, none⟩,
   ⟨"stgb-142-3-enabling", [notifySource, frustrationSource], a.actor,
     "Die Pflicht zur nachträglichen Ermöglichung der Feststellungen ist erfüllt", a.enabling, none⟩,
   ⟨"stgb-142-4-relief", [reliefSource], a.actor,
     s!"Pflichtmilderung nach § 49 Abs. 1 ({(Mitigation.mandatory accidentRange).text}) oder Absehen von Strafe", a.relief, none⟩,
   ⟨"stgb-142-5-participant", [participantSource], a.actor, "Unfallbeteiligter im Sinne des § 142",
     .fact "Das Verhalten kann zur Verursachung des Unfalls beigetragen haben" a.participant [participantSource], none⟩]

/-- Gefährdung des Straßenverkehrs (§ 315c) und Trunkenheit im Verkehr (§ 316).
    Die Grenze der Fahruntüchtigkeit ist Rechtsprechung und deshalb Eingabe. -/
structure Drive where
  actor : String
  publicTraffic : Evidence := .yes
  driving : Evidence := .yes
  intoxicated : Evidence := .yes
  defect : Evidence := .no
  grossReckless : Evidence := .no
  /-- Verkehrsverstöße nach § 315c Abs. 1 Nr. 2 Buchst. a bis g als Nummern 1 bis 7. -/
  violations : List Nat := []
  dangerPerson : Evidence := .no
  dangerProperty : Evidence := .no
  actIntent : Evidence := .yes
  actNegligence : Evidence := .no
  dangerIntent : Evidence := .yes
  dangerNegligence : Evidence := .no
  coveredBy315a : Evidence := .no
  deriving Repr

def Drive.unfitConduct (d : Drive) : Guard := .all [
  .fact "Der Täter führt ein Fahrzeug" d.driving [unfitSource],
  .any [.fact "Fahruntüchtig infolge alkoholischer Getränke oder anderer berauschender Mittel" d.intoxicated [unfitSource],
        .fact "Fahruntüchtig infolge geistiger oder körperlicher Mängel" d.defect [unfitSource]]]

def Drive.recklessConduct (d : Drive) : Guard := .all [
  .fact "Grob verkehrswidrig und rücksichtslos" d.grossReckless [grossSource],
  .check "Ein Verstoß nach Nr. 2 Buchst. a bis g ist verwirklicht" (d.violations.any (fun n => 1 ≤ n && n ≤ 7))]

def Drive.danger (d : Drive) : Guard := .any [
  .fact "Leib oder Leben eines anderen Menschen ist konkret gefährdet" d.dangerPerson [dangerSource],
  .fact "Fremde Sachen von bedeutendem Wert sind konkret gefährdet" d.dangerProperty [dangerSource]]

def Drive.road (d : Drive) : Guard := .fact "Im Straßenverkehr" d.publicTraffic [trafficSource]

def Drive.deliberate (d : Drive) : Guard := .all [
  .fact "Vorsatz hinsichtlich der Tathandlung" d.actIntent [dangerSource],
  .fact "Vorsatz hinsichtlich der Gefahr" d.dangerIntent [dangerSource]]

def Drive.intentionalNr1 (d : Drive) : Guard := .all [d.road, d.unfitConduct, d.danger, d.deliberate]
def Drive.intentionalNr2 (d : Drive) : Guard := .all [d.road, d.recklessConduct, d.danger, d.deliberate]

def Drive.conductOffence (d : Drive) : Guard := .any [d.unfitConduct, d.recklessConduct]

/-- Abs. 3 Nr. 1: vorsätzliche Handlung, fahrlässig verursachte Gefahr. -/
def Drive.negligentDanger (d : Drive) : Guard := .all [
  d.road, d.conductOffence, d.danger,
  .fact "Vorsatz hinsichtlich der Tathandlung" d.actIntent [negligentDangerSource],
  .deny (.fact "Vorsatz hinsichtlich der Gefahr" d.dangerIntent [negligentDangerSource]),
  .fact "Die Gefahr ist fahrlässig verursacht" d.dangerNegligence [negligentDangerSource]]

/-- Abs. 3 Nr. 2: fahrlässige Handlung und fahrlässig verursachte Gefahr. -/
def Drive.negligentBoth (d : Drive) : Guard := .all [
  d.road, d.conductOffence, d.danger,
  .deny (.fact "Vorsatz hinsichtlich der Tathandlung" d.actIntent [negligentBothSource]),
  .fact "Die Handlung ist fahrlässig" d.actNegligence [negligentBothSource],
  .fact "Die Gefahr ist fahrlässig verursacht" d.dangerNegligence [negligentBothSource]]

def Drive.endangerment (d : Drive) : Guard :=
  .any [d.intentionalNr1, d.intentionalNr2, d.negligentDanger, d.negligentBoth]

def Drive.drunkBase (d : Drive) : Guard := .all [
  .fact "Im Verkehr" d.publicTraffic [drunkSource],
  .fact "Der Täter führt ein Fahrzeug" d.driving [drunkSource],
  .fact "Fahruntüchtig infolge alkoholischer Getränke oder anderer berauschender Mittel" d.intoxicated [drunkSource]]

def Drive.notDisplaced (d : Drive) : Guard := .all [
  .deny d.endangerment,
  .deny (.fact "Die Tat ist in § 315a mit Strafe bedroht" d.coveredBy315a [subsidiarySource])]

def Drive.drunkIntentional (d : Drive) : Guard := .all [
  d.drunkBase, .fact "Vorsatz" d.actIntent [drunkSource], d.notDisplaced]

def Drive.drunkNegligent (d : Drive) : Guard := .all [
  d.drunkBase, .deny (.fact "Vorsatz" d.actIntent [drunkNegligentSource]),
  .fact "Fahrlässigkeit" d.actNegligence [drunkNegligentSource], d.notDisplaced]

def Drive.displaced (d : Drive) : Guard := .all [
  d.drunkBase, .any [.fact "Vorsatz" d.actIntent [subsidiarySource], .fact "Fahrlässigkeit" d.actNegligence [subsidiarySource]],
  .any [d.endangerment, .fact "Die Tat ist in § 315a mit Strafe bedroht" d.coveredBy315a [subsidiarySource]]]

def Drive.findings (d : Drive) : List (Branch String) :=
  [⟨"stgb-315c-1-unfit", [trafficSource, unfitSource, dangerSource, dangerPenaltySource], d.actor,
     s!"Gefährdung des Straßenverkehrs durch Fahruntüchtigkeit: {dangerRange.text}", d.intentionalNr1, none⟩,
   ⟨"stgb-315c-1-reckless", [trafficSource, grossSource, dangerSource, dangerPenaltySource], d.actor,
     s!"Gefährdung des Straßenverkehrs durch grob verkehrswidriges Verhalten: {dangerRange.text}", d.intentionalNr2, none⟩,
   ⟨"stgb-315c-3-1-negligent-danger", [negligentDangerSource, negligentPenaltySource], d.actor,
     s!"Vorsätzliche Handlung, fahrlässig verursachte Gefahr: {negligentDangerRange.text}", d.negligentDanger, none⟩,
   ⟨"stgb-315c-3-2-negligent-both", [negligentBothSource, negligentPenaltySource], d.actor,
     s!"Fahrlässige Handlung und fahrlässig verursachte Gefahr: {negligentDangerRange.text}", d.negligentBoth, none⟩,
   ⟨"stgb-316-1-drunk", [drunkSource, drunkPenaltySource, subsidiarySource], d.actor,
     s!"Trunkenheit im Verkehr: {drunkRange.text}", d.drunkIntentional, none⟩,
   ⟨"stgb-316-2-negligent", [drunkNegligentSource, drunkSource, drunkPenaltySource, subsidiarySource], d.actor,
     s!"Fahrlässige Trunkenheit im Verkehr: {drunkRange.text}", d.drunkNegligent, none⟩,
   ⟨"stgb-316-displaced", [subsidiarySource], d.actor,
     "§ 316 tritt hinter § 315a oder § 315c zurück", d.displaced, none⟩]

namespace Examples

def leaver : Accident := { actor := "Ina Berg" }
def waiter : Accident := { actor := "Ina Berg", waited := .yes, nobodyWilling := .yes }
def hospital : Accident := { actor := "Ina Berg", justified := .yes }
def caller : Accident :=
  { actor := "Ina Berg", notified := .yes, detailsGiven := .yes, vehicleAvailable := .yes, prompt := .yes, justified := .yes }
def lateParker : Accident :=
  { actor := "Ina Berg", notified := .yes, detailsGiven := .yes, vehicleAvailable := .yes,
    within24h := .yes, outsideFlowingTraffic := .yes, minorDamageOnly := .yes, voluntary := .yes }

def drunk : Drive := { actor := "Tom Wald" }
def drunkDanger : Drive := { actor := "Tom Wald", dangerPerson := .yes }
def overtaker : Drive :=
  { actor := "Tom Wald", intoxicated := .no, grossReckless := .yes, violations := [2], dangerPerson := .yes }

theorem waiting_moves_the_offence_to_paragraph_2 :
    leaver.leaving.established ∧ waiter.leaving.established false ∧ waiter.laterDuty.established ∧
    ({ waiter with notified := .yes, detailsGiven := .yes, vehicleAvailable := .yes, prompt := .yes } : Accident).laterDuty.established false := by decide

theorem no_interest_no_offence :
    ({ leaver with needForDeterminations := .no } : Accident).leaving.established false ∧
    ({ waiter with needForDeterminations := .no } : Accident).laterDuty.established false := by decide

theorem justified_departure_needs_later_enabling :
    hospital.leaving.established false ∧ hospital.laterDuty.established ∧
    caller.laterDuty.established false ∧ caller.enabling.established := by decide

theorem enabling_needs_every_step_and_no_frustration :
    lateParker.enabling.established ∧
    ({ lateParker with notified := .no } : Accident).enabling.established false ∧
    ({ lateParker with vehicleAvailable := .no } : Accident).enabling.established false ∧
    ({ lateParker with frustrated := .yes } : Accident).enabling.established false := by decide

theorem relief_needs_all_conditions_and_mitigates_to_two_thirds_of_the_range :
    lateParker.relief.established ∧
    ({ lateParker with within24h := .no } : Accident).relief.established false ∧
    ({ lateParker with minorDamageOnly := .no } : Accident).relief.established false ∧
    ({ lateParker with outsideFlowingTraffic := .no } : Accident).relief.established false ∧
    ({ lateParker with voluntary := .no } : Accident).relief.established false ∧
    Mitigation.mandatory accidentRange = { minMonths := 1, maxMonths := 27, fineMaxRates := some 270 } := by decide

theorem drunk_driving_without_danger_is_only_paragraph_316 :
    drunk.drunkIntentional.established ∧ drunk.endangerment.established false ∧ drunk.displaced.established false := by decide

theorem danger_displaces_paragraph_316 :
    drunkDanger.intentionalNr1.established ∧ drunkDanger.drunkIntentional.established false ∧
    drunkDanger.displaced.established ∧
    ({ drunkDanger with coveredBy315a := .yes, dangerPerson := .no } : Drive).drunkIntentional.established false := by decide

theorem negligence_combinations_of_paragraph_315c_3 :
    ({ drunkDanger with dangerIntent := .no, dangerNegligence := .yes } : Drive).negligentDanger.established ∧
    ({ drunkDanger with dangerIntent := .no, dangerNegligence := .yes } : Drive).intentionalNr1.established false ∧
    ({ drunkDanger with actIntent := .no, actNegligence := .yes, dangerIntent := .no, dangerNegligence := .yes } : Drive).negligentBoth.established ∧
    ({ drunkDanger with actIntent := .no, actNegligence := .yes, dangerIntent := .no, dangerNegligence := .yes } : Drive).negligentDanger.established false := by decide

theorem danger_must_be_concrete_and_conduct_listed :
    overtaker.intentionalNr2.established ∧ overtaker.displaced.established false ∧
    ({ overtaker with dangerPerson := .no } : Drive).endangerment.established false ∧
    ({ overtaker with violations := [] } : Drive).endangerment.established false ∧
    ({ overtaker with dangerPerson := .no, dangerProperty := .yes } : Drive).intentionalNr2.established := by decide

theorem negligent_drunk_driving_needs_no_intent :
    ({ drunk with actIntent := .no, actNegligence := .yes } : Drive).drunkNegligent.established ∧
    ({ drunk with actIntent := .no, actNegligence := .yes } : Drive).drunkIntentional.established false ∧
    ({ drunk with publicTraffic := .no } : Drive).drunkNegligent.established false := by decide

private def accidentDemo (id description : String) (a : Accident) : PackageCase :=
  ⟨"stgb-" ++ id, description, a.findings, none, [],
    ["Unfall, Beteiligung, Wartezeit, Mitteilung und Schadenshöhe sind festgestellt."]⟩

private def driveDemo (id description : String) (d : Drive) : PackageCase :=
  ⟨"stgb-" ++ id, description, d.findings, none, [],
    ["Fahruntüchtigkeit, Vorsatz oder Fahrlässigkeit und die konkrete Gefahr sind festgestellt."]⟩

def cases : List PackageCase := [
  accidentDemo "142-leaving" "Die Fahrerin streift ein parkendes Auto und fährt weiter, ohne zu warten." leaver,
  accidentDemo "142-waited" "Die Fahrerin wartet eine Stunde, niemand erscheint, dann fährt sie ohne Nachricht weg." waiter,
  accidentDemo "142-justified" "Die verletzte Fahrerin lässt sich ins Krankenhaus fahren und meldet sich nicht." hospital,
  accidentDemo "142-enabled-later" "Die verletzte Fahrerin meldet sich aus dem Krankenhaus sofort bei der Polizei." caller,
  accidentDemo "142-no-interest" "Die Fahrerin rollt gegen einen Poller, der unbeschädigt bleibt, und fährt weiter."
    { leaver with needForDeterminations := .no },
  accidentDemo "142-relief" "Die Fahrerin streift nachts ein parkendes Auto und meldet sich am Morgen bei der Polizei." lateParker,
  accidentDemo "142-frustrated" "Die Fahrerin meldet sich bei der Polizei, trinkt aber vorher Alkohol nach, um die Feststellung zu vereiteln."
    { lateParker with frustrated := .yes },
  accidentDemo "142-not-participant" "Ein Fußgänger entfernt sich, dessen Verhalten den Unfall nicht verursacht haben kann."
    { leaver with participant := .no },
  driveDemo "316-no-danger" "Der Fahrer ist alkoholbedingt fahruntüchtig und wird bei einer Kontrolle angehalten." drunk,
  driveDemo "316-private-ground" "Der Betrunkene fährt auf seinem eigenen Grundstück." { drunk with publicTraffic := .no },
  driveDemo "316-2-negligent" "Der Fahrer glaubt nach dem Abend, wieder fahrtüchtig zu sein." { drunk with actIntent := .no, actNegligence := .yes },
  driveDemo "315c-1-drunk-danger" "Der betrunkene Fahrer schneidet einen Radfahrer, der gerade noch ausweicht." drunkDanger,
  driveDemo "315c-1-overtaking" "Ein nüchterner Fahrer überholt vor einer Kuppe, ein Gegenverkehrsfahrer muss ausweichen." overtaker,
  driveDemo "315c-no-danger" "Ein nüchterner Fahrer überholt verbotswidrig, aber es kommt niemand in Gefahr."
    { overtaker with dangerPerson := .no },
  driveDemo "315c-3-1-negligent-danger" "Der Fahrer fährt vorsätzlich betrunken und gefährdet fahrlässig einen Fußgänger."
    { drunkDanger with dangerIntent := .no, dangerNegligence := .yes },
  driveDemo "315c-3-2-negligent-both" "Der Fahrer hält sich fahrlässig für fahrtüchtig und gefährdet fahrlässig einen Radfahrer."
    { drunkDanger with actIntent := .no, actNegligence := .yes, dangerIntent := .no, dangerNegligence := .yes }
]

end Examples

def package : Package := ⟨"traffic-offences","Unerlaubtes Entfernen vom Unfallort, Gefährdung des Straßenverkehrs und Trunkenheit im Verkehr nach §§ 142, 315c, 316 StGB",Examples.cases⟩

end GermanLegalLean.StGB.TrafficOffences
